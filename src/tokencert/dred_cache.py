"""Incremental O(delta) DRed (Delete-and-Rederive) cache for BPE rules & grammar masks.

Mirrors the Lean 4.37.0 `TokenCert.checkDRedReuse` invariant:
  - Every cached certificate entry records `(entry_epoch, deps, payload, digest_sha256)`.
  - On a dictionary merge-rule or JSON-schema delta `changed_deps`:
      1. `live_epoch` increments monotonically.
      2. Delete phase: ONLY entries whose `deps & changed_deps != empty` are invalidated.
      3. Rederive phase: ONLY invalidated entries are re-synthesized & re-certified.
      4. Untouched entries with `deps ∩ dirty == empty` remain reusable in `O(1)` with `0` stale certs.
  - Strictly fail-closed: reading a dirty, stale-epoch, or digest-tampered entry raises
    `StaleCacheError` (blocking `ATK-11` and `ATK-12`).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

from tokencert.checker import check_dred_reuse
from tokencert.ir import DRedMeta, canonical_sha256_hex


class StaleCacheError(RuntimeError):
    """Raised fail-closed when a stale, invalidated, or tampered DRed cache entry is accessed."""


@dataclass
class DRedCacheEntry:
    entry_id: str
    deps: frozenset[int]
    entry_epoch: int
    value: Any
    digest_sha256: str
    dirty: bool = False


@dataclass(frozen=True)
class DRedDeltaStats:
    old_epoch: int
    new_epoch: int
    changed_deps: tuple[int, ...]
    total_entries: int
    invalidated_entries: int
    recomputed_entries: int
    reused_entries: int
    stale_served: int


class DRedCertificateCache:
    """Dependency-tracked incremental DRed cache for BPE rules and constrained-decoding masks."""

    def __init__(self) -> None:
        self._live_epoch: int = 1
        self._entries: dict[str, DRedCacheEntry] = {}
        self._producers: dict[str, Callable[[], Any]] = {}
        self._dep_to_entries: dict[int, set[str]] = {}
        self._last_dirty_deps: frozenset[int] = frozenset()
        self._stale_served: int = 0
        self._total_recomputes: int = 0
        self._total_reuses: int = 0

    @property
    def live_epoch(self) -> int:
        return self._live_epoch

    @property
    def stale_served(self) -> int:
        return self._stale_served

    @property
    def total_entries(self) -> int:
        return len(self._entries)

    def _compute_entry_digest(
        self,
        entry_id: str,
        deps: frozenset[int],
        entry_epoch: int,
        value: Any,
    ) -> str:
        return canonical_sha256_hex(
            {
                "entry_id": entry_id,
                "deps": sorted(deps),
                "entry_epoch": entry_epoch,
                "value": value,
            }
        )

    def register(
        self,
        entry_id: str,
        deps: set[int] | frozenset[int] | list[int] | tuple[int, ...],
        producer: Callable[[], Any],
    ) -> DRedCacheEntry:
        """Compute, hash, and register a dependency-tracked certificate entry."""
        dep_set = frozenset(deps)
        if entry_id in self._entries:
            for old_dep in self._entries[entry_id].deps:
                self._dep_to_entries.get(old_dep, set()).discard(entry_id)

        val = producer()
        digest = self._compute_entry_digest(entry_id, dep_set, self._live_epoch, val)
        entry = DRedCacheEntry(
            entry_id=entry_id,
            deps=dep_set,
            entry_epoch=self._live_epoch,
            value=val,
            digest_sha256=digest,
            dirty=False,
        )
        self._entries[entry_id] = entry
        self._producers[entry_id] = producer
        for d in dep_set:
            self._dep_to_entries.setdefault(d, set()).add(entry_id)
        self._total_recomputes += 1
        return entry

    def mark_dirty(
        self,
        changed_deps: set[int] | list[int] | tuple[int, ...],
    ) -> list[str]:
        """DRed Delete phase only: advance epoch and mark impacted entries dirty without rederiving."""
        dirty_set = frozenset(changed_deps)
        self._live_epoch += 1
        self._last_dirty_deps = dirty_set

        impacted: set[str] = set()
        for d in dirty_set:
            impacted.update(self._dep_to_entries.get(d, set()))

        for eid in impacted:
            self._entries[eid].dirty = True
        return sorted(impacted)

    def apply_delta(
        self,
        changed_deps: set[int] | list[int] | tuple[int, ...],
    ) -> DRedDeltaStats:
        """Execute full DRed Delete + Rederive cycle in `O(|impacted|)` time."""
        old_epoch = self._live_epoch
        impacted = self.mark_dirty(changed_deps)

        recomputed = 0
        for eid in impacted:
            entry = self._entries[eid]
            val = self._producers[eid]()
            entry.value = val
            entry.entry_epoch = self._live_epoch
            entry.digest_sha256 = self._compute_entry_digest(
                eid, entry.deps, self._live_epoch, val
            )
            entry.dirty = False
            recomputed += 1
            self._total_recomputes += 1

        reused = len(self._entries) - recomputed
        self._total_reuses += reused
        return DRedDeltaStats(
            old_epoch=old_epoch,
            new_epoch=self._live_epoch,
            changed_deps=tuple(sorted(changed_deps)),
            total_entries=len(self._entries),
            invalidated_entries=len(impacted),
            recomputed_entries=recomputed,
            reused_entries=reused,
            stale_served=self._stale_served,
        )

    def dred_meta_for(self, entry_id: str) -> DRedMeta:
        """Construct a Lean-compatible `DRedMeta` receipt for `entry_id`."""
        entry = self._entries[entry_id]
        return DRedMeta(
            entry_epoch=entry.entry_epoch,
            live_epoch=self._live_epoch,
            deps=tuple(sorted(entry.deps)),
            dirty=tuple(sorted(self._last_dirty_deps)),
        )

    def get_certified(self, entry_id: str) -> Any:
        """Retrieve a certified entry, failing closed on dirty, stale, or tampered state (ATK-11)."""
        if entry_id not in self._entries:
            raise StaleCacheError(f"Unknown DRed cache entry: {entry_id}")
        entry = self._entries[entry_id]
        if entry.dirty:
            raise StaleCacheError(
                f"DRed entry {entry_id!r} is dirty after epoch advance ({entry.entry_epoch} < {self._live_epoch})"
            )
        meta = self.dred_meta_for(entry_id)
        if not check_dred_reuse(meta):
            raise StaleCacheError(
                f"DRed reuse gate rejected entry {entry_id!r}: deps intersect dirty set"
            )
        expected_digest = self._compute_entry_digest(
            entry.entry_id, entry.deps, entry.entry_epoch, entry.value
        )
        if entry.digest_sha256 != expected_digest:
            raise StaleCacheError(f"DRed digest mismatch (tampered entry) for {entry_id!r}")
        return entry.value

    def verify_external_snapshot(
        self,
        entry_id: str,
        claimed_epoch: int,
        claimed_digest: str,
    ) -> bool:
        """Fail-closed freshness check for an externally cached token-mask or cut certificate."""
        if entry_id not in self._entries:
            return False
        entry = self._entries[entry_id]
        if entry.dirty:
            return False
        meta = DRedMeta(
            entry_epoch=claimed_epoch,
            live_epoch=self._live_epoch,
            deps=tuple(sorted(entry.deps)),
            dirty=tuple(sorted(self._last_dirty_deps)),
        )
        if not check_dred_reuse(meta):
            return False
        return claimed_digest == entry.digest_sha256
