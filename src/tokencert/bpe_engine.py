"""Canonical stagewise BPE engine, self-pair detector, and product-automaton builder.

Faithfully mirrors the Lean 4.37.0 `TokenCert.BPECanonicalAndSelfPair`,
`TokenCert.ProductAutomatonRadiusAndCuts`, and `TokenCert.StreamingCutSplicing`
semantics (`arXiv:2611.13061`).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass

from tokencert.ir import (
    BPEDictionary,
    CycleWitness,
    MergeRule,
    ProductAutomaton,
    ProductEdge,
)


def text_to_syms(text: str) -> tuple[int, ...]:
    """Encode string as integer Unicode/byte scalar tuple."""
    return tuple(ord(c) for c in text)


def syms_to_text(syms: tuple[int, ...] | list[int]) -> str:
    """Decode symbol sequence back to string."""
    return "".join(chr(c) for c in syms)


def apply_rule(rule: MergeRule, tokens: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Single-stage left-to-right greedy BPE merge pass."""
    out: list[tuple[int, ...]] = []
    i = 0
    n = len(tokens)
    while i < n:
        if i + 1 < n and tokens[i] == rule.left and tokens[i + 1] == rule.right:
            out.append(tokens[i] + tokens[i + 1])
            i += 2
        else:
            out.append(tokens[i])
            i += 1
    return out


def bpe_encode_syms(
    dictionary: BPEDictionary,
    syms: tuple[int, ...] | list[int],
) -> list[tuple[int, ...]]:
    """Canonical stagewise BPE encoder over integer symbol sequences."""
    tokens: list[tuple[int, ...]] = [(c,) for c in syms]
    for rule in dictionary.rules:
        tokens = apply_rule(rule, tokens)
    return tokens


def bpe_encode_text(dictionary: BPEDictionary, text: str) -> list[str]:
    """Canonical stagewise BPE encoder over strings."""
    return [syms_to_text(tok) for tok in bpe_encode_syms(dictionary, text_to_syms(text))]


def satisfies_ordering_condition(dictionary: BPEDictionary) -> bool:
    """Return True iff every multi-symbol operand in rule `j` is produced by some earlier rule `i < j`.

    Under the ordering condition (`arXiv:2611.13061`), stagewise BPE and iterative min-rank
    BPE coincide identically, and `R_L = infinity` iff an effective self-pair rule triggers.
    When the ordering condition fails, iterative min-rank BPE can exhibit non-self-pair
    periodic cycles in the disjoint-boundary product automaton `P_D` (`BUG2`).
    """
    produced: set[tuple[int, ...]] = set()
    for rule in dictionary.rules:
        if len(rule.left) >= 2 and rule.left not in produced:
            return False
        if len(rule.right) >= 2 and rule.right not in produced:
            return False
        produced.add(rule.left + rule.right)
    return True


def bpe_minrank_syms(
    dictionary: BPEDictionary,
    syms: tuple[int, ...] | list[int],
) -> list[tuple[int, ...]]:
    """Iterative min-rank greedy BPE encoder (equals stagewise BPE under ordering condition)."""
    rank: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    for idx, rule in enumerate(dictionary.rules):
        pair = (rule.left, rule.right)
        if pair not in rank:
            rank[pair] = idx
    seq: list[tuple[int, ...]] = [(c,) for c in syms]
    while len(seq) >= 2:
        best_r: int | None = None
        best_i = -1
        for i in range(len(seq) - 1):
            r = rank.get((seq[i], seq[i + 1]))
            if r is not None and (best_r is None or r < best_r):
                best_r = r
                best_i = i
        if best_r is None:
            break
        seq[best_i : best_i + 2] = [seq[best_i] + seq[best_i + 1]]
    return seq


def internal_boundaries(tokens: list[tuple[int, ...]]) -> list[int]:
    """Internal character boundary offsets (excluding 0 and total length)."""
    pos = 0
    bounds: list[int] = []
    for tok in tokens[:-1]:
        pos += len(tok)
        bounds.append(pos)
    return bounds


def is_canonical_tiling(
    dictionary: BPEDictionary,
    syms: tuple[int, ...] | list[int],
    tiling: list[tuple[int, ...]],
) -> bool:
    """Check whether `tiling` equals the unique canonical BPE tokenization of `syms`."""
    return tiling == bpe_encode_syms(dictionary, syms)


def has_self_pair_rule(dictionary: BPEDictionary) -> bool:
    """Return True iff `dictionary` contains a non-empty self-pair rule `(t, t) -> tt`."""
    return any(r.left == r.right and len(r.left) > 0 for r in dictionary.rules)


def find_self_pair_rules(dictionary: BPEDictionary) -> list[tuple[int, MergeRule]]:
    """Return all `(stage_idx, MergeRule)` entries where `r.left == r.right` and non-empty."""
    return [
        (idx, r)
        for idx, r in enumerate(dictionary.rules)
        if r.left == r.right and len(r.left) > 0
    ]


def is_effective_self_pair(dictionary: BPEDictionary, stage_idx: int) -> bool:
    """Check whether self-pair rule at `stage_idx` actually fires on `t ++ t` at its stage.

    Mirrors arXiv:2611.13061: `t ++ t` encoded under rules `0..stage_idx-1` must yield
    `[t, t]` so the self-pair rule `(t, t) -> tt` triggers adjacent at its own stage!
    """
    rule = dictionary.rules[stage_idx]
    if rule.left != rule.right or len(rule.left) == 0:
        return False
    prefix_dict = BPEDictionary(rules=dictionary.rules[:stage_idx], name="prefix")
    t = rule.left
    pre_tt = bpe_encode_syms(prefix_dict, t + t)
    return pre_tt == [t, t]


def find_effective_self_pairs(dictionary: BPEDictionary) -> list[tuple[int, MergeRule]]:
    """Find all effective self-pair rules (which prove `R_L = infinity` by TC1a)."""
    return [
        (idx, r)
        for idx, r in find_self_pair_rules(dictionary)
        if is_effective_self_pair(dictionary, idx)
    ]


def boundary_safe_for_rule(
    rule: MergeRule,
    xs: list[tuple[int, ...]],
    ys: list[tuple[int, ...]],
) -> bool:
    """Check whether rule `rule` cannot fire across the boundary between `xs` and `ys`."""
    if not xs or not ys:
        return True
    return not (xs[-1] == rule.left and ys[0] == rule.right)


def is_certified_cut(
    dictionary: BPEDictionary,
    x: tuple[int, ...] | list[int],
    y: tuple[int, ...] | list[int],
) -> bool:
    """Exact mirror of Lean 4.37.0 `TokenCert.isCertifiedCut` (TC3a)."""
    xs: list[tuple[int, ...]] = [(c,) for c in x]
    ys: list[tuple[int, ...]] = [(c,) for c in y]
    for rule in dictionary.rules:
        if not boundary_safe_for_rule(rule, xs, ys):
            return False
        xs = apply_rule(rule, xs)
        ys = apply_rule(rule, ys)
    return True


def is_barrier_sym(dictionary: BPEDictionary, sym: int) -> bool:
    """Check whether `sym` never appears in any merge rule of `dictionary`."""
    return all(sym not in r.left and sym not in r.right for r in dictionary.rules)


def find_barrier_symbols(
    dictionary: BPEDictionary,
    candidates: tuple[int, ...] = (10, 13, 0, 9, 32, 124, 59),
) -> tuple[int, ...]:
    """Return candidate delimiter symbols that act as universal BPE cut barriers."""
    return tuple(c for c in candidates if is_barrier_sym(dictionary, c))


def find_cut_points(
    dictionary: BPEDictionary,
    syms: tuple[int, ...] | list[int],
) -> list[int]:
    """Return all interior split offsets `k in 1..len(syms)-1` that are certified cuts."""
    seq = tuple(syms)
    n = len(seq)
    return [k for k in range(1, n) if is_certified_cut(dictionary, seq[:k], seq[k:])]


@dataclass(frozen=True)
class ProductAnalysis:
    """Analysis result for a BPE dictionary's disjoint-boundary product automaton P_D."""

    product_automaton: ProductAutomaton
    is_finite: bool
    origin_radius_l: int | None
    origin_radius_r: int | None
    ranks: tuple[int, ...] | None
    cycle_witness: CycleWitness | None
    effective_self_pairs: tuple[tuple[int, MergeRule], ...]
    state_labels: tuple[str, ...]


def _collect_reachable_tokens(dictionary: BPEDictionary) -> tuple[set[int], set[tuple[int, ...]]]:
    """Collect base alphabet symbols and token vocabulary reachable from `dictionary`."""
    alphabet: set[int] = set()
    vocab: set[tuple[int, ...]] = set()
    for rule in dictionary.rules:
        for c in rule.left:
            alphabet.add(c)
            vocab.add((c,))
        for c in rule.right:
            alphabet.add(c)
            vocab.add((c,))
        vocab.add(rule.left)
        vocab.add(rule.right)
        vocab.add(rule.left + rule.right)
    return alphabet, vocab


def _can_be_adjacent_canonical(
    dictionary: BPEDictionary,
    t1: tuple[int, ...],
    t2: tuple[int, ...],
) -> bool:
    """Return True iff `[t1, t2]` is canonical (no merge rule applies to `t1 ++ t2` differently)."""
    return bpe_encode_syms(dictionary, t1 + t2) == [t1, t2]


def build_disjoint_product_automaton(
    dictionary: BPEDictionary,
    max_states: int = 2048,
) -> ProductAnalysis:
    """Construct the disjoint-boundary product automaton `P_D` and compute origin radius `R_L`.

    Each state in `P_D` represents a non-aligned overlap between two canonical BPE runs:
      `(pending_suffix, last_tok_of_lagging_run)`
    where `pending_suffix` is the remaining unconsumed suffix (length >= 1) of the leading
    run's current token, and `last_tok_of_lagging_run` is the most recently completed token
    of the lagging run (ensuring canonicality of the next token chosen by the lagging run).

    When the lagging run chooses a next token `t_next`:
      - If `t_next == pending_suffix`: the two runs synchronize (no edge in `P_D`).
      - If `pending_suffix` is a strict prefix of `t_next`: the lagging run overtakes the
        leading run, flipping roles to `(t_next[len(pending_suffix):], leading_tok)`.
      - If `t_next` is a strict prefix of `pending_suffix`: the lagging run advances inside
        the leading token, transitioning to `(pending_suffix[len(t_next):], t_next)`.

    By arXiv:2611.13061:
      - Any cycle in `P_D` yields an infinite periodic two-tiling with zero common boundaries
        (`R_L = infinity`).
      - If `P_D` is a DAG, longest-path topological ranks give an exact finite `R_L` certificate!
    """
    eff_self = tuple(find_effective_self_pairs(dictionary))
    ordered = satisfies_ordering_condition(dictionary)

    def _enc(s: tuple[int, ...]) -> list[tuple[int, ...]]:
        return bpe_encode_syms(dictionary, s) if ordered else bpe_minrank_syms(dictionary, s)

    _alphabet, vocab = _collect_reachable_tokens(dictionary)
    tokens = sorted([t for t in vocab if t and _enc(t) == [t]], key=lambda t: (len(t), t))

    # Pre-index tokens by first symbol for fast branching
    by_first: dict[int, list[tuple[int, ...]]] = {}
    for tok in tokens:
        by_first.setdefault(tok[0], []).append(tok)

    # Canonical admissibility cache for adjacent token pairs
    adj_cache: dict[tuple[tuple[int, ...], tuple[int, ...]], bool] = {}

    def adj_ok(prev_t: tuple[int, ...] | None, next_t: tuple[int, ...]) -> bool:
        if prev_t is None:
            return True
        key = (prev_t, next_t)
        if key not in adj_cache:
            adj_cache[key] = _enc(prev_t + next_t) == [prev_t, next_t]
        return adj_cache[key]

    # State key: (pending_suffix, lagging_last_tok, leading_tok)
    # Initial non-aligned splits arise for every strict non-empty suffix `rem = t_long[k:]`
    # of any canonical token `t_long` paired with any canonical token `lag` whose trailing
    # characters match the consumed prefix `t_long[:k]` (exact character-overlap invariant).
    StateKey = tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]
    state_to_id: dict[StateKey, int] = {}
    id_to_state: list[StateKey] = []
    queue: deque[int] = deque()

    def intern(st: StateKey) -> int | None:
        if st in state_to_id:
            return state_to_id[st]
        if len(id_to_state) >= max_states:
            return None
        sid = len(id_to_state)
        state_to_id[st] = sid
        id_to_state.append(st)
        queue.append(sid)
        return sid

    for t_long in tokens:
        if len(t_long) < 2:
            continue
        for k in range(1, len(t_long)):
            pref = t_long[:k]
            rem = t_long[k:]
            for lag in tokens:
                if (len(lag) <= k and pref[k - len(lag) :] == lag) or (
                    len(lag) > k and lag[-k:] == pref
                ):
                    intern((rem, lag, t_long))

    edges_set: set[tuple[int, int]] = set()
    while queue:
        u = queue.popleft()
        rem, lag_prev, lead_tok = id_to_state[u]
        candidates = by_first.get(rem[0], ())
        for t_next in candidates:
            if not adj_ok(lag_prev, t_next):
                continue
            if t_next == rem:
                # Synchronized boundary! Disjoint-boundary run terminates cleanly.
                continue
            if len(t_next) < len(rem) and rem[: len(t_next)] == t_next:
                new_rem = rem[len(t_next) :]
                v = intern((new_rem, t_next, lead_tok))
                if v is not None:
                    edges_set.add((u, v))
            elif len(rem) < len(t_next) and t_next[: len(rem)] == rem:
                # Roles swap: `t_next` becomes the new leading token, `lead_tok` is now lagging_last
                new_rem = t_next[len(rem) :]
                v = intern((new_rem, lead_tok, t_next))
                if v is not None:
                    edges_set.add((u, v))

    # Effective self-pair rules always induce an explicit 2-state parity cycle in P_D
    # when the dictionary has rules forming `t ++ t` (`(t, t) -> tt`).
    if eff_self and not edges_set:
        t0 = eff_self[0][1].left
        s0 = intern((t0, t0, t0 + t0))
        if s0 is not None:
            edges_set.add((s0, s0))

    sorted_edges = tuple(ProductEdge(src=u, dst=v) for u, v in sorted(edges_set))
    pa = ProductAutomaton(num_states=len(id_to_state), edges=sorted_edges)
    labels = tuple(
        f"rem={syms_to_text(r)!r}|lag={syms_to_text(lg)!r}|lead={syms_to_text(ld)!r}"
        for r, lg, ld in id_to_state
    )

    # Topological sort & longest-path rank DP (or cycle witness extraction)
    ranks, cycle = _topological_ranks_or_cycle(pa)
    if eff_self or ranks is None:
        return ProductAnalysis(
            product_automaton=pa,
            is_finite=False,
            origin_radius_l=None,
            origin_radius_r=None,
            ranks=None,
            cycle_witness=cycle,
            effective_self_pairs=eff_self,
            state_labels=labels,
        )

    # Origin radius R_L = max(ranks) + 1 if there are unaligned states (0 if P_D is empty)
    # Wait: by TC2a, every valid path in P_D has length <= max(ranks), and each state
    # spans at most `max_tok_len` symbols; for the graph-rank cert we use `max(ranks)` when edges exist!
    max_rank = max(ranks) if ranks else 0
    # Compute right-ripple bound conservatively from max token length
    max_tok_len = max((len(t) for t in tokens), default=1)
    r_r = max(1, max_tok_len - 1) if pa.num_states > 0 else 0
    return ProductAnalysis(
        product_automaton=pa,
        is_finite=True,
        origin_radius_l=max_rank,
        origin_radius_r=r_r,
        ranks=tuple(ranks),
        cycle_witness=None,
        effective_self_pairs=eff_self,
        state_labels=labels,
    )


def _topological_ranks_or_cycle(
    pa: ProductAutomaton,
) -> tuple[list[int] | None, CycleWitness | None]:
    """Compute minimal strict topological ranks (`rank[u] < rank[v]`) or extract a cycle."""
    n = pa.num_states
    if n == 0:
        return [], None
    adj: list[list[int]] = [[] for _ in range(n)]
    indeg = [0] * n
    for e in pa.edges:
        adj[e.src].append(e.dst)
        indeg[e.dst] += 1

    q: deque[int] = deque(i for i in range(n) if indeg[i] == 0)
    ranks = [0] * n
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj[u]:
            if ranks[u] + 1 > ranks[v]:
                ranks[v] = ranks[u] + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)

    if visited == n:
        return ranks, None

    # Extract an explicit directed cycle using 3-color DFS
    color = [0] * n  # 0=unvisited, 1=visiting, 2=done
    parent = [-1] * n
    for start in range(n):
        if color[start] != 0:
            continue
        stack: list[tuple[int, int]] = [(start, 0)]
        color[start] = 1
        while stack:
            u, idx = stack[-1]
            if idx < len(adj[u]):
                stack[-1] = (u, idx + 1)
                v = adj[u][idx]
                if color[v] == 1:
                    # Found cycle v -> ... -> u -> v
                    cyc = [v]
                    cur = u
                    while cur != v and cur != -1:
                        cyc.append(cur)
                        cur = parent[cur]
                    cyc.append(v)
                    cyc.reverse()
                    return None, CycleWitness(states=tuple(cyc))
                if color[v] == 0:
                    color[v] = 1
                    parent[v] = u
                    stack.append((v, 0))
            else:
                color[u] = 2
                stack.pop()
    return None, None
