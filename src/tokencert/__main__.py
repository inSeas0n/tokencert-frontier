"""Module entrypoint for `python -m tokencert`."""

from __future__ import annotations

from tokencert.mcp_adapter import main

if __name__ == "__main__":
    raise SystemExit(main())
