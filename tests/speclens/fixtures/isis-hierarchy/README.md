# Native IS-IS hierarchy fixtures

These flat Juniper configurations model three real routers:

- `a`: L1 only, area 49.0001.
- `b`: L1/L2 boundary in area 49.0001, with separate L1 and L2 point-to-point interfaces.
- `c`: L2 only, area 49.0002, originating 203.0.113.0/24.

`tests/speclens/run_isis_study.py` creates six hierarchy variants in a fresh output directory:
attached default, same-area backbone, disconnected backbone, L1-to-L2 loopback advertisement,
withdrawal after the L1 adjacency disappears, and L1 preference over a cheaper duplicate L2 prefix.
The last variant also exercises local delivery to a connected /32 on a non-final router.

Each variant checks simulation traces, symbolic reachability, and consistency at all three routers.
See [the encoding contract](../../../../projects/minesweeper/docs/isis-symbolic-encoding.md)
for support boundaries and the separate simulation/tool fixes.
