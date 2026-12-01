# Native IS-IS fixtures

Three Juniper routers form a physical triangle. All processes are IPv4 L2, wide-metrics-only,
with numbered point-to-point circuits. C advertises passive 203.0.113.0/24.

Directed costs: A→B 10, B→A 30, B→C 20, C→B 40, A→C 50, C→A 60.
A's expected route to the destination is ISIS_L2, metric 30, physical next hop B; B's metric is 20.
C uses its connected route. The baseline path is A→B→C.

Run `python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-study` from the repository
root. It copies these fixtures into an output directory, constructs 15 variants (including an isolated addressless interface), and runs parser,
simulation, symbolic, consistency, and metric subspec checks. Source configurations are not
mutated. Full support boundaries and the known overload simulation discrepancy are documented in
[the encoder design](../../../../projects/minesweeper/docs/isis-symbolic-encoding.md).
