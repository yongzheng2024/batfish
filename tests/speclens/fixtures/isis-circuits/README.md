# IS-IS redistribution and circuit fixtures

Three real Juniper routers: the original triangle, a second A–B circuit, and a shared A/B/C LAN.
C exports a non-IS-IS connected prefix through a protocol + prefix-list policy with metric 5.
There are no virtual neighbor nodes or iBGP sessions.

`tests/speclens/run_isis_study.py` derives ten cases here: baseline, parallel ECMP, one parallel
link down, broadcast-only forwarding, export rejection, static discard export, and an unused
parallel cost mutation. Three further static-tag cases use 910, 911 and 912 with a tag=911
export predicate. Only 911 produces the external advertisement; every case is unreachable at the
discard origin, so the runner separately checks the route protocol/metric rather than relying
on the negative reachability result. Configurations stay separate from user-study inputs.

Expected baseline: A uses the first A–B circuit then B–C, metric 35. With the first A–B circuit down,
A uses the second one, metric 45. Broadcast-only A→C has metric 105. The discard case is unreachable
but still installs external IS-IS routes at A/B and a static route (Juniper preference 5) at C.
All cases require satisfaction SAT / violation UNSAT on all three routers. The unused parallel
circuit's field and line subspecs are audited against the unsimplified guarantee; XOR proves the
exact cost range 11..16777215, excluding the new ECMP next hop at cost 10.

Current scope and remaining boundaries are documented in
[the encoder contract](../../../../projects/minesweeper/docs/isis-symbolic-encoding.md).
