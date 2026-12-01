# Isolated Juniper compatibility-mode L1 origins

A/B/C form the same wide-L2 triangle as `../isis`. C also enables default Juniper L1,
but every backbone circuit disables L1. Its active ge-0/0/2.0 originates 203.0.113.0/24
in L1 only; there is no potential L1 adjacency. C advertises this local prefix into L2.

`run_isis_study.py` derives nine cases:

- Base local metric 10: A has native L2 metric 40 (10 + 20 + 10).
- Effective local metric 63: A has metric 93; 63 is usable, not a disabled circuit.
- Configured local metric 100: the Juniper converter caps it at 63, again yielding 93.
- Passive local interface: prefix metric zero, so A has metric 30.
- Disabled source interface: the origin withdraws and the destination is unreachable.
- Connected export with metrics 0, 5, and 63: A has external L2 metric 30 plus the export metric.
- Cost mutation 10→11: reachability remains, but A's metric becomes 41. Field and line subspecs
  reject it; an XOR proof establishes the exact predicate effective-cost=10.

Each case checks all three routers using concrete route attributes. Java tests additionally prove
the unpinned 1–63 metric domain, source-interface failure, wide-L2 totals above 1023, and explicit
rejection of potential L1 neighbors, other vendors, non-wide L2 and non-wide L1 export metrics above 63.

This does not claim general narrow/mixed-metric SPF support. The model uses Batfish's fixed L3
topology; see [the support contract](../../../../projects/minesweeper/docs/isis-symbolic-encoding.md).
