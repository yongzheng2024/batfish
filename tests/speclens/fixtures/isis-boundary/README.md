# IS-IS MAIN-selection boundary fixtures

Three Juniper routers: A is L1-only, B is L1/L2, and C is L2-only in another area.
A originates 203.0.114.0/24. `run_isis_study.py` derives nine cases here:

- Native upward advertisement; a same-prefix static discard at B suppresses it; disabling that
  static restores it. A more-specific /25 does not suppress the /24 (probe the unaffected half).
- A non-IS-IS connected source at B suppresses remote L1. A local native L1 source at B instead
  contributes its own prefix metric; query B's address to avoid conflating LAN hosts.
- Export A's connected prefix with metric 5 into external L1; B carries metric 20 and C external
  L2 metric 40. Disable the source interface to withdraw it.
- Change B→A's L1 cost from 15 to 16. Reachability remains true, but both external route metrics
  change. Field and line subspecs must reject this change; XOR proves the exact predicate cost=15.

Run with a fresh output directory:

```bash
python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-boundary-study
```

Java unit tests additionally exercise static failure inside one symbolic encoding, cheaper remote
L1 versus local native provenance, native/upward advertisement ownership, restoration without an
L1 delta, Cisco/Juniper preference differences, and rejection of competitive dynamic MAIN routes.
