# iBGP configuration study

Five real Cisco routers (`r1`, `r2`, `r3`, `isp1`, `isp2`) cover overlay sessions over the
physical underlay. `scenarios.json` defines 24 mutations and `properties.json` defines the
reachability queries. The runner copies configurations into fresh output directories; source
fixtures stay unchanged.

```bash
python3 tests/speclens/run_ibgp_study.py --output /tmp/fresh-ibgp-study
```

The current replay passes all 24 simulation/symbolic property comparisons and 120 strict
router consistency checks. Public/private/no-transit, next-hop rewrite/resolution, route
reflection, originator/cluster loop prevention, static underlay, prefix lists and communities
are covered.

Subspec results have a separate limitation: the raw `private_ge23` field/line predicate retains
internal route/session state, so both that predicate and its negation can be SAT if those states
are left free. The audit correctly reports `indeterminate`, and the full runner returns failure
rather than claiming every subspec is a pure configuration predicate. The independent local
oracle accepts the mutation. Existential projection of the residual state is proven equivalent
to prefix-range-start 16..24 by an UNSAT XOR query. This projection proof does not make the raw
output configuration-only. Fixing/eliminating this residual-state contract remains separate work.
