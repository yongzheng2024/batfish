# Internet2 with IS-IS enabled and iBGP disabled

The configurations are maintained in `benchmarks/Internet2/configs`; this directory adds queries,
not another divergent copy of the 67 configurations. The 47 restored blocks in ten core files
are the existing IS-IS process, export-policy, prefix-list and RIB-group definitions, including
LOSA's separate `trcps` IS-IS block. Existing nested comments and `inactive:` statements remain.
All VRF BGP configurations compare equal before/after restoration; the converged simulation has
zero iBGP sessions. This is the repository's previously adapted Internet2 dataset.

`properties.json` contains four new cross-core interface-address queries that depend on IS-IS,
and the ten existing chic-to-wiscr queries for comparison. A /32 probe targets an actual configured
interface address; no new routes, addresses, peers or forwarding sinks are introduced.

## Measured status

- Parsing: 67/67; conversion: 55 PASSED, 12 WARNINGS (see the raw diagnostic files).
- Default VRF: ten L2 routers, 124 directed L2 adjacencies, no L1 adjacencies.
- Main RIB: 721 native L2 route rows and nine external L2 rows.
- Native reference SPF: all 721 rows match metrics and complete ECMP next-hop sets; no missing
  reachable native prefix. Local L1 origination contributes on LOSA/NEWY even without L1 neighbors.
  This check does not prove export policy, cross-area behavior, or symbolic equivalence.
- Four core-address probes: 0/4 before enabling IS-IS, 4/4 afterwards.
- Existing ten queries: 0/30 sampled destinations succeed, before and after, with identical
  `NULL_ROUTED` traces at chic. For example, chic selects a UOC BGP route for 100.64.10.0/24,
  with next hop 198.32.11.7; the original assumption that the selected route goes to wiscr does
  not hold. These existing queries have not been rewritten to force success.
- Symbolic encoding: complete. Property 1 is false, agreeing with the simulation's NULL_ROUTED
  result; the historical `SmtPropertyTest` requires true and therefore reports a failed assertion.
- Positive native cross-core probe (ATLA→SEAT): simulation and symbolic both true;
  **67/67** strict router checks pass, including explicit no-route states on microsoft/microsoft2.
- Strict consistency for original property 1: **67/67**, satisfaction SAT and violation UNSAT.
  Before the peer-owned SSA dependency fix, six cores allowed an extra route result (61/67).
  Simulation/configurations/attribute guarantees were not changed. Other properties and subspecs
  require separate checks.

Further configuration requirements, rather than assumptions from a simplified topology:

- All ten default-VRF processes have export policies; nine simulated external L2 routes advertise
  64.57.31.144/28. Redistribution cannot simply be ignored as IPv6-only.
- 146 active IS-IS interfaces use broadcast mode; all 18 connected core-router pairs have multiple
  circuits (two or four), so independent circuit identity matters.
- LOSA and NEWY enable L1 with narrow/mixed metrics alongside wide-metric L2, and run other protocols.
- Four IS-IS loopbacks have secondary IPv4 addresses. LOSA has one active addressless IS-IS interface with no edge in the fixed IPv4 topology.
- Additional VRFs and IPv6 configuration exist; current symbolic claims remain default-VRF IPv4.

Connected/static fixed-policy redistribution, broadcast adjacencies and independent parallel
circuits and supported mixed boundaries now have minimal-fixture regression coverage
(55 scenarios / 165 strict checks, with complete external IS-IS attribute guarantees). The encoder
now handles isolated local-L1 compatibility origination/export, passive /32 secondary loopbacks,
fixed literal tag predicates, and addressless interfaces without fixed-topology edges. Connected
mixed-metric L1 domains and actual unnumbered adjacencies remain explicitly rejected. These are
general configuration/topology checks, not conditions on the dataset name.
The simulation audit was rerun after the upward-advertisement fix: 721 native L2 rows still match
the independent SPF calculation; nine external L2 rows and zero established iBGP sessions remain.
The separate overload-only simulation discrepancy is not exercised here: no core has overload set.

## Reproduction

Use fresh output directories. The audit is a generic snapshot test and accepts any snapshot/query
file; there is no dataset-specific semantic switch.

```bash
bazel test //projects/allinone:smt_property_tests \
  --test_filter=org.batfish.allinone.smt.RoutingSnapshotAuditTest \
  --strategy=TestRunner=local --test_timeout=600 \
  --test_env=SPECLENS_AUDIT_SNAPSHOT="$PWD/benchmarks/Internet2" \
  --test_env=SPECLENS_AUDIT_PROPERTIES="$PWD/tests/speclens/fixtures/internet2-isis/properties.json" \
  --test_env=SPECLENS_AUDIT_OUTPUT=/tmp/fresh-internet2-isis-audit
python3 tests/speclens/audit_isis_snapshot.py /tmp/fresh-internet2-isis-audit

mkdir /tmp/fresh-internet2-symbolic
bazel test //projects/allinone:smt_property_tests \
  --test_filter=org.batfish.allinone.smt.SmtPropertyTest \
  --strategy=TestRunner=local --test_timeout=600 \
  --test_env=SMT_WORK_DIRECTORY=benchmarks/Internet2 \
  --test_env=SMT_PROPERTY_INDEX=1 \
  --test_env=SMT_DIRECTORY_PREFIX=/tmp/fresh-internet2-symbolic
```

The last command now generates complete SMT and fails the old reachability expectation. Its
encoding can be sliced; retain the negative property result rather than rewriting it to true. The audit retains converted configurations, parsing/conversion warnings,
IS-IS/BGP topologies, main/BGP RIBs, and full traceroutes; the Python summary is `audit-report.json`.
For the before/after experiment, the original ten core files were backed up before removing their
outer IS-IS comment layer, and the other 57 files were copied unchanged into a separate snapshot.
