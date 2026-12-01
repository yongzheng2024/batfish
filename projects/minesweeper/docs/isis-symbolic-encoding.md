# Native IS-IS symbolic encoding: design, scope, and validation

This includes native SPF, the first hierarchy milestone, connected/static redistribution, and
broadcast/parallel circuits, and exact-prefix MAIN selection at supported L1/L2 boundaries.
It is not complete IS-IS support. It adds a native,
level-specific SPF to the existing Minesweeper SMT encoder and SpecLens pipeline. Unsupported
configurations fail explicitly. The existing adapted Internet2 snapshot now has its IS-IS
configuration restored while iBGP remains disabled. Its simulation has been audited; symbolic
encoding now accepts isolated Juniper compatibility-mode L1 origination, passive /32 secondary
loopbacks, and fixed tag filters. Complete Internet2 SMT is generated; the first negative Internet2 property passes all 67 strict router checks after fixing peer-owned
SSA dependencies. Other properties and restored iBGP are checked separately.
See `tests/speclens/fixtures/internet2-isis/README.md` for the measured features and evidence.

## Plan and current status

1. Read the protocol specifications; compare the three reference branches and Batfish simulation.
   Completed for the IPv4 SPF foundation. Record differences rather than treating simulation as
   an infallible oracle.
2. Implement a separately computed IS-IS protocol RIB, physical forwarding, and shared iBGP
   underlay. Implemented for the checked scope below.
3. Validate independent expected metrics, simulation, global SMT satisfiability, and all-model
   implications. Validate real configuration parsing and SpecLens consistency. Tests and a
   repeatable runner are included below.
4. Validate metric subspecs against the unsimplified local guarantee, with exact range proofs.
   The tests deliberately distinguish preserving reachability from preserving concrete attributes.
5. L1/L2 upward selection accounts for exact-prefix connected/local/static MAIN competition,
   native and external L1 candidates, and vendor preference against native L2. A better static
   source suppresses upward advertisement; withdrawal restores it even without a new L1 delta.
   Dynamic protocols are permitted at a remote-L1 boundary only with a strictly worse preference.
   Next: competitive dynamic MAIN selection, L2-to-L1 policies and down-bit provenance.
6. Connected/static redistribution with fixed export policies, real-neighbor broadcast adjacencies,
   independent parallel circuits, and attachment failure domains are implemented and tested.
   Isolated Juniper compatibility-mode L1 origination is now supported with a 1–63 metric domain.
   Internet2 now completes symbolic encoding; general unnumbered adjacencies remain rejected. No dataset-specific flags or
   synthetic OSPF are used.

## Protocol basis

IS-IS is a link-state protocol. L1 operates within an area; L2 provides inter-area connectivity.
SPF uses directed local circuit costs and advertised prefix costs. A router's winning MAIN route
must not replace its link-state database. See [RFC 1195](https://www.rfc-editor.org/rfc/rfc1195.html),
especially sections 3 and C.1.

[RFC 5302](https://www.rfc-editor.org/rfc/rfc5302.html), sections 2–3, adds domain-wide prefix
advertisements and the up/down rules. L2-to-L1 information must not be advertised back up.
Route-class preference precedes metric comparisons for equal prefixes. Treating two levels as
unrelated routing protocols is insufficient for hierarchical networks.

[RFC 5305](https://www.rfc-editor.org/rfc/rfc5305.html), sections 3–4, distinguishes 24-bit circuit
metrics from 32-bit prefix metrics. The maximum circuit metric, 0xFFFFFF, excludes that directed
link from normal SPF. Path metrics have a separate cap, 0xFE000000. The current bounded scope
ensures a finite simple path plus its native prefix metric never reaches this cap; it does not
confuse the two constants or silently truncate metrics to 16 bits.

[RFC 3787](https://www.rfc-editor.org/rfc/rfc3787.html), sections 4 and 7–10, explains overload,
attached/default behavior, and interoperability. Overload prevents transit while preserving
reachability to the overloaded origin's own IP advertisements. Adjacency creation is not a TCP
session and should not depend on a previously working IP route. [RFC 5303](https://www.rfc-editor.org/rfc/rfc5303.html)
defines the point-to-point three-way exchange; this steady-state model represents adjacency
eligibility and availability, not the exchange or convergence timing.

## Reference review

Reviewed isolated snapshots, without changing local Git remotes or references:

- [feature/yu-symbolic-route](https://github.com/123DSlin/batfish_lin/tree/242aab097ef2df461271d5da6ba1a9df2b9fa3d3):
  separate SMT SPF and guarded-route engines. The separation of SPF from generic IMPORT/EXPORT
  records is useful. Its SPF implementation cannot be adopted as-is: native prefix costs are zeroed,
  zero-cost ECMP rank constraints can conflict, and its reachability equations need additional
  completeness checks. Its own ISIS_TODO also lists important missing functionality.
- [backup/isis-path-vector-20261014](https://github.com/123DSlin/batfish_lin/tree/8ef318fd3bbf67f62cbf0ee1604db0714776f32d):
  route propagation, provenance, withdrawal, and explicit unsupported-feature handling are useful
  references. This architecture is not a drop-in replacement for Minesweeper's SMT slicing.
- [batfishlin](https://github.com/123DSlin/batfish_lin/tree/33e847917d8e24ff3867e93078610984bb12ea4d):
  includes the SPF/guarded-route work and additional SR integration. SR dependencies are not imported.

No branch was cherry-picked. The implementation here uses acyclic all-pairs SPF definitions,
shared across the existing packet slices, and independent regression expectations.

## Implemented contract

- Default-VRF IPv4, numbered point-to-point and broadcast circuits, wide-metrics-only processes,
  plus the isolated local-L1 compatibility case described below.
- Routers may run L1, L2, or both. L1 requires equal area IDs; L2 allows different areas;
  duplicate neighboring system IDs do not form an adjacency.
- L1/L2 boundaries advertise selected native/external L1 prefixes into L2, including the L1
  path and prefix metric. Selection is per exact prefix, independently of the packet slice.
  Better connected/local/static MAIN sources suppress remote L1 candidates; a more-specific
  route does not suppress the aggregate. Local native prefixes retain their connected-source
  provenance even when a cheaper remote L1 advertisement hides them in the protocol RIB.
  Native upward origins are resolved before external L1 competes with native L2, keeping the
  expression graph acyclic. Implicit attached defaults are synthesized last and never sent up.
- Non-overloaded boundaries set attached when another area is reachable over eligible L2 paths.
  Only L1-only receivers install the implicit default. Multi-hop discovery, overloaded transit,
  same-area-only backbones, and backbone failure are covered by simulation/SMT tests.
- For equal prefixes and administrative distance, native L1 takes precedence over L2 before
  comparing metrics. Longest-prefix matching still takes priority.
- Active interfaces form adjacencies only with compatible active peers. Passive interfaces originate
  prefixes without forming an adjacency. Native origination follows the Batfish VI contract:
  passive prefix cost zero, active prefix cost equal to the configured circuit cost.
- Positive active circuit costs, asymmetric costs, all equal-cost physical next hops, longest-prefix
  selection, vendor administrative distance, and competition with connected/static/OSPF/BGP routes.
- Physical link and node failures, including origin withdrawal and disconnected components.
  Parallel circuits have independent variables and cost/ECMP decisions. Broadcast circuits retain
  real neighbor nodes with one shared failure variable per local interface attachment. SPF uses
  the equivalent directed router-to-router LAN edges: sending-interface cost, no extra DIS-router
  transit dependency. This represents the converged LAN after DIS re-election, not transient
  election/LSDB behavior or independently failing switches absent from the input topology.
- Fixed-policy connected/static redistribution into ISIS_EL1/ISIS_EL2. Export permission and metric
  come from the converted routing policy; source availability and exact-prefix selection remain
  symbolic. A more-specific connected prefix does not suppress a static aggregate announcement.
  A same-prefix better connected/local/static route does. Explicit interface/discard static sources
  support failure-induced withdrawal. Directly connected IP-only next hops are accepted only with
  zero link/node failure budgets; recursive next-hop behavior is otherwise rejected.
- Export policy calls, ordered chains, protocol/family/prefix/literal-tag predicates, accept/reject/default
  actions, literal metric and level settings. Every IPv4 prefix length and every interval induced
  by prefix-filter and tag-comparison boundaries is checked to prove that unsupported source protocols cannot be
  accepted. Current simulation routes are not used as a proof of policy safety.
  Export policies and their referenced prefix lists remain fixed in all consumers (also if shared
  with BGP); they are not advertised as editable fields. Metric subspecs still cover circuit costs.
- Static records retain per-route preference and metric. Discard interfaces neither count as
  physical failure domains nor as successful delivery ports.
- Overload transit exclusion, including duplicated prefixes advertised by overloaded and ordinary
  routers. No overload fallback route is fabricated.
- Native IS-IS in iBGP session probes and NEXT_HOP resolution. Nodes remain real routers; iBGP
  sessions remain overlay control edges; packet forwarding uses physical underlay edges and ACLs.
- A single acyclic Floyd–Warshall computation per encoder/level is reused by all packet slices.
  This is polynomial in the configured IS-IS routers, not simple-path enumeration. It is equivalent
  to SPF in the supported nonnegative-cost domain and cannot invent routes in an isolated cycle.

Explicitly rejected: dynamic-protocol redistribution, floating static export, unsupported policy
predicates/actions, generated routes, competitive dynamic MAIN routes at remote-L1 boundaries,
recursive/failure-dependent IP-only static MAIN competition, and custom connected/local route
metadata or kernel/generated MAIN competition at export sources or upward boundaries. L2-to-L1 leaking/down-bit provenance is not implemented.
Authenticated or unnumbered adjacencies, secondary IPv4 outside passive all-/32 loopbacks, general narrow/mixed SPF,
nonpositive active costs, and domains/advertised metrics large enough to saturate path metrics are also rejected.
The topology is Batfish's inferred L3 graph; physical L2 adjacencies absent from that graph are not
inferred separately. IPv6, additional VRFs, packet-level exchanges, and transient convergence are
outside this IPv4/default-VRF contract. Parser omissions are not repaired by the symbolic encoder.

The shared distances are keyed by origin, so an overloaded router can be an endpoint without
becoming transit. SPF never exports a neighbor's MAIN winner. Fixed interface/level identities
and metric configuration variables are kept distinct; non-modeled topology settings are not
advertised as programmable repair fields.

## SpecLens integration

The simulation main RIB supplies `isisL1`, `isisL2`, `isisEL1`, and `isisEL2` attributes and history.
IS-IS peer-interface mappings have their own export file. `0_sim_isis_next_hops.txt` maps each
router/next-hop IP to its actual adjacency label, so a route via one parallel circuit does not
incorrectly activate all interfaces to the same peer. LAN labels distinguish neighbors on the
same real interface; these labels are not synthetic neighbor nodes. Metrics are ordinary
`Config_<router>_Interface_<interface>_Isis_Lx__Line1__cost` fields; Line1 is the one modeled metric
setting for that interface/level, not a physical source-file line number. Domain bounds survive
removal of the concrete pin.

Router-local slicing retains SPF **definitions**, not all consumers of a shared distance. Pulling
other routers' MAIN records through that dependency would overconstrain assume-guarantee boundaries.
The global slice also roots exported OVERALL attributes: an always-false forwarding result can be
independent of the explicit no-route record, but consistency still needs that record.

The initial recursive Bellman implementation produced correct forwarding on the test cases but
left internal distances in derived subspecs. Acyclic SPF layers and safe destination-prefix pruning
make internal state eliminable. The runner checks for residual symbols and proves the resulting
field range with an UNSAT XOR query, rather than accepting a sampled model.

## Isolated Juniper compatibility-mode L1

This is a topology-proven extension, not general narrow/mixed SPF support. Juniper's default mode
sends narrow and wide TLVs; `wide-metrics-only` disables the narrow advertisements and allows larger
interface metrics. See the [Juniper level reference](https://www.juniper.net/documentation/us/en/software/junos/cli-reference/topics/ref/statement/level-edit-protocols-isis.html)
and [metric display/capping behavior](https://www.juniper.net/documentation/us/en/software/junos/cli-reference/topics/ref/command/show-isis-interface.html).
The Juniper converter already caps non-wide interface costs at 63. Both hierarchical and flat
Juniper input formats use that converter.

For a non-wide L1 process, the encoder proves there are no potential L1 adjacencies in the fixed
L3 graph. It uses the same active-level, area, system-ID and physical-edge checks as SPF, before
any symbolic failures or cost assignments. Local active prefix metrics remain symbolic in 1–63;
passive prefix metrics remain zero. Selected native prefixes and fixed connected/static exports
with metrics 0–63 can be advertised into wide L2,
where the L2 path limit applies (a valid L2 total may exceed 1023). Failure of the source interface
withdraws the origin. The cost variable denotes the converted effective metric: raw Junos 100 is
capped at 63; it is not an editable 100-valued source token.

No received L1 TLVs or multi-hop L1 paths exist in this case, so metric-style selection and narrow
path saturation cannot affect the result. This is why NEWY/LOSA's local-L1 pattern is supportable
without pretending to implement a mixed-metric network. A live/potential L1 adjacency, non-wide L2,
other vendors, or export metrics outside the shared 0–63 domain still fail explicitly. Direct redistribution into
wide L2 remains governed by the existing policy checks.

General support requires more than `wideMetricsOnly=false`: the current VI model lacks distinct
send/receive metric styles and narrow/wide costs. Simulation does not apply that flag during SPF.
[RFC 3787 §§5.1–5.2](https://www.rfc-editor.org/rfc/rfc3787.html#section-5) describes the migration
and unequal-TLV rules; [RFC 5305](https://www.rfc-editor.org/rfc/rfc5305.html) defines wide metrics.
Those semantics and narrow path limits must be modeled before admitting connected mixed domains.

## Secondary loopbacks, fixed tags, and addressless interfaces

Passive loopbacks whose IPv4 addresses are all /32 now originate every address. Connected route
selection, owned-destination absorption, inferred destination headers, and counterexamples also
use all addresses; changing the primary does not change reachability. Loopbacks share node
availability and do not acquire independent physical-link failures. Multi-address transit
interfaces and non-/32 secondary loopbacks are still rejected.

Fixed `MatchTag` predicates accept literal comparisons. The policy-source proof partitions the
entire signed-long tag domain at each literal and its neighboring values, across every prefix
partition and unsupported protocol. This catches dynamic sources with unseen tags even when they
are absent from the concrete RIB. Tag-setting actions and dynamic tag expressions remain rejected.
Export policies remain fixed, including tags; this does not add programmable tag repair fields.

An active interface without IPv4 addresses contributes no IPv4 prefix or metric when the fixed
L3 graph also has no edge for it. An addressless interface with an explicit graph edge is rejected.
This admits LOSA's addressless unit without claiming discovery or support of unnumbered physical
transit links. The fixed-IPv4-topology scope remains unchanged.

## Simulation differences

`IsisEncodingTest.overloadOnlyTransitRecordsSimulationDisagreement` deliberately records a
known disagreement: current simulation retains a route when the only path transits an overloaded
router; the symbolic model rejects that transit, following RFC 3787. This is a documented simulator
gap, not a passing differential-equivalence claim. The implementation does not rewrite simulation
outputs to hide it. Maximum-link-metric behavior is also tested against the RFC independently.

Attached-default generation is now corrected in `VirtualRouter.initIsisExports`: L1/L2
process enablement alone no longer originates a default. The check uses L2 topology costs,
active adjacencies, overload transit exclusion, and the wide-metric reachability limits.
Existing `IsisTest` expectations that required defaults on a same-area-only topology have been
corrected, and a different-area positive case added. Native symbolic tests independently cover
absence, presence, multi-hop discovery, and snapshot/link-failure withdrawal.

Following RFC 5302 section 3.3, simulation reconciles upward advertisements against current MAIN
selection. It re-offers the existing combined IS-IS RIB after a MAIN competitor vanishes, tracks
local connected/export-source provenance, and withdraws obsolete advertisements. Native and upward
owners are deduplicated after normalizing transport fields. The boundary stamps its own system ID;
returned local advertisements cannot sustain their withdrawn source. Symbolic selection implements
the supported fixed-source/preference cases above, without importing concrete simulation winners.
Competitive dynamic MAIN selection is still explicitly rejected.

## BUGFIX annotation index

- `VirtualRouter.computeIsisL2Advertisements` / `unstageIsisRoutes`: MAIN-dependent upward
  advertisement, withdrawal/restoration without L1 deltas, and deduplicated advertisement owners.
- `VirtualRouter.propagateIsisRoutes`: reject returned local-system advertisements.

- `VirtualRouter.initIsisExports`: simulation attached-default eligibility; tests in `IsisTest`
  and `IsisEncodingTest` for same-area, other-area, multi-hop and failure cases.
- `VirtualRouter.addRedistributedRoutesToDeltas`: withdrawals remove advertisements; duplicate
  source ownership is retained; a level-1-2 export expands into both enabled levels. Regression
  tests withdraw two equivalent sources one at a time and check both level RIBs.
- `IsisProtocolHelper.exportNonIsisRouteToIsis`: a policy level override also updates external
  protocol and vendor administrative distance; a dedicated L1-default → L2 override test checks it.
- `IbgpUserStudyTest`: test harness probes for a /32 stay inside the requested prefix.
- `speclens/1_router_level_subspec.py`: tool expectation for a local /32 is local delivery,
  not control-forwarding on the connected interface (including Juniper `lo0.0`), except for
  explicitly designated terminal ports. `Encoder.computeEncoding` exports those ports in
  `0_smt_destination_ports.txt` so the existing delivery-edge convention is available to SpecLens.
  This metadata describes the query, not a solved forwarding value.

Simulation fixes use `// BUGFIX: ...`; the Python tool uses `# BUGFIX: ...`. These are separate
categories: the VirtualRouter and IsisProtocolHelper items change Batfish protocol simulation. Find the annotations with
`rg -n 'BUGFIX:' projects/batfish/src/main/java/org/batfish/dataplane/ibdp/VirtualRouter.java
projects/batfish/src/main/java/org/batfish/dataplane/protocols/IsisProtocolHelper.java
projects/allinone/src/test/java/org/batfish/allinone/smt/IbgpUserStudyTest.java
speclens/1_router_level_subspec.py` (as one shell command).

## Tool corrections exposed by boundary tests

- `0_physical_next_hops.txt` maps physical interfaces to graph edges and peer addresses. Connected
  routes on shared LANs get destination-dependent forwarding guarantees, not all-neighbor forwarding.
  Both satisfaction and violation constraints retain these conditions.
- ISIS_EL1/EL2 now join native L1/L2 in the requested-attribute map. Previously their handlers existed
  but were never asked for metric, preference, prefix length or history; consistency could pass with
  a weaker guarantee. The cross-level metric mutation and exact subspec proof detect this omission.

- Router-owned SSA definitions are also indexed as dependencies. A receiver's peer-export
  expression must include the peer's policy definitions, even when those definitions reference
  peer MAIN inputs. Without this, an unconstrained SSA condition can suppress a valid route.
  Internet2 property 1 improved from 61/67 to 67/67 strict checks with identical simulation data.
- Every router exports its MAIN permission variable as a slicing root, including a router with
  no relevant protocol. Python accepts that metadata and retains the explicit no-route state.
  Fixed connected/static/IS-IS prefix membership ignores policy annotations on shared converted
  Prefix objects; changing a policy filter must not change a fixed route's network.
- Transfer-function inlining uses a bounded AST walk; disabled debug output does not render Z3
  terms. SMT export streams declarations and assertions rather than formatting the whole solver
  into one large string. A round-trip XOR test checks assertion equivalence, including symbols
  absent from the encoder's variable registry.
- NEXT_HOP slices cover modeled BGP session endpoints and explicit policy literals. Unmatched
  neighbor statements do not create underlays; this pruning does not use simulation RIBs or
  established-session observations.

## Reproduction

Run Java regressions (fresh export path), then Python integration tests:

```bash
bazel test //projects/minesweeper:minesweeper_tests \
  '--test_filter=org.batfish.minesweeper.smt.*|org.batfish.minesweeper.GraphTest' \
  --strategy=TestRunner=local \
  --test_env=SPECLENS_TEST_EXPORT_DIR=/tmp/fresh-isis-exports
SPECLENS_TEST_EXPORT_DIR=/tmp/fresh-isis-exports \
  python3 -m unittest discover -s tests/speclens -p 'test_*.py'
python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-study
```

The study creates 55 snapshots from `tests/speclens/fixtures/isis`,
`tests/speclens/fixtures/isis-hierarchy`, `tests/speclens/fixtures/isis-boundary`, and
`tests/speclens/fixtures/isis-circuits`, `tests/speclens/fixtures/isis-local-l1`, and
`tests/speclens/fixtures/isis-secondary`, records independent
simulation traces and SMT results, checks every router with satisfaction SAT / violation UNSAT,
and audits field and line subspecs. The hierarchy cases cover attached default, same-area and
disconnected backbones, upward advertisement/withdrawal, and L1 preference over a cheaper L2
route. Added cases exercise connected/static export, policy rejection, parallel ECMP/failure, and
broadcast-only forwarding. Boundary cases cover static shadow/restore, more-specific static,
non-IS-IS connected suppression, local origination, external L1-to-L2 propagation/withdrawal, and
a cross-level metric mutation. Local-L1 cases cover metric 10/63, raw-to-effective capping, passive
origination, withdrawal and a metric mutation. All 55 scenarios / 165 strict router checks pass.
Selected Java regressions pass 116 tests (108 Minesweeper and 8 simulation); Python passes 32 tests.
All five exact-predicate XOR checks are UNSAT. The five exact field expectations are:

- The isolated local-L1 prefix metric at C must remain 10 to preserve A's native L2 metric 40.
  Its domain remains 1–63 after removing the concrete pin.
- A→B's used metric must remain 10 to preserve A's concrete metric 30.
- A→C's unused metric may range from 31 through 16777215. At 30 it introduces an additional ECMP
  next hop; below 30 it changes the best route. Increasing it from 50 to 60 preserves the guarantee.
- Across the boundary, B→A's L1 cost must remain 15 to preserve B's external L1 metric 20 and
  C's external L2 metric 40. Changing it to 16 preserves reachability but changes both attributes.
- In the combined redistribution/parallel fixture, the unused second A→B circuit may range from
  11 through 16777215. At 10 it adds ECMP; a change from 20 to 30 preserves the concrete guarantee.

These are attribute-preservation predicates, not the complete set of configurations that preserve
end-to-end reachability. Reports and solver queries stay in the requested output directory.
