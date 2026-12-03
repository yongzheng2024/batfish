# Configuration object function interfaces

The current Java implementation compiles reachable configuration objects into
device-local parameterized native definitions. Both native and open connections
use the same function. A selected object's mode disables its native definition,
leaving its interpretation symbolic for repair. This is a bounded eBGP interface;
the historical milestone sections below identify earlier implementation stages.

The interfaces live in
[`ConfigurationObjectFunctions`](../projects/minesweeper/src/main/java/org/batfish/minesweeper/smt/ConfigurationObjectFunctions.java).
Ordinary verification still uses native encoding. `ProgrammableRepair.export`
enables object definitions even with no selected repair targets; `exportNative`
provides the explicit unmodularized baseline.

## Identity and expressions

Use one registry per repair problem and its native community dictionary. A key
contains device, kind, and configuration name. For example:

```text
Function_r0_route_map_IMPORT
Function_r0_prefix_list_MATCH
Function_r0_community_list_MATCH
```

Same-object applications reuse the declaration; same-named objects on another
device are independent. Names do not determine identity. Device underscores and
unsafe UTF-8 bytes are escaped to prevent delimiter collisions; ordinary object
names such as `PL_IN` remain readable. The original components remain available
through `ObjectId`. A registry must not be shared between different configuration
versions merely because they happen to use the same Z3 context.

Application methods return terms over existing native expressions without scalar
aliases or changes to `Encoder.getAllVariables()`. `defineNative` separately records
one universal implementation equation, guarded by the object's mode if selectable;
the encoder asserts these definitions after building its connections. Function
declarations have their own registry. `let` expressions in exported SMT
are local expression sharing, not extra declared route state.

## Signatures and native mapping

**Prefix-list:** `(destinationIp BV32, prefixLength Int) -> Bool`. Both arguments
are borrowed directly from native matching context: the packet destination and
the current route length at the match site. The caller retains the native domain
`0 <= prefixLength <= 32`. Connections do not construct another address by masking
the packet destination. Native rule masks and ordered permit/deny semantics remain
inside the object's body, compiled through the existing matcher.

**Community-list:** `(currentCommunities BVw) -> Bool`. Pass the current SSA set,
including earlier community updates. All calls in a problem use the encoder's community dictionary and width.
Full encoding retains a native community field even when the configuration-derived
dictionary is empty; see the full-encoding extension below. An incomplete expression
view with no community field is rejected. Empty-set legality is enforced by the
open-mode integration.

**Route-map:** the current bounded eBGP observation family is destination IP, length,
AS-path length (`metric`), MED, local preference, and communities (always present).
`routeMap` receives `TransferEncoding.getPolicyInput()` after protocol preparation.
Its result is the datatype `Result_route`, with `Reject_route` and
`Accept_route(asPathLength, med, localPreference, communities)` constructors.
The width belongs to the community field's BitVec sort, not the datatype name.
All route-map objects in one registry share this result schema; differing widths
are rejected rather than creating similarly named result variants.

The earlier manual interface helper `bindNativeResult` connects the application to
`TransferEncoding.getPolicyResult()`, guarded by an existing activation/native-mode
expression. Native SSA definitions must accompany it. Only accepted results carry
route attributes. Rejected native records may have different payload values
without making the object inconsistent. Field selectors are meaningful only
under acceptance. The method does not bind postprocessed output availability or
output validity to the policy's own accept/reject decision.

The integrated connection binds the same function result to the existing native
output via `F(inputs) = ite(permitted, Accept_route(fields), Reject_route)`, with
native validity, protocol fields, and open-mode capability constraints retained.
It does not duplicate the policy body at each entry connection.

Connections must reuse native symbolic inputs and expressions, not enumerate
concrete prefixes or create duplicate port variables. Keep current SSA community
updates and protocol preparation in their original evaluation order. Additional
interface expressions require a semantic reason and symbolic-domain validation.
The current interface directly observes the native destination. Earlier snapshots
canonicalized it with the route length; that conversion has been removed following
the manual 01 experiment and user instruction. Consequently an open function can
distinguish hosts within one route prefix. This intentionally broadens the unknown
behavior space; it is not open-mode equivalence with the earlier interface. Candidate
checks must cover all supplied destination addresses, and concrete configuration
realization remains a separate gate. Native closed-mode equivalence is still required.
The first object definition and connection are exported without additional
`simplify()` calls. Existing native TransferSSA local simplification is retained by
user instruction; preprocessing for extraction/proofs remains a separate view.

The bounded observation family is not a complete interface for arbitrary native
routing policy code. Protocol-history tests, call/default/chain context, nested
calls, and import/export adapters require the support audit described in the
restart plan before automatic policy replacement is enabled. Administrative
distance, availability, and failures are connection state, not new policy inputs.

## Two validation layers

`ConfigurationObjectFunctionsTest` checks declaration sharing, device isolation,
direct native coordinates, current-community inputs, absent fields, schema rejection,
accepted/rejected results, activation guards, scalar-variable inventory, existing
solver tactics, and SMT serialization. `FullEncodingTest` additionally binds a
real `TransferSSA` result with nested policy SSA definitions and verifies the
resulting local preference without increasing native scalar/assertion inventory.

`ConfigurationObjectEncodingTest` parses three minimal Cisco configurations with
one external peer. The route-map sets local preference to 150; the other fixtures
use one named predicate as the route-map's sole match. Each exports:

- `r0.cfg`: the parsed input configuration.
- `original_encoding.smt2`: native full encoding.
- `function_binding.smt2`: the interface constraint in isolation.
- `closed_encoding.smt2`: native encoding, binding, and explicit supplied-route scope.
- `counterexample.smt2`: the same query with the expected behavior negated.
- `interface.txt`: function, native records, activation, and check results.

The predicate fixture's policy decision equals its sole predicate result; this
is a fixture-specific binding, not a generic method for recovering arbitrary
predicate calls from a policy's final decision.

The independent Python checker verifies SAT/SAT/UNSAT outcomes, eliminates each
native function definition by substitution and checks XOR UNSAT, and checks that
no scalar variables were added. Each fixture contains one application, so this
substitution proves a definitional extension over its original scalar states.
Shared-call conflicts are covered separately by the Java tests. These checks do
not establish open repair correctness, all-prefix realizability, or performance.

Export original assertions through a normal solver. A solved tactic solver's
printed state can include internal model-converter symbols that are not valid
standalone SMT declarations. The tests check re-parsing of the exported formulas.

## Reproduce

From the repository root (Bazel and the repository's Z3 runtime must be available):

```sh
bazel test --enable_bzlmod=false \
  --test_env=SMT_DIRECTORY_PREFIX=/tmp/object-functions/native \
  --test_filter='org.batfish.minesweeper.smt.ConfigurationObjectFunctionsTest|org.batfish.minesweeper.smt.ModuleInvocationTest|org.batfish.minesweeper.smt.FullEncodingTest|org.batfish.minesweeper.smt.ConfigurationObjectEncodingTest' \
  //projects/minesweeper:minesweeper_tests //projects/allinone:full_encoding_tests
unzip bazel-testlogs/projects/allinone/full_encoding_tests/test.outputs/outputs.zip \
  -d /tmp/object-functions/review
python3 -B speclens/tools/check_object_function_encoding.py \
  /tmp/object-functions/review/object_interfaces \
  --report /tmp/object-functions/review/checks.json
```

Commit source, tests, and this documentation. Keep generated SMT, logs, archives,
and reports outside the staged changes. The first verified run is preserved
locally under `smts/object_function_interfaces_0001` for formula review.

## Historical milestone: selected predicate integration

Before `computeEncoding`, call `Encoder.registerProgrammableObject(ObjectId)` on
a standalone full-encoding problem. The configuration object must exist. An
unencountered target or unsupported non-eBGP use is rejected. Registrations must
not change after encoding starts. Different configuration versions sharing a Z3
context are not supported repair problems at this stage.

Each selected object owns one `Enabled_<device>_<kind>_<name>` Boolean. This is
necessary repair state, not a call alias. The earlier implementation used:

```text
if Enabled_object then Function_object(actual input expressions)
                  else native predicate expression
```

At that milestone the function denoted the unknown replacement; in closed mode its unused values
are unrestricted. Analyzing the original configuration requires
`getObjectFunctions().nativeModes()`; repair queries explicitly assert the selected
modes. Registering targets is a repair-analysis API, not a change to default
verification. No per-call match or invocation variable is introduced. The community
empty-set restriction is a policy-owned constraint; other native bounds remain.

Compiler fixtures cover open accept/reject choices, closed-mode native equivalence,
three peers sharing one object (conflicting equal-input requirements are UNSAT),
and two devices with same-named objects (different results are SAT). Both kinds
add exactly one scalar per selected object, its mode.

For the sharing fixtures also include `ProgrammableObjectSharingTest` in the test
filter, or run the complete `full_encoding_tests` target. Generated review files
for this increment are under `smts/object_function_predicates_0001`. The Python
checker automatically validates the additional fixtures when present. Twenty-seven
focused Java tests pass across the two targets.


## Historical milestone: route-map replacement integration

Selected eBGP entry policies and named `CallExpr` policy uses now share the same
function registry. Cisco export wrappers are retained: only the named source
route-map call is opened. This matters when one configuration object is attached
to both import and export. Export preprocessing increments the AS-path length
before the application; the repair result must be at least that prepared length.
The function does not add another hop.

Closing a parent preserves independently opened child predicates. Opening a parent
gates its original POLICY definitions, including child constraints, while retaining
PROTOCOL_INPUT definitions. Unknown policies return a decisive accept/reject result;
arbitrary context-dependent fallthrough repair and unsupported side effects are not
part of this bounded interface. Existing native evaluation remains in the closed
branch. No result aliases are registered in the scalar variable inventory.

The route-map increment passes 34 focused Java tests (12 interface/guard tests and
22 parsed-network tests). Generated-SMT checks independently prove native-mode
recovery for import, community-bearing route-map, and mixed import/export fixtures.
Additional checks cover prepend-only bounds, attribute/community changes, rejected
and unavailable routes, both parent/child flags, three-peer conflict, device
isolation, and a single export increment. Artifacts are local under
`smts/object_function_route_maps_0001`; they are not source fixtures or committed
outputs. At this milestone, functional subspec extraction and concrete candidate realization
were the next separate gates; both are covered in the completion sections below.

## Native definitions and public export

The current compiler reuses native TransferSSA evaluation on formal route fields
to build one expression body per object. It rejects captured connection state and
recursive compilation. Source route-map calls nested inside another source object,
caller-dependent context/default behavior, and policy effects outside the bounded
result interface are unsupported. Generated export wrappers remain native adapters.
Closed parents may refer to independently open predicate children. An opened
parent no longer uses its old body, but a selected child's own capability constraint
still applies: in particular an open community-list cannot match the empty set.

The selected object definition is:

```smt2
(assert (=> (not Enabled_object)
  (forall ((input InputSort)) (= (Function_object input) nativeBody))))
```

Unselected dependencies omit the mode guard. This is a total definition, including
uncalled inputs; finite equations at observed calls would be a weaker model.
The schema-2 adapter in `utils/native_objects.py` checks asserted definitions,
parameter coverage/order, configuration-constant captures, and acyclic dependencies.
It fixes modes and substitutes closed bodies, checking their total interpretation
witnesses before invoking the QF extractor. It also rewrites guarantees. Open
functions stay symbolic; arbitrary quantified formulas remain unsupported.

`ProgrammableRepair.export(graph, question, destinations, targets, directory)`
creates a standalone full-encoding problem. Each `Target` explicitly names a
device, object kind (`prefix_list`, `community_list`, `route_map`), and source
configuration name. It writes `network.smt2` and schema-versioned `interface.json`
to a new output directory; it refuses to replace an existing artifact. Schema 2
includes all reached objects, their `repairable` status, asserted `definition`, and
explicit compiler-owned `configurationConstants`. Modes select repairable objects
only. `RepairCaseEncoder` accepts `nativeBaseline: true` with no targets to select
`exportNative`; an empty target list alone now produces closed object modules.
The native
encoder still requires its normal writable `SMT_DIRECTORY_PREFIX` environment.
Each export needs freshly parsed configuration ASTs: native initialization stores
context-owned SMT expressions in them. A new Graph wrapping previously encoded
ASTs is insufficient.

The manifest contains function schemas, object modes, the encoder community
dictionary, and each connection's device/interface/direction, converted entry
policy, activation expression, native input, prepared input, policy result,
output, and actual function applications. Cisco wrapper entry names and source
function identities are distinct metadata fields. The converted Graph does not
provide vendor source lines, so `sourceLocation` is explicitly null. Consumers
must not infer a source line or object identity from SMT variable suffixes.

The public API and re-parsed closed export pass a real-configuration Java test;
there are now 35 focused tests. Modes and requirements remain explicit query
inputs: exporting an open object is not itself a verified repair.

## Functional subspecifications and candidate checks

The function-aware path is `speclens/utils/functional_subspec.py`, exposed by
`speclens/tools/extract_functional_subspec.py`. Legacy scalar-only analysis scripts
are unchanged; function exports must use this adapter.

The adapter lowers finite applications to temporary scalar projection coordinates
and same-object congruence. Nested applications are processed in dependency order.
Route results use an acceptance tag and accepted payload; selectors on Reject have
one shared value per datatype/accessor, not an independent value per call. Forward
substitution and a constructed finite-table interpretation check both directions
of the lowering. These temporary coordinates are not added to the network export.

Projection keeps `exists H.B AND NOT exists H.(B AND NOT G)`. Explicit hidden
SSA definitions are eliminated first, while retained coordinates remain free.
Positive projection is used only after the quantifier-free certificate
`positive_projection AND B AND NOT G` is UNSAT. Otherwise both projections are
computed and their raw/compact XOR checked. SMT round-trips verify binder
alpha-equivalence or semantic equivalence. Unknown, timeout and incomplete QE are
errors, never passing results.

A query explicitly selects every mode, its environment domain, retained external
context variables, and its guarantee. The manifest's `externalContext` identifies
actual environment records, packet coordinates and failures; output/repair state
cannot be used to restrict the covered environment. `routing` and `forwarding`
expose native best routes and control/data forwarding, so guarantees need not be
limited to individual policy outputs. Generated routing wrappers cannot be selected
as repair objects; select the source routing policy instead.

Candidate bodies use lexically bound `argument0`, `argument1`, ... and cannot
capture network state, other unknown functions, quantifiers, unresolved datatype
selectors or integer division/remainder/modulo operations. One body replaces every
application of its function. Validation checks a nonempty E, no bad completion,
and no covered E lacking a feasible native completion. A safety counterexample
rejects the candidate immediately. This is separate from pointwise contract SAT.

The compiler fixtures now pass 41 focused Java tests. Sixteen Python tests cover
lowering, projection, nondeterministic hidden state, datatype payloads, name
collisions, serialization and candidate feasibility. Twelve generated-network
contract checks cover all three kinds under single-call, shared-peer, different-
device and multi-prefix scenarios. Their guarantees include native best-route
attributes and control/data forwarding. The shared-peer contracts are UNSAT;
separate connection views identify one broken use and two already-correct uses.
Multi-prefix candidates preserve the two initially correct prefixes while fixing
the third. These checks use the supplied external route assumptions, not inferred
RIB contents or an unlimited environment domain.

Cisco `continue` is explicitly unsupported by the native baseline's CallStatement
handling. A separate policy-IR test prepends SetCommunity to a parsed policy and
proves that the predicate function observes the updated SSA value. That test does
not claim vendor `continue` support. Non-eBGP calls, unsupported native statements and arbitrary vendor synthesis
remain outside the supported boundary. Empty configuration-derived dictionaries
now use the full-encoding abstraction documented below.


## Concrete configuration verification and reproduction

`RepairCaseEncoder` is a small maintained parser/export driver. Its JSON request
contains explicit `prefixes` and `targets` (device, kind, name); an empty target
list produces the ordinary native encoding. It records configuration, request
and SMT hashes. `realize_repair_examples.py` supports three checked templates:
permit-all prefix-list, one exact standard community, and a permit route-map that
sets local preference to 100 while preserving the other supported attributes.
Native re-verification is mandatory after realization.

`recheck_preserved_cases.py` adapts the preserved 01–09 case data without editing
it or using the obsolete pre-restart harness. It compiles native and programmable
versions, checks closed-mode equivalence, extracts contracts, validates candidates,
and diagnoses each prefix/connection. For the six feasible cases it emits a concrete
configuration, reparses it with no repair objects, and checks the native best route
and forwarding over the supplied domain. Case 09's realization preserves all three
supplied community values (100, 200 and 300). Cases 04–06 correctly stop at the
shared-content conflict; reference replacement is not part of this implementation.

Run from the repository root with Bazel 7.2.1 and Python `z3-solver` 4.15.3 available.
Choose a new output directory on each run. These commands leave original cases
unchanged and keep outputs outside tracked source:

```bash
bazel --batch test --enable_bzlmod=false --jobs=4 \
  --test_env=SMT_DIRECTORY_PREFIX=/tmp/repair-java-verification \
  --test_output=errors \
  '--test_filter=org.batfish.minesweeper.smt.ConfigurationObjectFunctionsTest|org.batfish.minesweeper.smt.ModuleInvocationTest|org.batfish.minesweeper.smt.FullEncodingTest|org.batfish.minesweeper.smt.ConfigurationObjectEncodingTest|org.batfish.minesweeper.smt.ProgrammableObjectSharingTest' \
  //projects/minesweeper:minesweeper_tests \
  //projects/allinone:full_encoding_tests \
  //projects/allinone:repair_case_encoder
python3 -B -m unittest discover -s speclens/tests -p test_functional_subspec.py -v
python3 -B speclens/tools/recheck_preserved_cases.py \
  speclens/cases /tmp/repair-preserved-verification
```

The last command is the complete original-case reproduction, including fresh Java
compilation of each network and native checks of all six realized repairs. Its
`checks.json` is the aggregate report. Each case has `native`, `programmable`,
`subspec`, and, where realizable, `repaired_configs` and `repaired_native` outputs.

The Java test's undeclared-output archive contains `object_interfaces/`. After
extracting it to a fresh directory, run the independent compiler and contract checks:

```bash
python3 -B speclens/tools/check_object_function_encoding.py \
  /tmp/repair-fixtures/object_interfaces --report /tmp/repair-encoding-checks.json
python3 -B speclens/tools/check_functional_subspec_encoding.py \
  /tmp/repair-fixtures/object_interfaces /tmp/repair-fixture-contracts
python3 -B speclens/tools/realize_repair_examples.py \
  --artifacts /tmp/repair-fixtures/object_interfaces \
  --contracts /tmp/repair-fixture-contracts --output /tmp/repair-realizations
for repair_kind in prefix_list community_list route_map; do
  SMT_DIRECTORY_PREFIX="/tmp/repair-realizations/$repair_kind/scratch" \
    bazel-bin/projects/allinone/repair_case_encoder \
    "/tmp/repair-realizations/$repair_kind/configs" \
    "/tmp/repair-realizations/$repair_kind/request.json" \
    "/tmp/repair-realizations/$repair_kind/native"
done
python3 -B speclens/tools/realize_repair_examples.py \
  --verify-native /tmp/repair-realizations
```

For a custom query use `extract_functional_subspec.py --help`; it requires explicit
modes, external assumptions, guaranteed behavior and retained environment coordinates.
`measure_object_encoding.py NATIVE_DIRECTORY PROGRAMMABLE_DIRECTORY REPORT.json`
checks same-configuration provenance and closed-mode equivalence before measuring.
Its one-shot timings cannot establish a performance improvement.

Final evidence is local under `smts/programmable_repair_verified_0002`. The full
bounded acceptance record is in `PROGRAMMABLE_REPAIR_RESTART_PLAN.md`. The focused
checks passed 41 Java tests, 16 Python tests, 12 generated-network scenarios, all
nine original cases, and native re-verification of six original-case repairs plus
three additional fixture repairs. These results apply to the explicit supplied
domains; they do not infer a RIB or prove unrestricted vendor-policy synthesis.


## Full encoding: retain communities even without configuration references

The original `fullEncoding` extension retained numeric BGP fields but still dropped
communities when the graph dictionary was empty. This omission is now fixed in the
native encoding, not patched with repair-only aliases. An encoder owns the dictionary
used for route allocation, masks, zero/default bindings, output decoding and metadata.
When `fullEncoding=true` and the graph dictionary is empty, its schema contains one
`OTHER` entry with regex `.*`: bit 0 records whether the route has any community.
`#b0` denotes an empty set; `#b1` denotes a nonempty set whose literals are not
individually modeled. No concrete community such as `0:0` or `65000:100` is inserted.
Existing nonempty dictionaries retain their original abstraction and bit ordering.
The Graph is not mutated, and ordinary optimized encoding retains its prior behavior.

This is a finite abstraction, not a representation of every literal or set cardinality.
To distinguish particular values, include them in the tracked dictionary before
encoding. A repair request requiring previously untracked literal identity needs an
explicit dictionary extension and recompilation; the OTHER bit does not supply that
identity. `interface.json` records both `communityDictionary` and `communityAbstraction`.
The legacy literal-only community-index text file is not a replacement for that schema.

In the regenerated 01 case, the declaration is now:

```smt2
(declare-datatypes ((Result_route 0))
  (((Reject_route)
    (Accept_route (asPathLength Int) (med Int)
                  (localPreference Int) (communities (_ BitVec 1))))))
(declare-fun Function_r0_route_map_IMPORT
  ((_ BitVec 32) Int Int Int Int (_ BitVec 1)) Result_route)
```

The route-map always receives communities and can return modified communities.
Closing it restores the native policy's handling of the field. Native tests prove
that both empty/nonempty inputs remain feasible and propagate through best-route
selection even without any community configuration; open-mode tests allow changing
an empty input to a nonempty output. Shared-input fixtures explicitly align this
new observation, so the shared-conflict checks still compare identical inputs.

The extension passes 44 focused Java checks, the 16 Python semantic tests, independent
SMT checks, and all 12 generated-network contract scenarios. All nine original cases
were regenerated, with closed-mode equivalence and six concrete native repairs
verified again. Updated artifacts are under `smts/programmable_repair_communities_0001`;
`preserved_cases/01_route_map` contains the new native/programmed formulas and
`subspec/functional_subspec.smt2`. Earlier output directories are historical snapshots.


## Historical experiment: quantified definitions and extraction boundary

The intended module boundary is now explicit: declare the object function, bind it
to its configuration implementation in closed mode, then connect existing network
records to applications of that function in both modes. Opening repair releases the
implementation equation; it does not replace the connection with a separate body.
The Java implementation at the time of this experiment had not adopted this boundary.
Prior closed-mode network-equivalence checks alone did not establish native-body
modularization. The integrated schema-2 implementation above now uses this boundary.

`probe_object_definitions.py` is a standalone SMT/Python design experiment:

```bash
python3 -B speclens/tools/probe_object_definitions.py /tmp/object-definition-probe
```

It constructs `Result_route`, a six-argument route-map function, a native deny-all
implementation guarded by `not Enabled`, and mode-independent connections. A second
case has a closed route-map whose native body calls an open prefix-list. The native
prefix-list implementation is a simple exact prefix match. The probe does not claim
to support arbitrary native policy syntax or arbitrary quantified axioms.

Observed results with Z3 4.15.3, recorded under `smts/object_definition_probe_0004`:

- Closed deny-all can reject and cannot accept; opened behavior can accept; two
  calls at identical inputs cannot require different results. Direct solver checks
  pass with the quantified definition present.
- The current extractor rejects raw quantified input, even if `Enabled` is merely
  conjoined with it. Substituting the selected open mode and simplifying removes the
  disabled definition, after which extraction succeeds and matches the expected
  accepted route result (XOR UNSAT).
- Generic `qe` leaves the closed function definition quantified in this experiment.
  Direct solving of the closed-parent/open-child SAT query returned UNKNOWN after
  the 10-second limit. This is inconclusive, not UNSAT or a passing solver result.
- Substituting the closed parent's total, acyclic native expression leaves only the
  open child function. The extracted subspec is precisely
  `Function_r0_prefix_list_MATCH(#xcb007100, 24)`. The definition becomes universally
  true under this substitution, providing a total parent extension for any child
  interpretation. A concrete child witness and the rewritten network are SAT.
- After explicit mode substitution, `macro-finder` also removes the parent's
  definitional quantifier. Its result matches explicit native-body substitution
  (XOR UNSAT), and the existing extractor produces the same child subspec. This is
  a demonstrated preprocessing route, not general quantified-UF elimination.
- One finite call instance is implied by the universal definition but is not equal
  to it: the probe exhibits a different result at an uncalled input under the finite
  constraint, which the universal native definition forbids. Finite compilation
  requires an explicit relevant-call completeness argument.
- A `define-fun` native body and mode wrapper parse without quantifiers. This Z3
  parser expands those known definitions, leaving only the repair UF. A known
  `define-fun` cannot itself become an unconstrained repair function by dropping an
  assertion; a separate unknown behavior or a different encoding is required.

`declare-fun` supplies typed identity and shared determinism; `forall` specifies
what its implementation does for every input. Their roles are different. Retaining
that object-level representation is compatible with a separate solving view that
fixes modes, eliminates closed definitional functions and preserves open functions
for extraction. A compiler implementation must recognize supported definitions,
reject cyclic/unsupported bodies, rewrite guarantees as well as network constraints,
and prove the projection/reconstruction boundary before replacing the earlier path.
Full formulas before and after definition elimination are not equivalent over an
arbitrarily fixed interpretation of an eliminated closed function; equivalence is
through its defining interpretation (or projection of that function).

The integrated milestone passes 46 focused Java tests and 24 Python tests. Its
generated-SMT checks include mixed import/export, current SSA community arguments,
availability guards, all parent/child modes, shared-object conflicts, and device
isolation. Twelve functional-subspecification scenarios and nine preserved cases
pass; six concrete repairs were independently reparsed and verified with native
encoding. Artifacts are under `smts/native_object_modules_0003`, with final Java
fixture checks in `compiler_fixtures_final/checks.json`. These are bounded semantic
checks, not a full repository test run or a performance claim.

The subsequent connection review removes the newly introduced body/connection
`simplify()` calls and preserves existing native local simplification. It passes
47 focused Java tests, including symbolic connection equivalence with overflow
on/off and exact preservation of input terms/compiler-provided bodies. Independent
SMT checks, 12 extraction scenarios, all nine preserved cases, and six reparsed native
repairs pass. Closed/open previous/current differences and closed native differences
are UNSAT for every case. See `smts/symbolic_connection_review_0002/comparisons` for
raw old/new/native files, diffs, isolated object/connection fragments, and checks;
`preserved_cases` contains regenerated functional subspecifications. The source
encoding and the extraction preprocessing are separate artifacts.

### Independent artifact review: configuration bindings in excerpts

Review found a defect in the manually extracted review fragments, not the Java
network: the old `comparisons/<case>/objects_and_connections.smt2` files omitted
separate assertions binding `Config_*` symbols. In 02/03 this allowed a closed
predicate to change the source configuration's deny decision. The complete
`network.smt2` files include these assertions, so full-network equivalence,
subspecification, and native-repair checks remain valid.

Use `tools/export_object_review.py` to include object definitions, capabilities,
connections, and native configuration bindings without simplifying their ASTs:

```sh
python3 -B speclens/tools/export_object_review.py \
  path/to/network.smt2 path/to/interface.json path/to/review_fragment.smt2
```

Corrected excerpts for all nine cases are under
`smts/symbolic_connection_review_0002/independent_review/<case>/objects_and_connections_with_configuration.smt2`.
The old excerpts are retained as the reproducer; do not use them to evaluate closed
configuration behavior. Even corrected excerpts omit other network constraints;
verification/extraction must still use the complete network.

An explicit 02/03 deny counterexample changes from SAT with the old excerpt to
UNSAT with the corrected excerpt. The new regression brings Python tests to 25.
An independent contract check builds expected object outcomes from supplied route
rows and requirements, rather than projecting the network again. Its XOR with the
generated functional subspecification is UNSAT for all nine cases. These reference
contracts and the checks are saved in the same `independent_review` directory.

### Current direct-input compiler validation

Following the manual 01 SMT experiment, route-map and prefix-list now receive native
destination/length expressions directly. Their manifest argument label is
`destinationIp`, replacing `networkAddress`; signatures retain the same sorts.
Community-list retains the existing current-community input. This changes the
observable domain of open functions; older normalized-prefix artifacts keep their
original meaning and are not interchangeable under an arbitrary fixed UF.

The current run under `smts/native_transfer_modules_0001` passes 47 Java tests,
25 Python tests, independent generated-SMT checks, 12 contract scenarios and all nine
preserved cases, including six native configuration repairs. Closed-mode equivalence
holds for every case; generated 01 also matches the manually edited direct-input
formula in both modes. `review/<case>` contains raw diffs and object/connection
excerpts including configuration bindings. The restart plan records the high-level
module/symbolic rationale and the limits of the FPGA analogy.
