# Configuration object function interfaces

The first increment implements explicit function interfaces in
[`ConfigurationObjectFunctions`](../projects/minesweeper/src/main/java/org/batfish/minesweeper/smt/ConfigurationObjectFunctions.java).
Selected prefix-list and community-list objects now integrate with `TransferSSA`.
Route-map opening and UF contract extraction remain subsequent increments.
Ordinary verification, with no registered targets, still uses native encoding.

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

Methods return applications over existing native expressions. They do not create
scalar aliases, append solver assertions, or modify `Encoder.getAllVariables()`.
Function declarations have their own registry. `let` expressions in exported SMT
are local expression sharing, not extra declared route state.

## Signatures and native mapping

**Prefix-list:** `(network BV32, prefixLength Int) -> Bool`. The input address is
`destination & mask(prefixLength)`, built as an expression. The length is the
current route length at the match site. The caller retains the native domain
`0 <= prefixLength <= 32`. A symbolic proof covers canonicalization for every
legal rule/route-length pair; /0 and /32 are also checked explicitly. Native
ordered-list semantics are supplied by the caller in closed mode.

**Community-list:** `(currentCommunities BVw) -> Bool`. Pass the current SSA set,
including earlier community updates. All calls in a problem use the encoder's community dictionary and width.
Full encoding retains a native community field even when the configuration-derived
dictionary is empty; see the full-encoding extension below. An incomplete expression
view with no community field is rejected. Empty-set legality is enforced by the
open-mode integration.

**Route-map:** the current bounded eBGP observation family is network, length,
AS-path length (`metric`), MED, local preference, and communities (always present).
`routeMap` receives `TransferEncoding.getPolicyInput()` after protocol preparation.
Its result is the datatype `Result_route`, with `Reject_route` and
`Accept_route(asPathLength, med, localPreference, communities)` constructors.
The width belongs to the community field's BitVec sort, not the datatype name.
All route-map objects in one registry share this result schema; differing widths
are rejected rather than creating similarly named result variants.

`bindNativeResult` connects the application to
`TransferEncoding.getPolicyResult()`, guarded by an existing activation/native-mode
expression. Native SSA definitions must accompany it. Only accepted results carry
route attributes. Rejected native records may have different payload values
without making the object inconsistent. Field selectors are meaningful only
under acceptance. The method does not bind postprocessed output availability or
output validity to the policy's own accept/reject decision.

The bounded observation family is not a complete interface for arbitrary native
routing policy code. Protocol-history tests, call/default/chain context, nested
calls, and import/export adapters require the support audit described in the
restart plan before automatic policy replacement is enabled. Administrative
distance, availability, and failures are connection state, not new policy inputs.

## Two validation layers

`ConfigurationObjectFunctionsTest` checks declaration sharing, device isolation,
canonical prefixes, current-community inputs, absent fields, schema rejection,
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

## Selected predicate integration

Before `computeEncoding`, call `Encoder.registerProgrammableObject(ObjectId)` on
a standalone full-encoding problem. The configuration object must exist. An
unencountered target or unsupported non-eBGP use is rejected. Registrations must
not change after encoding starts. Different configuration versions sharing a Z3
context are not supported repair problems at this stage.

Each selected object owns one `Enabled_<device>_<kind>_<name>` Boolean. This is
necessary repair state, not a call alias. Every call uses:

```text
if Enabled_object then Function_object(actual input expressions)
                  else native predicate expression
```

The function denotes the unknown replacement; in closed mode its unused values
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


## Route-map compiler integration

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

## Public export and semantic metadata

`ProgrammableRepair.export(graph, question, destinations, targets, directory)`
creates a standalone full-encoding problem. Each `Target` explicitly names a
device, object kind (`prefix_list`, `community_list`, `route_map`), and source
configuration name. It writes `network.smt2` and schema-versioned `interface.json`
to a new output directory; it refuses to replace an existing artifact. The native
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
