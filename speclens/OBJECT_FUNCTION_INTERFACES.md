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
including earlier community updates. All calls in a problem must use the native
dictionary's width and meaning. A missing dictionary/BitVec is explicitly rejected
for this interface rather than replaced with a new variable or a zero-width sort.
The empty-set legality constraint belongs to the later open-mode integration.

**Route-map:** the current bounded eBGP observation family is network, length,
AS-path length (`metric`), MED, local preference, and communities when present.
`routeMap` receives `TransferEncoding.getPolicyInput()` after protocol preparation.
Its result is a datatype with `Reject` and `Accept(metric, med, localPreference,
communities)` constructors. When native communities are absent, that coordinate
is omitted from both the input and result schema; no empty-set assumption is
invented. Mixed schemas for one object are rejected.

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
outputs. Functional subspec extraction and concrete candidate realization are the
next separate gates.

## Public export and semantic metadata

`ProgrammableRepair.export(graph, question, destinations, targets, directory)`
creates a standalone full-encoding problem. Each `Target` explicitly names a
device, object kind (`prefix_list`, `community_list`, `route_map`), and source
configuration name. It writes `network.smt2` and schema-versioned `interface.json`
to a new output directory; it refuses to replace an existing artifact. The native
encoder still requires its normal writable `SMT_DIRECTORY_PREFIX` environment.

The manifest contains function schemas, object modes, the exact graph community
dictionary, and each connection's device/interface/direction, converted entry
policy, activation expression, native input, prepared input, policy result,
output, and actual function applications. Cisco wrapper entry names and source
function identities are distinct metadata fields. The converted Graph does not
provide vendor source lines, so `sourceLocation` is explicitly null. Consumers
must not infer a source line or object identity from SMT variable suffixes.

The public API and re-parsed closed export pass a real-configuration Java test;
there are now 35 focused tests. Modes and requirements remain explicit query
inputs: exporting an open object is not itself a verified repair.
