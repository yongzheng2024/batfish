# Configuration object function interfaces

The first increment implements explicit function interfaces in
[`ConfigurationObjectFunctions`](../projects/minesweeper/src/main/java/org/batfish/minesweeper/smt/ConfigurationObjectFunctions.java).
It does not yet automatically open policies in `TransferSSA`, add repair mode
flags, or enable UF contract extraction. Ordinary verification still uses the
native encoding.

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
