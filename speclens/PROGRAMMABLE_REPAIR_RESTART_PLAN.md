# Minesweeper programmable repair restart plan

Date: 2026-12-04. Status: the bounded native-object-definition implementation is integrated. The current interface follows the manual 01 experiment and directly connects native destination/route coordinates, without prefix normalization or newly introduced intermediate simplification. Historical acceptance records below describe their respective earlier implementations; this is not support for arbitrary routing policy code.

## Objective

Derive functional subspecifications for device-local configuration objects from
network requirements, then use those subspecifications to construct and validate
programmable repairs. Modular SMT functions provide the explicit boundary between
an unknown object's behavior and the existing network encoding. Reducing textual
SMT duplication is useful, but is not the primary objective or a performance claim.

The intended workflow is:

```text
network requirements + supplied environment/RIB assumptions
    -> native network encoding with selected object behavior opened
    -> functional subspecification, with requirements traced to their connections
    -> shared behavior feasibility and concrete configuration realization
    -> repaired configuration and independent network verification
```

The first design task is the interface of ALL THREE object kinds: route-map,
prefix-list, and community-list. Derive these interfaces from the implemented
symbolic semantics before changing Java. Implement and validate them incrementally
after the interface design is reviewed.

## Preservation and starting point

A complete backup was created at:

`/home/deza/data/batfish-backup-20261204-001336/batfish`

The adjacent `verification.json` records 23,842 regular files, four symbolic links,
and 629,381,992 regular-file bytes. SHA-256 content and recorded metadata matched;
the source did not change during copying. Symbolic links were preserved, without
copying their external targets. This backup precedes this plan document.

Before restart, branch `specloom` was at `e8bd5d8df8`, with uncommitted Java and
Python changes, build-support files, and untracked experiments. In particular,
`speclens/cases` is untracked and would not be preserved merely by creating a branch.

Recommended implementation base:
`8577e5b5cf526a55dba6ea8719e2e00a5bd2379c`.

This commit follows `bd46768424c9e8c00482677af7bc26d785c589f4` and provides
`RouteInterface`, `ModuleInvocation`, and `TransferEncoding`, including SSA
constraint ownership. The first later programmable-transfer commit is
`6d7a0bb1cc`. Use `bd46768424` as the earlier native-semantics comparison point.
The interfaces in `8577e5b5cf` are a useful starting point. Fresh baseline checks
passed: two `ModuleInvocationTest` tests and six `FullEncodingTest` tests. They ran
in the comparison worktree, whose tracked source is identical to the restored
primary tree. `FullEncodingTest` requires `SMT_DIRECTORY_PREFIX` to point to a
writable output directory; outputs were placed under `/tmp`. These are focused
baseline tests, not a proof of the new function interfaces or a full-suite run.

The primary development directory is `/home/deza/codes/batfish`, on `specloom`.
At the user's request, restore its tracked source tree to `8577e5b5cf` and record
that state as a NEW commit, preserving branch history. Push validated milestones
to `origin/specloom`; use explicit staging and exclude generated/intermediate
files. A second complete pre-reset backup, including the latest plan, is at:

`/home/deza/data/batfish-backup-20261204-003311/batfish`

Retain `speclens/cases` locally with its original content. Archive obsolete
untracked repair tools, build-generated module manifests, and superseded working
notes outside the active source tree. Keep generated SMT and experimental outputs
out of commits. The separately created `batfish-programmable-repair` worktree is
available for baseline checks; it is not the main development directory.

The preserved case harness depends on later APIs and must be adapted before
regeneration. Write new outputs separately. Audit later native fixes and local
changes individually, porting only fixes supported by a reproducer and a semantic
check. Do not wholesale cherry-pick the old repair implementation.

## Design invariants

1. One object belongs to one device configuration. Its semantic key is
   `(device identity, object kind, configuration object identity/name)`, qualified
   by the actual configuration namespace where necessary. Equal names or equal
   bodies on different devices NEVER make the same repair object. Parser-generated
   wrappers and source objects need an explicit mapping.
2. Object, reference, and call are distinct. An object owns behavior. A reference
   identifies a source attachment. A call supplies expressions and an activation
   condition. Multiple calls to one object share one function interpretation.
3. Peer ID, call number, failure state, and repair mode are not policy observations.
   Do not add them to permit different answers for equal legitimate inputs. Any
   additional semantic context required by native evaluation must be audited and
   explicitly supported or rejected.
4. Do not introduce duplicate `prefix`, `in...`, `out...`, `call...`, or
   `programmable_invoked` SMT variables. Pass existing expressions directly and
   bind results to existing SSA/native outputs. Keep activation as an expression.
   A Java expression view, formal function parameter, or SMT `let` is not a fresh
   globally declared state variable.
5. Store provenance and field mappings in structured metadata, not alias variables.
   Names should identify device, object kind/name, and meaningful native fields.
   Analysis must not depend on today's suffixes or reconstruct identity by regex.
   Use the function naming convention `Function_<device>_<object_type>_<config_name>`.
   Prefer names such as `Function_r0_route_map_IMPORT`, `Function_r0_prefix_list_PL_IN`, and
   `Function_r0_community_list_CL_CUSTOMER`, matching the configuration vocabulary. Keep
   source files/lines, attachment locations, and call provenance in metadata.
   Escape names without collisions; avoid long call histories in function names.
6. Preserve native routing domains, protocol processing, availability, selection,
   forwarding, and rejected-record defaults. Remove redundant repair scaffolding,
   not native semantics or currently disabled repair capabilities.
7. Object-content repair uses an object-owned mode flag. Opening an object changes
   its behavior consistently at all references. A per-reference replacement or
   detachment is a different repair operation, with separately designed choices.
   Moving from legacy per-call flags is an intentional semantic change, not merely
   an equivalent alias elimination.
8. Connections must preserve Minesweeper's symbolic representation. Supply existing
   symbolic route fields and expressions, retain native activation and protocol
   processing, and bind results to existing outputs. Do not enumerate concrete
   prefixes, specialize to test values, duplicate transfer semantics, or add aliases
   merely to resemble module ports. Review every added expression for necessity,
   ownership, and readability, even if it is technically symbolic. A conversion at
   the interface needs a semantic reason and a proof over its legal symbolic domain.
   Sharing an object must not merge distinct sessions' input expressions or state.
9. Preserve the first compiler encoding for review. Do not add `simplify()` to object
   definition compilation or connection construction. Existing native TransferSSA
   simplification is retained by explicit user instruction. Definition elimination
   and simplification for proof/extraction are a separate solving view and must not
   overwrite the original Java-generated SMT.

## First milestone: define interfaces from the native implementation

### Prefix-list

Current semantics: `(native destination IP, current prefix length) -> Bool`, using
Minesweeper's existing matching coordinates. The flattened SMT signature is:

```smt2
(declare-fun |Function_r0_prefix_list_PL| ((_ BitVec 32) Int) Bool)
```

`TransferSSA.matchFilterList` calls `EncoderSlice.isRelevantFor`, which currently
reads the symbolic destination address and the route's current prefix length.
The caller supplies those existing expressions directly. The earlier canonical
network-address conversion is superseded by the native-coordinate interface after
the manual 01 experiment. Keep configured rule masks inside native matching; do not
add a connection-level mask or specialize inputs to a fixed prefix. An open function
can now distinguish destinations within one prefix, so this is an abstraction change,
not open-mode equivalence with the earlier normalized-address interface.

Preserve ordered permit/deny and implicit-deny behavior in closed mode. In open
mode the function application itself is the predicate result; no second
`call_matches` alias is required. Direct use may also eliminate the standalone
`programmable_matches` variable where it was only naming that same application.

### Community-list

Intended semantics: `CommunitySet -> Bool`. Bind its argument to the CURRENT
community expression at the match site, including preceding set/add/delete
operations. Do not use the original incoming set if policy statements changed it.

The SMT argument is the existing graph dictionary's bit-vector sort. Record the
dictionary and width in the schema; never infer set meaning from bit positions
alone. Preserve the current abstraction and empty-set legality. Do not introduce
new communities or independently choose a bit ordering for each call.

Full encoding must retain communities even when the configuration-derived
dictionary is empty. The completed extension uses one encoder-local OTHER `.*`
bucket in that case, representing empty versus nonempty sets without inventing
literal identity. All encoding paths and metadata use that schema. Nonempty graph
dictionaries keep their existing interpretation; ordinary optimized mode is unchanged.

### Route-map

Intended semantics: `PolicyObservation -> Reject | Accept(PolicyResult)`.
This must be an actual function returning a result, not a Boolean relation with
both inputs and outputs supplied as arguments. The latter does not enforce a
unique output for each input.

For the existing small eBGP cases, the starting observation family is prefix,
prefix length, AS-path length (`metric`), MED, local preference, and communities.
The initial repair result is acceptance plus writable AS-path length, MED, local
preference, and communities. Prefix length and administrative distance remain
subject to the existing protocol/capability rules. This is a proposed bounded
repair interface, NOT a complete signature for arbitrary native routing policies.

A concrete two-community-bit illustration of the THREE declarations is below.
The width is illustrative, not a compiler constant. The route-map declaration is
provisional until the dependency and result-representation checks below pass.

```smt2
(define-sort CommunitySet () (_ BitVec 2))
(declare-datatypes ()
  ((Result_route
     (Reject_route)
     (Accept_route (asPathLength Int)
                   (med Int)
                   (localPreference Int)
                   (communities CommunitySet)))))

(declare-fun |Function_r0_prefix_list_PL| ((_ BitVec 32) Int) Bool)
(declare-fun |Function_r0_community_list_CL| (CommunitySet) Bool)
(declare-fun |Function_r0_route_map_IMPORT|
  ((_ BitVec 32) Int Int Int Int CommunitySet) Result_route)
; Route-map argument order: network address, prefix length, AS-path length,
; MED, local preference, current communities.
```

This uses one result term, not a new output record variable. Datatype selectors
must only be interpreted on accepted results. Rejected native record fields keep
their existing defaults; they are not returned route attributes.

Compare this representation with scalar result functions sharing exactly the same
argument tuple. Scalar functions fit the existing Bool/Int/BitVec extractor more
closely, but are several declarations implementing one logical object. Decide the
physical representation using a small round-trip and extraction prototype before
committing to a Java API; do not silently change the one-object semantics.

### Required implementation audit

Use these concrete boundaries in the baseline and compare with the current code:

- `TransferSSA.preparePolicyInput`: import administrative distance, export metric
  updates, aggregation, MED/local-preference defaults. These remain in connection
  adapters, in their existing order. Export's current +1 behavior must not become
  an additional increment inside the shared route-map function.
- `TransferSSA.computeEncoding` and outermost policy finalization: snapshot input
  after preprocessing and policy result BEFORE `relateVariables` output binding.
  Expressions may refer to policy SSA definitions; retaining just the final
  relation is insufficient.
- `TransferEncoding`: preserve definition phases, policy scope, output validity,
  and conditional bindings. A reusable native body must not capture one peer's
  concrete variables. Abstract real dependencies or instantiate a verified
  expression template; do not relabel a call-specific relation as a pure module.
- `RouteInterface`: borrows expressions without allocation, but is explicitly a
  partial view. `MatchProtocol` reads protocol history, and native policy evaluation
  also observes call/default/chain context. Identify every dependency before
  claiming a universal route-map interface. Support top-level eBGP entry policies
  first; reject unsupported modular targets explicitly, retaining native behavior.
- `SymbolicRouteBV` and `SymbolicRoute`: retain optional-field semantics. A missing
  attribute is not a fresh unconstrained value or an automatic zero.
- Named predicate evaluation: preserve nested policy semantics and the current SSA
  value at each use. Predicate calls inside a bypassed whole-policy body must not
  accidentally constrain the opened route-map function.

Same-device import/export references remain one semantic object. If their inputs
cannot yet be normalized to the same supported policy boundary, report this as an
unsupported case rather than silently creating separate objects by direction.

Milestone deliverables: typed signatures, a field-to-native-expression mapping,
result representation, dependency/support rules, object registry ownership, mode
semantics, and SMT examples for all three kinds. No production rewrite before
these are concrete and testable.

## Connections and native/open modes

A connection supplies availability, prepared inputs, the referenced object, and
conditional output bindings. It owns protocol preprocessing/postprocessing, not
policy behavior. Use the same object declaration across its supported calls and
symbolic slices within one solver context. Device identity scopes the declaration;
it is not an extra argument through which one network-wide function dispatches.

Closed mode evaluates the native implementation at the call; the unused replacement
function is not constrained to reproduce the native body. Closing modes restores
native network behavior without extra function-binding equations. Open mode removes the selected implementation constraints while retaining the
allowed behavior domain. For route-maps, retain prepend-only metric bounds as an
explicit repair capability, not a general BGP law. For community predicates,
retain the current empty-set restriction. Bounds apply at valid, relevant uses;
a total SMT function does not turn unavailable routes into active calls.

A native route-map may call an independently opened prefix-list or community-list.
Preserve that composition: closing the parent does not freeze the child's native
implementation. Opening the whole parent bypasses its original body and associated
body-only constraints. Design and test every supported parent/child mode combination.

Prefer native expression templates or `define-fun` for known behavior and
`declare-fun` for unknown behavior. A declaration alone supplies no legality,
native binding, or guarantee of realizability by vendor configuration syntax.

## Functional subspecification and extraction integration

Keep network requirements and environment assumptions explicit. Never treat one
SAT model of an unknown function as its functional subspecification.

For retained interface coordinates I and hidden native state H, preserve the
current conservative pointwise contract:

```text
C(I) = (exists H. B(I,H)) AND NOT (exists H. B(I,H) AND NOT G(I,H))
```

The positive projection is an optimization only after its no-bad-completion
certificate. For one repaired function F over the whole covered external context E,
the intended requirement additionally includes all-domain feasibility and safety:

```text
for every covered E:
    (exists H. B(E,H,F)) AND (for every H. B(E,H,F) implies G(E,H,F))
```

Do not eliminate F as private state, or independently choose a different function
for each prefix. Finite-call congruence within one context does not by itself prove
one implementation works across every context.

The pre-restart `util_symbolic_contract.py` (preserved in the backup) rejected
nonzero-arity UFs and non-scalar sorts. It also rejected call observations/activation depending on repair outputs.
Consequently, UF support is an explicit adapter milestone, not just removal of the
validation error. Nested function applications and sequential policy updates need
a dependency-aware treatment or an explicit initial support restriction.

Prototype lowering the finite applications to scalar result coordinates and
same-object congruence, reusing native coordinates wherever they represent the
actual policy result. Any necessary solver-local intermediate is an extraction
implementation detail, not a new alias layer in the exported network encoding.
Preserve activation and accepted-result semantics. Prove the correspondence to the
original UF formula over the supported domain, and reconstruct readable constraints
on object applications afterward. Test constant propagation, serialization, hidden
variable elimination, and candidate checks, including datatype results if selected.

Produce two clearly labeled views when needed:

- Per-connection requirements, with provenance, for explaining existing correct and
  incorrect uses. If sharing is relaxed for diagnosis, explicitly label that view.
- The actual shared-object contract and realizability result, with function
  consistency enforced. This result can be `false`.

Case 04 has identical allowed observations but requires acceptance at one peer and
rejection at two others. Its shared-object result should remain UNSAT. This is useful
diagnostic evidence, not a reason to add peer identity to the function interface.
Content repair cannot solve that fixture under this observation model; reference
repair is a separate later capability.

## Interface sketch checks completed

The illustrative declarations were parsed with Z3 4.15.3. Seven small checks
passed: declaration parsing; contradictory results for equal inputs of one
prefix object; independent results for distinct prefix inputs; independence of
same-named prefix objects on two devices; equal-set community consistency;
contradictory accept/reject results for one route object at equal inputs; and
independence of same-named route objects on two devices. These check the proposed
SMT representation only. At this early sketch stage, native-binding equivalence, the bounded route-map
signature, datatype lowering, and Java integration were still acceptance gates;
the completion record below gives their final validation status.

## Implementation sequence and acceptance gates

1. **Interface design first.** Complete the three interfaces and native dependency
   audit above. Validate same-object determinism, different-device independence,
   field types, absent fields, and result binding in small SMT examples.
2. **Establish the restart baseline.** Restore the primary worktree as described
   above and preserve cases. Build the baseline, run focused tests, and compare native
   exports with the earlier baseline and retained fixtures under aligned assumptions.
   Record any intentional native fixes separately from repair additions.
3. **Introduce object and connection metadata.** Add a device-scoped registry and
   typed expression views without changing default verification. Use a separate
   function-declaration registry rather than treating functions as scalar entries
   in `getAllVariables`. Check SMT export/import and semantic metadata round-trips.
4. **Implement prefix-list, then community-list.** Use direct native expressions,
   one object mode, and one predicate function per object. Prove closed-mode native
   recovery and open-mode legality. Test repeated calls and two devices with
   identical object names and bodies, requiring independent behavior.
5. **Implement route-map.** Keep preprocessing, policy evaluation, and output
   binding distinct. Cover accept, reject, unavailable input, failure guards,
   attribute updates, nested predicates, and supported import/export connections.
   Do not port the old `programmable_invoked` variable or duplicate input/output
   records. Prove closed-mode equivalence with native SSA definitions included.
6. **Integrate functional subspec extraction.** Validate the UF/result adapter and
   exact simplification, then exercise single, shared, and multi-prefix requirements.
   Keep compiler fixtures immutable and put new reports in separate run directories.
7. **Validate concrete repairs.** Substitute one candidate implementation across all
   relevant calls and contexts. Check all-domain feasibility, absence of bad
   completions, and legal configuration realization; then reparse the repaired
   configuration and verify the original network requirements. Add reference
   selection/detachment only after its own interface and tests are designed.

Each increment should provide changed Java/Python code, generated native/open SMT,
semantic metadata, the precise assumptions, and executable checks. For removed
auxiliaries compare existential projections, not formulas with mismatched free
variables. For pure representation changes check all mode combinations, including
currently disabled capabilities. Shared UF consistency is a deliberate strengthening
relative to the diagnostic case encodings and must be checked separately.

The retained nine cases cover single-use, shared-use, and multi-prefix objects.
Add multi-device isolation, distinct inputs to one object, inactive calls, nested
predicate updates, and mixed import/export boundary tests. Existing tests are a
source of regression scenarios, not a substitute for rerunning them on the restart.
Unknown/timeout is inconclusive, never a passing equivalence result.

Only after semantic gates pass, measure exported bytes, scalar declarations,
function declarations/applications, assertions, construction time, solving time,
and extraction time. Compare equivalent tasks under the same domain and sharing
semantics. Fewer declarations or one module definition alone does not establish
faster solving.

## Scope boundaries

The initial work covers the modeled eBGP behaviors and supplied environment/RIB
assumptions. It does not infer the correct RIB, extend AS-path length into complete
AS-path semantics, expand the community universe, or synthesize arbitrary vendor
configuration syntax. These are separately scoped extensions.

The tracked code was restarted from the native baseline. Validated milestones
are committed and pushed to `origin/specloom`, with explicit staging of maintained
source, tests and documentation. Generated SMT, reports, caches and intermediate
outputs remain local. The bounded implementation is now complete; broader policy
semantics and reference repair remain separately scoped work.

## Completion record 2026-12-04

All seven implementation gates passed for the supported interfaces. The device-local
registry, direct expression connections, native/open modes, semantic export,
function-aware projection, shared candidate validation and native configuration
re-verification are implemented. No duplicate repair input/output/call/invoked
variables were added. An object contributes its function and one enabled flag.

Evidence:

- 41 focused Java tests and 16 Python semantic tests passed. Java-generated SMT
  checks cover native equivalence, guards, parent/child modes, current SSA values,
  import/export preprocessing, determinism and cross-device independence.
- 12 generated-network scenarios passed, covering each of the three object kinds
  under single-use, shared-peer, multi-device and multi-prefix requirements.
- All nine preserved cases were recompiled from their actual configurations,
  `spec.json` and `route_attributes.json`. Every closed-mode/native XOR was UNSAT.
  Cases 01–03 and 07–09 have SAT contracts and valid shared candidates. Concrete
  configurations for these six cases were reparsed and verified with zero repair
  objects, including native best-route attributes and control/data forwarding.
- Cases 04–06 have UNSAT shared contracts: identical legitimate object inputs
  require conflicting results. Their individual requirements are feasible, and
  native diagnostics identify one broken and two protected uses. No peer identity
  was added to make this conflict disappear.
- Three additional multi-prefix fixture candidates were realized and independently
  checked through fresh native compilation. Candidate checks require feasibility
  and no bad completion over every supplied external context, not one SAT model.
- All 165 preserved case files still match the second pre-restart backup byte for
  byte. Neither the case directory nor generated output files were committed.

The reproducible verification tools and commands are documented in
[OBJECT_FUNCTION_INTERFACES.md](OBJECT_FUNCTION_INTERFACES.md). Final local artifacts
are under `smts/programmable_repair_verified_0002`: `object_interfaces`,
`contracts_final`, `realizations_final`, `preserved_cases`, and `measurements`.
Each extracted case includes `subspec/functional_subspec.smt2`, its explicit query,
source hashes, and a validation report. Generated artifacts are intentionally not
part of source control.

A representative equivalent native/closed comparison measured 18,652 versus
23,130 exported bytes, 42 versus 43 scalar variables, zero versus one function,
and 106 top-level conjuncts in each. Construction took approximately 0.0496 versus
0.0510 seconds; solver checks took 0.00197 versus 0.00161 seconds. These are single
samples, not evidence of a speedup. Extraction timings are recorded per contract.
The functional boundary and determinism are the result, not a performance claim.

Support remains bounded: full standalone eBGP encoding, explicit modes and supplied
RIB/environment assumptions, a fixed community dictionary, and the documented
route-map observation/result family. Empty configuration-derived community
dictionaries are now retained through the full-encoding OTHER abstraction;
unsupported native statements are rejected. Cisco `continue` lowers
to a native-unsupported CallStatement; the current-community update check uses a
supported policy-IR mutation and is labeled accordingly. Configuration realization
uses checked example templates, not arbitrary vendor policy synthesis. Every
export requires freshly parsed configuration ASTs because native initialization
stores context-owned SMT terms in them. Source locations unavailable in the converted
Graph are null metadata, not guessed names or line numbers.

## Historical progress 2026-12-04

The baseline restart is committed as `86fb72ec81`. The first interface increment
adds device-local function declarations and a native policy-result binding, with
no scalar aliases. See [the interface implementation and validation notes](OBJECT_FUNCTION_INTERFACES.md).
Twenty-one focused Java tests pass, including three parsed-configuration SMT
exports. Independent SMT checks validate the native bindings and zero added
scalar variables. Automatic open-mode integration and UF contract extraction are
still pending; these results do not claim that programmable repair is complete.

### Predicate compiler integration

The interface milestone is committed as `92633afa95`. Selected prefix-list and
community-list functions now participate in native `TransferSSA` evaluation, with
one mode per device-local object and no additional match/input/output aliases.
Closed-mode equivalence, open-mode choices, community empty-set legality, three-peer
sharing and cross-device isolation pass Java and independent generated-SMT checks.
There are 27 focused Java tests across the interface and encoding targets.
Route-map opening, functional contract extraction and concrete candidate checking
remain active work; generated examples stay local and out of commits.


### Route-map compiler integration

The predicate milestone is committed as `87efb7a1c7`. Route-map opening now uses the
same device-local registry at entry policies and named policy-expression calls.
The latter is necessary for Cisco's generated export wrappers; replacing a wrapper
would incorrectly replace protocol behavior along with configuration behavior.
Thirty-four focused Java tests and independent exported-SMT equivalence checks
cover this increment, including mixed import/export and all parent/child modes.
The existing cases and full backups remain untouched. UF contract extraction,
semantic export metadata, and concrete candidate/configuration checks remain to be
completed; the earlier introductory status paragraphs describe historical stages.

### Semantic export boundary

Route-map integration is committed as `950cb72eaf`. A public standalone export API
now writes the network formula and structured object/connection metadata, without
changing ordinary verification defaults. Its parsed-configuration test passes,
bringing focused Java coverage to 35 tests. The Graph's missing vendor source-line
information is represented explicitly, rather than guessed from generated names.

### Function-aware extraction milestone

The export boundary is committed as `8b439817bf`. The new adapter supports Boolean
predicates, scalar results and the route-map datatype, with same-object congruence,
dependency-aware finite lowering, exact projection and no-bad-completion checks.
External context coordinates and network best-route/forwarding views are now
explicit metadata. Source objects are distinguished from generated protocol
wrappers, which cannot be opened as repair targets.

Validation passes 41 focused Java tests, 16 Python semantic tests and 12 generated
network contract scenarios. Shared conflicts remain UNSAT and are diagnosed per
connection; different devices remain independent. Multi-prefix candidate checks
use one implementation for the complete supplied domain. A separate native
configuration realization gate follows; arbitrary vendor policy synthesis is not
claimed. See OBJECT_FUNCTION_INTERFACES.md for the support boundary and evidence.


### Follow-up: full community fields and readable route results

The user identified the omitted community coordinate in the original full-encoding
extension. This has been corrected at native route allocation, with consistent
encoder-local dictionaries across masks, bindings, exports and decoding. Route-map
functions always include communities and return `Result_route`, with `Reject_route`
and `Accept_route` constructors; names no longer encode presence or width.

The empty-dictionary case represents empty/nonempty sets with one OTHER `.*` bit,
not an invented literal or an unconstrained duplicate variable. It does not encode
untracked literal identities. Validation passed 44 focused Java checks, 16 Python
tests, 12 generated-network scenarios and all nine preserved cases, including six
native configuration repairs. Current artifacts are in
`smts/programmable_repair_communities_0001`; earlier counts and measurements above
refer to the preceding implementation. See OBJECT_FUNCTION_INTERFACES.md for the
schema and concrete 01 declaration. The original case inputs remain unchanged.


### Architecture correction: define native objects before connecting them

The user clarified that object modularization includes the known configuration
implementation, not only a shared replacement function. The preceding compiler kept
native per-call branches and therefore does not meet that stronger object boundary.
The earlier completed checks remain evidence for replacement semantics, not evidence
that native object implementation was compiled once independently of its calls.

The next compiler design must bind each function to its native parameterized body,
connect all uses through the same function, and open the implementation binding for
repair. A small experiment (`speclens/tools/probe_object_definitions.py`) checks
`declare-fun` plus guarded `forall` definitions, mode-independent connections,
shared determinism and a closed parent with an opened child. Explicit mode fixing
and native-definition substitution, or `macro-finder` for the tested definition,
allow the existing QF extractor to compute the child subspec. Raw quantified input
remains unsupported; one direct quantified SAT query timed out and is recorded as
inconclusive. Finite instances are not a universal definition, as demonstrated by an
uncalled-input counterexample. See OBJECT_FUNCTION_INTERFACES.md for results and
`smts/object_definition_probe_0004` for reproducible formulas and reports.

That experiment was a design prototype; the following milestone records Java
integration. General quantified functional subspecification extraction remains
unsupported.

### Native object definitions: integrated bounded milestone

Each reachable device-local source object now has one parameterized native body,
compiled through the existing TransferSSA semantics. Selected objects have the
binding `!Enabled => forall inputs. Function(inputs) = nativeBody(inputs)`;
unselected dependencies have an unconditional definition. Connections use the
same function in both modes. No prefix/in/out/call/invoked scalar aliases are added.
Protocol preparation, operational availability, and native output fields remain
owned by the connection. Generated export wrappers retain native evaluation.

Schema 2 exports record definitions and compiler-owned configuration constants.
Before functional extraction, the adapter validates total acyclic definitions,
fixes object modes, substitutes closed bodies, and checks a total interpretation
witness for each removed definition. Open functions remain symbolic. The existing
finite-application extraction then receives a quantifier-free formula. Arbitrary
quantifiers, recursive definitions, and captured connection state are rejected.
Ordinary verification remains native; the repair export API enables object modules,
while `exportNative` / driver `nativeBaseline: true` explicitly select the baseline.

Validation: 46 focused Java tests, 24 Python tests, independent generated-SMT
interface checks, 12 functional-subspec scenarios, and all nine preserved cases.
All nine closed-mode differences are UNSAT after definition elimination. Six cases
have validated candidates and independently reparsed native configuration repairs;
the three equal-input shared-object conflicts remain UNSAT with one faulty and two
protected connections diagnosed. Outputs are local under
`smts/native_object_modules_0003`; the focused 01 comparisons are under
`smts/native_object_import_review_0001`. Generated outputs are not committed.

This milestone supports the tested eBGP observation family, not arbitrary native
policies. Nested source route-map calls and caller-dependent context/default state
are rejected; the interface does not model every native policy operation. A selected
community-list's empty-set restriction belongs to the object even if an opened
parent no longer consumes it. The finite community abstraction is unchanged.

Lessons and next review boundary:

- Native equivalence alone did not establish independent native object definitions;
  validate the architectural boundary as well as observable network behavior.
- Check Java behavior and emitted SMT separately. Solver timeout is inconclusive;
  adapter rejection is a support boundary, not a semantic counterexample.
- Compare closed networks after explicit definitional elimination. A raw XOR with
  extra universally constrained functions is not the intended scalar projection.
- Keep connections symbolic and minimal. The current prefix normalization is an
  expression over native destination/length, not a fixed-prefix constant; it prevents
  open functions from distinguishing hosts of one route prefix. Its necessity and
  placement still need joint review. Do not remove that property merely to shorten
  printed SMT, or treat ugly solver rewriting as evidence of concrete enumeration.
- Smaller printed formulas do not establish faster solving; no speedup is claimed.

### Symbolic connection review and first-encoding preservation

Decision: retain the current shared functions for route-map, prefix-list, and
community-list. Object identity and deterministic behavior at equal inputs are
necessary for the shared-session cases; independent scalar outputs alone do not
provide that guarantee. Removing functions would require an alternative consistency
and reconstruction mechanism. The existing extraction adapter already performs
finite-application lowering when needed, while the source encoding keeps identity
explicit. This decision does not claim that quantified modularization is faster.

For 01 IMPORT, the connection contains one constructor equality binding the function
result to existing accepted/rejected output, the native prefix-length/admin-distance
bindings under acceptance, and the enabled prepend-only bound. The original
availability/failure guard remains outside. No duplicate input/output variables are
introduced. Prefix-list calls return Bool directly; community-list calls use the
current SSA community expression. All three kinds use device-local identity.

The canonical network expression is retained: native matching observes packet
destination plus route length, whereas a shared repair object must not distinguish
hosts within the same route prefix. A rule's configuration mask is not the route's
symbolic prefix mask and cannot simply replace it. The existing symbolic proof covers
legal rule/route-length pairs, /0 and /32. No concrete prefix enumeration is added.

Removed the new whole-connection `simplify()` and native-body `simplify()` calls.
Connections omit construction-time Boolean placeholders directly and borrow their
input expressions unchanged. The three existing TransferSSA simplifications (guard,
arithmetic SSA, Boolean SSA) are retained, as requested. Solver/extractor processing
remains separate. Consequently an `ite false` in the first object definition may
remain visible; first-encoding size is not compared against a simplified output as
if it measured solver cost.

The new symbolic connection test fixes no route prefix, attribute, mode, or failure
value in its equivalence query. It checks a selector-based reference relation against
the constructor-based connection with overflow modeling both disabled and enabled,
and verifies that function arguments retain their original ASTs. A registry test
also verifies that the compiler-supplied body is preserved without simplification.

Review artifacts are local under `smts/symbolic_connection_review_0002`:
`preserved_cases` contains the first Java-generated native/programmable SMT and
functional subspecifications for 01–09; `01_import_review` contains the exact old/new
network copies, `before_after.diff`, `native_current.diff`, the isolated object and
connection, and semantic comparison checks. `_0001` is the intermediate run before
removing the object-body simplification. Only source/tests/docs are committed.

Final checks pass: 47 focused Java tests (including the updated body-preservation
test), independent Python rechecks of generated SMT, 12 functional-subspec scenarios,
and all nine preserved cases with six native configuration repairs. Each of 01–09
also has old/current comparisons in both closed and open modes, plus current/native
closed comparison: all differences are UNSAT and native scalar inventories match.
These comparisons and isolated object/connection fragments for all three kinds are
under `comparisons/<case>`. The original 165 case files remain unchanged.

In the focused 01 comparison the connection has one printed function occurrence
and 46 unique AST nodes (previously 50); scalar count remains 45. The complete
first-encoding file is slightly larger because the native object body is no longer
simplified. This is intentional evidence of the requested generation boundary,
not a regression/speedup conclusion from text size.

### Independent review follow-up

Read the generated definitions/connections and independently reconstructed object
requirements from the supplied input rows. All nine expected contracts match the
generated functional subspecifications (XOR UNSAT); 04–06 correctly expose equal-input
conflicting requirements, rather than a per-session repair opportunity.

Found and corrected a review-artifact defect: the manually isolated object excerpts
omitted separate configuration-constant bindings. Full Java networks include them
and were unaffected. In 02/03 the old excerpt admits a closed native-deny violation;
the corrected excerpt makes that query UNSAT. Added `export_object_review.py` and a
regression test (25 Python tests pass) to preserve configuration bindings and first
encoding ASTs. No Java semantic changes were needed for this correction.

Corrected excerpts, independent reference contracts, and checks are under
`smts/symbolic_connection_review_0002/independent_review/<case>`. Retain the previous
fragments as reproductions, but use the corrected excerpts for module review and
the full `network.smt2` for verification. Keep this distinction explicit: a module's
configuration parameters are not free repair choices merely because their bindings
live outside its function-definition assertion.

### Native-coordinate modules after the manual 01 experiment

The manually edited 01 SMT demonstrated direct native destination input, closed
native equivalence, subspec extraction and candidate validity. The two-host test
also demonstrated that open behavior is broader than the earlier normalized-prefix
model. Following the user's decision, the Java interfaces now pass the existing
destination and current prefix length directly for route-map and prefix-list.
Community-list continues to receive the current SSA community expression. Formal
parameters and manifest argument labels use `destinationIp`; connection-only prefix
mask construction is removed. Native policy match masks remain in the object body.

Protocol preparation still belongs to the transfer: for example, import local
preference 100 is the native prepared expression, not a new interface default.
Prefix length, administrative distance, availability and failures retain their
native constraints. No new scalar aliases or `simplify()` calls are introduced.

The current direct-input signature is an abstraction of native evaluation context,
not a claim that every total UF interpretation can be written as a prefix-list or
route-map. One candidate must satisfy the whole supplied symbolic environment;
native configuration realization and independent verification remain required.
The existing concrete realizations are bounded templates, not a general UF-to-policy
synthesizer. Equal full inputs on one device still require equal results; device
identity is part of object identity, not an input that lets sessions disagree.

Validation passed: 47 focused Java tests, 25 Python tests, independent generated-SMT
checks, 12 functional-subspec scenarios, and all nine preserved cases. All nine
closed/native differences are UNSAT; six concrete configuration repairs pass native
verification and the three shared equal-input conflicts remain UNSAT. Java-generated
01 matches the manually edited direct-input 01 in both modes (XOR UNSAT). Audits
confirm unchanged scalar inventories and direct destination expressions at exported
connections; original case files remain unchanged (165 files).

Current review root: `smts/native_transfer_modules_0001`. `preserved_cases/<case>`
contains raw Java-native/programmable networks and computed subspecifications;
`review/<case>` contains corrected object excerpts with configuration bindings and
native/current plus previous/current diffs. The previous/current open semantics are
intentionally different; do not label that textual diff an equivalence result.

### High-level module/symbolic review and FPGA analogy

The design separates three concerns: a native object definition describes behavior;
a connection supplies existing symbolic expressions and binds native outputs; an
object-owned repair mode releases the native definition while preserving one shared
interpretation. All allowed signal valuations remain symbolic until assumptions or
requirements constrain them. Width checking, identity/provenance, activation, and
protocol preparation are explicit boundary obligations.

This separation has a useful RTL analogy. Yosys represents module ports as wires
with direction/width properties, and cell ports connect to wires or constants.
Our function arguments correspond to those existing signals; an SMT alias is not
needed merely to draw a port. This is an architectural analogy, not a hardware
implementation of the encoding. See the primary
[Yosys RTLIL description](https://yosyshq.readthedocs.io/projects/yosys/en/latest/yosys_internals/formats/rtlil_rep.html).

Definition, instance, and physical resource are distinct. Multiple RTL instances
can use the same module definition with different connections. A shared SMT function
means the same deterministic interpretation at every application; it does not imply
one physical unit, resource arbitration, latency, or a single solver expansion.
Our bounded objects are pure functions; clocks, registers and history would require
an explicit state/transition interface rather than adding them implicitly.

Keep the first object/connection representation reviewable and treat solving
preprocessing as a separate derived view. Vivado distinguishes elaborated RTL from
technology mapping, and Yosys can later flatten cells into their implementations.
This supports our separation of source modules from closed-definition substitution,
but does not prove that SMT quantifiers are efficient. Sources:
[AMD UG892 RTL elaboration](https://docs.amd.com/r/2023.2-English/ug892-vivado-design-flows-overview/Opening-an-Elaborated-RTL-Design)
and [Yosys hierarchy passes](https://yosyshq.readthedocs.io/projects/yosys/en/docs-preview-ci/cmd/index_passes_hierarchy.html).

Finally, `Enabled_object` is a repair-model choice, not an RTL clock-enable or route
availability signal. Releasing its definition is not equivalent to giving each
connection independent arbitrary outputs: functional consistency must survive.
The relevant analogy is a common chosen implementation used at all references.
Like hardware equivalence checking, our validation compares native and reconstructed
behavior over symbolic inputs; here it uses the Java-generated SMT and total native
definition witnesses. [Yosys EQY](https://yosyshq.readthedocs.io/projects/eqy/en/latest/)
documents the separate hardware equivalence-checking role. No FPGA synthesis run or
hardware performance result is claimed for this work.
