# Shared programmable eBGP blocks and functional contracts

The compiler retains the existing eBGP route model and opens selected configuration
boundaries. This does not add unsupported protocol features or infer a correct RIB.
`--full-encoding` retains modeled attributes; `--full-repair` additionally constructs
programmable boundaries. Normal verification closes the registered mode flags.

## Objects, references and calls

A named prefix-list or community-list is one shared predicate object. A source
configuration reference owns a bounded selector: its current object, explicitly
provided existing alternatives, and optionally a fresh object. A call owns the
current input/output expressions. Candidate discovery is not automatic.

Internal registration APIs on `EncoderSlice`, used before encoding:

- `addPrefixListReference` and `addCommunityListReference` use the initialized
  source configuration location to share a selector across expanded evaluations.
- `addRoutingPolicyReference` registers one explicit eBGP neighbor import/export
  reference with native alternatives and a router-scoped shared NEW policy.

The compiler uses scalar variables and existing route records. It adds same-object
finite-call congruence and keeps candidate native SSA definitions, output relations
and interface metadata aligned with the reference selector. Disabled references
select their original object. No global arbitrary-candidate enumeration is added.

The fresh route-policy observation family is canonical destination prefix and
length, modeled AS-path length, MED, local preference and current communities.
Peer identity, host bits outside the prefix and receiver-local administrative
distance are not policy inputs. Prepend-only remains an explicit capability of the
current open transfer. Same-direction import/export sharing is supported; sharing
one NEW across both directions is rejected until their postprocessing boundaries
are reconciled. A null/default current policy is also a valid candidate zero: its
native transfer is reused, including protocol processing. Vendor-generated named
wrappers remain named policies. Selecting default as a replacement for an originally
named policy is not yet supported; supplied existing alternatives must be named.

Community experiments use only communities present in the configuration and the
unchanged native dictionary. The observation is the whole current set, including
the empty set, after preceding transformations. A different destination does not
permit a different answer for the same observed set. A behavioral predicate is
still an abstraction; concrete ordered-list realization requires separate checking.

## One local encoding, multiple prefixes

Normal stage-1 input accepts disjoint IPv4 entries in `0_all_dst_ips.txt`. It builds
one interface per router:

```text
D(q) = union of destination regions
A(q) = AND_i (region_i(q) => peer RIB and boundary decisions_i)
G(q) = AND_i (region_i(q) => local RIB and forwarding_i)
```

Stage 1 writes D & A & G and D & A & !G using the existing per-router filenames.
Single-prefix output retains its previous format. The new multi-region path
rejects overlapping targets and regions containing more-specific RIB entries;
automatic longest-prefix-match partitioning is not implemented. No native route
state is copied once per prefix. The source SMT must cover the requested domain;
adding targets cannot widen an old fixed-header SMT query.

Single-prefix normalization is skipped when there is more than one target. The
optional model-derived route-map summary from one satisfaction witness rejects
multi-prefix inputs; it is not the shared functional-contract extractor below.

## Functional-contract API and command

`utils/util_symbolic_contract.py` exposes `SymbolicProblem`, `SharedCall`, `derive`
and `check_candidate`. Given base B (native encoding plus scope assumptions and
within-context congruence), guarantee G and retained coordinates I, extraction is:

```text
C(I) = (exists hidden. B) AND NOT (exists hidden. B AND NOT G)
```

The faster positive projection P = exists hidden.(B & G) is used only after proving
P & B & !G UNSAT. Otherwise the extractor computes the robust relation above.
Unknown, timeout or residual quantifiers are inconclusive, never successful proofs.
SAT of C means a pointwise relation is nonempty, not that one configuration repairs
every prefix or that the relation has a legal configuration implementation.

The thin file-based entry point uses normal RIB loading and a trusted explicit
module manifest, rather than guessing ownership from SMT names:

```sh
python3 speclens/tools/functional_contract.py WORK_DIR MODULE.json \
  --output OUTPUT_DIR --timeout-ms 30000
```

Manifest fields:

- `router`: router whose typed RIB interface is used.
- `network`: optional path relative to WORK_DIR, defaulting to its stage-2 local
  encoding. Supply the native body, not a satisfaction/functional seed with G
  already asserted. Arbitrary SMT cannot be automatically audited for a hidden G.
- `keep`: scalar names retained in the contract; include call input dependencies,
  outputs and shared choices. `choices` identifies shared configuration selectors.
- `calls`: each has `object`, `inputs`, `outputs`, optional `active`, and optional
  `accept_index`. Each input gives an SMT `expression` and `sort` (`Bool`, `Int`,
  or `(_ BitVec N)`). Predicate calls have a match output and no accept index;
  route calls identify their acceptance output and the accepted-route fields.
- `aliases`: optional named input coordinates with `sort` and defining
  `expression`. Definitions are retained. Cycles and dependencies on repair
  outputs/choices are rejected.
- `open_flags`: trusted mode variable names. The driver removes exactly their
  direct disabled assertions in a separate query and asserts them true. It leaves
  other flags and Config equalities intact and records how many assertions were
  removed. Name conventions are checked; Java registry discovery is not inferred.
- `environment`: optional trusted SMT Boolean scope assumption, default true.
  Together with D and A it defines coverage. Candidate generation must not change
  this scope, the RIB, object identities or the allowed observations.
- `candidate`: optional mapping from every shared choice and call output to an
  SMT expression. Choices must be literals; outputs are proposed programs over
  observations. No Config-to-text serializer is provided by this command.

The driver saves the original encoding, the positive modified seed, base, coverage,
guarantee, positive projection/safety query, raw/compact contract and verification
metadata. In fallback cases the robust contract is **not** merely the existential
projection of the positive seed. Native, manifest and RIB input hashes are recorded.

## Candidate acceptance and simplification

The checker first proves candidate functional consistency using two independent
contexts with equal allowed observations. It does not use native congruence or G
to filter away non-functional candidate states. Observation/activation expressions
cannot depend on repair outputs. Native input aliases whose equality is only
established by B may be conservatively rejected; write candidates in their actual
declared observation coordinates.

Only active results are bound; rejected route fields are not program outputs and
remain governed by native defaults. Then every declared external context must have
a native completion, and no such completion may violate G. These checks reject
partial repairs, infeasible-context tricks and favorable-stable-state witnesses.
They establish correctness in the supplied model/domain, not concrete syntax
realizability or independent whole-network verification.

Compaction uses value propagation, contextual simplification and elimination of
hidden coordinates. Hidden masked destination aliases may be replaced only after
an invariance proof. Final interface constants are suggested by a model but each
is proved with an UNSAT inequality query and its defining equality is retained.
Common guards/Boolean factors and discrete bit-vector address sets are compacted
algebraically; low-bit masks prevent broadening network addresses into host ranges.
Each accepted compact relation is checked by XOR UNSAT. No old configuration
defaults are restored for unconstrained fields.

An optional `--compact-prefix RETAINED_COORDINATE` regroups an already extracted
contract by canonical network addresses from the supplied RIB target regions. It
does not repeat native encoding or projection per prefix. Pure constant substitution
produces cofactors; identical ASTs share a guard. The result preserves every other
interface coordinate, including choices and route attributes, as free variables.

This optional pass uses an exhaustive disjoint-partition equivalence certificate:
both old and new relations must be false outside the listed addresses, and their
cofactor XOR must be UNSAT at **every** address. Only identical proof queries are
reused; checking one representative of a group alone is insufficient. Thus a host
address variable or incomplete address set is rejected if it omits possible states.
Timeout remains inconclusive. `functional_subspec_before_partition.smt2` retains
the preceding relation; verification metadata records the finite domain and proof
counts. The original raw projection remains unchanged.

## Checks

```sh
bazel test //projects/allinone:full_encoding_tests --test_output=errors \
  --test_env=SMT_DIRECTORY_PREFIX=/tmp/specloom-repair-tests --test_timeout=300
python3 -B -m unittest discover -s speclens/tests -v
```

Tests include closed/native equivalence, reference changes and shared conflicts,
native candidate realizations, mixed repair/protected prefixes, exact region
guards, raw/compact equivalence, wrong-state witnesses, cross-context observation
conflicts, inactive/rejected-field counterexamples and invalid manifests.
Generated SMT, scale runs and local research notes are not required repository
inputs and are not included in code commits.
