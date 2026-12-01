# SpecLens regression tests

Run commands from the repository root. Keep generated snapshots, SMT exports, solver queries,
logs and reports outside the source fixture directories. Examples below use fresh `/tmp` paths;
`tests/speclens/results/` is also ignored for optional local runs. Runners require a new output
directory so previous exports cannot contaminate a result.

## Layout

- `test_isis_encoding.py`: external/native IS-IS concrete attributes, parallel/LAN next hops,
  destination-dependent connected forwarding, and shared-SPF dependency boundaries.
- `test_ibgp_overlay.py`: iBGP overlay contracts and actual Java exports, including IS-IS/OSPF underlays.
- `pipeline_test_utils.py`: shared loader for the numbered pipeline modules; no test cases.
- `test_consistency_status.py`, `test_router_slice_closure.py`: generic checker and slicing regressions.
- `run_isis_study.py`: configuration → simulation → symbolic property → per-router consistency →
  field/line subspec mutation audits and exact-predicate equivalence proofs.
- `run_ibgp_study.py`, `test_ibgp_study_audit.py`: existing iBGP study and audit contracts. The IS-IS
  runner reuses its generic consistency/subspec utilities.
- `audit_isis_snapshot.py`, `test_isis_snapshot_audit.py`: independent concrete SPF audit and oracle tests.

Configuration inputs live under `fixtures/`, separate from `user-study`:

- [`isis`](fixtures/isis/README.md): 15 native SPF, cost, failure, and mutation cases.
- [`isis-local-l1`](fixtures/isis-local-l1/README.md): 9 isolated Juniper compatibility-mode L1 cases.
- [`isis-secondary`](fixtures/isis-secondary/README.md): 6 passive multi-address loopback cases.
- [`isis-hierarchy`](fixtures/isis-hierarchy/README.md): 6 hierarchy and attached-default cases.
- [`isis-boundary`](fixtures/isis-boundary/README.md): 9 MAIN-selection and external L1→L2 cases.
- [`isis-circuits`](fixtures/isis-circuits/README.md): 10 redistribution, broadcast and parallel-circuit cases.
- [`internet2-isis`](fixtures/internet2-isis/README.md): audit queries and reproduction instructions;
  actual benchmark configs remain in `benchmarks/Internet2/configs`.
- [`ibgp`](fixtures/ibgp/README.md): 24 configurations, 120 strict router checks, and a documented
  residual-state limitation in the raw field/line subspec audit.
- [`internet2-ibgp`](fixtures/internet2-ibgp/README.md): reproducible restoration of the original
  IPv4 core groups into a separate snapshot.

## Java and Python regressions

Java tests remain beside their owning modules: `IsisTest` tests simulation, `IsisEncodingTest`
checks symbolic metrics/forwarding/failures against independent expectations and simulation,
and `IbgpEncodingTest` checks overlay/underlay integration.

```bash
bazel test //projects/batfish/src/test/java/org/batfish/dataplane/ibdp:tests \
  //projects/minesweeper:minesweeper_tests \
  '--test_filter=org.batfish.dataplane.ibdp.IsisTest|org.batfish.minesweeper.smt.*|org.batfish.minesweeper.GraphTest' \
  --strategy=TestRunner=local \
  --test_env=SPECLENS_TEST_EXPORT_DIR=/tmp/fresh-speclens-exports \
  --test_output=errors
SPECLENS_TEST_EXPORT_DIR=/tmp/fresh-speclens-exports \
  python3 -m unittest discover -s tests/speclens -p 'test_*.py'
```

Without `SPECLENS_TEST_EXPORT_DIR`, the Python suite runs standalone contracts and explicitly skips
actual Java-export integration tests. A negative audit test intentionally prints a failed
consistency observation; the unittest exit status determines whether that expected rejection passed.

## Complete configuration studies

```bash
python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-study
python3 tests/speclens/run_ibgp_study.py --output /tmp/fresh-ibgp-study
```

The generic Java study harness retains the historical name `IbgpUserStudyTest`; both runners invoke
it. IS-IS currently covers 55 scenarios, 165 strict router checks (satisfaction SAT and violation
UNSAT), and five exact subspec predicates. A global reachability pass alone is insufficient:
subspecs preserve concrete route attributes and can correctly reject a reachability-preserving edit.

Internet2 is a separate diagnostic, not a required passing consistency fixture. Its current
symbolic encoding completes; strict consistency is audited separately. The baseline retains iBGP
disabled; `fixtures/internet2-ibgp/prepare.py` creates an independent restored IPv4-core snapshot. Consult its fixture
README for the audit commands and remaining blockers. Full protocol scope, limitations, RFC
references and simulation `BUGFIX` index are in the
[encoder contract](../../projects/minesweeper/docs/isis-symbolic-encoding.md).
