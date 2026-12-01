# Internet2 IPv4 core iBGP diagnostic

Create a separate snapshot from the maintained IS-IS-enabled, iBGP-disabled baseline:

```bash
python3 tests/speclens/fixtures/internet2-ibgp/prepare.py \
  benchmarks/Internet2 /tmp/fresh-internet2-ibgp
bazel test //projects/allinone:smt_property_tests \
  --test_filter=org.batfish.allinone.smt.RoutingSnapshotAuditTest \
  --strategy=TestRunner=local --test_timeout=600 \
  --test_env=SPECLENS_AUDIT_SNAPSHOT=/tmp/fresh-internet2-ibgp \
  --test_env=SPECLENS_AUDIT_PROPERTIES="$PWD/tests/speclens/fixtures/internet2-isis/properties.json" \
  --test_env=SPECLENS_AUDIT_OUTPUT=/tmp/fresh-internet2-ibgp-audit
python3 tests/speclens/audit_isis_snapshot.py /tmp/fresh-internet2-ibgp-audit
```

The preparation script removes exactly one existing comment layer from ten `group INTERNET2`
blocks. It preserves original peers, local addresses, import/export policies and nested statements.
IPv6 and other disabled groups remain unchanged. No simulation or symbolic semantic flag is used.
The source directory is never edited. Output must be a fresh directory and is not a source fixture.

Measured simulation: 67 parsed devices, 124 directed L2 adjacencies, 721 matching native-L2 RIB
rows, 9 external-L2 rows, 110 directed eBGP and 12 directed iBGP sessions. The iBGP sessions form
the four-node HOUS/LOSA/SALT/SEAT mesh; only these four original loopbacks are currently advertised
by IS-IS. Restoring configured neighbors does not justify inventing reachability for the other
six core loopbacks. SALT installs ten iBGP prefixes with SEAT as NEXT_HOP. Native core-address
probes remain successful; the original chic→wiscr probes remain NULL_ROUTED.

These are simulation observations. Full iBGP symbolic and strict consistency results are separate
checks; neither a parsed group nor a generated encoding counts as a consistency pass.

The restored SALT→wiscr replay currently hits a 1,200-second test limit while serializing SMT
(about 1.6 GB of partial output). It allocates 449 NEXT_HOP and 180 TCP session-probe slices.
Stack samples remain in Z3 AST rendering; the run does not reach the global solver or router
consistency checks. Concrete attribute extraction succeeds for all 67 routers. This is a measured
export-performance blocker, not a demonstrated simulation/encoding inconsistency. Partial SMT
from a timed-out run must not be used as a completed encoding.

`symbolic-cases.json` records a native core-address probe and an external-prefix probe selected
by iBGP on SALT. The negative expectation preserves the original external discard routes; it is
not an assertion that routing failed to converge. To run the generic symbolic harness, add the
absolute prepared snapshot path to each case in a temporary manifest:

```bash
python3 - <<'PY'
import json
from pathlib import Path
output = Path('/tmp/fresh-internet2-ibgp-symbolic')
output.mkdir()
cases = json.loads(Path('tests/speclens/fixtures/internet2-ibgp/symbolic-cases.json').read_text())
for case in cases:
    case['snapshot'] = '/tmp/fresh-internet2-ibgp'
(output / 'manifest.json').write_text(json.dumps(cases, indent=2))
PY
bazel test //projects/allinone:smt_property_tests \
  --test_filter=org.batfish.allinone.smt.IbgpUserStudyTest \
  --strategy=TestRunner=local --test_timeout=2400 \
  --test_env=SPECLENS_IBGP_MANIFEST=/tmp/fresh-internet2-ibgp-symbolic/manifest.json \
  --test_env=SMT_DIRECTORY_PREFIX=/tmp/fresh-internet2-ibgp-symbolic
```

Only completed entries in `observations.json` are ready for slicing. For each entry's `output`
directory, run these stages in order:

```bash
python3 speclens/1_router_level_subspec.py <output>
python3 speclens/2_router_local_encoding.py <output>
python3 speclens/3_consistency_checker.py <output>
```

Retain both satisfaction and violation statuses; a timeout is not a passing check. The full
`speclens/tools/run.py` workflow also computes subspecs; its `-c` flag enables community subspecs
and does not select a consistency-only run.
