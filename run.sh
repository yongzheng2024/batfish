#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"

usage() {
  cat <<'EOF'
Usage:
  ./run.sh --speclens [options] <case_dir>
  ./run.sh --specloom [options] <case_dir>
  ./run.sh --pipeline [options] <case_dir>

Modes (pick one):
  --speclens              Generate SpecLens SMT encoding (restored org.batfish.minesweeper)
  --specloom              Generate SpecLoom latest SMT encoding (org.batfish.specloom)
  --pipeline              Run full 4-stage StarLoom -> SpecLoom -> Multi-Prefix Functional Subspec
                          pipeline with step-by-step intermediate artifacts (1_.. / 2_.. / 3_.. / 4_..)

Common options:
  --configs <dir>         Config directory (default: <case_dir>/configs or <case_dir>/final_configs/configs)
  --specs <csv>           Cornetto specifications CSV (default: <case_dir>/specifications/specifications_10pct.csv,
                          falling back to specifications_100pct.csv)
  --topology <file>       Topology file (default: <case_dir>/topology.csv or batfish/layer1_topology.json)
  --output <dir>          Output directory (default: smts/<mode>_<case>_<timestamp>)
  --property <idx|all>    1-based predicate index from specs CSV, or "all" (default: all)
  --rebuild               Force rebuild of the Bazel encoder binary before running
  -h, --help              Show this help message

SpecLens-only options:
  --broken-only           Encode only broken predicates when --property all

SpecLoom-only options:
  --device <hostname>     Isolate encoding to a single router (<hostname>.cfg)
  --targets <list>        Comma-separated repair targets: dev:kind:name[,dev:kind:name...]
                          (omit to open all reached objects)
  --native-baseline       Export native baseline without programmable object modules

Examples:
  ./run.sh --speclens --property 6 examples/example1
  ./run.sh --specloom --property 6 examples/example1
  ./run.sh --specloom examples/example1
  ./run.sh --specloom --device r3 --targets r3:prefix_list:private_ips,r3:route_map:R3_IN_FROM_R2 examples/example1
EOF
}

MODE=""
CASE_DIR=""
CONFIGS_DIR=""
SPECS_CSV=""
TOPOLOGY_FILE=""
OUTPUT_DIR=""
REBUILD=false
PROPERTY_FILTER="all"
BROKEN_ONLY=false
SINGLE_DEVICE=""
TARGETS=""
NATIVE_BASELINE=false

while [[ $# -gt 0 ]]; do
  case "$1" in
    --speclens)
      MODE="speclens"
      shift
      ;;
    --specloom)
      MODE="specloom"
      shift
      ;;
    --pipeline)
      MODE="pipeline"
      shift
      ;;
    --configs)
      CONFIGS_DIR="$2"
      shift 2
      ;;
    --specs)
      SPECS_CSV="$2"
      shift 2
      ;;
    --topology)
      TOPOLOGY_FILE="$2"
      shift 2
      ;;
    --output)
      OUTPUT_DIR="$2"
      shift 2
      ;;
    --rebuild)
      REBUILD=true
      shift
      ;;
    --property)
      PROPERTY_FILTER="$2"
      shift 2
      ;;
    --broken-only)
      BROKEN_ONLY=true
      shift
      ;;
    --device)
      SINGLE_DEVICE="$2"
      shift 2
      ;;
    --targets)
      TARGETS="$2"
      shift 2
      ;;
    --native-baseline)
      NATIVE_BASELINE=true
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    -*)
      echo "[!] Unknown option: $1" >&2
      usage >&2
      exit 1
      ;;
    *)
      if [[ -n "${CASE_DIR}" ]]; then
        echo "[!] Unexpected extra positional argument: $1" >&2
        usage >&2
        exit 1
      fi
      CASE_DIR="$1"
      shift
      ;;
  esac
done

if [[ -z "${MODE}" ]]; then
  echo "[!] Must specify either --speclens or --specloom." >&2
  usage >&2
  exit 1
fi

if [[ -n "${CASE_DIR}" ]]; then
  CASE_DIR="$(cd "${CASE_DIR}" && pwd -P)"
fi

# Resolve configs directory
if [[ -z "${CONFIGS_DIR}" ]]; then
  if [[ -z "${CASE_DIR}" ]]; then
    echo "[!] Provide <case_dir> or --configs <dir>." >&2
    exit 1
  fi
  if [[ -d "${CASE_DIR}/configs" ]]; then
    CONFIGS_DIR="${CASE_DIR}/configs"
  elif [[ -d "${CASE_DIR}/final_configs/configs" ]]; then
    CONFIGS_DIR="${CASE_DIR}/final_configs/configs"
  else
    echo "[!] Could not find configs/ or final_configs/configs/ under ${CASE_DIR}" >&2
    exit 1
  fi
fi

# Resolve specifications CSV
if [[ -z "${SPECS_CSV}" && -n "${CASE_DIR}" ]]; then
  if [[ "${MODE}" == "pipeline" ]]; then
    SPEC_CANDIDATES=(
      "${CASE_DIR}/specifications/specifications_100pct.csv"
      "${CASE_DIR}/specifications/specifications_10pct.csv"
      "${CASE_DIR}/specifications/specification_10pct.csv"
    )
  else
    SPEC_CANDIDATES=(
      "${CASE_DIR}/specifications/specifications_10pct.csv"
      "${CASE_DIR}/specifications/specification_10pct.csv"
      "${CASE_DIR}/specifications/specifications_100pct.csv"
    )
  fi
  for cand in "${SPEC_CANDIDATES[@]}"; do
    if [[ -f "${cand}" ]]; then
      SPECS_CSV="${cand}"
      break
    fi
  done
fi
if [[ -z "${SPECS_CSV}" || ! -f "${SPECS_CSV}" ]]; then
  echo "[!] Could not find specifications CSV (use --specs <csv>)." >&2
  exit 1
fi

# Resolve optional topology file
if [[ -z "${TOPOLOGY_FILE}" && -n "${CASE_DIR}" ]]; then
  for cand in \
    "${CASE_DIR}/topology.csv" \
    "${CASE_DIR}/batfish/layer1_topology.json" \
    "${CASE_DIR}/final_configs/batfish/layer1_topology.json"; do
    if [[ -f "${cand}" ]]; then
      TOPOLOGY_FILE="${cand}"
      break
    fi
  done
fi

# Resolve output directory
if [[ -z "${OUTPUT_DIR}" ]]; then
  CASE_NAME="$(basename "${CASE_DIR:-custom}")"
  STAMP="$(date +%Y%m%d_%H%M%S)"
  OUTPUT_DIR="${ROOT_DIR}/smts/run_${MODE}_${CASE_NAME}_${STAMP}"
fi
mkdir -p "${OUTPUT_DIR}"

if [[ "${MODE}" == "speclens" ]]; then
  TARGET="//projects/specloom:speclens_smt_encoder"
  BIN="${ROOT_DIR}/bazel-bin/projects/specloom/speclens_smt_encoder"
elif [[ "${MODE}" == "pipeline" ]]; then
  TARGET="//projects/specloom:starloom_handoff_exporter"
  BIN="${ROOT_DIR}/bazel-bin/projects/specloom/starloom_handoff_exporter"
else
  TARGET="//projects/specloom:specloom_smt_encoder"
  BIN="${ROOT_DIR}/bazel-bin/projects/specloom/specloom_smt_encoder"
fi

if [[ "${REBUILD}" == true || ! -x "${BIN}" ]]; then
  echo "[*] Building ${TARGET} ..."
  (cd "${ROOT_DIR}" && bazel build "${TARGET}")
fi

echo "[*] Mode:     ${MODE}"
echo "[*] Configs:  ${CONFIGS_DIR}"
echo "[*] Specs:    ${SPECS_CSV}"
echo "[*] Topology: ${TOPOLOGY_FILE:-<auto-inferred by Batfish>}"
echo "[*] Output:   ${OUTPUT_DIR}"

if [[ "${MODE}" == "speclens" ]]; then
  CMD=(
    "${BIN}"
    --configs "${CONFIGS_DIR}"
    --specs "${SPECS_CSV}"
    --output "${OUTPUT_DIR}"
    --property "${PROPERTY_FILTER}"
  )
  if [[ -n "${TOPOLOGY_FILE}" ]]; then
    CMD+=(--topology "${TOPOLOGY_FILE}")
  fi
  if [[ "${BROKEN_ONLY}" == true ]]; then
    CMD+=(--broken-only)
  fi
  SMT_DIRECTORY_PREFIX="${OUTPUT_DIR}" "${CMD[@]}"
elif [[ "${MODE}" == "pipeline" ]]; then
  CMD=(
    python3 "${ROOT_DIR}/speclens/tools/run_specloom_pipeline.py"
    --configs "${CONFIGS_DIR}"
    --specs "${SPECS_CSV}"
    --output "${OUTPUT_DIR}"
    --exporter-bin "${BIN}"
  )
  if [[ -n "${CASE_DIR}" ]]; then
    CMD+=(--scenario "$(basename "${CASE_DIR}")")
  fi
  if [[ -n "${TARGETS}" ]]; then
    CMD+=(--open-objects "${TARGETS}")
  fi
  "${CMD[@]}"
else
  CMD=(
    "${BIN}"
    --configs "${CONFIGS_DIR}"
    --specs "${SPECS_CSV}"
    --output "${OUTPUT_DIR}"
    --property "${PROPERTY_FILTER}"
  )
  if [[ -n "${TOPOLOGY_FILE}" ]]; then
    CMD+=(--topology "${TOPOLOGY_FILE}")
  fi
  if [[ -n "${SINGLE_DEVICE}" ]]; then
    CMD+=(--device "${SINGLE_DEVICE}")
  fi
  if [[ -n "${TARGETS}" ]]; then
    CMD+=(--targets "${TARGETS}")
  fi
  if [[ "${NATIVE_BASELINE}" == true ]]; then
    CMD+=(--native-baseline)
  fi
  if [[ "${PROPERTY_FILTER}" != "all" && -z "${SINGLE_DEVICE}" && -z "${TARGETS}" && "${NATIVE_BASELINE}" != true ]]; then
    SMT_DIRECTORY_PREFIX="${OUTPUT_DIR}" "${CMD[@]}"
  else
    SCRATCH_DIR="${OUTPUT_DIR}/_smt_scratch"
    mkdir -p "${SCRATCH_DIR}"
    SMT_DIRECTORY_PREFIX="${SCRATCH_DIR}" "${CMD[@]}"
  fi
fi

echo "[✓] Done. Artifacts written to: ${OUTPUT_DIR}"
