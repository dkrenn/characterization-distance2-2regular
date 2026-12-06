#!/usr/bin/env bash
# Check Solution.lean against Challenge.lean with the `lake comparator` of the pinned toolchain,
# using the toolchain's bundled independent kernels (NanoDa, con-ron) in addition to Lean's kernel,
# as Palomar does. Requires `bwrap` (bubblewrap) for the sandbox.
#
# Usage (from the `lean/` directory):  ./scripts/verify-comparator.sh
set -euo pipefail
cd "$(dirname "$0")/.."

prefix=$(lean --print-prefix)
config=$(mktemp "${TMPDIR:-/tmp}/comparator.XXXXXX.json")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json, sys
src, dst, prefix = sys.argv[1:]
c = json.load(open(src, encoding="utf-8"))
c.pop("enable_nanoda", None)
c["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"],
                         "con-ron": [f"{prefix}/bin/con-ron"]}
json.dump(c, open(dst, "w", encoding="utf-8"), indent=2)
PY

lake exe cache get
lake comparator --config "$config" "$@"
