#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for command in bwrap lake lean python3; do
  command -v "$command" >/dev/null
done
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$tool"
done
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "${1:-comparator.json}" "$config" "$prefix" <<'PY'
import json, pathlib, sys
src, dst, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(src).read_text())
assert "external_kernels" not in cfg
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {"nanoda": [f"{prefix}/bin/nanoda_bin"],
                           "con-ron": [f"{prefix}/bin/con-ron"]}
pathlib.Path(dst).write_text(json.dumps(cfg, indent=2) + "\n")
PY
lake exe cache get
lake comparator --config "$config"
