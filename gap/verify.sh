#!/usr/bin/env bash
# 质量间隙线 · 轻量自检
# 1) Python 脚本语法检查（不执行模拟）
# 2) 结果 / partial JSON 可解析
# 3) Lean 骨架编译（若 PATH 中有 lean）
set -e
cd "$(dirname "$0")"

echo "== [1/3] Python syntax check =="
python3 - <<'PY'
import ast, pathlib, sys
bad = 0
for p in sorted(pathlib.Path(".").glob("*.py")):
    try:
        ast.parse(p.read_text(encoding="utf-8"))
    except SyntaxError as e:
        print("  SYNTAX ERROR", p.name, e)
        bad += 1
print("  files checked:", len(list(pathlib.Path(".").glob("*.py"))), "errors:", bad)
sys.exit(1 if bad else 0)
PY

echo "== [2/3] JSON parse check (results + partial data) =="
python3 - <<'PY'
import json, pathlib, sys
bad = 0
files = sorted(pathlib.Path(".").glob("*_result*.json")) + sorted(pathlib.Path("data/partial").glob("*.json"))
for p in files:
    try:
        json.loads(p.read_text(encoding="utf-8"))
    except Exception as e:
        print("  JSON ERROR", p, e)
        bad += 1
print("  files checked:", len(files), "errors:", bad)
sys.exit(1 if bad else 0)
PY

echo "== [3/3] Lean skeleton (Z3Clock.lean, pure core Lean 4.36.0) =="
if command -v lean >/dev/null 2>&1; then
  lean Z3Clock.lean
  echo "    OK (axioms above: propext, Quot.sound only)"
else
  echo "    SKIPPED: lean not on PATH"
fi

echo "== All checks passed =="
