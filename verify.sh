#!/bin/sh
# Check everything again:   sh verify.sh DIR
#
# DIR is a new or empty directory for temporary files.
#
# Before the first run: `cd lean && lake exe cache get`, which downloads the compiled Mathlib.  Python
# 3.10 or later with numpy is needed.  Variables:
#   JOBS=4       so many processes or threads at the same time (default 1); a process needs up to 3 GB of memory
#   FRESH=no     keep the modules that are already compiled; lake still checks that they are up to date
#   KERNELS=...  short: step 7 without q = 1277 and 1361;  no: without step 7
#   PYTHON=...   the Python program (default python3)
# Step 3 takes about 17 hours in one thread.  Step 7 takes about 20 hours of CPU time: 13.1 for q = 1361,
# 4.7 for q = 1277 and 2.6 for the other twelve values of q.  The other steps take minutes; see README.md.
set -eu
[ $# = 1 ] || { sed -n '2,13p' "$0"; exit 2; }
mkdir -p "$1"
[ -z "$(ls -A "$1")" ] || { echo "$1 is not empty"; exit 2; }
DIR=$(cd "$1" && pwd)
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
JOBS=${JOBS:-1}
KERNELS=${KERNELS:-yes}
case $KERNELS in yes|short|no) ;; *) echo "KERNELS must be yes, short or no"; exit 2;; esac
export TMPDIR="$DIR" PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
step() { echo "== $(date +%H:%M:%S) $*"; }

step "1. the graphs, built from their definitions"
"$PYTHON" tools/graph.py --check

step "2. no unproved or unchecked statement in the sources"
"$PYTHON" - <<'PY'
import re, sys
from pathlib import Path
bad = r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|csimp|skipKernelTC|debug)\b"
files = [f for f in Path("lean").rglob("*.lean") if ".lake" not in f.parts]
for f in files:
    code = re.sub(r"/-.*?-/|--[^\n]*", "", f.read_text(encoding="utf-8"), flags=re.S)
    if re.search(bad, code):
        sys.exit(f"{f}: {re.search(bad, code).group()}")
print(len(files), "files")
PY

cd lean
step "3. build from source"
[ "${FRESH:-yes}" = no ] || rm -rf .lake/build
LEAN_NUM_THREADS="$JOBS" lake build RamseyCopies RamseyCopies.Print > "$DIR/build.txt" 2>&1 ||
  { tail -40 "$DIR/build.txt"; exit 1; }
tail -1 "$DIR/build.txt"

step "4. the theorems and their axioms"
lake env lean Audit.lean > "$DIR/audit.txt"
good=$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$DIR/audit.txt" || true)
[ "$good" = 119 ] && [ "$(wc -l < "$DIR/audit.txt")" -eq 119 ] ||
  { echo "expected 119 theorems with the three standard axioms, found $good"; exit 1; }
echo "119 theorems, all with the axioms propext, Classical.choice, Quot.sound"

step "5. controls: changed checks must fail"
lake env "$PYTHON" ../tools/controls.py --jobs "$JOBS"

step "6. the graphs of the theorems, printed by Lean"
lake env "$PYTHON" ../tools/compare.py --jobs "$JOBS"

case $KERNELS in
yes)
  step "7. a second type checker"
  lake env "$PYTHON" ../tools/kernels.py --jobs "$JOBS" --dir "$DIR/kernels"
  end="ALL CHECKS PASSED" ;;
short)
  step "7. a second type checker, without q = 1277 and 1361"
  lake env "$PYTHON" ../tools/kernels.py --jobs "$JOBS" --dir "$DIR/kernels" --skip-large
  end="ALL CHECKS PASSED, but step 7 was done without q = 1277 and 1361" ;;
no)
  step "7. a second type checker: LEFT OUT"
  end="ALL CHECKS PASSED, but step 7 was left out" ;;
esac
rm -rf "$DIR/build.txt" "$DIR/audit.txt" "$DIR/kernels"
step "$end"
