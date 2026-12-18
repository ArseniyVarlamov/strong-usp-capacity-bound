#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEAN_DIR="$ROOT_DIR/lean"

echo "[1/4] Running standalone Python verification suite (-W error)..."
python3 -W error "$ROOT_DIR/scripts/verify_strong_usp_bounds.py"

echo "[2/4] Checking for forbidden keywords (sorry, admit, native_decide, axiom, maxHeartbeats)..."
python3 - "$LEAN_DIR" <<'PY'
import glob, os, re, sys
root = sys.argv[1]
def strip_comments(src):
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        if depth == 0 and not in_str and src[i] == '"': in_str = True; out.append(src[i]); i += 1
        elif in_str:
            if src[i] == '\\' and i + 1 < n: out.append(src[i:i+2]); i += 2
            elif src[i] == '"': in_str = False; out.append(src[i]); i += 1
            else: out.append(src[i]); i += 1
        elif src[i:i+2] == '/-': depth += 1; i += 2
        elif depth > 0 and src[i:i+2] == '-/': depth -= 1; i += 2
        elif depth > 0:
            if src[i] == '\n': out.append('\n')
            i += 1
        elif src[i:i+2] == '--':
            while i < n and src[i] != '\n': i += 1
        else: out.append(src[i]); i += 1
    return "".join(out)

for f in sorted(glob.glob(os.path.join(root, "Post2026PnP", "*.lean")) + [os.path.join(root, "Post2026PnP.lean")]):
    code = strip_comments(open(f).read())
    bad = re.findall(r'\b(sorry|admit|native_decide|maxHeartbeats)\b|^\s*axiom\b', code, re.M)
    if bad:
        print(f"ERROR: Forbidden token(s) {bad} in {f}")
        sys.exit(1)
print("OK: 0 sorry, 0 admit, 0 native_decide, 0 custom axioms, 0 maxHeartbeats.")
PY

echo "[3/4] Building Post2026PnP..."
(cd "$LEAN_DIR" && lake build Post2026PnP)

echo "[4/4] Auditing axioms for all 17 main theorems..."
AXIOM_OUT="$(cd "$LEAN_DIR" && lake env lean VerifyAxioms.lean 2>&1)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
if len(entries) != 17:
    print(f"ERROR: Expected 17 axiom entries, got {len(entries)}.")
    sys.exit(1)
for name, ax_str in entries:
    axioms = {a.strip() for a in ax_str.split(",") if a.strip()}
    extra = axioms - allowed
    if extra:
        print(f"ERROR: {name} uses disallowed axioms: {sorted(extra)}")
        sys.exit(1)
print(f"OK: All {len(entries)} theorems depend strictly on {sorted(allowed)}.")
PY
