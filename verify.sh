#!/usr/bin/env bash
# End-to-End Verification Script for Clifford Hierarchy P^5 Closure.
# BrightBurrow Labs (2026).
#
# Usage:
#   ./verify.sh [--skip-figures] [--skip-lean] [--skip-paper]
#   PYTHON=/path/to/python ./verify.sh

set -euo pipefail

REPO_DIR="$(cd "$(dirname "$0")" && pwd)"
SKIP_FIGURES=0
SKIP_LEAN=0
SKIP_PAPER=0

for arg in "$@"; do
  case "$arg" in
    --skip-figures) SKIP_FIGURES=1 ;;
    --skip-lean)    SKIP_LEAN=1 ;;
    --skip-paper)   SKIP_PAPER=1 ;;
    -h|--help)
      echo "Usage: $0 [--skip-figures] [--skip-lean] [--skip-paper]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

# Auto-detect Python interpreter (respects $PYTHON, local .venv, or PATH python3)
if [ -n "${PYTHON:-}" ]; then
  PY="$PYTHON"
elif [ -x "$REPO_DIR/.venv/bin/python" ]; then
  PY="$REPO_DIR/.venv/bin/python"
elif command -v python3 >/dev/null 2>&1; then
  PY="$(command -v python3)"
else
  echo "ERROR: No python3 interpreter found. Set PYTHON=/path/to/python." >&2
  exit 1
fi

echo "========================================================================"
echo "BrightBurrow Labs — Full Repository Verification"
echo "Python: $PY"
echo "========================================================================"

# ------------------------------------------------------------------------------
# 1. Deterministic Python Verification Suite -> results/audit_results.json
# ------------------------------------------------------------------------------
echo ""
echo "[Step 1/5] Running scripts/verify_all.py..."
"$PY" "$REPO_DIR/scripts/verify_all.py"

AUDIT_JSON="$REPO_DIR/results/audit_results.json"
if [ ! -f "$AUDIT_JSON" ]; then
  echo "ERROR: $AUDIT_JSON was not created." >&2
  exit 1
fi

"$PY" - "$AUDIT_JSON" << 'PYEOF'
import json, sys
data = json.load(open(sys.argv[1], encoding="utf-8"))
assert data["verification_status"]["all_passed"] is True, "audit_results.json all_passed != True"
print("[Step 1/5] Confirmed results/audit_results.json all_passed=True.")
PYEOF

# ------------------------------------------------------------------------------
# 2. Publication Figures Generation (from results/audit_results.json)
# ------------------------------------------------------------------------------
echo ""
if [ "$SKIP_FIGURES" -eq 1 ]; then
  echo "[Step 2/5] Skipping figure regeneration (--skip-figures)."
elif "$PY" -c "import matplotlib" >/dev/null 2>&1; then
  echo "[Step 2/5] Generating publication figures via scripts/generate_figures.py..."
  "$PY" "$REPO_DIR/scripts/generate_figures.py"
  for stem in fig1_density_landscape fig2_separation_and_wire_collision fig3_block_diagonal_landscape; do
    for ext in pdf png; do
      if [ ! -s "$REPO_DIR/paper/figures/${stem}.${ext}" ]; then
        echo "ERROR: Missing or empty paper/figures/${stem}.${ext}" >&2
        exit 1
      fi
    done
  done
  echo "[Step 2/5] Confirmed all 6 figure outputs (PDF + PNG)."
else
  echo "[Step 2/5] matplotlib not available in $PY; verifying existing figure files..."
  for stem in fig1_density_landscape fig2_separation_and_wire_collision fig3_block_diagonal_landscape; do
    for ext in pdf png; do
      if [ ! -s "$REPO_DIR/paper/figures/${stem}.${ext}" ]; then
        echo "ERROR: Missing paper/figures/${stem}.${ext} (install matplotlib to generate)." >&2
        exit 1
      fi
    done
  done
  echo "[Step 2/5] Existing figure files verified."
fi

# ------------------------------------------------------------------------------
# 3. Standalone Lean 4 Verification & #print axioms Audit
# ------------------------------------------------------------------------------
echo ""
if [ "$SKIP_LEAN" -eq 1 ]; then
  echo "[Step 3/5] Skipping Lean 4 verification (--skip-lean)."
elif [ -d "$REPO_DIR/lean" ] && ls "$REPO_DIR/lean"/*.lean >/dev/null 2>&1; then
  LEAN_CMD=""
  if command -v elan >/dev/null 2>&1 && elan toolchain list 2>/dev/null | grep -q "leanprover/lean4:v4.33.1"; then
    LEAN_CMD="elan run leanprover/lean4:v4.33.1 lean"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_CMD="lean"
  fi

  if [ -z "$LEAN_CMD" ]; then
    echo "[Step 3/5] WARNING: Lean 4 not installed on PATH; skipping Lean kernel check."
  else
    echo "[Step 3/5] Compiling standalone Lean 4 modules ($LEAN_CMD)..."
    # Comment-aware banned-token scan across lean/*.lean
    "$PY" - "$REPO_DIR/lean" << 'PYEOF'
import pathlib, re, sys
lean_dir = pathlib.Path(sys.argv[1])
banned = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|ofReduceNat|trustCompiler|unsafe|partial|implemented_by|extern)\b")
bad = []
for f in sorted(lean_dir.glob("*.lean")):
    txt = f.read_text(encoding="utf-8")
    txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    for lineno, line in enumerate(txt.splitlines(), 1):
        code = line.split("--", 1)[0]
        m = banned.search(code)
        if m:
            bad.append(f"{f.name}:{lineno}: {m.group(0)}")
if bad:
    print("ERROR: Banned Lean token(s) detected:\n  " + "\n  ".join(bad), file=sys.stderr)
    sys.exit(1)
print("  Banned-token scan clean across lean/*.lean.")
PYEOF

    # Compile modules in dependency order with LEAN_PATH=lean
    ORDERED_MODULES=(
      "AlgebraCores.lean"
      "WitnessQubits.lean"
      "WitnessQutrits.lean"
      "SummitCores.lean"
      "MainTheorems.lean"
    )
    COMPILED=""
    for mod in "${ORDERED_MODULES[@]}"; do
      if [ -f "$REPO_DIR/lean/$mod" ]; then
        base="${mod%.lean}"
        echo "  Compiling lean/$mod..."
        if [ "$mod" = "MainTheorems.lean" ]; then
          AXIOM_OUT="$(LEAN_PATH="$REPO_DIR/lean" $LEAN_CMD "$REPO_DIR/lean/$mod" 2>&1)"
          echo "$AXIOM_OUT"
          if echo "$AXIOM_OUT" | grep -E "sorryAx|ofReduceBool|ofReduceNat|Lean\.trustCompiler|error:|warning:" >/dev/null; then
            echo "ERROR: Forbidden axiom, warning, or Lean error detected in lean/$mod!" >&2
            exit 1
          fi
        else
          MOD_OUT="$(LEAN_PATH="$REPO_DIR/lean" $LEAN_CMD -o "$REPO_DIR/lean/${base}.olean" "$REPO_DIR/lean/$mod" 2>&1)"
          if [ -n "$MOD_OUT" ]; then
            echo "$MOD_OUT"
            if echo "$MOD_OUT" | grep -E "error:|warning:" >/dev/null; then
              echo "ERROR: Lean error or warning detected in lean/$mod!" >&2
              exit 1
            fi
          fi
        fi
        COMPILED="$COMPILED $mod "
      fi
    done

    # Compile any additional standalone .lean modules not in the default list
    for f in "$REPO_DIR/lean"/*.lean; do
      mod="$(basename "$f")"
      case "$COMPILED" in
        *" $mod "*) ;;
        *)
          base="${mod%.lean}"
          echo "  Compiling lean/$mod..."
          LEAN_PATH="$REPO_DIR/lean" $LEAN_CMD -o "$REPO_DIR/lean/${base}.olean" "$f"
          ;;
      esac
    done
    echo "[Step 3/5] Standalone Lean 4 compilation and #print axioms audit passed."
  fi
else
  echo "[Step 3/5] No lean/*.lean files present; skipping."
fi

# ------------------------------------------------------------------------------
# 4. LaTeX Manuscript Build via tectonic (optional if tectonic is installed)
# ------------------------------------------------------------------------------
echo ""
if [ "$SKIP_PAPER" -eq 1 ]; then
  echo "[Step 4/5] Skipping LaTeX build (--skip-paper)."
elif [ -f "$REPO_DIR/paper/main.tex" ]; then
  if command -v tectonic >/dev/null 2>&1; then
    echo "[Step 4/5] Compiling paper/main.tex with tectonic..."
    TEX_OUT="$(cd "$REPO_DIR/paper" && SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1798243200}" tectonic main.tex 2>&1)"
    echo "$TEX_OUT"
    if echo "$TEX_OUT" | grep -iE "warning:|overfull|underfull" >/dev/null; then
      echo "ERROR: LaTeX or xdvipdfmx warning detected while building paper/main.pdf!" >&2
      exit 1
    fi
    if [ ! -s "$REPO_DIR/paper/main.pdf" ]; then
      echo "ERROR: paper/main.pdf was not produced." >&2
      exit 1
    fi
    echo "[Step 4/5] paper/main.pdf compiled cleanly (0 warnings)."
  else
    echo "[Step 4/5] tectonic not found on PATH; skipping paper/main.pdf compilation."
  fi
else
  echo "[Step 4/5] paper/main.tex not found; skipping."
fi

# ------------------------------------------------------------------------------
# 5. SHA256SUMS.txt Integrity Verification (if present)
# ------------------------------------------------------------------------------
echo ""
if [ -f "$REPO_DIR/SHA256SUMS.txt" ]; then
  echo "[Step 5/5] Verifying SHA256SUMS.txt..."
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$REPO_DIR" && sha256sum -c SHA256SUMS.txt)
  elif command -v shasum >/dev/null 2>&1; then
    (cd "$REPO_DIR" && shasum -a 256 -c SHA256SUMS.txt)
  else
    echo "ERROR: Neither sha256sum nor shasum found." >&2
    exit 1
  fi
  echo "[Step 5/5] SHA256SUMS.txt verified."
else
  echo "[Step 5/5] SHA256SUMS.txt not present; skipping checksum verification."
fi

echo ""
echo "========================================================================"
echo "ALL VERIFICATION STEPS COMPLETED SUCCESSFULLY."
echo "========================================================================"
