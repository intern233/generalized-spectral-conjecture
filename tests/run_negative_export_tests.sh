#!/usr/bin/env bash
# Isolated three-case export-guard negative tests.
# Run from the root of a built checkout (with .lake/build and .lake/packages).
# Only temporary copies under /tmp are modified; cleaned up on exit.
set -euo pipefail
ROOT="$(pwd)"
PY="${PYTHON:-python3}"
FLAGS=(-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)

TMPD="$(mktemp -d /tmp/gsc_neg_tests_XXXXXX)"
cleanup() {
  for d in "$TMPD"/*/.lake/packages; do
    [ -L "$d" ] && unlink "$d" || true
  done
  rm -rf "$TMPD"
}
trap cleanup EXIT

make_copy() {
  local name="$1"
  local p="$TMPD/$name"
  mkdir -p "$p/.lake"
  cp -a "$ROOT/GeneralizedSpectralConjecture" "$ROOT/GeneralizedSpectralConjecture.lean" \
        "$ROOT/lakefile.toml" "$ROOT/lean-toolchain" "$ROOT/lake-manifest.json" "$ROOT/tools" "$p/"
  cp -a "$ROOT/.lake/build" "$p/.lake/"
  ln -s "$ROOT/.lake/packages" "$p/.lake/packages"
  echo "$p"
}

echo "--- CASE A: Direct public alias (extraForAuditOnly) ---"
P1=$(make_copy direct)
cd "$P1"
cat >> GeneralizedSpectralConjecture/PaperStatements.lean <<'LN'

namespace GeneralizedSpectralConjecture.PaperStatements
abbrev extraForAuditOnly := @GeneralizedSpectralConjecture.theorem_1_1_iff
end GeneralizedSpectralConjecture.PaperStatements
LN
"$PY" -B tools/verify_release.py --generate-inventory
lake --wfail build > /dev/null
for tool in StatementCheck Audit; do
  set +e
  lake env lean "${FLAGS[@]}" "tools/$tool.lean" > "$TMPD/direct_$tool.out" 2>&1
  rc=$?
  set -e
  echo "CASE A $tool exit=$rc"
  test "$rc" -ne 0
  grep -F 'ACTUAL 39 EXPECTED 38 MISSING [] EXTRA [GeneralizedSpectralConjecture.PaperStatements.extraForAuditOnly]' "$TMPD/direct_$tool.out"
done

echo "--- CASE B: Nested namespace public alias (Nested.extraForAuditOnly) ---"
P2=$(make_copy nested)
cd "$P2"
cat >> GeneralizedSpectralConjecture/PaperStatements.lean <<'LN'

namespace GeneralizedSpectralConjecture.PaperStatements.Nested
abbrev extraForAuditOnly := @GeneralizedSpectralConjecture.theorem_1_1_iff
end GeneralizedSpectralConjecture.PaperStatements.Nested
LN
"$PY" -B tools/verify_release.py --generate-inventory
lake --wfail build > /dev/null
for tool in StatementCheck Audit; do
  set +e
  lake env lean "${FLAGS[@]}" "tools/$tool.lean" > "$TMPD/nested_$tool.out" 2>&1
  rc=$?
  set -e
  echo "CASE B $tool exit=$rc"
  test "$rc" -ne 0
  grep -F 'ACTUAL 39 EXPECTED 38 MISSING [] EXTRA [GeneralizedSpectralConjecture.PaperStatements.Nested.extraForAuditOnly]' "$TMPD/nested_$tool.out"
done

echo "--- CASE C: Underscore-prefixed public alias (_extraForAuditOnly) + private control ---"
P3=$(make_copy underscore)
cd "$P3"
cat >> GeneralizedSpectralConjecture/PaperStatements.lean <<'LN'

namespace GeneralizedSpectralConjecture.PaperStatements
abbrev _extraForAuditOnly := @GeneralizedSpectralConjecture.theorem_1_1_iff
private abbrev controlForAuditOnly := @GeneralizedSpectralConjecture.theorem_1_1_iff
end GeneralizedSpectralConjecture.PaperStatements
LN
"$PY" -B tools/verify_release.py --generate-inventory
set +e
"$PY" -B tools/verify_release.py --receipt "$TMPD/underscore_receipt.json" > "$TMPD/underscore_verify.out" 2>&1
VRC=$?
set -e
echo "CASE C full verify_release.py exit=$VRC"
test "$VRC" -eq 1
grep -E 'PREFLIGHT|LEXICAL_SCAN_PASSED|passed \(exit|failed \(exit|^STMT_EXPORTS ACTUAL|^ACTUAL|export set mismatch|declaration set mismatch|RELEASE_VERIFICATION_' "$TMPD/underscore_verify.out"
"$PY" -B - "$TMPD/underscore_receipt.json" <<'PY3'
import json, sys
r = json.load(open(sys.argv[1]))
extra = "GeneralizedSpectralConjecture.PaperStatements._extraForAuditOnly"
assert r["exit_code"] == 1
assert [c["exit_code"] for c in r["checks"]] == [0, 0, 1, 1, 0], [c["exit_code"] for c in r["checks"]]
assert r["statement_check_summary"]["env_export_guard"] == dict(actual=39, expected=38, missing="", extra=extra)
assert r["audit_summary"]["env_export_guard"] == dict(actual=39, expected=38, missing="", extra=extra)
print("CASE C RECEIPT ASSERTED: caught ONLY _extraForAuditOnly and ignored private control!")
PY3

echo "ALL_THREE_NEGATIVE_EXPORT_TESTS_PASSED"
