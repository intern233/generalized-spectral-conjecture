# Verification Regression Tests

This directory contains regression tests for `tools/verify_release.py`, `tools/StatementCheck.lean`, and `tools/Audit.lean`. No test aliases exist in `GeneralizedSpectralConjecture/`.

1. **Parser unit tests** (38 baseline + 10 hardened cases using recorded Lean outputs):
   ```bash
   mkdir -p /tmp/gsc_test_logs
   lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean > /tmp/gsc_test_logs/StatementCheck.log 2>&1
   lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean > /tmp/gsc_test_logs/Audit.log 2>&1
   python3 -B tests/check_parser.py --fixed --logdir /tmp/gsc_test_logs
   python3 -B tests/parser_scope.py --hardened --logdir /tmp/gsc_test_logs
   ```
2. **Isolated three-case export-guard negative tests** (direct alias, nested namespace alias, and underscore-prefixed public alias with private control — runs strictly in a `/tmp` copy and cleans up on exit):
   ```bash
   bash tests/run_negative_export_tests.sh
   ```
