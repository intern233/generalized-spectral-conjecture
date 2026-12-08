# Paper alignment and formal verification status

**English** | [简体中文](FORMALIZATION_STATUS.zh-CN.md)

Every numbered theorem, proposition, lemma, and concrete realization certificate in [the accompanying paper](../paper/generalized-spectral-conjecture.pdf) ([LaTeX source](../paper/generalized-spectral-conjecture.tex)) has a complete, closed proof in this Lean 4 development. All 18 source modules compile under `warningAsError = true` with zero warnings and zero forbidden constructs, and every project-owned declaration reduces strictly to Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Canonical paper statements (27 declarations)

All 27 declarations exported in [`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) are verified directly by [`tools/Audit.lean`](../tools/Audit.lean):

| Section | Paper item | `PaperStatements.*` declaration | Underlying module | Status |
| --- | --- | --- | --- | --- |
| 1 | Theorem 1.1 (sufficiency, all $S \subset \mathbb{R}$) | `theorem_1_1_sufficiency` | `MainTheorem.lean` | Closed (weak & strong GSC) |
| 1 | Theorem 1.1 (sufficiency, $\mathbb{Z}$) | `theorem_1_1_integer_sufficiency` | `MainTheorem.lean` | Closed (weak & strong GSC) |
| 1 | Theorem 1.1 (necessity) | `theorem_1_1_necessity` | `Necessity.lean` | Closed (Perron–Frobenius & Möbius) |
| 1 | Theorem 1.1 (complete iff, all $S \subset \mathbb{R}$) | `theorem_1_1_iff` | `Necessity.lean` | Closed |
| 1 | Theorem 1.1 (complete iff, $\mathbb{Z}$) | `theorem_1_1_integer_iff` | `Necessity.lean` | Closed |
| 2 | Proposition 2.1 (dense $S$) | `proposition_2_1_dense` | `ScalarRenewal.lean` | Closed |
| 2 | Proposition 2.1 ($S = \mathbb{Z}$) | `proposition_2_1_integer` | `ScalarRenewal.lean` | Closed |
| 2 | Lemma 2.2 | `lemma_2_2_scalar_peeling` | `ScalarRenewal.lean` | Closed |
| 3 | Proposition 3.1 | `proposition_3_1_polynomial_normalization` | `IntegerNormalization.lean` | Closed |
| 3 | Lemma 3.2 | `lemma_3_2_integer_unit_interpolation` | `IntegerInterpolation.lean` | Closed |
| 3 | Lemma 3.3 | `lemma_3_3_integer_two_entry` | `IntegerNormalization.lean` | Closed |
| 4 | Lemma 4.1 | `lemma_4_1_graph_mixing` | `GraphAssembly.lean` | Closed |
| 5 | Lemma 5.1 | `lemma_5_1_graph_assembly` | `GraphAssembly.lean` | Closed |
| 6 | Proposition 6.1 | `proposition_6_1_graph_module` | `MainTheorem.lean` | Closed |
| 6 | Lemma 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | Closed |
| 6 | Strong GSC Higman bridge | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | Closed (self-contained over all unital $S$) |
| 7 | Proposition 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | Closed |
| 7 | Proposition 7.2 | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | Closed ($\le 9L + 27$) |
| 8 | Proposition 8.1 | `proposition_8_1_order_three_family` | `Examples.lean` | Closed |
| 8 | Proposition 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | Closed |
| 8 | 1993 matrix $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | Closed (optimal order 4) |
| 8 | Proposition 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | Closed |
| 8 | Benchmark $M$ | `example_M_optimal_order3` | `Examples.lean` | Closed (optimal order 3) |
| 8 | Uniform family $B_{u,v}$ ($u,v \ge 3$) | `example_uniform_family_order31` | `ConcreteCertificates.lean` | Closed (order-31 kernel certificate) |
| 8 | Benchmark $M$ via $B_{3,13}$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | Closed (order-31 kernel certificate) |
| 8 | Forward $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | Closed (order-33 kernel certificate) |
| 8 | Nonfield $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | Closed (order-20 kernel certificate) |

## Verification record

The server verification receipt is recorded in [`docs/validation-2026-12-09.json`](validation-2026-12-09.json):

- **Toolchain**: `leanprover/lean4:v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
- **Mathlib**: `0df444a360eaa60ab8c11dca51a86af692955474`
- **Source inventory**: 18 modules, 28,394 lines, 1,671,059 bytes (`inventory_sha256: bbc131088968127e5a6b81319a44ae8cf79daf76a734307beb2128e6ec793c35`, `audit_lean_sha256: b6a76aaa3e994764ddeeb4e2cecfe24adc247f568333912c50a938e0e77a3e9b`)
- **Lexical scan**: 18 files scanned, 0 forbidden tokens
- **Strict build**: `lake --wfail build` (`warningAsError = true`), exit code 0
- **Three-axiom ownership audit**: `lake env lean -DwarningAsError=true tools/Audit.lean`, exit code 0 — `audited_modules = 18`, `audited_owned_declarations = 2766`, `audited_paper_declarations = 27`, strictly `[propext, Classical.choice, Quot.sound]`, zero `unsafe`/`opaque`/`axiom` declarations.

## Reproducing verification

Run [`tools/verify_release.py`](../tools/verify_release.py) from the repository root after fetching Mathlib's olean cache (`lake exe cache get`):

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

A valid run ends with `RELEASE_VERIFICATION_PASSED` (exit code 0) and produces a receipt whose `sources.inventory_sha256` and `sources.audit_lean_sha256` match [`docs/validation-2026-12-09.json`](validation-2026-12-09.json).
