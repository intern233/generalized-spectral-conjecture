# Paper alignment and formal verification status

**English** | [简体中文](FORMALIZATION_STATUS.zh-CN.md)

Every numbered theorem, proposition, lemma, and concrete realization certificate stated in [the accompanying paper](../paper/generalized-spectral-conjecture.pdf) ([LaTeX source](../paper/generalized-spectral-conjecture.tex)) has a complete, closed proof in this Lean 4 development. All 18 source modules compile under `warningAsError = true` with zero warnings and zero policy violations, all 35 canonical declarations are typechecked verbatim in [`tools/StatementCheck.lean`](../tools/StatementCheck.lean), and every project-owned declaration reduces strictly to Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Canonical paper statements (35 declarations)

All 35 declarations exported in [`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) are typechecked verbatim by [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) and audited directly by [`tools/Audit.lean`](../tools/Audit.lean):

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
| 3 | Proposition 3.1 (literal `Tendsto` sequence) | `proposition_3_1_polynomial_normalization_seq` | `IntegerNormalization.lean` | Closed |
| 3 | Proposition 3.1 ($\varepsilon$-approximation) | `proposition_3_1_polynomial_normalization` | `IntegerNormalization.lean` | Closed |
| 3 | Lemma 3.2 (literal point-set Taylor jets) | `lemma_3_2_integer_unit_interpolation_pointSet` | `IntegerInterpolation.lean` | Closed |
| 3 | Lemma 3.2 (open unit disk $\mathbb{D}$) | `lemma_3_2_integer_unit_interpolation_openUnitDisk` | `IntegerInterpolation.lean` | Closed |
| 3 | Lemma 3.2 (closed subdisk $\mathcal{A}_r(\mathbb{Z})$) | `lemma_3_2_integer_unit_interpolation` | `IntegerInterpolation.lean` | Closed |
| 3 | Lemma 3.3 | `lemma_3_3_integer_two_entry` | `IntegerNormalization.lean` | Closed |
| 4 | Lemma 4.1 (literal `∀ᶠ L` sequence) | `lemma_4_1_graph_mixing_eventually` | `GraphAssembly.lean` | Closed |
| 4 | Lemma 4.1 (bundled witness) | `lemma_4_1_graph_mixing` | `GraphAssembly.lean` | Closed |
| 5 | Lemma 5.1 (abstract coefficient-level form) | `lemma_5_1_graph_assembly_abstract` | `GraphAssembly.lean` | Closed (decoupled from $U_L, V_L, T$ and order $k$) |
| 5 | Lemma 5.1 (bundled `GraphMixingData` form) | `lemma_5_1_graph_assembly` | `GraphAssembly.lean` | Closed |
| 6 | Proposition 6.1 (private-path subdivision) | `proposition_6_1_graph_module_privatePath` | `MainTheorem.lean` | Closed |
| 6 | Proposition 6.1 (destination-suffix sharing) | `proposition_6_1_graph_module` | `MainTheorem.lean` | Closed |
| 6 | Lemma 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | Closed |
| 6 | Strong GSC Higman bridge | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | Closed (self-contained over all unital $S$) |
| 7 | Proposition 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | Closed |
| 7 | Proposition 7.2 | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | Closed ($\le 9L + 27$) |
| 8 | Proposition 8.1 ($h = 9q + 5$) | `proposition_8_1_order_three_family` | `Examples.lean` | Closed |
| 8 | Proposition 8.1 (all positive $h \equiv 2 \pmod 3$) | `proposition_8_1_order_three_all_mod3` | `Examples.lean` | Closed (general order-3 minimality remark) |
| 8 | Proposition 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | Closed |
| 8 | 1993 matrix $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | Closed (optimal order 4, min entry = 2 + minimality bounds) |
| 8 | Proposition 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | Closed |
| 8 | Benchmark $M$ | `example_M_optimal_order3` | `Examples.lean` | Closed (optimal order 3) |
| 8 | Uniform family $B_{u,v}$ ($u,v \ge 3$) | `example_uniform_family_order31` | `ConcreteCertificates.lean` | Closed (order-31, 39/35/35/35 positive terms) |
| 8 | Benchmark $M$ via $B_{3,13}$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | Closed (order-31 via `SL_2(ℤ)` conjugacy) |
| 8 | Forward $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | Closed (order-33, 102 nnz, exact `revCharPoly` & `charpoly`) |
| 8 | Nonfield $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | Closed (order-20, $\neg\mathrm{IsField}$, explicit $B$, $\det P = 2^{28}$, exact complex generalized-eigenspace nullities 3,4,4,… for both $B$ and $A$ [Jordan blocks 2,1,1], SSE & lag-3 SE) |
| 8 | Two-hub, two-stage Laurent chain | `example_laurent_two_hub_two_stage_order23` | `ConcreteCertificates.lean` | Closed (order-23 primitive graph with $A^{11} > 0$, $\det C_{23} = 1$, $\mathrm{SL}_{23}(\mathbb{Z}[t])$ elimination & Laurent multipliers) |

### Scope note

All numbered results and concrete realization certificates stated in Sections 1–8 of the paper are locked in the 35 public Lean 4 theorem types above (the asymptotic $O(\sqrt{b}\log(2b))$ bound in Proposition 7.2 is an immediate corollary of the formally verified $\le 9L + 27$ bound). Additional numerical diagnostics in the companion Python scripts of the archival verification package (such as explicit lag-29 shift-equivalence witnesses for $B_{3,3}$ and $B_{3,13}$, or the Smith normal form of $I + A$ and lag-21 witness for the order-33 forward matrix) are supplementary computations outside the formal statement list of the paper.

## Verification record

The server verification receipt is recorded in [`docs/validation-2026-12-21.json`](validation-2026-12-21.json):

- **Toolchain**: `leanprover/lean4:v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
- **Mathlib**: `0df444a360eaa60ab8c11dca51a86af692955474`
- **Source inventory**: 18 modules, 32,370 lines, 1,906,180 bytes (`inventory_sha256: 82f41e9261b0929e9580047c284413a1f88343ed6525b4933e23dafa3d0418c5`, `audit_lean_sha256: d0548659d1d6ceba7b6f53a88c054b8f1929c891dba0631b475b1ba6e0f2020b`, `statement_check_lean_sha256: 5307aa84c9aa3612db6525abbfb5942fca482193992d5a75605675e449024b94`, `verify_release_py_sha256: 577006210b0938c78db83f1cdb9625afac20df7d0831e4c522f9c85e1744a4ea`)
- **Lexical scan**: 20 files scanned (18 project modules + `tools/StatementCheck.lean` + `tools/Audit.lean`), 0 policy violations (0 forbidden tokens across all 18 library modules and `tools/StatementCheck.lean`; `.partial` appears in `tools/Audit.lean` solely in the safety-enum pattern match)
- **Strict build**: `lake --wfail build` (`warningAsError = true`), exit code 0
- **Verbatim statement check**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`, exit code 0 (all 35 canonical declarations)
- **Three-axiom ownership audit**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`, exit code 0 — `audited_modules = 18`, `audited_owned_declarations = 3318`, `audited_theorem_bodies = 2822`, `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)` (scanning types, definition values, theorem proof bodies via `getUsedConstantsAsSet`, and recursor rules), `audited_paper_declarations = 35` (all unique), strictly `[propext, Classical.choice, Quot.sound]`, zero `unsafe`/`opaque`/`axiom`/`@[extern]`/`@[implemented_by]`/hand-written `partial` declarations.
- **Kernel replay**: `LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`, exit code 0 (replays all replayable declarations across all 18 modules; per Lean's `Lean/Replay.lean`, replay skips the 3 compiler-generated `._unsafe_rec` runtime helpers).

## Reproducing verification

Run [`tools/verify_release.py`](../tools/verify_release.py) from the repository root after fetching Mathlib's olean cache (`lake exe cache get`):

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

A valid run ends with `RELEASE_VERIFICATION_PASSED` (exit code 0) and produces a receipt whose `sources.inventory_sha256`, `sources.audit_lean_sha256`, `sources.statement_check_lean_sha256`, and `sources.verify_release_py_sha256` match [`docs/validation-2026-12-21.json`](validation-2026-12-21.json).
