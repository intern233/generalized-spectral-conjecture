# Paper alignment and formal verification status

**English** | [简体中文](FORMALIZATION_STATUS.zh-CN.md)

All numbered results and the stated realization conclusions in [the accompanying paper](../paper/generalized-spectral-conjecture.pdf) ([LaTeX source](../paper/generalized-spectral-conjecture.tex)) have closed proofs in this Lean 4 development. Some auxiliary identities and witness constructions occur in the proof terms; the scope note below identifies all public types, proof-term constructions, and supplementary archival computations. All 18 source modules compile under `warningAsError = true` with zero warnings and zero policy violations, all 38 canonical declarations are checked against explicit restatements by universe-aligned full-type `Meta.isDefEq` equality in [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) together with structured live `env.constants.map₁` export-set guards (`Name.isPrefixOf` + `!isPrivateName`) in both [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) and [`tools/Audit.lean`](../tools/Audit.lean), and every project-owned declaration reduces strictly to Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Canonical paper statements (38 declarations)

All 38 declarations exported in [`GeneralizedSpectralConjecture/PaperStatements.lean`](../GeneralizedSpectralConjecture/PaperStatements.lean) are checked against explicit restatements by full-type `Meta.isDefEq` in [`tools/StatementCheck.lean`](../tools/StatementCheck.lean) and audited as an exact public export set (via structured `Name.isPrefixOf` + `!isPrivateName` enumeration of `env.constants.map₁`, with unique guard and summary-line parsing) by [`tools/Audit.lean`](../tools/Audit.lean) and [`tools/verify_release.py`](../tools/verify_release.py):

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
| 6 | Proposition 6.1 (private-path subdivision) | `proposition_6_1_graph_module_privatePath` | `MainTheorem.lean` | Closed (same-order `GraphMixingData` retaining `hK_def`) |
| 6 | Proposition 6.1 (destination-suffix sharing) | `proposition_6_1_graph_module` | `MainTheorem.lean` | Closed (same-order `GraphMixingData` retaining `hK_def`) |
| 6 | Lemma 6.2 | `lemma_6_2_shiftEquivalent_of_dimModule` | `ShiftEquivAlgebra.lean` | Closed |
| 6 | Proposition 6.3 (Strong GSC Higman bridge) | `strongShiftEquivalent_of_elemPolyEquiv` | `StrongShiftEquiv.lean` | Closed (self-contained over all commutative unital $S$) |
| 7 | Proposition 7.1 | `proposition_7_1_quadratic_direct` | `QuadraticDirect.lean` | Closed |
| 7 | Proposition 7.2 (explicit bound) | `proposition_7_2_quadratic_size_bound` | `QuadraticDirect.lean` | Closed ($\le 9L + 27$) |
| 7 | Proposition 7.2 (asymptotic bound) | `proposition_7_2_quadratic_asymptotic_bound` | `QuadraticDirect.lean` | Closed ($O(\sqrt{b}\log(2b))$, explicit $K = 468$) |
| 8 | Proposition 8.1 ($h = 9q + 5$) | `proposition_8_1_order_three_family` | `Examples.lean` | Closed |
| 8 | Proposition 8.1 (all positive $h \equiv 2 \pmod 3$) | `proposition_8_1_order_three_all_mod3` | `Examples.lean` | Closed (general order-3 minimality remark) |
| 8 | Proposition 8.2 | `proposition_8_2_rank_two_trace_bound` | `Examples.lean` | Closed ($M \le d + 2 \le \operatorname{tr} B + 2$ intermediate inequalities exposed) |
| 8 | 1993 matrix $B_0$ | `example_bh1993_optimal_order4` | `Examples.lean` | Closed (optimal order 4, $\min_{i,j}(A_0^3)_{ij}=2$, minimality bounds) |
| 8 | Proposition 8.3 | `proposition_8_3_minimum_order_four_family` | `Examples.lean` | Closed (explicit $X, Y$ and all four lag-2 identities exposed) |
| 8 | Benchmark $M$ | `example_M_optimal_order3` | `Examples.lean` | Closed (optimal order 3) |
| 8 | Uniform family $B_{u,v}$ ($u,v \ge 3$) | `example_uniform_family_order31` | `ConcreteCertificates.lean` | Closed (directly on explicit `fam31Mat u v`, `fam31VertMap`, 39/35/35/35 positive terms) |
| 8 | 1993 $B_{3,3}$ order-31 lag-29 | `example_B33_order31_lag29` | `ConcreteCertificates.lean` | Closed ($A = \mathrm{fam31Mat}\,3\,3$, exact 67 nonzero entries of $A$, integral SNF $\operatorname{diag}(1^{[29]}, 3, 3)$ of $I + A$, exact `charpoly`, explicit `R_B33, V_B33`, all four lag-29 equations) |
| 8 | $B_{3,13}$ order-31 lag-29 | `example_B313_order31_lag29` | `ConcreteCertificates.lean` | Closed (`fam31Mat 3 13`, exact `charpoly`, explicit `R_B313, V_B313`, all four lag-29 equations) |
| 8 | Benchmark $M$ via $B_{3,13}$ | `example_M_order31_from_family` | `ConcreteCertificates.lean` | Closed (`fam31Mat 3 13`, explicit `H, Hi`, `R_M = R_B313 * Hi`, `V_M = H * V_B313`, all four lag-29 equations) |
| 8 | Forward $\operatorname{diag}(8, J_2(-1))$ | `example_forward_diag8_J2_order33` | `ConcreteCertificates.lean` | Closed (directly on explicit $A = \mathrm{fwd33Mat}$, `fwd33VertMap`, 102 nonzero entries of $A$, exact `revCharPoly` & `charpoly`, integral SNF $\operatorname{diag}(1^{[31]}, 9, 0)$ of $I + A$, rational nullities $1$ of $I + A$ and $2$ of $(I + A)^k$ for $k \ge 2$, explicit `R_fwd33, V_fwd33`, all four lag-21 equations) |
| 8 | Nonfield $\mathbb{Z}[\sqrt{2}, 1/2]$ | `example_nonfield_Z_sqrt2_half_order20` | `ConcreteCertificates.lean` | Closed (order-20, $\neg\mathrm{IsField}$, explicit $B$, $\det P = 2^{28}$ via denominator-cleared PLU identity, exact complex generalized-eigenspace nullities 3,4,4,… for both $B$ and $A$ [Jordan blocks 2,1,1], SSE & lag-3 SE) |
| 8 | Two-hub, two-stage Laurent chain | `example_laurent_two_hub_two_stage_order23` | `ConcreteCertificates.lean` | Closed (order-23 primitive graph with $A^{11} > 0$, $\det C_{23} = 1$, $\mathrm{SL}_{23}(\mathbb{Z}[t])$ elimination & Laurent multipliers) |

### Scope note

All numbered results and the stated realization conclusions in Sections 1–8 of the paper are locked in the 38 public Lean 4 theorem types above, including the asymptotic $O(\sqrt{b}\log(2b))$ bound of Proposition 7.2, the intermediate trace inequalities of Proposition 8.2, the explicit lag-2 intertwiners of Proposition 8.3, the explicit canonical matrices `fam31Mat` and `fwd33Mat`, the lag-29 certificates for $B_{3,3}$, $B_{3,13}$, and $M$ (with $A = \mathrm{fam31Mat}\,3\,3$ having exactly 67 nonzero entries and $I + A$ having integral Smith normal form $\operatorname{diag}(1^{[29]}, 3, 3)$), and the order-33 certificate on $A = \mathrm{fwd33Mat}$ (with $A$ having exactly 102 nonzero entries, $I + A$ having integral Smith normal form $\operatorname{diag}(1^{[31]}, 9, 0)$, $(I + A)^k$ having rational nullity $1$ for $k = 1$ and $2$ for $k \ge 2$, and explicit lag-21 intertwiners). Certain internal witness constructions (such as the denominator-cleared PLU matrices for the order-20 nonfield certificate, the unimodular Smith-form multipliers for `fam31Mat 3 3`, and the Krylov nilpotent basis for the order-33 lag-21 proof) live inside the corresponding Lean proof terms. Supplementary Python scripts (included in [`supplementary/checks/`](../supplementary/checks/)) perform additional numerical and algebraic checks outside the 38 public theorem types, including a 56-case quadratic grid sweep (`verify_quadratic_grid.py`), 1,000 parameter specializations $q = 0, \dots, 999$ ($h = 9q + 5$) of the order-3 family in Proposition 8.1 (`verify_quadratic_family.py`, whose general statement is proved in `proposition_8_1_order_three_family`), a 320-digit complex interpolation test (`verify_interpolation.py`), symbolic identity checks and two specializations for the uniform order-31 family (`verify_gsc_bh1993_family.py`), and auxiliary exact diagnostics such as selected minor determinants (`verify_gsc_bh1993.py`, `verify_gsc_forward.py`) and matrix common denominators (`verify_gsc_jordan.py`).

## Verification record

The server verification receipt is recorded in [`docs/validation-2026-12-21.json`](validation-2026-12-21.json):

- **Toolchain**: `leanprover/lean4:v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)
- **Mathlib**: `0df444a360eaa60ab8c11dca51a86af692955474`
- **Source inventory**: 18 modules, 34,253 lines, 2,025,645 bytes (`inventory_sha256: 480dff4b6be4065384561aedfbe197b6721fb57c1af4fa89c3e91af3ff266ef5`, `audit_lean_sha256: 2b8b1f4d85d5f7c6d0ad222f80b3190c71ccc4df9f6b1a73d955250cd7059922`, `statement_check_lean_sha256: 509b7618cba08427bb7348a143db4639bdd42293afbbbad46a544159e64a7fc2`, `verify_release_py_sha256: 9b31ea60e44861a2b26e59b3a5b12e138cf9ca3c86428342036dd0d3203f117f`)
- **Lexical scan**: 20 files scanned (18 project modules + `tools/StatementCheck.lean` + `tools/Audit.lean`), 0 policy violations (0 forbidden tokens across all 18 library modules and `tools/StatementCheck.lean`; `.partial` appears in `tools/Audit.lean` solely in the safety-enum pattern match)
- **Strict build**: `lake --wfail build` (`warningAsError = true`), exit code 0
- **Explicit-restatement, `Meta.isDefEq` & live-export statement check**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`, exit code 0 — `STATEMENT_CHECK_DEFEQ_PASSED 38` (38/38 universe-aligned full-type `Meta.isDefEq = true`; 36/38 raw `Expr ==`, 2/38 defeq-only on `proposition_2_1_dense` and `proposition_2_1_integer`; structured live `env.constants.map₁` export guard via `Name.isPrefixOf` + `!isPrivateName` emitting `STMT_EXPORTS ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`; exact marker, signature-line format, and unique guard line enforced by `tools/verify_release.py`)
- **Three-axiom ownership audit & live export guard**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`, exit code 0 — structured live `env.constants.map₁` export guard (`Name.isPrefixOf` + `!isPrivateName`, catching nested and underscore-prefixed public names while excluding private declarations) emitting `ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`, `audited_modules = 18`, `audited_owned_declarations = 3538`, `audited_theorem_bodies = 3001`, exact parsed `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)` (scanning types, definition values, theorem proof bodies via `getUsedConstantsAsSet`, and recursor rules; exact counter syntax, deduplicated allowed-axiom lists, unique marker, and unique guard/summary prefixes enforced by `tools/verify_release.py`, covered by 48 parser unit tests and 3 isolated negative export tests in [`tests/`](../tests/)), `audited_paper_declarations = 38` (exact bidirectional set match with zero missing/duplicate/extra names), strictly `[propext, Classical.choice, Quot.sound]`, zero `unsafe`/`opaque`/`axiom`/`@[extern]`/`@[implemented_by]`/hand-written `partial` declarations.
- **Kernel replay**: `LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`, exit code 0 (replays all replayable declarations across all 18 modules; per Lean's `Lean/Replay.lean`, replay skips the 3 compiler-generated `._unsafe_rec` runtime helpers).

## Reproducing verification

Run [`tools/verify_release.py`](../tools/verify_release.py) from the repository root after fetching Mathlib's olean cache (`lake exe cache get`):

```bash
python3 tools/verify_release.py --receipt /tmp/gsc-receipt.json
```

A valid run ends with `RELEASE_VERIFICATION_PASSED` (exit code 0) and produces a receipt whose `sources.inventory_sha256`, `sources.audit_lean_sha256`, `sources.statement_check_lean_sha256`, and `sources.verify_release_py_sha256` match [`docs/validation-2026-12-21.json`](validation-2026-12-21.json).
