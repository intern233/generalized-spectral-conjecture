# Primitive representatives of shift equivalence classes over real subrings

**English** | [简体中文](README.zh-CN.md)

Mingfang Ji, Tao Xie and Wei Yang prove the weak and strong forms of the Boyle–Handelman Generalized Spectral Conjecture over every unital subring of $\mathbb R$. The [paper](paper/generalized-spectral-conjecture.pdf) constructs a primitive representative in the prescribed shift equivalence class and proves strong shift equivalence for that same representative.

The [Lean 4 formalization](GeneralizedSpectralConjecture/PaperStatements.lean) uses Mathlib. Its 18 modules cover the main theorem in both directions, the supporting results, the quadratic order bound and the examples described in Appendix A. The library exposes 38 canonical statements. Two [additional proofs](extra/ExactExtras.lean) establish exact numerical claims in Section 8. See the [statement map and verification record](docs/FORMALIZATION_STATUS.md) for the scope of each check.

## Background and paper

Boyle and Handelman posed the generalized spectral problem for shift equivalence in 1991 and 1993. Boyle recorded the strong form in 1993. Kim, Ormes and Roush solved the ordinary integer spectral problem in 2000. Boyle and Schmieding discuss the generalized conjectures in [Section 4.5.11 of the published chapter](https://doi.org/10.1017/9781009465939.005). The integral quadratic problem is Problem 4.11.6 in [their preprint](https://arxiv.org/pdf/2006.01051v3#page=61).

Theorem 1.1 gives necessary and sufficient conditions for both forms. Section 7 gives a direct quadratic construction with an $O(\sqrt b\log(2b))$ order bound, where $b$ is the absolute determinant. Section 8 gives examples in which the minimum order depends on the integral shift equivalence class even for a fixed spectrum.

| File | Contents |
| --- | --- |
| [Paper PDF](paper/generalized-spectral-conjecture.pdf) | Paper by Ji, Xie and Yang with the Lean correspondence in Appendix A |
| [LaTeX source](paper/generalized-spectral-conjecture.tex) | Standalone pdfLaTeX source |
| [Additional proofs and checks](extra/) | Exact minimum, hub determinants and comparison of explicit witnesses with Lean tables |
| [Supplementary scripts](supplementary/checks/) | Archival Python numerical/algebraic spot-check and diagnostic scripts |
| [Regression tests](tests/) | Parser unit tests (48 cases) and 3-case isolated export-guard negative tests |

## Main statements and scope

All `PaperStatements.*` declarations below are in namespace `GeneralizedSpectralConjecture.PaperStatements` ([`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean)).

| Paper item | Formal declaration | Module and scope |
| --- | --- | --- |
| Theorem 1.1 (sufficiency) | `PaperStatements.theorem_1_1_sufficiency`, `PaperStatements.theorem_1_1_integer_sufficiency` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) — Weak & strong GSC over all unital $S \subset \mathbb{R}$ and over $\mathbb{Z}$. |
| Theorem 1.1 (necessity & iff) | `PaperStatements.theorem_1_1_necessity`, `PaperStatements.theorem_1_1_iff`, `PaperStatements.theorem_1_1_integer_iff` | [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) — Perron–Frobenius dominance, trace/Möbius necessity, and full equivalence. |
| Proposition 2.1 | `PaperStatements.proposition_2_1_dense`, `PaperStatements.proposition_2_1_integer` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — Scalar rational renewal series $R_* = 1 - p/D$ with simple dominant pole $\delta$. |
| Lemma 2.2 | `PaperStatements.lemma_2_2_scalar_peeling` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — Finite polynomial-tail decomposition across the $m$ factors of $D$. |
| Proposition 3.1 | `PaperStatements.proposition_3_1_polynomial_normalization_seq`, `PaperStatements.proposition_3_1_polynomial_normalization` | [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — Literal `Tendsto` sequence & $\varepsilon$-form unimodular pencil approximation $P_L = U_L (I - tB) V_L \to \operatorname{diag}(p, 1, \ldots, 1)$. |
| Lemmas 3.2 & 3.3 | `PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet`, `PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk`, `PaperStatements.lemma_3_2_integer_unit_interpolation`, `PaperStatements.lemma_3_3_integer_two_entry` | [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean), [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — Zero-free holomorphic integer-coefficient interpolation on the full open unit disk $\mathbb{D}$ (and closed subdisks $\mathcal{A}_r(\mathbb{Z})$) and two-entry reduction. |
| Lemmas 4.1 & 5.1 | `PaperStatements.lemma_4_1_graph_mixing_eventually`, `PaperStatements.lemma_4_1_graph_mixing`, `PaperStatements.lemma_5_1_graph_assembly_abstract`, `PaperStatements.lemma_5_1_graph_assembly` | [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) — Unimodular mixing matrix $T$ (literal `∀ᶠ L` sequence & witness) and shared auxiliary chain weighted delay graph assembly (abstract coefficient-level form & bundled form). |
| Propositions 6.1, 6.3 & Lemma 6.2 | `PaperStatements.proposition_6_1_graph_module_privatePath`, `PaperStatements.proposition_6_1_graph_module`, `PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule`, `PaperStatements.strongShiftEquivalent_of_elemPolyEquiv` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean), [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean), [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) — Presentation preservation on same-order `GraphMixingData` retaining `hK_def` (private-path & shared-suffix), dimension module criterion, and self-contained Higman lift from `IsElemPoly` to strong shift equivalence. |
| Propositions 7.1 & 7.2 | `PaperStatements.proposition_7_1_quadratic_direct`, `PaperStatements.proposition_7_2_quadratic_size_bound`, `PaperStatements.proposition_7_2_quadratic_asymptotic_bound` | [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) — Direct $2 \times 2$ integral proof (Problem 4.11.6), explicit $\le 9L + 27$ bound, and explicit asymptotic $O(\sqrt{b}\log(2b))$ bound. |
| Propositions 8.1, 8.2, 8.3 & optimal witnesses | `PaperStatements.proposition_8_1_order_three_family`, `PaperStatements.proposition_8_1_order_three_all_mod3`, `PaperStatements.proposition_8_2_rank_two_trace_bound`, `PaperStatements.example_bh1993_optimal_order4`, `PaperStatements.proposition_8_3_minimum_order_four_family`, `PaperStatements.example_M_optimal_order3` | [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) — Spectral-vs-SE separation ($h = 9q + 5$ and general $h \equiv 2 \pmod 3$), rank-two trace bound ($M \le d + 2 \le \operatorname{tr} B + 2$), 1993 $B_0$ optimal order 4 ($\min_{i,j}(A_0^3)_{ij}=2$ & minimality lower bounds), minimum-order-4 infinite family (with explicit $X, Y$ and all four lag-2 equations), and benchmark $M$ optimal order 3. |
| Concrete kernel certificates (Section 8) | `PaperStatements.example_uniform_family_order31`, `PaperStatements.example_B33_order31_lag29`, `PaperStatements.example_B313_order31_lag29`, `PaperStatements.example_M_order31_from_family`, `PaperStatements.example_forward_diag8_J2_order33`, `PaperStatements.example_nonfield_Z_sqrt2_half_order20`, `PaperStatements.example_laurent_two_hub_two_stage_order23` | [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) — Explicit canonical order-31 `fam31Mat` ($B_{u,v}$) with lag-29 SE certificates for $B_{3,3}$, $B_{3,13}$, and $M$ (with $A = \mathrm{fam31Mat}\,3\,3$ having 67 nonzero entries and $I + A$ having integral Smith normal form $\operatorname{diag}(1^{[29]}, 3, 3)$); explicit canonical order-33 $A = \mathrm{fwd33Mat}$ ($\operatorname{diag}(8, J_2(-1))$, 102 nonzero entries of $A$, exact `charpoly`, integral Smith normal form $\operatorname{diag}(1^{[31]}, 9, 0)$ of $I + A$, rational nullities $1$ of $I + A$ and $2$ of $(I + A)^k$ for $k \ge 2$, and lag-21 SE); order-20 nonfield $\mathbb{Z}[\sqrt{2}, 1/2]$ ($\neg\mathrm{IsField}$, explicit $B$, Jordan blocks 2,1,1 for both $B$ and $A$, $\det P = 2^{28}$ via denominator-cleared PLU identity, SSE & lag-3 SE); and 23-vertex two-hub Laurent chain ($A^{11} > 0$, $\det C_{23} = 1$). |

### Strong shift equivalence over the original ring

Section 6 eliminates the paths and auxiliary stages by polynomial operations over $S[t]$. The proof of Proposition 6.3 in [StrongShiftEquiv.lean](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) then converts stable elementary equivalence of the matrix pencils into strong shift equivalence over $S$. For the underlying correspondence see [Boyle and Schmieding, Theorem 7.2 in the preprint](https://arxiv.org/pdf/1501.04695v2#page=36). The proposition here allows invertible constant matrices among the generators.

## Module architecture

| Module | Lines | Role |
| --- | ---: | --- |
| [`GeneralizedSpectralConjecture.lean`](GeneralizedSpectralConjecture.lean) | 30 | Root barrel importing all 17 submodules |
| [`Defs.lean`](GeneralizedSpectralConjecture/Defs.lean) | 345 | Core definitions (`IsPrimitive`, `ShiftEquivalent`, `StrongShiftEquivalent`, `HasDominantSimplePositiveEigenvalue`, `DenseTraceCondition`, `IntegerTraceCondition`) |
| [`SubringDichotomy.lean`](GeneralizedSpectralConjecture/SubringDichotomy.lean) | 672 | Unital subring dichotomy ($S = \mathbb{Z}$ vs. dense in $\mathbb{R}$) and $\rho = 1$ idempotent edge case |
| [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean) | 1,228 | Dimension module $\mathcal{D}_C$ and Lemma 6.2 |
| [`WeightedSeries.lean`](GeneralizedSpectralConjecture/WeightedSeries.lean) | 1,132 | Weighted power-series norm $\|\cdot\|_\beta$ and partial-fraction bounds |
| [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) | 2,047 | Elementary polynomial equivalence and Higman linearization bridge to strong shift equivalence |
| [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) | 2,756 | Proposition 2.1 (dense & $\mathbb{Z}$) and Lemma 2.2 (scalar peeling) |
| [`HolomorphicRing.lean`](GeneralizedSpectralConjecture/HolomorphicRing.lean) | 1,358 | Analytic ring $\mathcal{A}_r(S)$, Cauchy truncation sequence (`Tendsto`), and matrix pencil norm convergence |
| [`DenseNormalization.lean`](GeneralizedSpectralConjecture/DenseNormalization.lean) | 1,800 | Real block-triangularization, $\mathrm{SL}_\ell(S)$ density approximation, Schur complement diagonalization |
| [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean) | 3,516 | Lemma 3.2 (open-unit-disk zero-free holomorphic integer-coefficient unit interpolation & $\mathcal{A}_r(\mathbb{Z})$ corollary) |
| [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) | 2,211 | Lemma 3.3 (two-entry reduction), integral pencil normalization, and Proposition 3.1 (literal `Tendsto` sequence & $\varepsilon$-form) |
| [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) | 2,455 | Lemmas 4.1 & 5.1 (including abstract coefficient-level Lemma 5.1), weighted delay graph construction, edge subdivision, and primitivity |
| [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) | 2,538 | Proposition 6.1 and Theorem 1.1 sufficiency (weak & strong GSC over all unital $S \subset \mathbb{R}$ and $\mathbb{Z}$) |
| [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) | 1,689 | Perron–Frobenius spectral dominance, Möbius inversion on walks, and Theorem 1.1 necessity & iff |
| [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) | 2,935 | Propositions 7.1 & 7.2 (direct quadratic proof, explicit $\le 9L + 27$ bound, and asymptotic $O(\sqrt{b}\log(2b))$ bound) |
| [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) | 1,447 | Propositions 8.1 ($h = 9q + 5$ and all positive $h \equiv 2 \pmod 3$), 8.2 ($M \le d + 2 \le \operatorname{tr} B + 2$), 8.3 (explicit $X, Y$ & lag-2), 1993 $B_0$ optimal order-4, and benchmark $M$ optimal order-3 |
| [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) | 5,948 | Kernel-checked explicit `fam31Mat` ($B_{u,v}$ + lag-29 for $B_{3,3}, B_{3,13}, M$, plus 67 nnz & integral SNF for $B_{3,3}$), explicit `fwd33Mat` (SNF, nullities $1, 2$, lag-21), order-20 ($\mathbb{Z}[\sqrt{2}, 1/2]$), and order-23 Laurent chain certificates |
| [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) | 146 | Canonical 38-declaration export matching Appendix A of the paper |
| **Total (18 modules)** | **34,253** | **3,538 audited project-owned declarations (3,001 theorem proof bodies)** |

## Reproduce the build and audits

The environment is pinned to Lean `4.33.1` (`leanprover/lean4:v4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```bash
git clone https://github.com/intern233/generalized-spectral-conjecture.git
cd generalized-spectral-conjecture
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false extra/ExactExtras.lean
```

[`tools/verify_release.py`](tools/verify_release.py) checks:
1. **Source inventory & import closure** against [`source_inventory.json`](source_inventory.json) (all 18 modules, SHA-256 digests, byte/line counts, pinned toolchain, `lakefile.toml`, `lake-manifest.json`, `tools/Audit.lean`, `tools/StatementCheck.lean`, and `tools/verify_release.py`).
2. **Comment- and string-stripped lexical scan** across all 20 Lean files (18 project modules + `tools/StatementCheck.lean` + `tools/Audit.lean`) asserting 0 policy violations (zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `implemented_by`, `extern`, `sorryAx`, `ofReduceBool`, or `trustCompiler` across all 18 library modules and `tools/StatementCheck.lean`, with `.partial` exempted in `tools/Audit.lean` where it appears solely in the safety-enum pattern match).
3. **Strict compilation**: `lake --wfail build` with `warningAsError = true` in [`lakefile.toml`](lakefile.toml).
4. **Explicit-restatement, `Meta.isDefEq` & live-export statement-type check**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/StatementCheck.lean`, checking all 38 canonical `PaperStatements.*` declarations against explicit restatements by universe-aligned full-type `Meta.isDefEq` equality (`STATEMENT_CHECK_DEFEQ_PASSED 38`) while structurally enumerating `env.constants.map₁` via `Name.isPrefixOf` and `!isPrivateName` (covering nested and underscore-prefixed public names while excluding private declarations) to enforce an exact bidirectional set match (`STMT_EXPORTS ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`), with exact marker, signature-line, and unique guard-line validation in `tools/verify_release.py`.
5. **Module-ownership three-axiom audit & live export guard**: `lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false tools/Audit.lean`, structurally enumerating `env.constants.map₁` via `Name.isPrefixOf` and `!isPrivateName` to verify the exact live `PaperStatements.*` public export set (`ACTUAL 38 EXPECTED 38 MISSING [] EXTRA []`, zero missing/duplicate/extra names, with exact counter, axiom-list, unique marker, and unique guard/summary-line validation in `tools/verify_release.py`) and checking that all 3,538 project-owned declarations across all 18 modules (including all 3,001 theorem proof bodies via `ConstantInfo.getUsedConstantsAsSet` and recursor rules; zero `@[extern]`/`@[implemented_by]`/hand-written `partial`; exact parsed `compiler_partial_aux = 3 (self_edges=3, nonself_refs=0)` for the 3 compiler-generated `._unsafe_rec` runtime helpers) and all 38 canonical `PaperStatements.*` declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.
6. **Kernel replay**: `LEAN_NUM_THREADS=2 lake env leanchecker -v GeneralizedSpectralConjecture`, replaying all replayable declarations across all 18 modules (per Lean's `Lean/Replay.lean`, kernel replay skips the 3 runtime `._unsafe_rec` helpers).

The [release receipt](docs/validation-2026-12-30.json) covers the 18 library modules. The final command checks [ExactExtras.lean](extra/ExactExtras.lean) separately. Both additional theorems report only `propext`, `Classical.choice` and `Quot.sound`.

### Optional checks of the explicit matrices

From the repository root, use a Python environment with assertions enabled.

```bash
python3 -m pip install -r supplementary/checks/requirements.txt
python3 -B extra/witnesses.py
PYTHONPATH="$PWD/supplementary/checks" python3 -B extra/bridge.py GeneralizedSpectralConjecture/ConcreteCertificates.lean
```

The first script checks the order-20 and order-23 matrices. The second checks the reconstructed intertwiners for both order-31 cases and the order-33 case. These comparisons supplement the Lean proofs.

## License

Released under the [Apache 2.0 License](LICENSE). Third-party dependencies retain their respective licenses.
