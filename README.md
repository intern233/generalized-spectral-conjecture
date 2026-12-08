# Primitive representatives of shift equivalence classes over real subrings

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *Primitive representatives of shift equivalence classes over real subrings* and its complete, self-contained Lean 4 formalization of the Boyle–Handelman Generalized Spectral Conjecture (GSC) in both its weak (shift equivalence) and strong (strong shift equivalence) forms over every unital subring $S \subset \mathbb{R}$.

Every numbered theorem, proposition, lemma, and concrete realization certificate in the paper is formalized across 18 Lean 4 modules (28,394 lines of Lean code; 2,766 audited project-owned declarations; 27 canonical declarations exported in [`GeneralizedSpectralConjecture/PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean)). The entire library compiles cleanly under `warningAsError = true` (`lake --wfail build`) with zero occurrences of `sorry`, `admit`, custom `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `implemented_by`, or `extern`, and every declaration reduces strictly to Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Formalization status and verification record](docs/FORMALIZATION_STATUS.md)

## Background and paper

Boyle and Handelman (*The spectra of nonnegative matrices via symbolic dynamics*, *Ann. of Math.* **133** (1991), p. 253) formulated the Generalized Spectral Conjecture, asking when a finite square matrix $B$ over a unital subring $S \subset \mathbb{R}$ is shift equivalent (or strongly shift equivalent) over $S$ to a primitive matrix over $S$. Kim, Ormes, and Roush (*J. Amer. Math. Soc.* **13** (2000), 773–806) resolved the ordinary integer spectral conjecture for nonzero spectra, whereas Boyle and Schmieding (*Groups and Graphs, Designs and Dynamics*, LMS Lecture Note Ser. 491, 2024, Section 4.11) posed weak and strong GSC separately and highlighted the integral quadratic case as Problem 4.11.6.

The paper proves necessity and sufficiency of Theorem 1.1 for both weak and strong shift equivalence over every unital real subring $S \subset \mathbb{R}$, gives an independent direct quadratic proof with an explicit $\le 9L + 27$ ($O(\sqrt{b}\log(2b))$) size bound (Section 7), and establishes exact examples and realization certificates separating spectral from shift-equivalence realization (Section 8).

| File | Contents |
| --- | --- |
| [Paper PDF](paper/generalized-spectral-conjecture.pdf) | Complete paper with Appendix A Lean correspondence, 19 pages |
| [LaTeX source](paper/generalized-spectral-conjecture.tex) | Source of the paper |

## Main statements and scope

All `PaperStatements.*` declarations below are in namespace `GeneralizedSpectralConjecture.PaperStatements` ([`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean)).

| Paper item | Formal declaration | Module and scope |
| --- | --- | --- |
| Theorem 1.1 (sufficiency) | `PaperStatements.theorem_1_1_sufficiency`, `PaperStatements.theorem_1_1_integer_sufficiency` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) — Weak & strong GSC over all unital $S \subset \mathbb{R}$ and over $\mathbb{Z}$. |
| Theorem 1.1 (necessity & iff) | `PaperStatements.theorem_1_1_necessity`, `PaperStatements.theorem_1_1_iff`, `PaperStatements.theorem_1_1_integer_iff` | [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) — Perron–Frobenius dominance, trace/Möbius necessity, and full equivalence. |
| Proposition 2.1 | `PaperStatements.proposition_2_1_dense`, `PaperStatements.proposition_2_1_integer` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — Scalar rational renewal series $R_* = 1 - p/D$ with simple dominant pole $\delta$. |
| Lemma 2.2 | `PaperStatements.lemma_2_2_scalar_peeling` | [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) — Finite polynomial-tail decomposition across the $m$ factors of $D$. |
| Proposition 3.1 | `PaperStatements.proposition_3_1_polynomial_normalization` | [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — Polynomial unimodular pencil approximation $P_L = U_L (I - tB) V_L \to \operatorname{diag}(p, 1, \ldots, 1)$. |
| Lemmas 3.2 & 3.3 | `PaperStatements.lemma_3_2_integer_unit_interpolation`, `PaperStatements.lemma_3_3_integer_two_entry` | [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean), [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) — Zero-free holomorphic integer-coefficient interpolation and two-entry reduction. |
| Lemmas 4.1 & 5.1 | `PaperStatements.lemma_4_1_graph_mixing`, `PaperStatements.lemma_5_1_graph_assembly` | [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) — Unimodular mixing $T$ and shared auxiliary-stage weighted delay graph. |
| Proposition 6.1 & Lemma 6.2 | `PaperStatements.proposition_6_1_graph_module`, `PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule`, `PaperStatements.strongShiftEquivalent_of_elemPolyEquiv` | [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean), [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean), [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) — Laurent/polynomial presentation preservation, dimension-module criterion, and self-contained Higman lift to strong shift equivalence. |
| Propositions 7.1 & 7.2 | `PaperStatements.proposition_7_1_quadratic_direct`, `PaperStatements.proposition_7_2_quadratic_size_bound` | [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) — Direct $2 \times 2$ integral proof (Problem 4.11.6) and explicit $\le 9L + 27$ size bound. |
| Propositions 8.1, 8.2, 8.3 & optimal witnesses | `PaperStatements.proposition_8_1_order_three_family`, `PaperStatements.proposition_8_2_rank_two_trace_bound`, `PaperStatements.example_bh1993_optimal_order4`, `PaperStatements.proposition_8_3_minimum_order_four_family`, `PaperStatements.example_M_optimal_order3` | [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) — Spectral vs. shift-equivalence order separations, rank-two trace bound, optimal order-4 realization of 1993 $B_0$, infinite order-4 family, and optimal order-3 realization of $M$. |
| Concrete kernel certificates (Section 8) | `PaperStatements.example_uniform_family_order31`, `PaperStatements.example_M_order31_from_family`, `PaperStatements.example_forward_diag8_J2_order33`, `PaperStatements.example_nonfield_Z_sqrt2_half_order20` | [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) — Uniform order-31 family $B_{u,v}$ ($u,v \ge 3$), order-31 $M$, forward order-33 $\operatorname{diag}(8, J_2(-1))$, and order-20 nonfield certificate over $\mathbb{Z}[\sqrt{2}, 1/2]$. |

### Self-contained strong shift equivalence

In the formalization, strong shift equivalence over every unital real subring $S \subset \mathbb{R}$ is proved directly without invoking external classification theorems: the graph construction yields an elementary polynomial equivalence over $S[t]$ between $(I - tA) \oplus I$ and $(I - tB) \oplus I$, and [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) (`strongShiftEquivalent_of_elemPolyEquiv`) lifts any such elementary polynomial equivalence directly to strong shift equivalence over $S$ via Higman linearization and commutator factorization.

## Module architecture

| Module | Lines | Role |
| --- | ---: | --- |
| [`GeneralizedSpectralConjecture.lean`](GeneralizedSpectralConjecture.lean) | 30 | Root barrel importing all 17 submodules |
| [`Defs.lean`](GeneralizedSpectralConjecture/Defs.lean) | 345 | Core definitions (`IsPrimitive`, `ShiftEquivalent`, `StrongShiftEquivalent`, `SatisfiesGSC`) |
| [`SubringDichotomy.lean`](GeneralizedSpectralConjecture/SubringDichotomy.lean) | 672 | Unital subring dichotomy ($S = \mathbb{Z}$ vs. dense in $\mathbb{R}$) and $\rho = 1$ idempotent edge case |
| [`ShiftEquivAlgebra.lean`](GeneralizedSpectralConjecture/ShiftEquivAlgebra.lean) | 1,228 | Dimension module $\mathcal{D}_C$ and Lemma 6.2 |
| [`WeightedSeries.lean`](GeneralizedSpectralConjecture/WeightedSeries.lean) | 1,132 | Weighted power-series norm $\|\cdot\|_\beta$ and partial-fraction bounds |
| [`StrongShiftEquiv.lean`](GeneralizedSpectralConjecture/StrongShiftEquiv.lean) | 2,047 | Elementary polynomial equivalence and Higman linearization bridge to strong shift equivalence |
| [`ScalarRenewal.lean`](GeneralizedSpectralConjecture/ScalarRenewal.lean) | 2,756 | Proposition 2.1 (dense & $\mathbb{Z}$) and Lemma 2.2 (scalar peeling) |
| [`HolomorphicRing.lean`](GeneralizedSpectralConjecture/HolomorphicRing.lean) | 1,335 | Analytic ring $\mathcal{A}_r(S)$, Cauchy truncation, and matrix pencil norm convergence |
| [`DenseNormalization.lean`](GeneralizedSpectralConjecture/DenseNormalization.lean) | 1,800 | Real block-triangularization, $\mathrm{SL}_\ell(S)$ density approximation, Schur complement diagonalization |
| [`IntegerInterpolation.lean`](GeneralizedSpectralConjecture/IntegerInterpolation.lean) | 3,162 | Lemma 3.2 (zero-free holomorphic integer-coefficient unit interpolation on the open unit disk) |
| [`IntegerNormalization.lean`](GeneralizedSpectralConjecture/IntegerNormalization.lean) | 2,189 | Lemma 3.3 (two-entry reduction), integral pencil normalization, and Proposition 3.1 |
| [`GraphAssembly.lean`](GeneralizedSpectralConjecture/GraphAssembly.lean) | 2,032 | Lemmas 4.1 & 5.1, weighted delay graph construction, edge subdivision, and primitivity |
| [`MainTheorem.lean`](GeneralizedSpectralConjecture/MainTheorem.lean) | 1,817 | Proposition 6.1 and Theorem 1.1 sufficiency (weak & strong GSC over all unital $S \subset \mathbb{R}$ and $\mathbb{Z}$) |
| [`Necessity.lean`](GeneralizedSpectralConjecture/Necessity.lean) | 1,689 | Perron–Frobenius spectral dominance, Möbius inversion on walks, and Theorem 1.1 necessity & iff |
| [`QuadraticDirect.lean`](GeneralizedSpectralConjecture/QuadraticDirect.lean) | 2,830 | Propositions 7.1 & 7.2 (direct quadratic proof and explicit $\le 9L + 27$ size bound) |
| [`Examples.lean`](GeneralizedSpectralConjecture/Examples.lean) | 1,294 | Propositions 8.1, 8.2, 8.3, 1993 $B_0$ optimal order-4, and benchmark $M$ optimal order-3 |
| [`ConcreteCertificates.lean`](GeneralizedSpectralConjecture/ConcreteCertificates.lean) | 1,923 | Kernel-checked order-31 ($B_{u,v}$, $M$), order-33 ($\operatorname{diag}(8, J_2(-1))$), and order-20 ($\mathbb{Z}[\sqrt{2}, 1/2]$) certificates |
| [`PaperStatements.lean`](GeneralizedSpectralConjecture/PaperStatements.lean) | 113 | Canonical 27-declaration export matching Appendix A of the paper |
| **Total (18 modules)** | **28,394** | **2,766 audited project-owned declarations** |

## Reproduce the build and audits

The environment is pinned to Lean `4.33.1` (`leanprover/lean4:v4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).

```bash
git clone https://github.com/intern233/generalized-spectral-conjecture.git
cd generalized-spectral-conjecture
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
```

[`tools/verify_release.py`](tools/verify_release.py) checks:
1. **Source inventory & import closure** against [`source_inventory.json`](source_inventory.json) (all 18 modules, SHA-256 digests, byte/line counts, pinned toolchain, `lakefile.toml`, `lake-manifest.json`, and `tools/Audit.lean`).
2. **Comment- and string-stripped lexical scan** asserting zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `implemented_by`, `extern`, `sorryAx`, `ofReduceBool`, or `trustCompiler`.
3. **Strict compilation**: `lake --wfail build` with `warningAsError = true` in [`lakefile.toml`](lakefile.toml).
4. **Module-ownership three-axiom audit**: `lake env lean -DwarningAsError=true tools/Audit.lean`, verifying all 2,766 project-owned declarations across all 18 modules and all 27 canonical `PaperStatements.*` declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`.

The server verification receipt is recorded in [`docs/validation-2026-12-09.json`](docs/validation-2026-12-09.json).

## License

Released under the [Apache 2.0 License](LICENSE). Third-party dependencies retain their respective licenses.
