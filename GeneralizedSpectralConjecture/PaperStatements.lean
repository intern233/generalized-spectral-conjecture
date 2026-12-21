/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeneralizedSpectralConjecture.Necessity
import GeneralizedSpectralConjecture.Examples
import GeneralizedSpectralConjecture.ConcreteCertificates

/-!
# Paper-Indexed Theorem Export (`PaperStatements`)

This module re-exports every numbered theorem, proposition, lemma, and concrete certificate from
the paper under canonical `PaperStatements.*` aliases, matching Appendix A of the accompanying
paper one-to-one (38 canonical declarations).
-/

namespace GeneralizedSpectralConjecture.PaperStatements

/-! ### Section 1: Main Theorem (Generalized Spectral Conjecture) -/

/-- **Theorem 1.1 (Sufficiency, Weak & Strong GSC over all unital real subrings `S ⊆ ℝ`)**. -/
abbrev theorem_1_1_sufficiency := @GeneralizedSpectralConjecture.theorem_1_1_generalized_spectral_conjecture

/-- **Theorem 1.1 (Sufficiency over `ℤ`, explicit integral matrix formulation)**. -/
abbrev theorem_1_1_integer_sufficiency := @GeneralizedSpectralConjecture.theorem_1_1_integer_gsc

/-- **Theorem 1.1 (Necessity over all unital real subrings `S ⊆ ℝ`)**. -/
abbrev theorem_1_1_necessity := @GeneralizedSpectralConjecture.theorem_1_1_necessity

/-- **Theorem 1.1 (Complete Necessary and Sufficient Equivalence over all unital real subrings `S ⊆ ℝ`)**. -/
abbrev theorem_1_1_iff := @GeneralizedSpectralConjecture.theorem_1_1_iff

/-- **Theorem 1.1 (Complete Necessary and Sufficient Equivalence over `ℤ`)**. -/
abbrev theorem_1_1_integer_iff := @GeneralizedSpectralConjecture.theorem_1_1_integer_iff

/-! ### Section 2: Scalar Renewal Series and Peeling -/

/-- **Proposition 2.1 (Scalar renewal series, dense subring case `S ≠ ℤ`)**. -/
abbrev proposition_2_1_dense := @GeneralizedSpectralConjecture.proposition_2_1_scalar_renewal_dense

/-- **Proposition 2.1 (Scalar renewal series, integer case `S = ℤ`)**. -/
abbrev proposition_2_1_integer := @GeneralizedSpectralConjecture.proposition_2_1_scalar_renewal_int

/-- **Lemma 2.2 (Finite polynomial tails / scalar peeling)**. -/
abbrev lemma_2_2_scalar_peeling := @GeneralizedSpectralConjecture.lemma_2_2_scalar_peeling

/-! ### Section 3: Polynomial Normalization of a Matrix Pencil -/

/-- **Proposition 3.1 (Exact `Tendsto` sequence form: `U_L (I - tB) V_L → diag(p, 1, ..., 1)`)**. -/
abbrev proposition_3_1_polynomial_normalization_seq := @GeneralizedSpectralConjecture.proposition_3_1_polynomial_normalization_seq

/-- **Proposition 3.1 (Quantitative `ε`-approximation form)**. -/
abbrev proposition_3_1_polynomial_normalization := @GeneralizedSpectralConjecture.proposition_3_1_polynomial_normalization

/-- **Lemma 3.2 (Literal point-set / conjugation-compatible Taylor-jet formulation on `Metric.ball 0 1`)**. -/
abbrev lemma_3_2_integer_unit_interpolation_pointSet := @GeneralizedSpectralConjecture.lemma_3_2_integer_unit_interpolation_pointSet

/-- **Lemma 3.2 (Exact open-unit-disk real-polynomial form on `Metric.ball 0 1`)**. -/
abbrev lemma_3_2_integer_unit_interpolation_openUnitDisk := @GeneralizedSpectralConjecture.lemma_3_2_integer_unit_interpolation_openUnitDisk

/-- **Lemma 3.2 (Closed-subdisk `DiskRing r ⊥` corollary)**. -/
abbrev lemma_3_2_integer_unit_interpolation := @GeneralizedSpectralConjecture.lemma_3_2_integer_unit_interpolation

/-- **Lemma 3.3 (Integer two-entry normalization)**. -/
abbrev lemma_3_3_integer_two_entry := @GeneralizedSpectralConjecture.lemma_3_3_integer_two_entry

/-! ### Sections 4–6: Graph Mixing, Shared Assembly, and Laurent Presentation -/

/-- **Lemma 4.1 (Nonnegative matrix of return series, literal full-sequence `∀ᶠ L` form)**. -/
abbrev lemma_4_1_graph_mixing_eventually := @GeneralizedSpectralConjecture.lemma_4_1_graph_mixing_eventually

/-- **Lemma 4.1 (Nonnegative matrix of return series, bundled `GraphMixingData` witness)**. -/
abbrev lemma_4_1_graph_mixing := @GeneralizedSpectralConjecture.lemma_4_1_graph_mixing

/-- **Lemma 5.1 (Shared set of auxiliary vertices, abstract coefficient-level form)**. -/
abbrev lemma_5_1_graph_assembly_abstract := @GeneralizedSpectralConjecture.lemma_5_1_graph_assembly_abstract

/-- **Lemma 5.1 (Shared set of auxiliary vertices, bundled `GraphMixingData` form)**. -/
abbrev lemma_5_1_graph_assembly := @GeneralizedSpectralConjecture.lemma_5_1_graph_assembly

/-- **Proposition 6.1 (Preserving the Laurent presentation, literal private-path subdivision)**. -/
abbrev proposition_6_1_graph_module_privatePath := @GeneralizedSpectralConjecture.proposition_6_1_graph_module_privatePath

/-- **Proposition 6.1 (Preserving the Laurent presentation, destination-suffix sharing)**. -/
abbrev proposition_6_1_graph_module := @GeneralizedSpectralConjecture.proposition_6_1_graph_module

/-- **Lemma 6.2 (Shift equivalence from dimension module isomorphism)**. -/
abbrev lemma_6_2_shiftEquivalent_of_dimModule := @GeneralizedSpectralConjecture.DimensionModule.lemma_6_2_shiftEquivalent_of_dimModule_equiv

/-- **Higman–polynomial bridge (`strongShiftEquivalent_of_elemPolyEquiv`)**:
elementary polynomial equivalence over `R[t]` implies strong shift equivalence over `R`. -/
abbrev strongShiftEquivalent_of_elemPolyEquiv := @GeneralizedSpectralConjecture.strongShiftEquivalent_of_elemPolyEquiv

/-! ### Section 7: Direct Proof and Size Bound for `2 × 2` Integral Matrices -/

/-- **Proposition 7.1 (Direct proof for `2 × 2` integral matrices)**. -/
abbrev proposition_7_1_quadratic_direct := @GeneralizedSpectralConjecture.proposition_7_1_quadratic_direct

/-- **Proposition 7.2 (Explicit `≤ 9 L + 27` size bound in the quadratic case)**. -/
abbrev proposition_7_2_quadratic_size_bound := @GeneralizedSpectralConjecture.proposition_7_2_quadratic_size_bound

/-- **Proposition 7.2 (Explicit asymptotic `O(√|det A| log(2 |det A|))` size bound)**. -/
abbrev proposition_7_2_quadratic_asymptotic_bound := @GeneralizedSpectralConjecture.proposition_7_2_quadratic_asymptotic_bound

/-! ### Section 8: Exact Examples, Obstructions, and Realization Certificates -/

/-- **Proposition 8.1 (Order-3 vs order-2 spectral-versus-SE separation family `B_h`, `h = 9q + 5`)**. -/
abbrev proposition_8_1_order_three_family := @GeneralizedSpectralConjecture.proposition_8_1_order_three_family

/-- **Proposition 8.1 (General `h ≡ 2 (mod 3)` order-3 minimality remark)**. -/
abbrev proposition_8_1_order_three_all_mod3 := @GeneralizedSpectralConjecture.proposition_8_1_order_three_all_mod3

/-- **Proposition 8.2 (Rank-two trace bound `M ≤ d + 2 ≤ tr B + 2`, with intermediate inequalities exposed)**. -/
abbrev proposition_8_2_rank_two_trace_bound := @GeneralizedSpectralConjecture.proposition_8_2_rank_two_trace_bound

/-- **Historical 1993 example (`B₀ = !![2, 3; 3, -1]`, optimal order 4 with minimality lower bounds)**. -/
abbrev example_bh1993_optimal_order4 := @GeneralizedSpectralConjecture.example_bh1993_optimal_order4

/-- **Proposition 8.3 (Infinite family of minimum order 4, with explicit lag-2 intertwiners `X, Y` and all four equations)**. -/
abbrev proposition_8_3_minimum_order_four_family := @GeneralizedSpectralConjecture.proposition_8_3_minimum_order_four_family

/-- **Benchmark matrix `M = !![3, 5; 7, -2]` (optimal order 3)**. -/
abbrev example_M_optimal_order3 := @GeneralizedSpectralConjecture.example_M_optimal_order3

/-- **Uniform order-31 family (`B_{u,v} = !![2, u; v, -1]`, `u, v ≥ 3`) on explicit `fam31Mat u v`**. -/
abbrev example_uniform_family_order31 := @GeneralizedSpectralConjecture.example_uniform_family_order31

/-- **Order-31 lag-29 certificate for Boyle–Handelman's 1993 matrix `B_{3,3} = !![2, 3; 3, -1]` on `fam31Mat 3 3`**. -/
abbrev example_B33_order31_lag29 := @GeneralizedSpectralConjecture.example_B33_order31_lag29

/-- **Order-31 lag-29 certificate for `B_{3,13} = !![2, 3; 13, -1]` on `fam31Mat 3 13`**. -/
abbrev example_B313_order31_lag29 := @GeneralizedSpectralConjecture.example_B313_order31_lag29

/-- **Order-31 realization and lag-29 certificate for benchmark `M` on `fam31Mat 3 13` via `SL_2(ℤ)` conjugacy**. -/
abbrev example_M_order31_from_family := @GeneralizedSpectralConjecture.example_M_order31_from_family

/-- **Forward order-33 certificate (`diag(8, J_2(-1))`) on explicit `fwd33Mat`: 102 nnz, SNF `diag(1^[31], 9, 0)`, nullities `1, 2`, lag-21 SE, and SSE**. -/
abbrev example_forward_diag8_J2_order33 := @GeneralizedSpectralConjecture.example_forward_diag8_J2_order33

/-- **Nonfield order-20 example over `ℤ[√2, 1/2]` (`¬ IsField`, explicit `nonfield_B`, `det P = 2^28`, SSE & lag-3 SE)**. -/
abbrev example_nonfield_Z_sqrt2_half_order20 := @GeneralizedSpectralConjecture.example_nonfield_Z_sqrt2_half_order20

/-- **Two-hub, two-stage 23-vertex Laurent chain certificate (`adj23`, exact `SL_{23}(ℤ[X])` private-path elimination & Laurent multipliers)**. -/
abbrev example_laurent_two_hub_two_stage_order23 := @GeneralizedSpectralConjecture.example_laurent_two_hub_two_stage_order23

end GeneralizedSpectralConjecture.PaperStatements
