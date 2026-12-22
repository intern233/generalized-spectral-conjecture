/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeneralizedSpectralConjecture.PaperStatements
import Lean
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Rigid Statement-Type Verification (`tools/StatementCheck.lean`)

Typechecks the exact verbatim mathematical statement of all 38 canonical declarations exported in
`GeneralizedSpectralConjecture.PaperStatements` under `-DwarningAsError=true`, and additionally
verifies universe-parameter alignment and full-type `Meta.isDefEq` equality between each expected
specification and the exported `PaperStatements` declaration. Any silent weakening of conclusions,
strengthening of hypotheses, or signature drift fails compilation or `#eval compareSpecs`.
-/

open scoped Polynomial LaurentPolynomial Matrix
open GeneralizedSpectralConjecture

namespace GeneralizedSpectralConjecture.StatementCheck

/-! ### Section 1: Theorem 1.1 (Weak & Strong GSC, Sufficiency, Necessity, and Equivalence) -/

theorem expect_theorem_1_1_sufficiency {S : Subring ℝ} {l : ℕ} (B : Matrix (Fin l) (Fin l) S) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (htr_dense : Dense (S : Set ℝ) → DenseTraceCondition B)
    (htr_int : S = ⊥ → SubringIntegerTraceCondition B) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S),
      IsPrimitive A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B :=
  PaperStatements.theorem_1_1_sufficiency B hdom htr_dense htr_int

theorem expect_theorem_1_1_integer_sufficiency {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt B ρ)
    (htr : IntegerTraceCondition B) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ),
      IsPrimitiveInt A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B :=
  PaperStatements.theorem_1_1_integer_sufficiency B hdom htr

theorem expect_theorem_1_1_necessity {S : Subring ℝ} {l N : ℕ}
    {B : Matrix (Fin l) (Fin l) S} {A : Matrix (Fin N) (Fin N) S}
    (hprim : IsPrimitive A) (hSE : ShiftEquivalent A B) :
    (∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
    DenseTraceCondition B ∧
    (S = ⊥ → SubringIntegerTraceCondition B) :=
  PaperStatements.theorem_1_1_necessity hprim hSE

theorem expect_theorem_1_1_iff {S : Subring ℝ} {l : ℕ} (B : Matrix (Fin l) (Fin l) S) :
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ StrongShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B))) ∧
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ ShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B))) :=
  PaperStatements.theorem_1_1_iff B

theorem expect_theorem_1_1_integer_iff {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) :
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ StrongShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B)) ∧
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ ShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B)) :=
  PaperStatements.theorem_1_1_integer_iff B

/-! ### Section 2: Proposition 2.1 and Lemma 2.2 -/

theorem expect_proposition_2_1_dense {S : Subring ℝ} (hdense : Dense (S : Set ℝ)) {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hB_tr : DenseTraceCondition B)
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β)
    (N₀ : ℕ) :
    Nonempty (ScalarRenewalData S B ρ β N₀) :=
  PaperStatements.proposition_2_1_dense hdense B hdom hB_tr hβ_pos hβ_lt1 hβ_gt N₀

theorem expect_proposition_2_1_integer {l : ℕ} (B : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ)) {ρ β : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hρ1 : 1 < ρ)
    (hB_tr : SubringIntegerTraceCondition B)
    (hβ_lt1 : β < 1)
    (hβ_sqrt : Real.sqrt ρ⁻¹ < β)
    (hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β)
    (N₀ : ℕ) :
    Nonempty (ScalarRenewalData (⊥ : Subring ℝ) B ρ β N₀) :=
  PaperStatements.proposition_2_1_integer B hdom hρ1 hB_tr hβ_lt1 hβ_sqrt hβ_gt N₀

theorem expect_lemma_2_2_scalar_peeling {S : Subring ℝ} {m : ℕ} (hm : 1 ≤ m)
    (h : Fin m → S[X])
    (hh0 : ∀ i, (h i).eval 0 = 0)
    (hh_nn : ∀ i n, (0 : ℝ) ≤ ((h i).coeff n : ℝ))
    (d₀ : ℕ) (U : PowerSeries S)
    (hU_van : ∀ n ≤ d₀, PowerSeries.coeff n U = 0)
    (hU_nn : ∀ n, (0 : ℝ) ≤ ((PowerSeries.coeff n U : S) : ℝ))
    (hpoly : ∃ Q : S[X], (Q : PowerSeries S) = (prefixProd h m : PowerSeries S) * U)
    (hpos : ∀ j : ℕ, j < m → ∃ K : ℕ, ∀ n ≥ K,
      (0 : ℝ) < ((PowerSeries.coeff n ((prefixProd h j : PowerSeries S) * U) : S) : ℝ)) :
    ∃ P : Fin (m + 1) → S[X],
      (∀ i n, (0 : ℝ) ≤ ((P i).coeff n : ℝ)) ∧
      (∀ n ≤ d₀, (P 0).coeff n = 0) ∧
      (∀ i : Fin m, ∀ n ≤ i.val + 1, (P i.succ).coeff n = 0) ∧
      P (Fin.last m) ≠ 0 ∧
      U = (P 0 : PowerSeries S) +
        ∑ i : Fin m, (P i.succ : PowerSeries S) * polyInvOne (prefixProd h (i.val + 1)) :=
  PaperStatements.lemma_2_2_scalar_peeling hm h hh0 hh_nn d₀ U hU_van hU_nn hpoly hpos

/-! ### Section 3: Proposition 3.1, Lemma 3.2, and Lemma 3.3 -/

theorem expect_proposition_3_1_polynomial_normalization_seq {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ δ : ℝ}
    (hσ0 : 0 ≤ σ) (hδ0 : 0 < δ) (hδσ : δ * σ < 1)
    (hδ_int : S = ⊥ → δ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ U_seq V_seq : ℕ → Matrix (Fin l) (Fin l) S[X],
      (∀ L, IsElemPoly (U_seq L) ∧ IsElemPoly (V_seq L)) ∧
      (∀ L, (U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L).det =
        revCharPoly B) ∧
      (∀ L i j, ∀ n ≤ L,
        ((U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L) i j).coeff n =
          (diagTargetPoly (revCharPoly B) i j).coeff n) ∧
      Filter.Tendsto (fun L =>
        matWeightedNorm δ
          (polyMatToRealPS (U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L) -
            polyMatToRealPS (diagTargetPoly (revCharPoly B))))
        Filter.atTop (nhds 0) :=
  PaperStatements.proposition_3_1_polynomial_normalization_seq hl B hσ0 hδ0 hδσ hδ_int hdom hsub

theorem expect_proposition_3_1_polynomial_normalization {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ δ : ℝ}
    (hσ0 : 0 ≤ σ) (hδ0 : 0 < δ) (hδσ : δ * σ < 1)
    (hδ_int : S = ⊥ → δ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ)
    {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ L ≥ L₀, ∃ U_L V_L : Matrix (Fin l) (Fin l) S[X],
      IsElemPoly U_L ∧ IsElemPoly V_L ∧
      let P : Matrix (Fin l) (Fin l) S[X] :=
        U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_L
      P.det = revCharPoly B ∧
      (∀ i j : Fin l, ∀ n ≤ L, (P i j).coeff n = (diagTargetPoly (revCharPoly B) i j).coeff n) ∧
      matWeightedNorm δ (polyMatToRealPS P - polyMatToRealPS (diagTargetPoly (revCharPoly B))) < ε :=
  PaperStatements.proposition_3_1_polynomial_normalization hl B hσ0 hδ0 hδσ hδ_int hdom hsub hε L₀

theorem expect_lemma_3_2_integer_unit_interpolation_pointSet {s : ℕ}
    (z : Fin s → ℂ) (m : Fin s → ℕ) (jet : Fin s → ℂ[X])
    (hz_inj : Function.Injective z)
    (hz_lt1 : ∀ i, ‖z i‖ < 1)
    (hz_ne0 : ∀ i, z i ≠ 0)
    (hm_pos : ∀ i, 1 ≤ m i)
    (conjIdx : Fin s → Fin s)
    (hconj_z : ∀ i, z (conjIdx i) = starRingEnd ℂ (z i))
    (hconj_m : ∀ i, m (conjIdx i) = m i)
    (hconj_jet : ∀ i, ∀ k < m i, (jet (conjIdx i)).coeff k = starRingEnd ℂ ((jet i).coeff k))
    (hjet_ne0 : ∀ i, (jet i).eval 0 ≠ 0)
    (hjet_real_pos : ∀ i, (z i).im = 0 → 0 < ((jet i).eval 0).re)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (U : ℂ → ℂ) (c : PowerSeries ℤ),
      DifferentiableOn ℂ U (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, U w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n) (U w)) ∧
      PowerSeries.constantCoeff c = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j c = 0) ∧
      (∀ i : Fin s,
        (m i : ℕ∞) ≤ analyticOrderAt (fun w => U w - (jet i).eval (w - z i)) (z i)) :=
  PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet z m jet hz_inj hz_lt1 hz_ne0
    hm_pos conjIdx hconj_z hconj_m hconj_jet hjet_ne0 hjet_real_pos hN

theorem expect_lemma_3_2_integer_unit_interpolation_openUnitDisk {g h : ℝ[X]} (hg_mon : g.Monic)
    (hroots_lt1 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1)
    (hroots_ne0 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ≠ 0)
    (hh_ne : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → (h.map Complex.ofRealHom).eval z ≠ 0)
    (hh_pos : ∀ x : ℝ, g.IsRoot x → 0 < h.eval x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (U : ℂ → ℂ) (c : PowerSeries ℤ),
      DifferentiableOn ℂ U (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, U w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n) (U w)) ∧
      PowerSeries.constantCoeff c = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j c = 0) ∧
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => U w - (h.map Complex.ofRealHom).eval w) z) :=
  PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk hg_mon hroots_lt1 hroots_ne0 hh_ne hh_pos hN

theorem expect_lemma_3_2_integer_unit_interpolation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {g h : ℝ[X]} (hg_mon : g.Monic)
    (hroots_lt1 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1)
    (hroots_ne0 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ≠ 0)
    (hh_ne : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → (h.map Complex.ofRealHom).eval z ≠ 0)
    (hh_pos : ∀ x : ℝ, g.IsRoot x → 0 < h.eval x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : DiskRing r ⊥,
      IsUnit u ∧
      u.val.constantCoeff = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j u.val = 0) ∧
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => evalDisk u w - (h.map Complex.ofRealHom).eval w) z) :=
  PaperStatements.lemma_3_2_integer_unit_interpolation hr0 hr1 hg_mon hroots_lt1 hroots_ne0 hh_ne hh_pos hN

theorem expect_lemma_3_3_integer_two_entry {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (k : ℕ) (f g : DiskRing r ⊥),
      IsUnit f.val.constantCoeff →
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z = 0 → evalDisk g z ≠ 0) →
      ({x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR f x = 0}).ncard ≤ k →
      ∃ E : Matrix (Fin 2) (Fin 2) (DiskRing r ⊥),
        IsElemDisk r ⊥ E ∧ E.det = 1 ∧ IsUnit ((E *ᵥ ![f, g]) 0) :=
  PaperStatements.lemma_3_3_integer_two_entry hr0 hr1

/-! ### Sections 4–6: Graph Mixing, Shared Assembly, Laurent Presentation, and Higman Bridge -/

theorem expect_lemma_4_1_graph_mixing_eventually {S : Subring ℝ} {k l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin k) (Fin k) S) {ρ β : ℝ} {N₀ : ℕ}
    (hρ : 0 < ρ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (hδ_int : S = ⊥ → rd.δ < 1) :
    ∃ (T T_inv : Matrix (Fin l) (Fin l) S[X]) (a_exp : Fin l → ℕ) (c : ℝ) (n₀ : ℕ),
      IsElemPoly T ∧ IsElemPoly T_inv ∧ T * T_inv = 1 ∧ T_inv * T = 1 ∧
      a_exp ⟨0, hl⟩ = 0 ∧ (∀ j : Fin l, T_inv ⟨0, hl⟩ j = Polynomial.X ^ (a_exp j)) ∧
      0 < c ∧
      ∀ P : ℕ → Matrix (Fin l) (Fin l) S[X],
        (∀ᶠ L in Filter.atTop, ∀ i j : Fin l, ∀ n ≤ L,
          (P L i j).coeff n = (diagTargetPoly (revCharPoly B) i j).coeff n) →
        Filter.Tendsto (fun L => matWeightedNorm rd.δ
          (polyMatToRealPS (P L) - polyMatToRealPS (diagTargetPoly (revCharPoly B))))
          Filter.atTop (nhds 0) →
        ∀ᶠ L in Filter.atTop,
          let coePS : S[X] →+* PowerSeries S := Polynomial.coeToPowerSeries.ringHom
          let diagInvD : Matrix (Fin l) (Fin l) (PowerSeries S) :=
            Matrix.diagonal fun i : Fin l => if i.val = 0 then polyInvOne (prefixProd rd.h rd.m) else 1
          let K : Matrix (Fin l) (Fin l) (PowerSeries S) :=
            (1 : Matrix (Fin l) (Fin l) (PowerSeries S)) -
              T.map coePS * (P L).map coePS * diagInvD * T_inv.map coePS
          (∀ i j n, (0 : ℝ) ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)) ∧
          (∀ i j, PowerSeries.coeff 0 (K i j) = 0) ∧
          (∀ i j n, n₀ ≤ n → c * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)) ∧
          (∃ Δ : Matrix (Fin l) (Fin l) S[X], ∀ i j,
            K i j - ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * K i ⟨0, hl⟩ =
              (Δ i j : PowerSeries S)) ∧
          (∀ i, ∃ Q : S[X], (Q : PowerSeries S) =
            (prefixProd rd.h rd.m : PowerSeries S) * K i ⟨0, hl⟩) :=
  PaperStatements.lemma_4_1_graph_mixing_eventually hl B hρ rd hδ_int

theorem expect_lemma_4_1_graph_mixing {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ β : ℝ} {N₀ : ℕ}
    (hσ0 : 0 ≤ σ)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (hδσ : rd.δ * σ < 1)
    (hδ_int : S = ⊥ → rd.δ < 1) :
    Nonempty (GraphMixingData S hl B rd) :=
  PaperStatements.lemma_4_1_graph_mixing hl B hσ0 hdom hsub rd hδσ hδ_int

theorem expect_lemma_5_1_graph_assembly_abstract {S : Subring ℝ} {k l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin k) (Fin k) S) {ρ β : ℝ} {N₀ : ℕ}
    (hρ : 0 < ρ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphReturnSeriesData S hl B rd) :
    Nonempty (GraphAssemblyAbstractData S hl B rd gm) :=
  PaperStatements.lemma_5_1_graph_assembly_abstract hl B hρ rd gm

theorem expect_lemma_5_1_graph_assembly {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ} {N₀ : ℕ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphMixingData S hl B rd) :
    Nonempty (GraphAssemblyData S hl B rd gm) :=
  PaperStatements.lemma_5_1_graph_assembly hl B hdom rd gm

theorem expect_proposition_6_1_graph_module_privatePath {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    let W := stageDelayGraph ga
    let N := privOrder W
    let A := privMat W
    ∃ (hNl : l ≤ N) (U V : (Matrix (Fin (N + 0)) (Fin (N + 0)) S[T;T⁻¹])ˣ),
      U.val *
        ((Matrix.fromBlocks (DimensionModule.laurentPencil A) 0 0 (1 : Matrix (Fin 0) (Fin 0) S[T;T⁻¹])).reindex
          finSumFinEquiv finSumFinEquiv) * V.val =
      ((Matrix.fromBlocks (DimensionModule.laurentPencil B) 0 0 (1 : Matrix (Fin (N - l)) (Fin (N - l)) S[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) :=
  PaperStatements.proposition_6_1_graph_module_privatePath ga

theorem expect_proposition_6_1_graph_module {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    let W := stageDelayGraph ga
    let N := expandOrder W
    let A := expandMat W
    ∃ (hNl : l ≤ N) (U V : (Matrix (Fin (N + 0)) (Fin (N + 0)) S[T;T⁻¹])ˣ),
      U.val *
        ((Matrix.fromBlocks (DimensionModule.laurentPencil A) 0 0 (1 : Matrix (Fin 0) (Fin 0) S[T;T⁻¹])).reindex
          finSumFinEquiv finSumFinEquiv) * V.val =
      ((Matrix.fromBlocks (DimensionModule.laurentPencil B) 0 0 (1 : Matrix (Fin (N - l)) (Fin (N - l)) S[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) :=
  PaperStatements.proposition_6_1_graph_module ga

theorem expect_lemma_6_2_shiftEquivalent_of_dimModule {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (e : DimensionModule A ≃ₗ[R[T;T⁻¹]] DimensionModule B) :
    ShiftEquivalent A B :=
  PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule e

theorem expect_strongShiftEquivalent_of_elemPolyEquiv {R : Type*} [CommRing R] {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hsz : m + p = n + q)
    {U V : Matrix (Fin (m + p)) (Fin (m + p)) R[X]}
    (hU : IsElemPoly U) (hV : IsElemPoly V)
    (hUV : U *
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin m) (Fin m) R[X]) - (Polynomial.X : R[X]) • A.map Polynomial.C)
        0 0 (1 : Matrix (Fin p) (Fin p) R[X])).reindex finSumFinEquiv finSumFinEquiv) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin n) (Fin n) R[X]) - (Polynomial.X : R[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin q) (Fin q) R[X])).reindex
        (finSumFinEquiv.trans (finCongr hsz.symm))
        (finSumFinEquiv.trans (finCongr hsz.symm)))) :
    StrongShiftEquivalent A B :=
  PaperStatements.strongShiftEquivalent_of_elemPolyEquiv hsz hU hV hUV

/-! ### Section 7: Direct Quadratic Proof and Size Bound -/

theorem expect_proposition_7_1_quadratic_direct (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt A ρ) (hirr : Irrational ρ) :
    ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
      IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A :=
  PaperStatements.proposition_7_1_quadratic_direct A hdom hirr

theorem expect_proposition_7_2_quadratic_size_bound (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt A ρ) (hirr : Irrational ρ) :
    let a : ℤ := A.trace
    let b : ℤ := |A.det|
    let L : ℕ := 4 + Nat.ceil ((1 + Real.sqrt (b : ℝ) / (a : ℝ)) * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12))
    (0 < A.det → ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A) ∧
    (A.det < 0 → ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
      N ≤ 9 * L + 27 ∧ IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A) :=
  PaperStatements.proposition_7_2_quadratic_size_bound A hdom hirr

theorem expect_proposition_7_2_quadratic_asymptotic_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ},
        HasDominantSimplePositiveEigenvalueInt A ρ → Irrational ρ →
        ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
          (N : ℝ) ≤ K * Real.sqrt (|A.det| : ℝ) * Real.log (2 * (|A.det| : ℝ)) ∧
          IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A :=
  PaperStatements.proposition_7_2_quadratic_asymptotic_bound

/-! ### Section 8: Exact Examples, Obstructions, and Realization Certificates -/

theorem expect_proposition_8_1_order_three_family (q : ℕ) :
    let h : ℤ := 9 * (q : ℤ) + 5
    let F : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, 2; 0, 1, -1]
    let G : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 2, 0; h, 2 * h]
    let B : Matrix (Fin 2) (Fin 2) ℤ := F * G
    let A : Matrix (Fin 3) (Fin 3) ℤ := G * F
    let C₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 9 * h + 2; 1, 0]
    let ρ : ℝ := (1 + Real.sqrt (9 * (1 + 4 * (h : ℝ)))) / 2
    IsPrimitiveInt A ∧
    ElemStrongShiftEquivalent A B ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B ∧
    (∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B) ∧
    HasDominantSimplePositiveEigenvalueInt B ρ ∧
    Irrational ρ ∧
    IsPrimitiveInt C₂ ∧
    revCharPoly C₂ = revCharPoly B :=
  PaperStatements.proposition_8_1_order_three_family q

theorem expect_proposition_8_1_order_three_all_mod3 (r : ℕ) :
    let h : ℤ := 3 * (r : ℤ) + 2
    let F : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, 2; 0, 1, -1]
    let G : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 2, 0; h, 2 * h]
    let B : Matrix (Fin 2) (Fin 2) ℤ := F * G
    let A : Matrix (Fin 3) (Fin 3) ℤ := G * F
    let C₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 9 * h + 2; 1, 0]
    IsPrimitiveInt A ∧
    ElemStrongShiftEquivalent A B ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B ∧
    (∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B) ∧
    IsPrimitiveInt C₂ ∧
    revCharPoly C₂ = revCharPoly B :=
  PaperStatements.proposition_8_1_order_three_all_mod3 r

theorem expect_proposition_8_2_rank_two_trace_bound {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ)
    (hprim : IsPrimitiveInt B) (hrank : (B.map (Int.castRingHom ℝ)).rank = 2) :
    let d : ℕ := (Finset.univ.filter fun i : Fin N => 0 < B i i).card
    ∃ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ),
      M ≤ d + 2 ∧ d + 2 ≤ B.trace.toNat + 2 ∧ (d : ℤ) + 2 ≤ B.trace + 2 ∧ M ≤ B.trace.toNat + 2 ∧
      IsPrimitiveInt A ∧ ElemStrongShiftEquivalentNonnegInt B A :=
  PaperStatements.proposition_8_2_rank_two_trace_bound B hprim hrank

theorem expect_example_bh1993_optimal_order4 :
    let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 3, -1]
    let A₀ : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 1, 1; 0, 0, 1, 3; 1, 2, 0, 2; 2, 2, 0, 0]
    let X : Matrix (Fin 4) (Fin 2) ℤ := !![1, 0; 2, -1; 1, 1; 0, 2]
    let Y : Matrix (Fin 2) (Fin 4) ℤ := !![4, 4, 1, 3; 1, 0, 2, 4]
    (∀ i j, 2 ≤ (A₀ ^ 3) i j) ∧
    (∃ i j, (A₀ ^ 3) i j = 2) ∧
    IsPrimitiveInt A₀ ∧
    A₀ * X = X * B₀ ∧ Y * A₀ = B₀ * Y ∧ X * Y = A₀ ^ 2 ∧ Y * X = B₀ ^ 2 ∧
    ShiftEquivalent A₀ B₀ ∧
    StrongShiftEquivalent A₀ B₀ ∧
    (∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B₀) ∧
    (∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ StrongShiftEquivalent C B₀) :=
  PaperStatements.example_bh1993_optimal_order4

theorem expect_proposition_8_3_minimum_order_four_family (h : ℕ) (hh : 1 ≤ h) :
    let m : ℤ := 4 * (h : ℤ) - 1
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2 * (h : ℤ), m; m, 1 - 2 * (h : ℤ)]
    let k : ℤ := 20 * (h : ℤ) ^ 2 - 10 * (h : ℤ) + 1
    let d : ℤ := 5 * (h : ℤ) - 1
    let b : ℤ := (h : ℤ) * (10 * (h : ℤ) - 7)
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 0, 1, 1; 0, 0, 1, 5 * (h : ℤ); b - (h : ℤ), b, 0, (h : ℤ) * d; 1, 1, 0, 0]
    let X : Matrix (Fin 4) (Fin 2) ℤ := !![(h : ℤ), 2 * (h : ℤ) - 1; (h : ℤ), 2 * (h : ℤ); b, (h : ℤ); 1, 0]
    let Y : Matrix (Fin 2) (Fin 4) ℤ := !![1, 0, 2, 5 * (h : ℤ) + 1; 5 * (h : ℤ) - 2, d, -1, -1]
    let C₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, k; 1, 1]
    4 * k = 5 * m ^ 2 - 1 ∧
    IsPrimitiveInt A ∧
    A * X = X * B ∧
    Y * A = B * Y ∧
    X * Y = A ^ 2 ∧
    Y * X = B ^ 2 ∧
    ShiftEquivalent A B ∧
    StrongShiftEquivalent A B ∧
    (∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B) ∧
    (∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ StrongShiftEquivalent C B) ∧
    IsPrimitiveInt C₂ ∧
    revCharPoly C₂ = revCharPoly B :=
  PaperStatements.proposition_8_3_minimum_order_four_family h hh

theorem expect_example_M_optimal_order3 :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![3, 5; 7, -2]
    let F : Matrix (Fin 2) (Fin 3) ℤ := !![1, 2, 0; 0, -1, 1]
    let G : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 1, 2; 8, 0]
    let A : Matrix (Fin 3) (Fin 3) ℤ := G * F
    M = F * G ∧
    IsPrimitiveInt A ∧
    ElemStrongShiftEquivalent A M ∧
    StrongShiftEquivalent A M ∧
    ShiftEquivalent A M ∧
    (∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C M) :=
  PaperStatements.example_M_optimal_order3

theorem expect_example_uniform_family_order31 (u v : ℤ) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, u; v, -1]
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c00 i j).support.card) = 39 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c10 i j).support.card) = 35 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c01 i j).support.card) = 35 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c11 i j).support.card) = 35 ∧
    (∀ i j k, k ∈ (W_fam_c00 i j).support → 0 < (W_fam_c00 i j).coeff k) ∧
    (∀ i j k, k ∈ (W_fam_c10 i j).support → 0 < (W_fam_c10 i j).coeff k) ∧
    (∀ i j k, k ∈ (W_fam_c01 i j).support → 0 < (W_fam_c01 i j).coeff k) ∧
    (∀ i j k, k ∈ (W_fam_c11 i j).support → 0 < (W_fam_c11 i j).coeff k) ∧
    W_fam (u - 3) (v - 3) =
      W_fam_c00 + Polynomial.C (u - 3) • W_fam_c10 + Polynomial.C (v - 3) • W_fam_c01 +
      Polynomial.C ((u - 3) * (v - 3)) • W_fam_c11 ∧
    IsPrimitiveInt (fam31Mat u v) ∧
    StrongShiftEquivalent (fam31Mat u v) B ∧
    ShiftEquivalent (fam31Mat u v) B :=
  PaperStatements.example_uniform_family_order31 u v hu hv

theorem expect_example_B33_order31_lag29 :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 3, -1]
    let A : Matrix (Fin 31) (Fin 31) ℤ := fam31Mat 3 3
    let D_snf : Matrix (Fin 31) (Fin 31) ℤ :=
      Matrix.diagonal fun i : Fin 31 => if i.val < 29 then (1 : ℤ) else 3
    IsPrimitiveInt A ∧
    (Finset.univ.filter fun p : Fin 31 × Fin 31 => A p.1 p.2 ≠ 0).card = 67 ∧
    A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 11) ∧
    (∃ U Ui V Vi : Matrix (Fin 31) (Fin 31) ℤ,
      U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧ U * (1 + A) * V = D_snf) ∧
    A * R_B33 = R_B33 * B ∧
    V_B33 * A = B * V_B33 ∧
    R_B33 * V_B33 = A ^ 29 ∧
    V_B33 * R_B33 = B ^ 29 ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B :=
  PaperStatements.example_B33_order31_lag29

theorem expect_example_B313_order31_lag29 :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 13, -1]
    let A : Matrix (Fin 31) (Fin 31) ℤ := fam31Mat 3 13
    IsPrimitiveInt A ∧
    A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 41) ∧
    A * R_B313 = R_B313 * B ∧
    V_B313 * A = B * V_B313 ∧
    R_B313 * V_B313 = A ^ 29 ∧
    V_B313 * R_B313 = B ^ 29 ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B :=
  PaperStatements.example_B313_order31_lag29

theorem expect_example_M_order31_from_family :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![3, 5; 7, -2]
    let H : Matrix (Fin 2) (Fin 2) ℤ := !![-3, -1; -2, -1]
    let Hi : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 2, -3]
    let A : Matrix (Fin 31) (Fin 31) ℤ := fam31Mat 3 13
    let R_M : Matrix (Fin 31) (Fin 2) ℤ := R_B313 * Hi
    let V_M : Matrix (Fin 2) (Fin 31) ℤ := H * V_B313
    H * Hi = 1 ∧ Hi * H = 1 ∧ H * !![(2 : ℤ), 3; 13, -1] * Hi = M ∧
    IsPrimitiveInt A ∧
    A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 41) ∧
    A * R_M = R_M * M ∧
    V_M * A = M * V_M ∧
    R_M * V_M = A ^ 29 ∧
    V_M * R_M = M ^ 29 ∧
    StrongShiftEquivalent A M ∧
    ShiftEquivalent A M :=
  PaperStatements.example_M_order31_from_family

theorem expect_example_forward_diag8_J2_order33 :
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, 0, 0; 0, -1, 1; 0, 0, -1]
    let A : Matrix (Fin 33) (Fin 33) ℤ := fwd33Mat
    let D_snf : Matrix (Fin 33) (Fin 33) ℤ :=
      Matrix.diagonal fun i : Fin 33 => if i.val < 31 then 1 else if i.val = 31 then 9 else 0
    IsPrimitiveInt A ∧
    (Finset.univ.filter fun p : Fin 33 × Fin 33 => A p.1 p.2 ≠ 0).card = 102 ∧
    revCharPoly A = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2 ∧
    A.charpoly = Polynomial.X ^ 30 * (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 ∧
    (∃ U Ui V Vi : Matrix (Fin 33) (Fin 33) ℤ,
      U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧ U * (1 + A) * V = D_snf) ∧
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin ((1 + A).map (Int.castRingHom ℚ)))) = 1 ∧
    (∀ k : ℕ, 2 ≤ k →
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + A).map (Int.castRingHom ℚ)) ^ k))) = 2) ∧
    A * R_fwd33 = R_fwd33 * B ∧
    V_fwd33 * A = B * V_fwd33 ∧
    R_fwd33 * V_fwd33 = A ^ 21 ∧
    V_fwd33 * R_fwd33 = B ^ 21 ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B :=
  PaperStatements.example_forward_diag8_J2_order33

theorem expect_example_nonfield_Z_sqrt2_half_order20 :
    subringZSqrt2Half ≠ ⊥ ∧
    ¬ IsField subringZSqrt2Half ∧
    (∀ r : ℂ, (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r →
      (nonfield_Q.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).eval r ≠ 0 ∧
      (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).derivative.eval r ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ 1).mulVecLin) = 3 ∧
      (∀ k : ℕ, 2 ≤ k →
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) = 4)) ∧
    ∃ (A : Matrix (Fin 20) (Fin 20) subringZSqrt2Half),
      IsPrimitive A ∧
      StrongShiftEquivalent A nonfield_B ∧
      ShiftEquivalent A nonfield_B ∧
      (∃ (X : Matrix (Fin 20) (Fin 17) subringZSqrt2Half)
         (Y : Matrix (Fin 17) (Fin 20) subringZSqrt2Half),
        A * X = X * nonfield_B ∧ Y * A = nonfield_B * Y ∧
        X * Y = A ^ 3 ∧ Y * X = nonfield_B ^ 3) ∧
      (∃ P P_inv : Matrix (Fin 20) (Fin 20) subringZSqrt2Half,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        (P.det : ℝ) = (2 : ℝ) ^ 28 ∧
        A * P = P * Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks nonfield_B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0])) ∧
      (∀ r : ℂ, (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r →
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ 1).mulVecLin) = 3 ∧
        (∀ k : ℕ, 2 ≤ k →
          Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ k).mulVecLin) = 4)) ∧
      ((A ^ 1).trace : ℝ) = 0 ∧
      ((A ^ 2).trace : ℝ) = 12 * Real.sqrt 2 ∧
      ((A ^ 3).trace : ℝ) = 3 ∧
      ((A ^ 4).trace : ℝ) = 24 ∧
      ((A ^ 5).trace : ℝ) = 0 ∧
      ((A ^ 6).trace : ℝ) = 3 + 24 * Real.sqrt 2 ∧
      ((A ^ 7).trace : ℝ) = 14 :=
  PaperStatements.example_nonfield_Z_sqrt2_half_order20

theorem expect_example_laurent_two_hub_two_stage_order23 :
    IsPrimitiveInt adj23 ∧
    (∀ i j : Fin 23, 0 < (adj23 ^ 11) i j) ∧
    change23.det = 1 ∧
    (∃ U_sub V_sub : Matrix (Fin 23) (Fin 23) ℤ[X],
      U_sub.det = 1 ∧ V_sub.det = 1 ∧
      U_sub * ((1 : Matrix (Fin 23) (Fin 23) ℤ[X]) - (Polynomial.X : ℤ[X]) • adj23.map Polynomial.C) * V_sub =
        (Matrix.fromBlocks
          ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly) 0 0 (1 : Matrix (Fin 19) (Fin 19) ℤ[X])).reindex
          finSumFinEquiv finSumFinEquiv) ∧
    (∃ L R : Matrix (Fin 4) (Fin 4) ℤ[T;T⁻¹],
      L.det = LaurentPolynomial.T (-2) ∧
      R.det = LaurentPolynomial.T 2 ∧
      L * (((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly).map (Polynomial.toLaurent (R := ℤ))) * R =
        (Matrix.fromBlocks
          ((change23 * pencil23).map (Polynomial.toLaurent (R := ℤ))) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])).reindex
          finSumFinEquiv finSumFinEquiv) ∧
    revCharPoly adj23 = pencil23.det :=
  PaperStatements.example_laurent_two_hub_two_stage_order23

end GeneralizedSpectralConjecture.StatementCheck

open Lean
def compareSpecs : MetaM Unit := do
  let pairs : List (Name × Name) := [
    (`GeneralizedSpectralConjecture.StatementCheck.expect_theorem_1_1_sufficiency, `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_sufficiency),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_theorem_1_1_integer_sufficiency, `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_sufficiency),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_theorem_1_1_necessity, `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_necessity),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_theorem_1_1_iff, `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_iff),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_theorem_1_1_integer_iff, `GeneralizedSpectralConjecture.PaperStatements.theorem_1_1_integer_iff),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_2_1_dense, `GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_dense),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_2_1_integer, `GeneralizedSpectralConjecture.PaperStatements.proposition_2_1_integer),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_2_2_scalar_peeling, `GeneralizedSpectralConjecture.PaperStatements.lemma_2_2_scalar_peeling),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_3_1_polynomial_normalization_seq, `GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization_seq),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_3_1_polynomial_normalization, `GeneralizedSpectralConjecture.PaperStatements.proposition_3_1_polynomial_normalization),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_3_2_integer_unit_interpolation_pointSet, `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_pointSet),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_3_2_integer_unit_interpolation_openUnitDisk, `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation_openUnitDisk),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_3_2_integer_unit_interpolation, `GeneralizedSpectralConjecture.PaperStatements.lemma_3_2_integer_unit_interpolation),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_3_3_integer_two_entry, `GeneralizedSpectralConjecture.PaperStatements.lemma_3_3_integer_two_entry),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_4_1_graph_mixing_eventually, `GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing_eventually),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_4_1_graph_mixing, `GeneralizedSpectralConjecture.PaperStatements.lemma_4_1_graph_mixing),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_5_1_graph_assembly_abstract, `GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly_abstract),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_5_1_graph_assembly, `GeneralizedSpectralConjecture.PaperStatements.lemma_5_1_graph_assembly),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_6_1_graph_module_privatePath, `GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module_privatePath),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_6_1_graph_module, `GeneralizedSpectralConjecture.PaperStatements.proposition_6_1_graph_module),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_lemma_6_2_shiftEquivalent_of_dimModule, `GeneralizedSpectralConjecture.PaperStatements.lemma_6_2_shiftEquivalent_of_dimModule),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_strongShiftEquivalent_of_elemPolyEquiv, `GeneralizedSpectralConjecture.PaperStatements.strongShiftEquivalent_of_elemPolyEquiv),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_7_1_quadratic_direct, `GeneralizedSpectralConjecture.PaperStatements.proposition_7_1_quadratic_direct),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_7_2_quadratic_size_bound, `GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_size_bound),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_7_2_quadratic_asymptotic_bound, `GeneralizedSpectralConjecture.PaperStatements.proposition_7_2_quadratic_asymptotic_bound),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_8_1_order_three_family, `GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_family),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_8_1_order_three_all_mod3, `GeneralizedSpectralConjecture.PaperStatements.proposition_8_1_order_three_all_mod3),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_8_2_rank_two_trace_bound, `GeneralizedSpectralConjecture.PaperStatements.proposition_8_2_rank_two_trace_bound),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_proposition_8_3_minimum_order_four_family, `GeneralizedSpectralConjecture.PaperStatements.proposition_8_3_minimum_order_four_family),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_bh1993_optimal_order4, `GeneralizedSpectralConjecture.PaperStatements.example_bh1993_optimal_order4),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_M_optimal_order3, `GeneralizedSpectralConjecture.PaperStatements.example_M_optimal_order3),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_uniform_family_order31, `GeneralizedSpectralConjecture.PaperStatements.example_uniform_family_order31),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_B33_order31_lag29, `GeneralizedSpectralConjecture.PaperStatements.example_B33_order31_lag29),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_B313_order31_lag29, `GeneralizedSpectralConjecture.PaperStatements.example_B313_order31_lag29),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_M_order31_from_family, `GeneralizedSpectralConjecture.PaperStatements.example_M_order31_from_family),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_forward_diag8_J2_order33, `GeneralizedSpectralConjecture.PaperStatements.example_forward_diag8_J2_order33),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_nonfield_Z_sqrt2_half_order20, `GeneralizedSpectralConjecture.PaperStatements.example_nonfield_Z_sqrt2_half_order20),
    (`GeneralizedSpectralConjecture.StatementCheck.expect_example_laurent_two_hub_two_stage_order23, `GeneralizedSpectralConjecture.PaperStatements.example_laurent_two_hub_two_stage_order23)
  ]
  let env ← getEnv
  let mut envExports : List Name := []
  for (n, _) in env.constants.map₁.toList do
    if (`GeneralizedSpectralConjecture.PaperStatements).isPrefixOf n &&
      n != `GeneralizedSpectralConjecture.PaperStatements && !isPrivateName n then
      envExports := n :: envExports
  let expected := pairs.map Prod.snd
  let missing := expected.filter fun n => !envExports.contains n
  let extra := envExports.filter fun n => !expected.contains n
  let dupCount := expected.length - expected.eraseDups.length
  IO.println s!"STMT_EXPORTS ACTUAL {envExports.length} EXPECTED {expected.length} MISSING {missing} EXTRA {extra}"
  unless missing.isEmpty && extra.isEmpty && dupCount == 0 do
    throwError "StatementCheck export set mismatch: actual={envExports.length}, expected={expected.length}, missing={missing}, extra={extra}, duplicates={dupCount}"
  for (a,b) in pairs do
    let x ← getConstInfo a
    let y ← getConstInfo b
    unless x.levelParams.length == y.levelParams.length do throwError "universes {b}"
    let z := y.type.instantiateLevelParams y.levelParams (x.levelParams.map Level.param)
    let ok ← Meta.isDefEq x.type z
    IO.println s!"SIG {b} expr={x.type == z} defeq={ok}"
    unless ok do throwError "type mismatch {b}"
  IO.println s!"STATEMENT_CHECK_DEFEQ_PASSED {pairs.length}"

#eval compareSpecs
