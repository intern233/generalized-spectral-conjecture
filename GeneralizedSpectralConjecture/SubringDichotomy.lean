import GeneralizedSpectralConjecture.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Real Subring Dichotomy and the Integral Unit-Eigenvalue Edge Case

This module establishes:
* `subring_eq_bot_or_dense`: Every unital subring `S : Subring ℝ` is either `⊥` (`ℤ`) or dense in `ℝ`.
* `revCharPoly_eq_prod_roots_complex`: Over `ℂ`, `det(I - t B) = ∏_{μ ∈ roots(χ_B)} (1 - μ t)`.
* `trace_pow_eq_sum_roots_charpoly`: Over `ℂ`, `tr(B^n) = ∑_{μ ∈ roots(χ_B)} μ^n`.
* `int_dominant_eigenvalue_ge_one`: For `B ∈ M_l(ℤ)` with simple dominant `ρ > 0`, we have `ρ ≥ 1`,
  and `ρ = 1` forces `B.charpoly = X ^ (l - 1) * (X - 1)`.
* `int_rho_eq_one_shiftEquivalent_one`: When `B ∈ M_l(ℤ)` has `ρ = 1`, `B` is shift equivalent
  over `ℤ` to the `1 × 1` primitive matrix `(1)`.
-/

namespace GeneralizedSpectralConjecture

open Matrix Polynomial
open scoped BigOperators

/-- Any unital subring of `ℝ` is either `⊥` (i.e. `ℤ`) or dense in `ℝ`. -/
theorem subring_eq_bot_or_dense (S : Subring ℝ) : S = ⊥ ∨ Dense (S : Set ℝ) := by
  by_cases hInt : ∀ y ∈ S, ∃ z : ℤ, (z : ℝ) = y
  · left
    ext y
    constructor
    · intro hy
      rcases hInt y hy with ⟨z, rfl⟩
      exact intCast_mem (⊥ : Subring ℝ) z
    · intro hy
      exact (bot_le : (⊥ : Subring ℝ) ≤ S) hy
  · right
    push Not at hInt
    rcases hInt with ⟨y, hyS, hyNotInt⟩
    let x : ℝ := y - (⌊y⌋ : ℤ)
    have hxS : x ∈ S := S.sub_mem hyS (intCast_mem S ⌊y⌋)
    have hx0 : 0 < x := by
      have hle : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
      have hne : (⌊y⌋ : ℝ) ≠ y := hyNotInt ⌊y⌋
      exact sub_pos.mpr (lt_of_le_of_ne hle hne)
    have hx1 : x < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
    rw [Metric.dense_iff]
    intro r ε hε
    have htend : Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨n, hn⟩
    have hxn_pos : 0 < x ^ n := pow_pos hx0 n
    have hxn_lt : x ^ n < ε := by
      have h := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos hxn_pos] at h
      exact h
    let k : ℤ := ⌊r / x ^ n⌋
    refine ⟨(k : ℝ) * x ^ n, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : (k : ℝ) ≤ r / x ^ n := Int.floor_le _
      have h2 : r / x ^ n < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' : (k : ℝ) * x ^ n ≤ r := (le_div_iff₀ hxn_pos).mp h1
      have h2' : r < ((k : ℝ) + 1) * x ^ n := (div_lt_iff₀ hxn_pos).mp h2
      constructor <;> nlinarith
    · exact S.mul_mem (intCast_mem S k) (S.pow_mem hxS n)

/-- Ring isomorphism between `⊥ : Subring ℝ` and `ℤ`. -/
noncomputable def subringBotEquivInt : (⊥ : Subring ℝ) ≃+* ℤ :=
  (RingEquiv.ofBijective (Int.castRingHom ℝ).rangeRestrict
    ⟨fun a b h => Int.cast_injective (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        rcases RingHom.mem_range.mp hx with ⟨z, rfl⟩
        exact ⟨z, rfl⟩⟩).symm.trans (RingEquiv.refl ℤ)

/-- Over `ℂ`, evaluating `revCharPoly B` at `z` equals `∏ μ ∈ B.charpoly.roots, (1 - μ * z)`. -/
lemma revCharPoly_eval_complex {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ) (z : ℂ) :
    (revCharPoly B).eval z = (B.charpoly.roots.map (fun μ => 1 - μ * z)).prod := by
  have hsplits : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hcard : B.charpoly.roots.card = l := by
    have hdeg : B.charpoly.natDegree = l := by simp [B.charpoly_natDegree_eq_dim]
    exact hsplits.natDegree_eq_card_roots.symm.trans hdeg
  have hchar_eq : B.charpoly = (B.charpoly.roots.map (fun μ => X - C μ)).prod :=
    hsplits.eq_prod_roots_of_monic B.charpoly_monic
  have heval_det : (revCharPoly B).eval z = (1 - z • B).det := by
    unfold revCharPoly
    change (Polynomial.evalRingHom z) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> (simp [hij]; try ring)
  rw [heval_det]
  by_cases hz : z = 0
  · subst hz; simp
  · have hmat : (1 : Matrix (Fin l) (Fin l) ℂ) - z • B =
        z • (z⁻¹ • (1 : Matrix (Fin l) (Fin l) ℂ) - B) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, mul_sub, mul_inv_cancel₀ hz]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    have hdet_char : (z⁻¹ • (1 : Matrix (Fin l) (Fin l) ℂ) - B).det = B.charpoly.eval z⁻¹ := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      change _ = (Polynomial.evalRingHom z⁻¹) _
      rw [RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    rw [hdet_char]
    have heval_prod : B.charpoly.eval z⁻¹ = (B.charpoly.roots.map (fun μ => z⁻¹ - μ)).prod := by
      conv_lhs => rw [hchar_eq]
      rw [Polynomial.eval_multiset_prod]
      simp [Multiset.map_map]
    rw [heval_prod]
    have hprod_mul :
        z ^ B.charpoly.roots.card * (B.charpoly.roots.map (fun μ => z⁻¹ - μ)).prod =
          (B.charpoly.roots.map (fun μ => z * (z⁻¹ - μ))).prod := by
      clear hsplits hcard hchar_eq heval_det hmat hdet_char heval_prod
      induction B.charpoly.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        calc z * z ^ s.card * ((z⁻¹ - a) * (Multiset.map (fun μ => z⁻¹ - μ) s).prod)
            = z * (z⁻¹ - a) * (z ^ s.card * (Multiset.map (fun μ => z⁻¹ - μ) s).prod) := by ring
          _ = z * (z⁻¹ - a) * (Multiset.map (fun μ => z * (z⁻¹ - μ)) s).prod := by rw [ih]
    calc z ^ l * (B.charpoly.roots.map (fun μ => z⁻¹ - μ)).prod
        = z ^ B.charpoly.roots.card * (B.charpoly.roots.map (fun μ => z⁻¹ - μ)).prod := by
            rw [hcard]
      _ = (B.charpoly.roots.map (fun μ => z * (z⁻¹ - μ))).prod := hprod_mul
      _ = (B.charpoly.roots.map (fun μ => 1 - μ * z)).prod := by
            congr 1
            refine Multiset.map_congr rfl fun μ _ => ?_
            rw [mul_sub, mul_inv_cancel₀ hz, mul_comm]

/-- Polynomial identity over `ℂ`: `revCharPoly B = ∏ μ ∈ B.charpoly.roots, (1 - C μ * X)`. -/
lemma revCharPoly_eq_prod_roots_complex {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ) :
    revCharPoly B = (B.charpoly.roots.map (fun μ => (1 : ℂ[X]) - C μ * X)).prod := by
  apply Polynomial.funext
  intro z
  rw [revCharPoly_eval_complex, Polynomial.eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

/-- Mapping `revCharPoly` commutes with ring homomorphisms. -/
lemma revCharPoly_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) {l : ℕ}
    (B : Matrix (Fin l) (Fin l) R) :
    (revCharPoly B).map f = revCharPoly (B.map f) := by
  unfold revCharPoly
  change (Polynomial.mapRingHom f) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Over `ℂ`, the reversed characteristic polynomial equals the product over nonzero eigenvalues. -/
lemma revCharPoly_eq_prod_nonzero_roots {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ) :
    revCharPoly B =
      ((B.charpoly.roots.filter (· ≠ 0)).map (fun μ => (1 : ℂ[X]) - C μ * X)).prod := by
  rw [revCharPoly_eq_prod_roots_complex]
  have hsplit : B.charpoly.roots =
      B.charpoly.roots.filter (· ≠ 0) + B.charpoly.roots.filter (· = 0) := by
    simpa [not_not] using (Multiset.filter_add_not (fun μ : ℂ => μ ≠ 0) B.charpoly.roots).symm
  conv_lhs => rw [hsplit]
  rw [Multiset.map_add, Multiset.prod_add]
  have hzero : ((B.charpoly.roots.filter (· = 0)).map (fun μ => (1 : ℂ[X]) - C μ * X)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨μ, hμ, rfl⟩
    rw [Multiset.mem_filter] at hμ
    simp [hμ.2]
  rw [hzero, mul_one]

/-- Every complex square matrix is similar to an upper-triangular matrix. -/
lemma exists_similar_upperTriangular_complex :
    ∀ {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ),
      ∃ (P : (Matrix (Fin l) (Fin l) ℂ)ˣ) (U : Matrix (Fin l) (Fin l) ℂ),
        P.inv * B * P.val = U ∧ U.BlockTriangular id := by
  intro l
  induction l with
  | zero =>
    intro B
    exact ⟨1, B, by simp, fun i _ _ => False.elim (Fin.elim0 i)⟩
  | succ m ih =>
    intro B
    have hdeg : B.charpoly.natDegree = m + 1 := by simp [B.charpoly_natDegree_eq_dim]
    have hne : B.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree B.charpoly_monic.ne_zero, hdeg]
      exact_mod_cast Nat.succ_ne_zero m
    rcases IsAlgClosed.exists_root B.charpoly hne with ⟨lam, hlam⟩
    have hdet0 : (lam • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) - B).det = 0 := by
      rw [Polynomial.IsRoot, Matrix.charpoly, Matrix.charmatrix] at hlam
      change (Polynomial.evalRingHom lam) _ = 0 at hlam
      rw [RingHom.map_det] at hlam
      convert hlam using 2
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hvne, hv0⟩
    have hBv : B *ᵥ v = lam • v := by
      have : lam • v - B *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv0
      exact (sub_eq_zero.mp this).symm
    let L : Submodule ℂ (Fin (m + 1) → ℂ) := Submodule.span ℂ {v}
    rcases Submodule.exists_isCompl L with ⟨W, hLW⟩
    have hfinL : Module.finrank ℂ L = 1 := finrank_span_singleton hvne
    have hfinSum : Module.finrank ℂ L + Module.finrank ℂ W = m + 1 := by
      have := Submodule.finrank_add_eq_of_isCompl hLW
      simpa using this
    have hfinW : Module.finrank ℂ W = m := by omega
    let bW0 := Module.Basis.ofVectorSpace ℂ W
    have : Fintype (Module.Basis.ofVectorSpaceIndex ℂ W) :=
      Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ W)
    have hcardW : Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ W) = m := by
      rw [← Module.finrank_eq_card_basis bW0, hfinW]
    let bW : Module.Basis (Fin m) ℂ W := bW0.reindex (Fintype.equivFinOfCardEq hcardW)
    let bL : Module.Basis (Fin 1) ℂ L :=
      (Module.Basis.singleton (Fin 1) ℂ).map
        (LinearEquiv.ofBijective
          (LinearMap.toSpanSingleton ℂ (Fin (m + 1) → ℂ) v |>.codRestrict L (fun c => by
            simp [L, Submodule.mem_span_singleton]))
          ⟨fun c₁ c₂ h => by
            have hv : c₁ • v = c₂ • v := congrArg Subtype.val h
            exact smul_left_injective ℂ hvne hv,
           fun ⟨w, hw⟩ => by
            rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
            exact ⟨c, rfl⟩⟩)
    let eSum := Submodule.prodEquivOfIsCompl L W hLW
    let bProd : Module.Basis (Fin 1 ⊕ Fin m) ℂ (Fin (m + 1) → ℂ) := (bL.prod bW).map eSum
    let eFin : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := by
          rintro (a | b)
          · fin_cases a; rfl
          · rfl
        right_inv := by
          intro i
          refine Fin.cases rfl (fun _ => rfl) i }
    let b : Module.Basis (Fin (m + 1)) ℂ (Fin (m + 1) → ℂ) := bProd.reindex eFin
    have hb0 : b 0 = v := by
      rw [Module.Basis.reindex_apply]
      change bProd (Sum.inl 0) = v
      simp [bProd, eSum, bL]
      exact one_smul ℂ v
    let Qmat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of (fun i j => b j i)
    let Qinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of (fun j i => b.repr (Pi.single i 1) j)
    have hQQinv : Qmat * Qinv = 1 := by
      ext i k
      simp only [Qmat, Qinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hsum := congrArg (fun w : Fin (m + 1) → ℂ => w i) (b.sum_repr (Pi.single k 1))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
      calc ∑ x : Fin (m + 1), b x i * b.repr (Pi.single k 1) x
          = ∑ x : Fin (m + 1), b.repr (Pi.single k 1) x * b x i :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = if i = k then 1 else 0 := by simpa [eq_comm] using hsum
    have hQinvQ : Qinv * Qmat = 1 := by
      ext j k
      simp only [Qinv, Qmat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hlin : ∑ i : Fin (m + 1), b k i • Pi.single i (1 : ℂ) = b k := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have happly := congrArg (fun w : Fin (m + 1) → ℂ => b.repr w j) hlin
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply] at happly
      calc ∑ i : Fin (m + 1), b.repr (Pi.single i 1) j * b k i
          = ∑ i : Fin (m + 1), b k i * b.repr (Pi.single i 1) j :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = if k = j then 1 else 0 := happly
        _ = if j = k then 1 else 0 := by by_cases h : j = k <;> simp [h, eq_comm]
    let Q : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ := ⟨Qmat, Qinv, hQQinv, hQinvQ⟩
    set B1 := Q.inv * B * Q.val
    have hcol0 : ∀ i : Fin (m + 1), B1 i 0 = if i = 0 then lam else 0 := by
      have hmul : Q.val *ᵥ (Pi.single 0 1) = v := by
        ext i; simp [Q, Qmat, Matrix.mulVec_single, hb0]
      have hB1v : B1 *ᵥ (Pi.single 0 1) = lam • (Pi.single 0 1) := by
        change (Q.inv * B * Q.val) *ᵥ (Pi.single 0 1) = lam • (Pi.single 0 1)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul, hBv, Matrix.mulVec_smul]
        have hQv : Q.inv *ᵥ v = Pi.single 0 1 := by
          rw [← hmul, Matrix.mulVec_mulVec, Q.inv_val, Matrix.one_mulVec]
        rw [hQv]
      intro i
      have hi := congrArg (fun w : Fin (m + 1) → ℂ => w i) hB1v
      simpa [Matrix.mulVec_single, Pi.single_apply] using hi
    let B2 : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun i j => B1 i.succ j.succ)
    rcases ih B2 with ⟨R, U2, hRU2, htri2⟩
    let RliftMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => R.val i j)))
    let RliftInv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i => Fin.cases 0 (fun j => R.inv i j)))
    have hRl1 : RliftMat * RliftInv = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i']
      · simp only [RliftMat, RliftInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj]
        exact congrFun (congrFun R.val_inv i') j'
    have hRl2 : RliftInv * RliftMat = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
      · simp [RliftMat, RliftInv, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero i']
      · simp only [RliftMat, RliftInv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
          Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj]
        exact congrFun (congrFun R.inv_val i') j'
    let Rlift : (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)ˣ := ⟨RliftMat, RliftInv, hRl1, hRl2⟩
    refine ⟨Q * Rlift, Rlift.inv * B1 * Rlift.val, ?_, ?_⟩
    · have hinv : (Q * Rlift).inv = Rlift.inv * Q.inv := by simp [Units.inv_eq_val_inv, _root_.mul_inv_rev]
      rw [hinv, Units.val_mul]
      simp [B1, Matrix.mul_assoc]
    · intro i j hij
      change j < i at hij
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun i' => ?_) i hij
      refine Fin.cases ?_ (fun j' h => ?_) j
      · intro _
        simp only [Rlift, RliftMat, RliftInv, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul,
          zero_add, mul_one, Finset.sum_const_zero, add_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hcol0 k.succ, if_neg (Fin.succ_ne_zero k), mul_zero]
      · have hj'i' : j' < i' := Fin.succ_lt_succ_iff.mp h
        have hentry : (Rlift.inv * B1 * Rlift.val) i'.succ j'.succ = U2 i' j' := by
          rw [← hRU2]
          simp only [Rlift, RliftMat, RliftInv, B2, Matrix.mul_apply, Matrix.of_apply,
            Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_zero]
        rw [hentry]
        exact htri2 hj'i'

/-- Product of upper-triangular matrices is upper-triangular with diagonal entries multiplied. -/
lemma blockTriangular_pow_diag {l : ℕ} {U : Matrix (Fin l) (Fin l) ℂ}
    (hU : U.BlockTriangular id) :
    ∀ n : ℕ, (U ^ n).BlockTriangular id ∧ ∀ i : Fin l, (U ^ n) i i = (U i i) ^ n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, fun i => by simp⟩
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [hne]
  | succ n ih =>
    rcases ih with ⟨htri, hdiag⟩
    have hmul : (U ^ n * U).BlockTriangular id := htri.mul hU
    refine ⟨by simpa [pow_succ] using hmul, fun i => ?_⟩
    rw [pow_succ, Matrix.mul_apply, pow_succ, ← hdiag i]
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [htri hlt, zero_mul]
      · rw [hU hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Over `ℂ`, the trace of `B^n` equals the sum of the `n`-th powers of the roots of `B.charpoly`. -/
theorem trace_pow_eq_sum_roots_charpoly {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ) (n : ℕ) :
    (B ^ n).trace = (B.charpoly.roots.map (· ^ n)).sum := by
  rcases exists_similar_upperTriangular_complex B with ⟨P, U, hPU, htri⟩
  have hpow : P.inv * B ^ n * P.val = U ^ n := by
    rw [← hPU]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc P.inv * (B ^ n * B) * P.val
          = P.inv * B ^ n * (P.val * P.inv) * B * P.val := by simp [Matrix.mul_assoc]
        _ = (P.inv * B ^ n * P.val) * (P.inv * B * P.val) := by simp [Matrix.mul_assoc]
  have htr : (B ^ n).trace = (U ^ n).trace := by
    rw [← hpow, Matrix.trace_mul_cycle, P.val_inv, Matrix.one_mul]
  have hcp : B.charpoly = U.charpoly := by
    rw [← hPU]
    calc B.charpoly = (P.val * (P.inv * B)).charpoly := by
            rw [← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]
      _ = (P.inv * B * P.val).charpoly := Matrix.charpoly_mul_comm P.val (P.inv * B)
  have hcpU : U.charpoly = ∏ i : Fin l, (X - C (U i i)) :=
    Matrix.charpoly_of_isUpperTriangular U htri
  have hrootsU : U.charpoly.roots = (Finset.univ.val.map (fun i : Fin l => U i i)) := by
    rw [hcpU]
    have hprod : (∏ i : Fin l, (X - C (U i i))) =
        ((Finset.univ.val.map (fun i : Fin l => U i i)).map (fun a => X - C a)).prod := by
      simp [Function.comp_def, Finset.prod_eq_multiset_prod]
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
  rw [htr, hcp, hrootsU]
  change ∑ i : Fin l, (U ^ n) i i = _
  rw [Finset.sum_eq_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def]
  congr 1
  exact Multiset.map_congr rfl fun i _ => (blockTriangular_pow_diag htri n).2 i

/-- Helper: if `p = ∏_{μ ∈ s} (1 - C μ * X)`, then `p.coeff s.card = (-1)^s.card * s.prod`. -/
lemma coeff_prod_one_sub_C_mul_X (s : Multiset ℂ) :
    ((s.map (fun μ => (1 : ℂ[X]) - C μ * X)).prod).coeff s.card = (-1) ^ s.card * s.prod ∧
      ((s.map (fun μ => (1 : ℂ[X]) - C μ * X)).prod).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases ih with ⟨hcoeff, hdeg⟩
    set P := (s.map (fun μ => (1 : ℂ[X]) - C μ * X)).prod
    have hP_top : P.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    constructor
    · rw [sub_mul, one_mul, Polynomial.coeff_sub, hP_top, zero_sub]
      have hmul : (C a * X * P).coeff (s.card + 1) = a * P.coeff s.card := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      rw [hmul, hcoeff]
      ring
    · calc ((1 - C a * X) * P).natDegree
          ≤ (1 - C a * X).natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + s.card := by
            have h1 : (1 - C a * X).natDegree ≤ 1 := by
              calc (1 - C a * X).natDegree
                  ≤ max (1 : ℂ[X]).natDegree (C a * X).natDegree := Polynomial.natDegree_sub_le _ _
                _ ≤ max 0 (0 + 1) := by
                    apply max_le_max (by simp)
                    exact (Polynomial.natDegree_mul_le).trans (by simp)
                _ = 1 := by simp
            omega
        _ = s.card + 1 := by omega

/-- For an integer matrix with dominant simple positive eigenvalue `ρ`, we must have `ρ ≥ 1`,
and if `ρ = 1` then `1` is the sole nonzero eigenvalue and `charpoly B = X^(l-1) * (X - 1)`. -/
theorem int_dominant_eigenvalue_ge_one {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt B ρ) :
    1 ≤ ρ ∧ (ρ = 1 →
      (intToComplexMatrix B).charpoly = X ^ (l - 1) * (X - 1) ∧ 1 ≤ l) := by
  rcases hdom with ⟨hρpos, hcount, hstrict⟩
  set Bℂ := intToComplexMatrix B
  set nz := Bℂ.charpoly.roots.filter (· ≠ 0)
  have hρ_mem : (ρ : ℂ) ∈ Bℂ.charpoly.roots := by
    rw [← Multiset.count_pos, hcount]; exact Nat.zero_lt_one
  have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have hρ_nz : (ρ : ℂ) ∈ nz := Multiset.mem_filter.mpr ⟨hρ_mem, hρ_ne⟩
  have hrev_eq : (revCharPoly B).map (Int.castRingHom ℂ) =
      (nz.map (fun μ => (1 : ℂ[X]) - C μ * X)).prod := by
    rw [revCharPoly_map]
    exact revCharPoly_eq_prod_nonzero_roots Bℂ
  have hcoeff_eq := (coeff_prod_one_sub_C_mul_X nz).1
  have hprod_int : ((-1 : ℂ) ^ nz.card * nz.prod) = (((revCharPoly B).coeff nz.card : ℤ) : ℂ) := by
    rw [← hcoeff_eq, ← hrev_eq, Polynomial.coeff_map, eq_intCast]
  have hprod_ne_zero : nz.prod ≠ 0 := by
    intro h0
    have hmem := Multiset.prod_eq_zero_iff.mp h0
    exact (Multiset.mem_filter.mp hmem).2 rfl
  have hint_ne_zero : (revCharPoly B).coeff nz.card ≠ 0 := by
    intro h0
    have : (-1 : ℂ) ^ nz.card * nz.prod = 0 := by rw [hprod_int, h0]; simp
    rcases mul_eq_zero.mp this with h1 | h2
    · exact pow_ne_zero _ (by norm_num) h1
    · exact hprod_ne_zero h2
  have hnorm_ge_one : (1 : ℝ) ≤ ‖nz.prod‖ := by
    have hnorm_eq : ‖(-1 : ℂ) ^ nz.card * nz.prod‖ = ‖nz.prod‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [← hnorm_eq, hprod_int, Complex.norm_intCast]
    have habs : (1 : ℤ) ≤ |(revCharPoly B).coeff nz.card| := Int.one_le_abs hint_ne_zero
    exact_mod_cast habs
  have hnorm_prod_eq : ‖nz.prod‖ = (nz.map (fun μ => ‖μ‖)).prod := by
    induction nz using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hle_ρ : ∀ μ ∈ nz, ‖μ‖ ≤ ρ := by
    intro μ hμ
    have hmem := (Multiset.mem_filter.mp hμ).1
    by_cases hμρ : μ = (ρ : ℂ)
    · rw [hμρ, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
    · exact (hstrict μ hmem hμρ).le
  have hnorm_le_pow : ‖nz.prod‖ ≤ ρ ^ nz.card := by
    rw [hnorm_prod_eq]
    have haux : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ ≤ ρ) → (s.map (fun μ => ‖μ‖)).prod ≤ ρ ^ s.card := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hs a (Multiset.mem_cons_self _ _))
          (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
          (Multiset.prod_nonneg fun r hr => by
            rcases Multiset.mem_map.mp hr with ⟨μ, _, rfl⟩; exact norm_nonneg μ)
          hρpos.le
    exact haux nz hle_ρ
  have hnz_pos : 0 < nz.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hρ_nz⟩
  have hρ_ge_one : 1 ≤ ρ := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : ρ ^ nz.card < 1 := pow_lt_one₀ hρpos.le hlt (Nat.ne_of_gt hnz_pos)
    linarith
  refine ⟨hρ_ge_one, ?_⟩
  intro hρ1
  subst hρ1
  have hall_one : ∀ μ ∈ nz, μ = (1 : ℂ) := by
    intro μ hμ
    by_contra hne
    have hlt : ‖μ‖ < 1 := hstrict μ (Multiset.mem_filter.mp hμ).1 (by simpa using hne)
    have hcons := Multiset.cons_erase hμ
    have hprod_lt : ‖nz.prod‖ < 1 := by
      rw [hnorm_prod_eq, ← hcons, Multiset.map_cons, Multiset.prod_cons]
      have herase_le : ((nz.erase μ).map (fun ν => ‖ν‖)).prod ≤ 1 := by
        have haux : ∀ s : Multiset ℂ, (∀ ν ∈ s, ‖ν‖ ≤ 1) → (s.map (fun ν => ‖ν‖)).prod ≤ 1 := by
          intro s hs
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.prod_cons]
            have ha := hs a (Multiset.mem_cons_self _ _)
            have ht := ih fun ν hν => hs ν (Multiset.mem_cons_of_mem hν)
            nlinarith [norm_nonneg a, Multiset.prod_nonneg (s := t.map (fun ν => ‖ν‖)) (fun r hr => by
              rcases Multiset.mem_map.mp hr with ⟨ν, _, rfl⟩; exact norm_nonneg ν)]
        exact haux _ fun ν hν => hle_ρ ν (Multiset.mem_of_mem_erase hν)
      have herase_nn : 0 ≤ ((nz.erase μ).map (fun ν => ‖ν‖)).prod :=
        Multiset.prod_nonneg fun r hr => by
          rcases Multiset.mem_map.mp hr with ⟨ν, _, rfl⟩; exact norm_nonneg ν
      nlinarith [norm_nonneg μ]
    linarith
  have hcount_nz : nz.count (1 : ℂ) = 1 := by
    dsimp [nz]
    rw [Multiset.count_filter_of_pos (p := fun x : ℂ => x ≠ 0) (by norm_num)]
    simpa using hcount
  have hnz_eq : nz = {(1 : ℂ)} := by
    ext μ
    by_cases hμ : μ = 1
    · subst hμ; simp [hcount_nz]
    · simp only [Multiset.count_singleton, if_neg hμ]
      exact Multiset.count_eq_zero.mpr (fun hm => hμ (hall_one μ hm))
  have hsplits : Bℂ.charpoly.Splits := IsAlgClosed.splits Bℂ.charpoly
  have hcard : Bℂ.charpoly.roots.card = l := by
    have hdeg : Bℂ.charpoly.natDegree = l := by simp [Bℂ.charpoly_natDegree_eq_dim]
    exact hsplits.natDegree_eq_card_roots.symm.trans hdeg
  have hl_pos : 1 ≤ l := by
    have hpos : 0 < Bℂ.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hρ_mem⟩
    omega
  have hzeros_card : (Bℂ.charpoly.roots.filter (· = 0)).card = l - 1 := by
    have hsplit : Bℂ.charpoly.roots = nz + Bℂ.charpoly.roots.filter (· = 0) := by
      simpa [nz, not_not] using (Multiset.filter_add_not (fun μ : ℂ => μ ≠ 0) Bℂ.charpoly.roots).symm
    have hc := congrArg Multiset.card hsplit
    rw [hcard, Multiset.card_add, hnz_eq, Multiset.card_singleton] at hc
    omega
  have hzeros_eq : Bℂ.charpoly.roots.filter (· = 0) = Multiset.replicate (l - 1) (0 : ℂ) := by
    rw [Multiset.eq_replicate]
    refine ⟨hzeros_card, fun μ hμ => (Multiset.mem_filter.mp hμ).2⟩
  have hroots_eq : Bℂ.charpoly.roots = {(1 : ℂ)} + Multiset.replicate (l - 1) (0 : ℂ) := by
    have hsplit : Bℂ.charpoly.roots = nz + Bℂ.charpoly.roots.filter (· = 0) := by
      simpa [nz, not_not] using (Multiset.filter_add_not (fun μ : ℂ => μ ≠ 0) Bℂ.charpoly.roots).symm
    rw [hsplit, hnz_eq, hzeros_eq]
  have hchar : Bℂ.charpoly = (Bℂ.charpoly.roots.map (fun μ => X - C μ)).prod :=
    hsplits.eq_prod_roots_of_monic Bℂ.charpoly_monic
  refine ⟨?_, hl_pos⟩
  rw [hchar, hroots_eq, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton,
    Multiset.prod_singleton, Multiset.map_replicate, Multiset.prod_replicate]
  simp [mul_comm]

/-- If `B ∈ M_l(ℤ)` has dominant simple positive eigenvalue `ρ = 1`, then `B` is shift equivalent
over `ℤ` to the `1 × 1` primitive matrix `(1)`. -/
theorem int_rho_eq_one_shiftEquivalent_one {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ)
    (hdom : HasDominantSimplePositiveEigenvalueInt B 1) :
    ShiftEquivalent B (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
  have ⟨hcharC, hl_pos⟩ := (int_dominant_eigenvalue_ge_one B hdom).2 rfl
  have hcharZ : B.charpoly = X ^ (l - 1) * (X - 1) := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    have hmap : B.charpoly.map (Int.castRingHom ℂ) = (intToComplexMatrix B).charpoly := by
      unfold intToComplexMatrix
      exact (Matrix.charpoly_map B (Int.castRingHom ℂ)).symm
    rw [hmap, hcharC]
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub]
  have hch : B ^ (l - 1) * (B - 1) = 0 := by
    have h := Matrix.aeval_self_charpoly B
    rw [hcharZ] at h
    simpa [map_mul, map_pow, map_sub] using h
  set E : Matrix (Fin l) (Fin l) ℤ := B ^ (l - 1)
  have hEB : E * B = E := by
    have : E * B - E = 0 := by calc E * B - E = E * (B - 1) := by rw [mul_sub, mul_one]
      _ = 0 := hch
    exact sub_eq_zero.mp this
  have hBE : B * E = E := by
    have hcomm : B * E = E * B := by dsimp [E]; rw [← pow_succ', ← pow_succ]
    rw [hcomm, hEB]
  have hEpows : ∀ k : ℕ, E * B ^ k = E := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, hEB]
  have hEidem : E * E = E := hEpows (l - 1)
  by_cases hl1 : l = 1
  · subst hl1
    have hB1 : B = 1 := sub_eq_zero.mp (by simpa [E] using hch)
    rw [hB1]
    exact ShiftEquivalent.refl 1
  · have hl2 : 2 ≤ l := by omega
    let fE : (Fin l → ℤ) →ₗ[ℤ] (Fin l → ℤ) := Matrix.mulVecLin E
    let W : Submodule ℤ (Fin l → ℤ) := LinearMap.range fE
    rcases Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin l)) W with ⟨r, ⟨b⟩⟩
    let Xmat : Matrix (Fin l) (Fin r) ℤ := Matrix.of (fun i j => (b j : Fin l → ℤ) i)
    let Ymat : Matrix (Fin r) (Fin l) ℤ := Matrix.of (fun j i =>
      b.repr ⟨fE (Pi.single i 1), LinearMap.mem_range_self fE _⟩ j)
    have hXY : Xmat * Ymat = E := by
      ext i k
      simp only [Xmat, Ymat, Matrix.mul_apply, Matrix.of_apply]
      have hrepr := b.sum_repr ⟨fE (Pi.single k 1), LinearMap.mem_range_self fE _⟩
      have hval := congrArg (fun x : W => (x : Fin l → ℤ) i) hrepr
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul] at hval
      calc ∑ x : Fin r, (b x : Fin l → ℤ) i * b.repr ⟨fE (Pi.single k 1), _⟩ x
          = ∑ x : Fin r, b.repr ⟨fE (Pi.single k 1), _⟩ x * (b x : Fin l → ℤ) i :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = fE (Pi.single k 1) i := hval
        _ = E i k := by simp [fE, Matrix.mulVec_single]
    have hYX : Ymat * Xmat = (1 : Matrix (Fin r) (Fin r) ℤ) := by
      ext j k
      simp only [Ymat, Xmat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hlin : ∑ i : Fin l, (b k : Fin l → ℤ) i •
          (⟨fE (Pi.single i 1), LinearMap.mem_range_self fE _⟩ : W) =
          ⟨fE (b k : Fin l → ℤ), LinearMap.mem_range_self fE _⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← map_smul, ← map_sum]
        congr 1; ext m; simp [Finset.sum_apply, Pi.single_apply]
      have hfE_bk : fE (b k : Fin l → ℤ) = (b k : Fin l → ℤ) := by
        rcases (b k).2 with ⟨u, hu⟩
        rw [← hu]; change E *ᵥ (E *ᵥ u) = E *ᵥ u; rw [Matrix.mulVec_mulVec, hEidem]
      have hlin' : ∑ i : Fin l, (b k : Fin l → ℤ) i •
          (⟨fE (Pi.single i 1), LinearMap.mem_range_self fE _⟩ : W) = b k := by
        rw [hlin]; exact Subtype.ext hfE_bk
      have happly := congrArg (fun w : W => b.repr w j) hlin'
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply] at happly
      calc ∑ i : Fin l, b.repr ⟨fE (Pi.single i 1), _⟩ j * (b k : Fin l → ℤ) i
          = ∑ i : Fin l, (b k : Fin l → ℤ) i * b.repr ⟨fE (Pi.single i 1), _⟩ j :=
              Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = if k = j then 1 else 0 := happly
        _ = if j = k then 1 else 0 := by by_cases hjk : j = k <;> simp [hjk, eq_comm]
    have hBX : B * Xmat = Xmat := by
      have h1 : E * Xmat = Xmat := by rw [← hXY, Matrix.mul_assoc, hYX, Matrix.mul_one]
      calc B * Xmat = B * (E * Xmat) := by rw [h1]
        _ = (B * E) * Xmat := by rw [Matrix.mul_assoc]
        _ = E * Xmat := by rw [hBE]
        _ = Xmat := h1
    have hYB : Ymat * B = Ymat := by
      have h1 : Ymat * E = Ymat := by rw [← hXY, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
      calc Ymat * B = (Ymat * E) * B := by rw [h1]
        _ = Ymat * (E * B) := by rw [Matrix.mul_assoc]
        _ = Ymat * E := by rw [hEB]
        _ = Ymat := h1
    have htr_r : E.trace = (r : ℤ) := by
      rw [← hXY, Matrix.trace_mul_comm, hYX, Matrix.trace_one, Fintype.card_fin]
    have htr_1 : (E.trace : ℂ) = 1 := by
      have hmap : (E.trace : ℂ) = ((intToComplexMatrix B) ^ (l - 1)).trace := by
        have hpow_map : (B ^ (l - 1)).map (Int.castRingHom ℂ) = (intToComplexMatrix B) ^ (l - 1) := by
          change (Int.castRingHom ℂ).mapMatrix (B ^ (l - 1)) = ((Int.castRingHom ℂ).mapMatrix B) ^ (l - 1)
          exact map_pow (Int.castRingHom ℂ).mapMatrix B (l - 1)
        rw [← hpow_map]
        dsimp [E]
        simp [Matrix.trace, Matrix.diag]
      rw [hmap, trace_pow_eq_sum_roots_charpoly]
      have hroots : (intToComplexMatrix B).charpoly.roots =
          {(1 : ℂ)} + Multiset.replicate (l - 1) (0 : ℂ) := by
        have hne : ((X : ℂ[X]) ^ (l - 1)) * (X - C (1 : ℂ)) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 1)
        rw [hcharC, show (X - 1 : ℂ[X]) = X - C (1 : ℂ) by simp,
          Polynomial.roots_mul hne, Polynomial.roots_pow, Polynomial.roots_X,
          Polynomial.roots_X_sub_C, add_comm, Multiset.nsmul_singleton]
      rw [hroots, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_replicate, Multiset.sum_replicate, one_pow, zero_pow (by omega : l - 1 ≠ 0)]
      simp
    have hr1 : r = 1 := by
      have hZ : (r : ℤ) = 1 := by
        apply Int.cast_injective (α := ℂ)
        rw [← htr_r, htr_1]; simp
      omega
    subst hr1
    refine ⟨l - 1, by omega, Xmat, Ymat, ?_, ?_, hXY, ?_⟩
    · rw [Matrix.mul_one, hBX]
    · rw [Matrix.one_mul, hYB]
    · rw [one_pow, hYX]

end GeneralizedSpectralConjecture
