import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.SubringDichotomy
import GeneralizedSpectralConjecture.WeightedSeries
import GeneralizedSpectralConjecture.StrongShiftEquiv
import GeneralizedSpectralConjecture.ScalarRenewal
import GeneralizedSpectralConjecture.HolomorphicRing
import GeneralizedSpectralConjecture.IntegerNormalization

/-!
# Graph Mixing, Shared-Stage Assembly, and Primitive Expansion (§4–5)

This file formalizes Sections 4 and 5 of the paper:

* **Lemma 4.1 (`lemma_4_1_graph_mixing`)**: constructs an elementary polynomial matrix
  `T ∈ GL_l(S[t])` (`IsElemPoly T`) with `e₁ᵀ T⁻¹ = w` (monomials `t^{a_j}`, `a_0 = 0`)
  such that for sufficiently large truncation order `L`, the rational return matrix
  `K = I - T P_L diag(D⁻¹, 1, ..., 1) T⁻¹` has nonnegative Taylor coefficients, zero constant
  term, uniform exponential lower bound `[t^n] K_{ij} ≥ c δ⁻ⁿ` for `n ≥ n₀`, and
  polynomial differences `K_{ij} - w_j K_{i0} ∈ S[t]`.
* **Lemma 5.1 (`lemma_5_1_graph_assembly`)**: decomposes `K = G + ∑_{j=1}^m H_j w / D_j`
  with nonnegative `G ∈ S[t]^{l×l}`, `G(0) = 0`, `H_j ∈ t^{j+1} S[t]^l`, and every entry of
  `H_m` nonzero, using `lemma_2_2_scalar_peeling`.
* **Destination-suffix graph expansion (`expandMat`)**: expands any nonnegative zero-constant
  polynomial matrix `W ∈ M_M(S[t])` (where every vertex has an incoming edge) to an ordinary
  nonnegative matrix `A ∈ M_N(S)` by sharing deterministic suffix chains per destination.
* **Primitivity (`isPrimitive_expandMat`, `isPrimitive_stageExpandGraph`)**: proves that
  strong connectivity plus two consecutive positive self-loop lengths yields a primitive
  matrix, and instantiates this on the assembled hub-and-stage graph.
-/

open scoped Matrix Polynomial BigOperators
open Filter Topology

namespace GeneralizedSpectralConjecture

/-! ### Part 1: Elementary polynomial & power-series helpers -/

/-- Repeated `Polynomial.divX`: shifts coefficients down by `k`. -/
noncomputable def shiftDownPoly {R : Type*} [CommRing R] : ℕ → R[X] → R[X]
  | 0, P => P
  | k + 1, P => (shiftDownPoly k P).divX

lemma coeff_shiftDownPoly {R : Type*} [CommRing R] (k : ℕ) (P : R[X]) (n : ℕ) :
    (shiftDownPoly k P).coeff n = P.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp [shiftDownPoly]
  | succ k ih =>
    simp only [shiftDownPoly, Polynomial.coeff_divX, ih]
    congr 1; omega

lemma X_pow_mul_shiftDownPoly {R : Type*} [CommRing R] {k : ℕ} {P : R[X]}
    (hvan : ∀ n < k, P.coeff n = 0) :
    Polynomial.X ^ k * shiftDownPoly k P = P := by
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : k ≤ n
  · rw [if_pos h, coeff_shiftDownPoly, Nat.sub_add_cancel h]
  · rw [if_neg h]; exact (hvan n (by omega)).symm

lemma coeff_mul_eq_zero_of_vanish {R : Type*} [CommRing R] {L : ℕ} {f : PowerSeries R}
    (hf : ∀ n ≤ L, PowerSeries.coeff n f = 0) (g : PowerSeries R) :
    ∀ n ≤ L, PowerSeries.coeff n (g * f) = 0 := by
  intro n hn
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a g * PowerSeries.coeff b f)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hf (n - k) (by omega), mul_zero]

lemma coeff_mul_eq_zero_of_vanish_left {R : Type*} [CommRing R] {L : ℕ} {f : PowerSeries R}
    (hf : ∀ n ≤ L, PowerSeries.coeff n f = 0) (g : PowerSeries R) :
    ∀ n ≤ L, PowerSeries.coeff n (f * g) = 0 := by
  rw [mul_comm]; exact coeff_mul_eq_zero_of_vanish hf g

lemma hasWeightedNorm_poly (δ : ℝ) (P : ℝ[X]) :
    HasWeightedNorm δ (P : PowerSeries ℝ) := by
  refine summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun n hn => ?_
  have hgt : P.natDegree < n := by simp only [Finset.mem_range] at hn; omega
  simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

lemma abs_coeff_mul_le_weightedNorm {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    {e v : PowerSeries ℝ} (he : HasWeightedNorm δ e)
    (hv : ∀ n : ℕ, |PowerSeries.coeff n v| ≤ C * (δ⁻¹) ^ n) (n : ℕ) :
    |PowerSeries.coeff n (e * v)| ≤ C * weightedNorm δ e * (δ⁻¹) ^ n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a e * PowerSeries.coeff b v)]
  have h1 : |∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k e * PowerSeries.coeff (n - k) v| ≤
      ∑ k ∈ Finset.range (n + 1), |PowerSeries.coeff k e| * (C * (δ⁻¹) ^ (n - k)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv (n - k)) (abs_nonneg _)
  have h2 : ∑ k ∈ Finset.range (n + 1), |PowerSeries.coeff k e| * (C * (δ⁻¹) ^ (n - k)) =
      C * (∑ k ∈ Finset.range (n + 1), ‖PowerSeries.coeff k e‖ * δ ^ k) * (δ⁻¹) ^ n := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := by simp only [Finset.mem_range] at hk; omega
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hkle
    have hpow : (δ⁻¹) ^ (n - k) = δ ^ k * (δ⁻¹) ^ n := by
      calc (δ⁻¹) ^ (n - k) = (δ⁻¹) ^ (n - k) * ((δ⁻¹) ^ k * δ ^ k) := by
            rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ), one_pow, mul_one]
        _ = δ ^ k * ((δ⁻¹) ^ k * (δ⁻¹) ^ (n - k)) := by ring
        _ = δ ^ k * (δ⁻¹) ^ n := by rw [← pow_add, hadd]
    rw [hpow, Real.norm_eq_abs]; ring
  have h3 : ∑ k ∈ Finset.range (n + 1), ‖PowerSeries.coeff k e‖ * δ ^ k ≤ weightedNorm δ e :=
    he.sum_le_tsum (Finset.range (n + 1)) fun k _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg (le_of_lt hδ) k)
  calc |∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k e * PowerSeries.coeff (n - k) v|
      ≤ C * (∑ k ∈ Finset.range (n + 1), ‖PowerSeries.coeff k e‖ * δ ^ k) * (δ⁻¹) ^ n := by
        rw [← h2]; exact h1
    _ ≤ C * weightedNorm δ e * (δ⁻¹) ^ n := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC)
          (pow_nonneg (inv_nonneg.mpr (le_of_lt hδ)) n)

/-- Product of `transvection 0 j c` over `j ∈ Finset.univ` with `j ≠ 0`. -/
private lemma exists_row0_transv_prod {R : Type*} [CommRing R] {l : ℕ} (hl : 1 ≤ l) (f : R[X]) :
    ∃ M : Matrix (Fin l) (Fin l) R[X],
      IsElemPoly M ∧
      ∀ i j : Fin l, M i j = (if i = j then 1 else 0) + (if i = ⟨0, hl⟩ ∧ j ≠ ⟨0, hl⟩ then f else 0) := by
  have haux : ∀ t ≤ l, ∃ M : Matrix (Fin l) (Fin l) R[X],
      IsElemPoly M ∧
      ∀ i j : Fin l, M i j =
        (if i = j then 1 else 0) + (if i = ⟨0, hl⟩ ∧ j ≠ ⟨0, hl⟩ ∧ j.val < t then f else 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨1, IsElemPoly.one, fun i j => ?_⟩
      simp [Matrix.one_apply]
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨M, hM, hM_eq⟩
      by_cases ht0 : t = 0
      · refine ⟨M, hM, fun i j => ?_⟩
        rw [hM_eq i j]
        have hiff : (i = ⟨0, hl⟩ ∧ j ≠ ⟨0, hl⟩ ∧ j.val < t) ↔ (i = ⟨0, hl⟩ ∧ j ≠ ⟨0, hl⟩ ∧ j.val < t + 1) := by
          subst ht0
          constructor
          · intro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
          · intro ⟨_, h2, h3⟩
            have hj0 : j = ⟨0, hl⟩ := Fin.ext (by dsimp; omega)
            exact absurd hj0 h2
        simp [hiff]
      · let j_t : Fin l := ⟨t, by omega⟩
        have h0ne : (⟨0, hl⟩ : Fin l) ≠ j_t := fun h => ht0 (congrArg Fin.val h).symm
        let E := Matrix.transvection (⟨0, hl⟩ : Fin l) j_t f
        refine ⟨E * M, IsElemPoly.mul (IsElemPoly.transv _ _ h0ne f) hM, fun i j => ?_⟩
        by_cases hi0 : i = ⟨0, hl⟩
        · subst hi0
          rw [Matrix.transvection_mul_apply_same, hM_eq, hM_eq]
          have hjt_ne0 : j_t ≠ ⟨0, hl⟩ := h0ne.symm
          simp only [hjt_ne0, false_and, ↓reduceIte, add_zero]
          by_cases hjj : j_t = j
          · subst hjj
            have hj_lt : ¬ j_t.val < t := by dsimp [j_t]; omega
            have hj_lt1 : j_t.val < t + 1 := by dsimp [j_t]; omega
            simp [h0ne, hjt_ne0, hj_lt, hj_lt1]
          · have hiff : j.val < t ↔ j.val < t + 1 := by
              have : j.val ≠ t := fun h => hjj (Fin.ext h.symm)
              omega
            simp [hjj, hiff]
        · rw [Matrix.transvection_mul_apply_of_ne _ _ i j hi0, hM_eq]
          simp [hi0]
  rcases haux l le_rfl with ⟨M, hM, hM_eq⟩
  refine ⟨M, hM, fun i j => ?_⟩
  rw [hM_eq i j]; simp [j.isLt]

/-- Product of `transvection j 0 f` over `j ∈ Finset.univ` with `j ≠ 0`. -/
private lemma exists_col0_transv_prod {R : Type*} [CommRing R] {l : ℕ} (hl : 1 ≤ l) (f : R[X]) :
    ∃ M : Matrix (Fin l) (Fin l) R[X],
      IsElemPoly M ∧
      ∀ i j : Fin l, M i j = (if i = j then 1 else 0) + (if i ≠ ⟨0, hl⟩ ∧ j = ⟨0, hl⟩ then f else 0) := by
  have haux : ∀ t ≤ l, ∃ M : Matrix (Fin l) (Fin l) R[X],
      IsElemPoly M ∧
      ∀ i j : Fin l, M i j =
        (if i = j then 1 else 0) + (if i ≠ ⟨0, hl⟩ ∧ i.val < t ∧ j = ⟨0, hl⟩ then f else 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨1, IsElemPoly.one, fun i j => ?_⟩
      simp [Matrix.one_apply]
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨M, hM, hM_eq⟩
      by_cases ht0 : t = 0
      · refine ⟨M, hM, fun i j => ?_⟩
        rw [hM_eq i j]
        have hiff : (i ≠ ⟨0, hl⟩ ∧ i.val < t ∧ j = ⟨0, hl⟩) ↔ (i ≠ ⟨0, hl⟩ ∧ i.val < t + 1 ∧ j = ⟨0, hl⟩) := by
          subst ht0
          constructor
          · intro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
          · intro ⟨h1, h2, _⟩
            exact absurd (Fin.ext (by dsimp; omega) : i = ⟨0, hl⟩) h1
        simp [hiff]
      · let i_t : Fin l := ⟨t, by omega⟩
        have hne0 : i_t ≠ ⟨0, hl⟩ := fun h => ht0 (congrArg Fin.val h)
        let E := Matrix.transvection i_t (⟨0, hl⟩ : Fin l) f
        refine ⟨E * M, IsElemPoly.mul (IsElemPoly.transv _ _ hne0 f) hM, fun i j => ?_⟩
        by_cases hit : i = i_t
        · subst hit
          rw [Matrix.transvection_mul_apply_same, hM_eq, hM_eq]
          have hilt : ¬ i_t.val < t := by dsimp [i_t]; omega
          have hilt1 : i_t.val < t + 1 := by dsimp [i_t]; omega
          by_cases hj0 : j = ⟨0, hl⟩
          · subst hj0; simp [hne0, hilt, hilt1]
          · simp [hne0, hj0, Ne.symm hj0, hilt, hilt1]
        · rw [Matrix.transvection_mul_apply_of_ne _ _ i j hit, hM_eq]
          have hiff : i.val < t ↔ i.val < t + 1 := by
            have : i.val ≠ t := fun h => hit (Fin.ext h)
            omega
          simp [hiff]
  rcases haux l le_rfl with ⟨M, hM, hM_eq⟩
  refine ⟨M, hM, fun i j => ?_⟩
  rw [hM_eq i j]; simp [i.isLt]

/-! ### Part 2: Lemma 4.1 (Graph Mixing) -/

/-- Bundled output of Lemma 4.1 (`lemma_4_1_graph_mixing`). -/
structure GraphMixingData (S : Subring ℝ) {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ} {N₀ : ℕ}
    (rd : ScalarRenewalData S B ρ β N₀) where
  U_L : Matrix (Fin l) (Fin l) S[X]
  V_L : Matrix (Fin l) (Fin l) S[X]
  hU_L : IsElemPoly U_L
  hV_L : IsElemPoly V_L
  T : Matrix (Fin l) (Fin l) S[X]
  T_inv : Matrix (Fin l) (Fin l) S[X]
  hT : IsElemPoly T
  hT_inv : IsElemPoly T_inv
  hT_mul : T * T_inv = 1
  hT_inv_mul : T_inv * T = 1
  a_exp : Fin l → ℕ
  ha_zero : a_exp ⟨0, hl⟩ = 0
  hT_inv_row0 : ∀ j : Fin l, T_inv ⟨0, hl⟩ j = Polynomial.X ^ (a_exp j)
  K : Matrix (Fin l) (Fin l) (PowerSeries S)
  hK_def : K = (1 : Matrix (Fin l) (Fin l) (PowerSeries S)) -
    (T.map (Polynomial.coeToPowerSeries.ringHom (R := S))) *
    ((U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_L).map
      (Polynomial.coeToPowerSeries.ringHom (R := S))) *
    (Matrix.diagonal fun i : Fin l => if i.val = 0 then polyInvOne (prefixProd rd.h rd.m) else 1) *
    (T_inv.map (Polynomial.coeToPowerSeries.ringHom (R := S)))
  hK_nn : ∀ i j n, (0 : ℝ) ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)
  hK_zero : ∀ i j, PowerSeries.coeff 0 (K i j) = 0
  c_lb : ℝ
  hc_lb : 0 < c_lb
  n₀ : ℕ
  hK_lb : ∀ i j n, n₀ ≤ n → c_lb * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)
  Δ : Matrix (Fin l) (Fin l) S[X]
  hΔ : ∀ i j, K i j - ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * K i ⟨0, hl⟩ = (Δ i j : PowerSeries S)
  hDK_poly : ∀ i, ∃ Q : S[X], (Q : PowerSeries S) = (prefixProd rd.h rd.m : PowerSeries S) * K i ⟨0, hl⟩

/-- **Lemma 4.1 (`lemma_4_1_graph_mixing_eventually`, literal full-sequence form)**:
Given `rd : ScalarRenewalData S B ρ β N₀` with `0 < ρ` (and `rd.δ < 1` when `S = ⊥`),
there exist a fixed elementary polynomial mixing matrix `T ∈ GL_l(S[t])` (with inverse `T_inv`
whose first row is `w_j = t^{a_j}`, `a_0 = 0`), a uniform positive constant `c > 0`, and a
threshold `n₀` such that for **every** sequence of polynomial pencils `P : ℕ → M_l(S[t])`
eventually agreeing with `diag(revCharPoly B, 1, ..., 1)` through degree `L` and converging
to it in `‖·‖_δ`, for **all sufficiently large `L`** (`∀ᶠ L in Filter.atTop`), the return
matrix `K_L = I - T P_L diag(D⁻¹, 1, ..., 1) T⁻¹` has nonnegative entries, zero constant term,
uniform exponential lower bound `c * δ⁻ⁿ` for `n ≥ n₀`, polynomial column differences
`K_{ij} - t^{a_j} K_{i0} ∈ S[t]`, and polynomial first column `D K_{i0} ∈ S[t]`. -/
theorem lemma_4_1_graph_mixing_eventually {S : Subring ℝ} {k l : ℕ} (hl : 1 ≤ l)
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
            (prefixProd rd.h rd.m : PowerSeries S) * K i ⟨0, hl⟩) := by
  let D : S[X] := prefixProd rd.h rd.m
  let U : PowerSeries S := 1 - (revCharPoly B : PowerSeries S) * polyInvOne D
  have hδ0 : 0 < rd.δ := lt_trans (div_pos one_pos hρ) rd.hδ_lo
  have hδinv0 : 0 < rd.δ⁻¹ := inv_pos.mpr hδ0
  have hD_eval0 : D.eval 0 = 1 := prefixProd_eval_zero rd.h_eval_zero rd.m
  -- Step 1: Coefficient bounds for `U` from `rd.prefix_limit 0`.
  have hU_nn : ∀ n : ℕ, (0 : ℝ) ≤ ((PowerSeries.coeff n U : S) : ℝ) := by
    intro n
    by_cases hn : n ≤ rd.N
    · rw [rd.R_star_vanish n hn]; simp
    · exact le_of_lt (rd.R_star_pos n (by omega))
  have hU_zero : PowerSeries.coeff 0 U = 0 := rd.R_star_vanish 0 (Nat.zero_le _)
  rcases rd.prefix_limit 0 (by have := rd.hm; omega) with ⟨c_star, hc_star, hU_lim⟩
  have hU_lim' : Tendsto (fun n : ℕ => ((PowerSeries.coeff n U : S) : ℝ) / (rd.δ⁻¹) ^ n) atTop (nhds c_star) := by
    simpa [U, D, prefixProd_zero] using hU_lim
  rcases (Metric.tendsto_atTop.mp hU_lim') (c_star / 2) (by linarith) with ⟨n₁, hn₁⟩
  have hU_lb : ∀ n ≥ n₁, (c_star / 2) * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n U : S) : ℝ) := by
    intro n hn
    have h1 := hn₁ n hn
    rw [Real.dist_eq, abs_lt] at h1
    have h2 : c_star / 2 < ((PowerSeries.coeff n U : S) : ℝ) / (rd.δ⁻¹) ^ n := by linarith
    have hpow : 0 < (rd.δ⁻¹) ^ n := pow_pos hδinv0 n
    exact (le_div_iff₀ hpow).mp (le_of_lt h2)
  have hU_ub_ex : ∃ C_U > 0, ∀ n : ℕ, ((PowerSeries.coeff n U : S) : ℝ) ≤ C_U * (rd.δ⁻¹) ^ n := by
    let f : ℕ → ℝ := fun n => ((PowerSeries.coeff n U : S) : ℝ) / (rd.δ⁻¹) ^ n
    let M₀ : ℝ := (Finset.range (n₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ f
    let C_U : ℝ := max (max M₀ (3 * c_star / 2)) 1
    refine ⟨C_U, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n => ?_⟩
    have hfn : f n ≤ C_U := by
      by_cases hn : n ≤ n₁
      · have hle : f n ≤ M₀ := Finset.le_sup' f (Finset.mem_range.mpr (by omega))
        exact hle.trans ((le_max_left _ _).trans (le_max_left _ _))
      · have h1 := hn₁ n (by omega)
        rw [Real.dist_eq, abs_lt] at h1
        have hle : f n ≤ 3 * c_star / 2 := by dsimp [f]; linarith
        exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hpow : 0 < (rd.δ⁻¹) ^ n := pow_pos hδinv0 n
    exact (div_le_iff₀ hpow).mp hfn
  rcases hU_ub_ex with ⟨C_U, hCU_pos, hU_ub⟩
  -- Step 2: Construct mixing matrix `T, T_inv` (`IsElemPoly`) and monomial row `w_j = X^(a_exp j)`
  -- so `M_main := U * (T e₀) * w` has nonnegative coeffs, zero constant, and uniform lower bound `c₁ (δ⁻¹)^n`.
  have hmix : ∃ (T T_inv : Matrix (Fin l) (Fin l) S[X]) (a_exp : Fin l → ℕ) (c₁ : ℝ) (n₀ : ℕ),
      IsElemPoly T ∧ IsElemPoly T_inv ∧ T * T_inv = 1 ∧ T_inv * T = 1 ∧
      a_exp ⟨0, hl⟩ = 0 ∧ (∀ j, T_inv ⟨0, hl⟩ j = Polynomial.X ^ (a_exp j)) ∧
      0 < c₁ ∧
      (∀ i j n, (0 : ℝ) ≤ ((PowerSeries.coeff n ((T i ⟨0, hl⟩ : PowerSeries S) *
        ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * U) : S) : ℝ)) ∧
      (∀ i j, PowerSeries.coeff 0 ((T i ⟨0, hl⟩ : PowerSeries S) *
        ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * U) = 0) ∧
      (∀ i j n, n₀ ≤ n → c₁ * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n ((T i ⟨0, hl⟩ : PowerSeries S) *
        ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * U) : S) : ℝ)) := by
    by_cases hl1 : l = 1
    · refine ⟨1, 1, fun _ => 0, c_star / 2, n₁, IsElemPoly.one, IsElemPoly.one,
        by simp, by simp, rfl, fun j => ?_, by linarith, ?_, ?_, ?_⟩
      · have hj0 : j = ⟨0, hl⟩ := Fin.ext (by have := j.isLt; omega)
        subst hj0; simp
      · intro i j n
        have hi0 : i = ⟨0, hl⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0; simp [hU_nn n]
      · intro i j
        have hi0 : i = ⟨0, hl⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0; simp [hU_zero]
      · intro i j n hn
        have hi0 : i = ⟨0, hl⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0
        simpa only [Matrix.one_apply_eq, pow_zero, Polynomial.coe_one, one_mul] using hU_lb n hn
    · have hl2 : 2 ≤ l := by omega
      rcases subring_eq_bot_or_dense S with hbot | hdense
      · -- Integer case `S = ⊥`: `δ < 1`, use `T = T_upper(-X^h) * T_lower(X^h)`.
        have hδ1 : rd.δ < 1 := hδ_int hbot
        have hlim_pow : Tendsto (fun h : ℕ => rd.δ ^ (2 * h)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hδ0) hδ1).comp
            (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun h hh => by omega⟩)
        have hthr_pos : 0 < c_star / (4 * ((l - 1 : ℕ) : ℝ) * C_U) := by
          have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l - 1 by omega)
          positivity
        rcases (Metric.tendsto_atTop.mp hlim_pow) (c_star / (4 * ((l - 1 : ℕ) : ℝ) * C_U)) hthr_pos with ⟨h₀, hh₀⟩
        let h : ℕ := max h₀ (n₁ + 1)
        have hh_n1 : n₁ ≤ 2 * h := by dsimp [h]; omega
        have hh_small : ((l - 1 : ℕ) : ℝ) * C_U * rd.δ ^ (2 * h) < c_star / 4 := by
          have h1 := hh₀ h (le_max_left h₀ (n₁ + 1))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt hδ0) (2 * h))] at h1
          have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l - 1 by omega)
          have hden : 0 < 4 * ((l - 1 : ℕ) : ℝ) * C_U := by positivity
          have hmul := (lt_div_iff₀ hden).mp h1
          linarith
        rcases exists_row0_transv_prod hl (-Polynomial.X ^ h : S[X]) with ⟨TU, hTU, hTU_eq⟩
        rcases exists_row0_transv_prod hl (Polynomial.X ^ h : S[X]) with ⟨TU_inv, hTU_inv, hTU_inv_eq⟩
        rcases exists_col0_transv_prod hl (Polynomial.X ^ h : S[X]) with ⟨TL, hTL, hTL_eq⟩
        rcases exists_col0_transv_prod hl (-Polynomial.X ^ h : S[X]) with ⟨TL_inv, hTL_inv, hTL_inv_eq⟩
        have hTU_mul : TU * TU_inv = 1 := by
          ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
              · simp [hTU_eq, hTU_inv_eq]
              · intro k _ hk; simp [hTU_inv_eq, hk]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hsub : ({(⟨0, hl⟩ : Fin l), j} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair (Ne.symm hj0)]
                simp [hTU_eq, hTU_inv_eq, hj0, Ne.symm hj0]
              · intro k _ hk
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                have hkj : k ≠ j := fun h => hk (by simp [h])
                simp [hTU_inv_eq, hk0, hkj]
          · rw [Finset.sum_eq_single i]
            · simp [hTU_eq, hTU_inv_eq, hi0]
            · intro k _ hki; simp [hTU_eq, hi0, Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hTU_inv_mul : TU_inv * TU = 1 := by
          ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
              · simp [hTU_eq, hTU_inv_eq]
              · intro k _ hk; simp [hTU_eq, hk]
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hsub : ({(⟨0, hl⟩ : Fin l), j} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair (Ne.symm hj0)]
                simp [hTU_eq, hTU_inv_eq, hj0, Ne.symm hj0]
              · intro k _ hk
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                have hkj : k ≠ j := fun h => hk (by simp [h])
                simp [hTU_eq, hk0, hkj]
          · rw [Finset.sum_eq_single i]
            · simp [hTU_eq, hTU_inv_eq, hi0]
            · intro k _ hki; simp [hTU_inv_eq, hi0, Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hTL_mul : TL * TL_inv = 1 := by
          ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
            · simp [hTL_eq, hTL_inv_eq]
            · intro k _ hk; simp [hTL_eq, Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              have hsub : ({i, (⟨0, hl⟩ : Fin l)} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair hi0]
                simp [hTL_eq, hTL_inv_eq, hi0]
              · intro k _ hk
                have hki : k ≠ i := fun h => hk (by simp [h])
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                simp [hTL_eq, hki.symm, hk0]
            · rw [Finset.sum_eq_single j]
              · simp [hTL_eq, hTL_inv_eq, hj0]
              · intro k _ hkj; simp [hTL_inv_eq, hj0, hkj]
              · intro h; exact absurd (Finset.mem_univ _) h
        have hTL_inv_mul : TL_inv * TL = 1 := by
          ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
            · simp [hTL_eq, hTL_inv_eq]
            · intro k _ hk; simp [hTL_inv_eq, Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              have hsub : ({i, (⟨0, hl⟩ : Fin l)} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair hi0]
                simp [hTL_eq, hTL_inv_eq, hi0]
              · intro k _ hk
                have hki : k ≠ i := fun h => hk (by simp [h])
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                simp [hTL_inv_eq, hki.symm, hk0]
            · rw [Finset.sum_eq_single j]
              · simp [hTL_eq, hTL_inv_eq, hj0]
              · intro k _ hkj; simp [hTL_eq, hj0, hkj]
              · intro h; exact absurd (Finset.mem_univ _) h
        let T := TU * TL
        let T_inv := TL_inv * TU_inv
        let a_exp : Fin l → ℕ := fun j => if j = ⟨0, hl⟩ then 0 else h
        have hT_mul : T * T_inv = 1 := by
          dsimp [T, T_inv]
          calc TU * TL * (TL_inv * TU_inv) = TU * (TL * TL_inv) * TU_inv := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hTL_mul, Matrix.mul_one, hTU_mul]
        have hT_inv_mul : T_inv * T = 1 := by
          dsimp [T, T_inv]
          calc TL_inv * TU_inv * (TU * TL) = TL_inv * (TU_inv * TU) * TL := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [hTU_inv_mul, Matrix.mul_one, hTL_inv_mul]
        have hT_inv_row0 : ∀ j : Fin l, T_inv ⟨0, hl⟩ j = Polynomial.X ^ (a_exp j) := by
          intro j
          dsimp [T_inv, a_exp]; rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
          · by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0; simp [hTL_inv_eq, hTU_inv_eq]
            · simp [hTL_inv_eq, hTU_inv_eq, hj0, Ne.symm hj0]
          · intro k _ hk; simp [hTL_inv_eq, Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hT_col0 : ∀ i : Fin l, T i ⟨0, hl⟩ =
            if i = ⟨0, hl⟩ then 1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) else Polynomial.X ^ h := by
          intro i
          dsimp [T]; rw [Matrix.mul_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hl⟩ : Fin l))]
            have h0term : TU ⟨0, hl⟩ ⟨0, hl⟩ * TL ⟨0, hl⟩ ⟨0, hl⟩ = 1 := by simp [hTU_eq, hTL_eq]
            have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TU ⟨0, hl⟩ k * TL k ⟨0, hl⟩ =
                -(((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h)) := by
              have hterm : ∀ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l),
                  TU ⟨0, hl⟩ k * TL k ⟨0, hl⟩ = -(Polynomial.X ^ (2 * h)) := by
                intro k hk
                have hk0 : k ≠ ⟨0, hl⟩ := (Finset.mem_erase.mp hk).1
                simp [hTU_eq, hTL_eq, hk0, Ne.symm hk0, ← pow_add, show h + h = 2 * h by omega]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul]
              ring
            rw [h0term, hrest]; ring
          · rw [if_neg hi0, Finset.sum_eq_single i]
            · simp [hTU_eq, hTL_eq, hi0]
            · intro k _ hki; simp [hTU_eq, hi0, Ne.symm hki]
            · intro h; exact absurd (Finset.mem_univ _) h
        -- Check positivity & lower bound for `T i 0 * X^(a_exp j) * U`.
        have h0_series : ∀ n : ℕ,
            ((PowerSeries.coeff n (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) : S) : ℝ) =
            ((PowerSeries.coeff n U : S) : ℝ) -
              if 2 * h ≤ n then ((l - 1 : ℕ) : ℝ) * ((PowerSeries.coeff (n - 2 * h) U : S) : ℝ) else 0 := by
          intro n
          have hsplit : ((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U =
              U - (((l - 1 : ℕ) : S) • (PowerSeries.X ^ (2 * h) * U)) := by
            have h1 : (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S)) =
                1 - ((l - 1 : ℕ) : PowerSeries S) * PowerSeries.X ^ (2 * h) := by
              rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
              congr 2
              exact map_natCast (Polynomial.coeToPowerSeries.ringHom (R := S)) (l - 1)
            rw [h1, sub_mul, one_mul, mul_assoc]
            congr 1
            ext k
            simp [Algebra.smul_def]
          rw [hsplit, map_sub, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
          split_ifs with hle
          · simp
          · simp
        have h0_nn : ∀ n : ℕ,
            (0 : ℝ) ≤ ((PowerSeries.coeff n (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) : S) : ℝ) := by
          intro n
          rw [h0_series n]
          split_ifs with hle
          · have hlb := hU_lb n (le_trans hh_n1 hle)
            have hub := hU_ub (n - 2 * h)
            have hpow_eq : (rd.δ⁻¹) ^ (n - 2 * h) = rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by
              have : (n - 2 * h) + 2 * h = n := Nat.sub_add_cancel hle
              calc (rd.δ⁻¹) ^ (n - 2 * h)
                  = (rd.δ⁻¹) ^ (n - 2 * h) * ((rd.δ⁻¹) ^ (2 * h) * rd.δ ^ (2 * h)) := by
                    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ0), one_pow, mul_one]
                _ = rd.δ ^ (2 * h) * ((rd.δ⁻¹) ^ (n - 2 * h) * (rd.δ⁻¹) ^ (2 * h)) := by ring
                _ = rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by rw [← pow_add, this]
            have hsub_le : ((l - 1 : ℕ) : ℝ) * ((PowerSeries.coeff (n - 2 * h) U : S) : ℝ) ≤
                ((l - 1 : ℕ) : ℝ) * C_U * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by
              calc ((l - 1 : ℕ) : ℝ) * ((PowerSeries.coeff (n - 2 * h) U : S) : ℝ)
                  ≤ ((l - 1 : ℕ) : ℝ) * (C_U * (rd.δ⁻¹) ^ (n - 2 * h)) :=
                    mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg _)
                _ = ((l - 1 : ℕ) : ℝ) * C_U * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by rw [hpow_eq]; ring
            have hcomp : ((l - 1 : ℕ) : ℝ) * C_U * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n ≤ (c_star / 4) * (rd.δ⁻¹) ^ n :=
              mul_le_mul_of_nonneg_right (le_of_lt hh_small) (pow_nonneg (le_of_lt hδinv0) n)
            have hpos4 : (0 : ℝ) ≤ (c_star / 4) * (rd.δ⁻¹) ^ n :=
              mul_nonneg (by linarith) (pow_nonneg (le_of_lt hδinv0) n)
            linarith
          · rw [sub_zero]; exact hU_nn n
        have h0_lb : ∀ n ≥ n₁,
            (c_star / 4) * (rd.δ⁻¹) ^ n ≤
              ((PowerSeries.coeff n (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) : S) : ℝ) := by
          intro n hn
          rw [h0_series n]
          have hlb := hU_lb n hn
          split_ifs with hle
          · have hub := hU_ub (n - 2 * h)
            have hpow_eq : (rd.δ⁻¹) ^ (n - 2 * h) = rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by
              have : (n - 2 * h) + 2 * h = n := Nat.sub_add_cancel hle
              calc (rd.δ⁻¹) ^ (n - 2 * h)
                  = (rd.δ⁻¹) ^ (n - 2 * h) * ((rd.δ⁻¹) ^ (2 * h) * rd.δ ^ (2 * h)) := by
                    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ0), one_pow, mul_one]
                _ = rd.δ ^ (2 * h) * ((rd.δ⁻¹) ^ (n - 2 * h) * (rd.δ⁻¹) ^ (2 * h)) := by ring
                _ = rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by rw [← pow_add, this]
            have hsub_le : ((l - 1 : ℕ) : ℝ) * ((PowerSeries.coeff (n - 2 * h) U : S) : ℝ) ≤
                (c_star / 4) * (rd.δ⁻¹) ^ n := by
              calc ((l - 1 : ℕ) : ℝ) * ((PowerSeries.coeff (n - 2 * h) U : S) : ℝ)
                  ≤ ((l - 1 : ℕ) : ℝ) * (C_U * (rd.δ⁻¹) ^ (n - 2 * h)) :=
                    mul_le_mul_of_nonneg_left hub (Nat.cast_nonneg _)
                _ = ((l - 1 : ℕ) : ℝ) * C_U * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n := by rw [hpow_eq]; ring
                _ ≤ (c_star / 4) * (rd.δ⁻¹) ^ n :=
                    mul_le_mul_of_nonneg_right (le_of_lt hh_small) (pow_nonneg (le_of_lt hδinv0) n)
            linarith
          · rw [sub_zero]
            have : (0 : ℝ) ≤ (c_star / 4) * (rd.δ⁻¹) ^ n :=
              mul_nonneg (by linarith) (pow_nonneg (le_of_lt hδinv0) n)
            linarith
        let c₁ : ℝ := (c_star / 4) * rd.δ ^ (2 * h)
        let n₀ : ℕ := n₁ + 2 * h
        refine ⟨T, T_inv, a_exp, c₁, n₀, IsElemPoly.mul hTU hTL, IsElemPoly.mul hTL_inv hTU_inv,
          hT_mul, hT_inv_mul, by simp [a_exp], hT_inv_row0, by positivity, ?_, ?_, ?_⟩
        · intro i j n
          rw [hT_col0 i]
          split_ifs with hi0
          · have hre : ((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ a_exp j * (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring
            rw [hre, PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · exact h0_nn (n - a_exp j)
            · simp
          · have hre : ((Polynomial.X ^ h : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ (h + a_exp j) * U := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X, pow_add]
            rw [hre, PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · exact hU_nn (n - (h + a_exp j))
            · simp
        · intro i j
          rw [hT_col0 i]
          split_ifs with hi0
          · have hre : ((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ a_exp j * (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring
            rw [hre, PowerSeries.coeff_X_pow_mul']
            split_ifs with hle
            · have ha0 : a_exp j = 0 := Nat.eq_zero_of_le_zero hle
              rw [ha0, Nat.sub_zero]
              apply Subtype.ext
              rw [ZeroMemClass.coe_zero, h0_series 0]
              have hnot : ¬ 2 * h ≤ 0 := by dsimp [h]; omega
              rw [if_neg hnot, sub_zero, hU_zero, ZeroMemClass.coe_zero]
            · rfl
          · have hre : ((Polynomial.X ^ h : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ (h + a_exp j) * U := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X, pow_add]
            rw [hre, PowerSeries.coeff_X_pow_mul']
            have hnot : ¬ h + a_exp j ≤ 0 := by dsimp [h]; omega
            rw [if_neg hnot]
        · intro i j n hn
          have ha_le : a_exp j ≤ h := by dsimp [a_exp]; split_ifs <;> omega
          have hδ_pow_le : ∀ k ≤ 2 * h, rd.δ ^ (2 * h) ≤ rd.δ ^ k := fun k hk =>
            pow_le_pow_of_le_one (le_of_lt hδ0) (le_of_lt hδ1) hk
          rw [hT_col0 i]
          split_ifs with hi0
          · have hre : ((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ a_exp j * (((1 - ((l - 1 : ℕ) : S[X]) * Polynomial.X ^ (2 * h) : S[X]) : PowerSeries S) * U) := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring
            rw [hre, PowerSeries.coeff_X_pow_mul', if_pos (by dsimp [n₀] at hn; omega)]
            have hlb := h0_lb (n - a_exp j) (by dsimp [n₀] at hn; omega)
            have hpow_eq : (rd.δ⁻¹) ^ (n - a_exp j) = rd.δ ^ (a_exp j) * (rd.δ⁻¹) ^ n := by
              have hsub_add : (n - a_exp j) + a_exp j = n := Nat.sub_add_cancel (by dsimp [n₀] at hn; omega)
              calc (rd.δ⁻¹) ^ (n - a_exp j)
                  = (rd.δ⁻¹) ^ (n - a_exp j) * ((rd.δ⁻¹) ^ (a_exp j) * rd.δ ^ (a_exp j)) := by
                    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ0), one_pow, mul_one]
                _ = rd.δ ^ (a_exp j) * ((rd.δ⁻¹) ^ (n - a_exp j) * (rd.δ⁻¹) ^ (a_exp j)) := by ring
                _ = rd.δ ^ (a_exp j) * (rd.δ⁻¹) ^ n := by rw [← pow_add, hsub_add]
            rw [hpow_eq] at hlb
            have hle_c : c₁ * (rd.δ⁻¹) ^ n ≤ (c_star / 4) * (rd.δ ^ (a_exp j) * (rd.δ⁻¹) ^ n) := by
              dsimp [c₁]
              calc (c_star / 4) * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n
                  ≤ (c_star / 4) * rd.δ ^ (a_exp j) * (rd.δ⁻¹) ^ n :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hδ_pow_le (a_exp j) (by omega)) (by linarith))
                      (pow_nonneg (le_of_lt hδinv0) n)
                _ = (c_star / 4) * (rd.δ ^ (a_exp j) * (rd.δ⁻¹) ^ n) := by ring
            exact hle_c.trans hlb
          · have hre : ((Polynomial.X ^ h : S[X]) : PowerSeries S) *
                ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) * U =
                PowerSeries.X ^ (h + a_exp j) * U := by
              simp only [Polynomial.coe_pow, Polynomial.coe_X, pow_add]
            rw [hre, PowerSeries.coeff_X_pow_mul', if_pos (by dsimp [n₀] at hn; omega)]
            have hlb := hU_lb (n - (h + a_exp j)) (by dsimp [n₀] at hn; omega)
            have hpow_eq : (rd.δ⁻¹) ^ (n - (h + a_exp j)) = rd.δ ^ (h + a_exp j) * (rd.δ⁻¹) ^ n := by
              have hsub_add : (n - (h + a_exp j)) + (h + a_exp j) = n :=
                Nat.sub_add_cancel (by dsimp [n₀] at hn; omega)
              calc (rd.δ⁻¹) ^ (n - (h + a_exp j))
                  = (rd.δ⁻¹) ^ (n - (h + a_exp j)) * ((rd.δ⁻¹) ^ (h + a_exp j) * rd.δ ^ (h + a_exp j)) := by
                    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ0), one_pow, mul_one]
                _ = rd.δ ^ (h + a_exp j) * ((rd.δ⁻¹) ^ (n - (h + a_exp j)) * (rd.δ⁻¹) ^ (h + a_exp j)) := by ring
                _ = rd.δ ^ (h + a_exp j) * (rd.δ⁻¹) ^ n := by rw [← pow_add, hsub_add]
            rw [hpow_eq] at hlb
            have hle_c : c₁ * (rd.δ⁻¹) ^ n ≤ (c_star / 2) * (rd.δ ^ (h + a_exp j) * (rd.δ⁻¹) ^ n) := by
              dsimp [c₁]
              calc (c_star / 4) * rd.δ ^ (2 * h) * (rd.δ⁻¹) ^ n
                  ≤ (c_star / 2) * rd.δ ^ (h + a_exp j) * (rd.δ⁻¹) ^ n :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul (by linarith) (hδ_pow_le (h + a_exp j) (by omega))
                        (pow_nonneg (le_of_lt hδ0) _) (by linarith))
                      (pow_nonneg (le_of_lt hδinv0) n)
                _ = (c_star / 2) * (rd.δ ^ (h + a_exp j) * (rd.δ⁻¹) ^ n) := by ring
            exact hle_c.trans hlb
      · -- Dense case: choose constant unimodular `T_const ∈ GL_l(S)` with first col `u > 0`, `∑ u = 1`, `w = (1,...,1)`.
        have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
        have hopen : IsOpen (Set.Ioo (0 : ℝ) (1 / (l : ℝ))) := isOpen_Ioo
        have hne_int : (Set.Ioo (0 : ℝ) (1 / (l : ℝ))).Nonempty :=
          ⟨1 / (2 * (l : ℝ)), by positivity, by
            have : (l : ℝ) < 2 * (l : ℝ) := by linarith
            exact div_lt_div_of_pos_left one_pos hl_pos this⟩
        rcases hdense.exists_mem_open hopen hne_int with ⟨s_real, hs_S, hs_mem⟩
        let s₀ : S := ⟨s_real, hs_S⟩
        let u : Fin l → S := fun i =>
          if i.val < l - 1 then s₀ else 1 - ((l - 1 : ℕ) : S) * s₀
        have hu_pos : ∀ i : Fin l, (0 : ℝ) < (u i : ℝ) := by
          intro i
          dsimp [u]
          split_ifs with hi
          · exact hs_mem.1
          · simp only [AddSubgroupClass.coe_sub, OneMemClass.coe_one, MulMemClass.coe_mul, Subring.coe_natCast]
            have hlt : ((l - 1 : ℕ) : ℝ) * s_real < ((l - 1 : ℕ) : ℝ) * (1 / (l : ℝ)) :=
              mul_lt_mul_of_pos_left hs_mem.2 (by exact_mod_cast (show 0 < l - 1 by omega))
            have hle1 : ((l - 1 : ℕ) : ℝ) * (1 / (l : ℝ)) < 1 := by
              rw [mul_one_div, div_lt_one hl_pos]
              have : l - 1 < l := by omega
              exact_mod_cast this
            linarith
        have hu_sum : ∑ i : Fin l, u i = 1 := by
          let last : Fin l := ⟨l - 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
          have hlast : u last = 1 - ((l - 1 : ℕ) : S) * s₀ := by
            dsimp [u, last]; rw [if_neg (by omega)]
          have hrest : ∑ i ∈ Finset.univ.erase last, u i = ((l - 1 : ℕ) : S) * s₀ := by
            have hterm : ∀ i ∈ Finset.univ.erase last, u i = s₀ := by
              intro i hi
              have hne : i ≠ last := (Finset.mem_erase.mp hi).1
              have hilt : i.val < l - 1 := by
                have := i.isLt; have : i.val ≠ l - 1 := fun h => hne (Fin.ext h); omega
              dsimp [u]; rw [if_pos hilt]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_fin, nsmul_eq_mul]
          rw [hlast, hrest]; ring
        let T_c : Matrix (Fin l) (Fin l) S := Matrix.of fun i j =>
          if j = ⟨0, hl⟩ then u i else if i = j then 1 else if i = ⟨0, hl⟩ then -1 else 0
        let T_ci : Matrix (Fin l) (Fin l) S := Matrix.of fun i j =>
          if i = ⟨0, hl⟩ then 1 else (if i = j then 1 else 0) - u i
        have hTc_mul_inv : T_c * T_ci = 1 := by
          funext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hl⟩ : Fin l))]
            have h0 : T_c ⟨0, hl⟩ ⟨0, hl⟩ * T_ci ⟨0, hl⟩ j = u ⟨0, hl⟩ := by simp [T_c, T_ci]
            have hrest : ∑ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), T_c ⟨0, hl⟩ k * T_ci k j =
                (∑ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), u k) - (if j = ⟨0, hl⟩ then 0 else 1) := by
              have hterm : ∀ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l),
                  T_c ⟨0, hl⟩ k * T_ci k j = u k - (if k = j then 1 else 0) := by
                intro k hk
                have hk0 : k ≠ ⟨0, hl⟩ := (Finset.mem_erase.mp hk).1
                simp [T_c, T_ci, hk0, Ne.symm hk0]
              rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
              congr 1
              by_cases hj0 : j = ⟨0, hl⟩
              · subst hj0; rw [if_pos rfl]
                refine Finset.sum_eq_zero fun k hk => ?_
                rw [if_neg (Finset.mem_erase.mp hk).1]
              · rw [if_neg hj0, Finset.sum_eq_single j]
                · simp
                · intro k _ hkj; simp [hkj]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩) h
            rw [h0, hrest]
            have hsum_er : u ⟨0, hl⟩ + ∑ k ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), u k = 1 := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]; exact hu_sum
            by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0; simp only [↓reduceIte, sub_zero]; exact hsum_er
            · simp only [hj0, Ne.symm hj0, ↓reduceIte]
              calc u ⟨0, hl⟩ + ((∑ k ∈ Finset.univ.erase ⟨0, hl⟩, u k) - 1)
                  = (u ⟨0, hl⟩ + ∑ k ∈ Finset.univ.erase ⟨0, hl⟩, u k) - 1 := by ring
                _ = 1 - 1 := by rw [hsum_er]
                _ = 0 := sub_self 1
          · have hsub : ({(⟨0, hl⟩ : Fin l), i} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_pair (Ne.symm hi0)]
              simp [T_c, T_ci, hi0]
            · intro k _ hk
              have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
              have hki : k ≠ i := fun h => hk (by simp [h])
              simp [T_c, hi0, hk0, hki.symm]
        have hTci_mul : T_ci * T_c = 1 := by
          funext i j; rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi0 : i = ⟨0, hl⟩
          · subst hi0
            by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              have : ∀ k : Fin l, T_ci ⟨0, hl⟩ k * T_c k ⟨0, hl⟩ = u k := fun k => by simp [T_c, T_ci]
              simp_rw [this]; simpa using hu_sum
            · have hsub : ({(⟨0, hl⟩ : Fin l), j} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair (Ne.symm hj0)]
                simp [T_c, T_ci, hj0, Ne.symm hj0]
              · intro k _ hk
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                have hkj : k ≠ j := fun h => hk (by simp [h])
                simp [T_c, hj0, hk0, hkj]
          · by_cases hj0 : j = ⟨0, hl⟩
            · subst hj0
              have hterm : ∀ k : Fin l, T_ci i k * T_c k ⟨0, hl⟩ =
                  (if i = k then u k else 0) - u i * u k := by
                intro k; simp only [T_c, T_ci, Matrix.of_apply, hi0, ↓reduceIte, sub_mul]
                split_ifs <;> simp
              simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hu_sum, mul_one]
              rw [Finset.sum_eq_single i]
              · simp [hi0]
              · intro k _ hki; simp [Ne.symm hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            · have hsub : ({(⟨0, hl⟩ : Fin l), j} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair (Ne.symm hj0)]
                simp [T_c, T_ci, hi0, hj0, Ne.symm hj0]
              · intro k _ hk
                have hk0 : k ≠ ⟨0, hl⟩ := fun h => hk (by simp [h])
                have hkj : k ≠ j := fun h => hk (by simp [h])
                simp [T_c, hj0, hk0, hkj]
        let uT : (Matrix (Fin l) (Fin l) S)ˣ := ⟨T_c, T_ci, hTc_mul_inv, hTci_mul⟩
        let T := uT.val.map Polynomial.C
        let T_inv := uT.inv.map Polynomial.C
        have hT_mul : T * T_inv = 1 := by
          change (Polynomial.C.mapMatrix uT.val) * (Polynomial.C.mapMatrix uT.inv) = 1
          rw [← map_mul, uT.val_inv, map_one]
        have hT_inv_mul : T_inv * T = 1 := by
          change (Polynomial.C.mapMatrix uT.inv) * (Polynomial.C.mapMatrix uT.val) = 1
          rw [← map_mul, uT.inv_val, map_one]
        let u_min : ℝ := Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun i : Fin l => (u i : ℝ))
        have hu_min_pos : 0 < u_min := by
          rcases Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
            (fun i : Fin l => (u i : ℝ)) with ⟨i₀, _, hi₀⟩
          change 0 < Finset.univ.inf' _ (fun i : Fin l => (u i : ℝ))
          rw [hi₀]; exact hu_pos i₀
        have hu_ge_min : ∀ i : Fin l, u_min ≤ (u i : ℝ) := fun i =>
          Finset.inf'_le (fun j : Fin l => (u j : ℝ)) (Finset.mem_univ i)
        refine ⟨T, T_inv, fun _ => 0, u_min * (c_star / 2), n₁,
          IsElemPoly.const uT, IsElemPoly.const uT⁻¹, hT_mul, hT_inv_mul, rfl,
          fun j => by simp [T_inv, uT, T_ci], by positivity, ?_, ?_, ?_⟩
        · intro i j n
          have hT0 : T i ⟨0, hl⟩ = Polynomial.C (u i) := by simp [T, uT, T_c]
          rw [hT0, pow_zero, Polynomial.coe_one, mul_one, Polynomial.coe_C, PowerSeries.coeff_C_mul]
          simp only [MulMemClass.coe_mul]
          exact mul_nonneg (le_of_lt (hu_pos i)) (hU_nn n)
        · intro i j
          have hT0 : T i ⟨0, hl⟩ = Polynomial.C (u i) := by simp [T, uT, T_c]
          rw [hT0, pow_zero, Polynomial.coe_one, mul_one, Polynomial.coe_C, PowerSeries.coeff_C_mul, hU_zero, mul_zero]
        · intro i j n hn
          have hT0 : T i ⟨0, hl⟩ = Polynomial.C (u i) := by simp [T, uT, T_c]
          rw [hT0, pow_zero, Polynomial.coe_one, mul_one, Polynomial.coe_C, PowerSeries.coeff_C_mul]
          simp only [MulMemClass.coe_mul]
          calc u_min * (c_star / 2) * (rd.δ⁻¹) ^ n
              = u_min * ((c_star / 2) * (rd.δ⁻¹) ^ n) := by ring
            _ ≤ (u i : ℝ) * ((PowerSeries.coeff n U : S) : ℝ) :=
                mul_le_mul (hu_ge_min i) (hU_lb n hn) (by positivity) (le_of_lt (hu_pos i))
  -- Step 3: Fix mixing matrix `T` and error budget `ε > 0`, then quantify over any approximating sequence `P`.
  rcases hmix with ⟨T, T_inv, a_exp, c₁, n₀, hT, hT_inv, hT_mul, hT_inv_mul, ha_zero, hT_inv_row0,
    hc₁, hmain_nn, hmain_zero, hmain_lb⟩
  rcases rd.D_inv_bound with ⟨C_D, hCD_pos, hCD_bound⟩
  let C₁ : ℝ := max C_D 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_T : ℝ := matWeightedNorm rd.δ (polyMatToRealPS T) * matWeightedNorm rd.δ (polyMatToRealPS T_inv) + 1
  have hCT_pos : 0 < C_T := by
    have h1 := matWeightedNorm_nonneg (le_of_lt hδ0) (polyMatToRealPS T)
    have h2 := matWeightedNorm_nonneg (le_of_lt hδ0) (polyMatToRealPS T_inv)
    have : 0 ≤ matWeightedNorm rd.δ (polyMatToRealPS T) * matWeightedNorm rd.δ (polyMatToRealPS T_inv) :=
      mul_nonneg h1 h2
    linarith
  let ε : ℝ := c₁ / (2 * C₁ * C_T)
  have hε : 0 < ε := by positivity
  refine ⟨T, T_inv, a_exp, c₁ / 2, n₀, hT, hT_inv, hT_mul, hT_inv_mul,
    ha_zero, hT_inv_row0, by linarith, ?_⟩
  intro P hagree hlim
  filter_upwards [Filter.eventually_ge_atTop n₀, hagree, hlim.eventually (gt_mem_nhds hε)] with
    L hLn₀ hP_agree hP_norm
  let P_L : Matrix (Fin l) (Fin l) S[X] := P L
  let P_star : Matrix (Fin l) (Fin l) S[X] := diagTargetPoly (revCharPoly B)
  let E_L : Matrix (Fin l) (Fin l) S[X] := P_L - P_star
  let coePS : S[X] →+* PowerSeries S := Polynomial.coeToPowerSeries.ringHom
  let diagInvD : Matrix (Fin l) (Fin l) (PowerSeries S) :=
    Matrix.diagonal fun i : Fin l => if i.val = 0 then polyInvOne D else 1
  let K : Matrix (Fin l) (Fin l) (PowerSeries S) :=
    (1 : Matrix (Fin l) (Fin l) (PowerSeries S)) -
      T.map coePS * P_L.map coePS * diagInvD * T_inv.map coePS
  -- Step 4: Split `K = K_main - M_err` where `K_main i j = T i 0 * X^(a_exp j) * U`.
  have hK_split : ∀ i j : Fin l,
      K i j = (T i ⟨0, hl⟩ : PowerSeries S) * ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * U -
        (T.map coePS * E_L.map coePS * diagInvD * T_inv.map coePS) i j := by
    have hTT : T.map coePS * T_inv.map coePS = 1 := by
      change coePS.mapMatrix T * coePS.mapMatrix T_inv = 1
      rw [← map_mul, hT_mul, map_one]
    have hP_eq : P_L.map coePS = P_star.map coePS + E_L.map coePS := by
      change coePS.mapMatrix P_L = coePS.mapMatrix P_star + coePS.mapMatrix (P_L - P_star)
      rw [← map_add, add_sub_cancel]
    have hK_mat : K =
        T.map coePS * ((1 : Matrix (Fin l) (Fin l) (PowerSeries S)) - P_star.map coePS * diagInvD) * T_inv.map coePS -
        T.map coePS * E_L.map coePS * diagInvD * T_inv.map coePS := by
      dsimp only [K]
      rw [hP_eq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      have h1 : T.map coePS * (1 - P_star.map coePS * diagInvD) * T_inv.map coePS =
          1 - T.map coePS * P_star.map coePS * diagInvD * T_inv.map coePS := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hTT]
        simp only [Matrix.mul_assoc]
      rw [h1]; abel
    have hdiag_U : (1 : Matrix (Fin l) (Fin l) (PowerSeries S)) - P_star.map coePS * diagInvD =
        Matrix.diagonal fun a : Fin l => if a = ⟨0, hl⟩ then U else 0 := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, diagInvD, P_star, diagTargetPoly,
        Matrix.map_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single b]
      · by_cases hab : a = b
        · subst hab
          by_cases ha0 : a = ⟨0, hl⟩
          · subst ha0; simp [U, coePS]
          · have hval : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            simp [ha0, hval]
        · simp [hab]
      · intro k _ hkb; simp [hkb]
      · intro h; exact absurd (Finset.mem_univ b) h
    intro i j
    rw [hK_mat, Matrix.sub_apply, hdiag_U]
    congr 1
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
    · simp only [↓reduceIte, Matrix.map_apply, hT_inv_row0 j, coePS]
      change (T i ⟨0, hl⟩ : PowerSeries S) * U * ((Polynomial.X ^ a_exp j : S[X]) : PowerSeries S) = _
      ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 5: `M_err` vanishes through degree `L` and is bounded by `(c₁ / 2) * (δ⁻¹)^n`.
  let M_err : Matrix (Fin l) (Fin l) (PowerSeries S) :=
    T.map coePS * E_L.map coePS * diagInvD * T_inv.map coePS
  have hEL_van : ∀ a b : Fin l, ∀ n ≤ L, PowerSeries.coeff n (E_L.map coePS a b) = 0 := by
    intro a b n hn
    simp only [Matrix.map_apply, coePS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    dsimp only [E_L]
    rw [Matrix.sub_apply, Polynomial.coeff_sub, hP_agree a b n hn, sub_self]
  have hMerr_van : ∀ i j : Fin l, ∀ n ≤ L, PowerSeries.coeff n (M_err i j) = 0 := by
    intro i j n hn
    dsimp [M_err]
    simp only [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    refine coeff_mul_eq_zero_of_vanish_left ?_ _ n hn
    intro k hk
    simp only [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine coeff_mul_eq_zero_of_vanish_left ?_ _ k hk
    intro m hm
    simp only [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    exact coeff_mul_eq_zero_of_vanish (hEL_van a b) _ m hm
  have hMerr_bound : ∀ i j : Fin l, ∀ n : ℕ,
      |((PowerSeries.coeff n (M_err i j) : S) : ℝ)| ≤ (c₁ / 2) * (rd.δ⁻¹) ^ n := by
    intro i j n
    let toR : PowerSeries S →+* PowerSeries ℝ := PowerSeries.map (algebraMap S ℝ)
    have hcoeff_R : ∀ f : PowerSeries S, ((PowerSeries.coeff n f : S) : ℝ) = PowerSeries.coeff n (toR f) := by
      intro f; simp only [toR, PowerSeries.coeff_map]; rfl
    have hdiag_bound : ∀ b : Fin l, ∀ k : ℕ, |PowerSeries.coeff k (toR (diagInvD b b))| ≤ C₁ * (rd.δ⁻¹) ^ k := by
      intro b k
      dsimp [diagInvD]; rw [Matrix.diagonal_apply_eq]
      split_ifs with hb0
      · have hmap : toR (polyInvOne D) = polyInvOne (D.map (algebraMap S ℝ)) :=
          polyInvOne_map (algebraMap S ℝ) hD_eval0
        rw [hmap]
        exact (hCD_bound k).trans (mul_le_mul_of_nonneg_right (le_max_left C_D 1) (pow_nonneg (le_of_lt hδinv0) k))
      · rw [map_one]
        cases k with
        | zero => simp [C₁]
        | succ k => simp; positivity
    have hMerr_entry : toR (M_err i j) =
        ∑ b : Fin l, (∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
          polyMatToRealPS T_inv b j * toR (diagInvD b b) := by
      dsimp [M_err]
      simp only [Matrix.mul_apply, map_sum, map_mul]
      have hcomm : ∀ x : Fin l,
          (∑ x_1 : Fin l, (∑ x_2 : Fin l, toR (T.map coePS i x_2) * toR (E_L.map coePS x_2 x_1)) *
            toR (diagInvD x_1 x)) * toR (T_inv.map coePS x j) =
          (∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a x) *
            polyMatToRealPS T_inv x j * toR (diagInvD x x) := by
        intro x
        rw [Finset.sum_eq_single x]
        · have hcoe_eq : ∀ (M : Matrix (Fin l) (Fin l) S[X]) (p q : Fin l),
              toR (M.map coePS p q) = polyMatToRealPS M p q := by
            intro M p q; ext m
            simp [toR, coePS, polyMatToRealPS, PowerSeries.coeff_map, Polynomial.coeff_coe]
          simp_rw [hcoe_eq]
          ring
        · intro b _ hbx
          have : diagInvD b x = 0 := Matrix.diagonal_apply_ne _ hbx
          rw [this, map_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ x) h
      exact Finset.sum_congr rfl fun x _ => hcomm x
    rw [hcoeff_R, hMerr_entry, map_sum]
    have hE_wn : matWeightedNorm rd.δ (polyMatToRealPS E_L) < ε := by
      have heq : polyMatToRealPS E_L = polyMatToRealPS P_L - polyMatToRealPS P_star := by
        ext a b k
        simp [E_L, polyMatToRealPS, Polynomial.coeff_coe]
      rw [heq]; exact hP_norm
    have hsum_bd : |∑ b : Fin l, PowerSeries.coeff n
        ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
          polyMatToRealPS T_inv b j * toR (diagInvD b b))| ≤
        ∑ b : Fin l, C₁ * weightedNorm rd.δ ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
          polyMatToRealPS T_inv b j) * (rd.δ⁻¹) ^ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      have he_wn : HasWeightedNorm rd.δ ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
          polyMatToRealPS T_inv b j) := by
        have hsum_has : HasWeightedNorm rd.δ (∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) := by
          have : ∀ s : Finset (Fin l), HasWeightedNorm rd.δ (∑ a ∈ s, polyMatToRealPS T i a * polyMatToRealPS E_L a b) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simpa using hasWeightedNorm_zero rd.δ
            | cons a t hat iht =>
              rw [Finset.sum_cons]
              exact hasWeightedNorm_add (le_of_lt hδ0)
                (hasWeightedNorm_mul (le_of_lt hδ0) (hasWeightedNorm_poly rd.δ _) (hasWeightedNorm_poly rd.δ _)) iht
          exact this Finset.univ
        exact hasWeightedNorm_mul (le_of_lt hδ0) hsum_has (hasWeightedNorm_poly rd.δ _)
      exact abs_coeff_mul_le_weightedNorm hδ0 (le_of_lt hC₁_pos) he_wn (hdiag_bound b) n
    have hwn_b : ∀ b : Fin l,
        weightedNorm rd.δ ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
          polyMatToRealPS T_inv b j) ≤
        (∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) * weightedNorm rd.δ (polyMatToRealPS E_L a b)) *
          weightedNorm rd.δ (polyMatToRealPS T_inv b j) := by
      intro b
      have hsum_has : HasWeightedNorm rd.δ (∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) := by
        have : ∀ s : Finset (Fin l), HasWeightedNorm rd.δ (∑ a ∈ s, polyMatToRealPS T i a * polyMatToRealPS E_L a b) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simpa using hasWeightedNorm_zero rd.δ
          | cons a t hat iht =>
            rw [Finset.sum_cons]
            exact hasWeightedNorm_add (le_of_lt hδ0)
              (hasWeightedNorm_mul (le_of_lt hδ0) (hasWeightedNorm_poly rd.δ _) (hasWeightedNorm_poly rd.δ _)) iht
        exact this Finset.univ
      refine (weightedNorm_mul_le (le_of_lt hδ0) hsum_has (hasWeightedNorm_poly rd.δ _)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (weightedNorm_nonneg (le_of_lt hδ0) _)
      have hsum_has_sub : ∀ s : Finset (Fin l),
          HasWeightedNorm rd.δ (∑ x ∈ s, polyMatToRealPS T i x * polyMatToRealPS E_L x b) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using hasWeightedNorm_zero rd.δ
        | cons x u hxu ihu =>
          rw [Finset.sum_cons]
          exact hasWeightedNorm_add (le_of_lt hδ0)
            (hasWeightedNorm_mul (le_of_lt hδ0) (hasWeightedNorm_poly rd.δ _) (hasWeightedNorm_poly rd.δ _)) ihu
      have hsum_le : ∀ s : Finset (Fin l),
          weightedNorm rd.δ (∑ a ∈ s, polyMatToRealPS T i a * polyMatToRealPS E_L a b) ≤
          ∑ a ∈ s, weightedNorm rd.δ (polyMatToRealPS T i a) * weightedNorm rd.δ (polyMatToRealPS E_L a b) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [weightedNorm_zero]
        | cons a t hat iht =>
          rw [Finset.sum_cons, Finset.sum_cons]
          refine (weightedNorm_add_le (le_of_lt hδ0)
            (hasWeightedNorm_mul (le_of_lt hδ0) (hasWeightedNorm_poly rd.δ _) (hasWeightedNorm_poly rd.δ _))
            (hsum_has_sub t)).trans ?_
          exact add_le_add
            (weightedNorm_mul_le (le_of_lt hδ0) (hasWeightedNorm_poly rd.δ _) (hasWeightedNorm_poly rd.δ _)) iht
      exact hsum_le Finset.univ
    have hsum_le_CT : ∑ b : Fin l,
        (∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) * weightedNorm rd.δ (polyMatToRealPS E_L a b)) *
          weightedNorm rd.δ (polyMatToRealPS T_inv b j) ≤
        C_T * matWeightedNorm rd.δ (polyMatToRealPS E_L) := by
      have hT_le : ∀ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) ≤
          matWeightedNorm rd.δ (polyMatToRealPS T) := by
        intro a
        have h1 : weightedNorm rd.δ (polyMatToRealPS T i a) ≤ ∑ c : Fin l, weightedNorm rd.δ (polyMatToRealPS T i c) :=
          Finset.single_le_sum (fun c _ => weightedNorm_nonneg (le_of_lt hδ0) _) (Finset.mem_univ a)
        exact h1.trans (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ =>
          weightedNorm_nonneg (le_of_lt hδ0) _) (Finset.mem_univ i))
      have hTi_le : ∀ b : Fin l, weightedNorm rd.δ (polyMatToRealPS T_inv b j) ≤
          matWeightedNorm rd.δ (polyMatToRealPS T_inv) := by
        intro b
        have h1 : weightedNorm rd.δ (polyMatToRealPS T_inv b j) ≤
            ∑ c : Fin l, weightedNorm rd.δ (polyMatToRealPS T_inv b c) :=
          Finset.single_le_sum (fun c _ => weightedNorm_nonneg (le_of_lt hδ0) _) (Finset.mem_univ j)
        exact h1.trans (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ =>
          weightedNorm_nonneg (le_of_lt hδ0) _) (Finset.mem_univ b))
      calc ∑ b : Fin l, (∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) *
              weightedNorm rd.δ (polyMatToRealPS E_L a b)) * weightedNorm rd.δ (polyMatToRealPS T_inv b j)
          ≤ ∑ b : Fin l, (∑ a : Fin l, matWeightedNorm rd.δ (polyMatToRealPS T) *
              weightedNorm rd.δ (polyMatToRealPS E_L a b)) * matWeightedNorm rd.δ (polyMatToRealPS T_inv) := by
            refine Finset.sum_le_sum fun b _ => mul_le_mul
              (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hT_le a) (weightedNorm_nonneg (le_of_lt hδ0) _))
              (hTi_le b) (weightedNorm_nonneg (le_of_lt hδ0) _)
              (Finset.sum_nonneg fun a _ => mul_nonneg (matWeightedNorm_nonneg (le_of_lt hδ0) _)
                (weightedNorm_nonneg (le_of_lt hδ0) _))
        _ = matWeightedNorm rd.δ (polyMatToRealPS T) * matWeightedNorm rd.δ (polyMatToRealPS T_inv) *
              ∑ b : Fin l, ∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS E_L a b) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
            have : ∀ b : Fin l, (∑ a : Fin l, matWeightedNorm rd.δ (polyMatToRealPS T) *
                weightedNorm rd.δ (polyMatToRealPS E_L a b)) =
                matWeightedNorm rd.δ (polyMatToRealPS T) * ∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS E_L a b) :=
              fun b => (Finset.mul_sum _ _ _).symm
            simp_rw [this, ← Finset.mul_sum]; ring
        _ = matWeightedNorm rd.δ (polyMatToRealPS T) * matWeightedNorm rd.δ (polyMatToRealPS T_inv) *
              matWeightedNorm rd.δ (polyMatToRealPS E_L) := by
            rw [Finset.sum_comm]; rfl
        _ ≤ C_T * matWeightedNorm rd.δ (polyMatToRealPS E_L) := by
            refine mul_le_mul_of_nonneg_right ?_ (matWeightedNorm_nonneg (le_of_lt hδ0) _)
            dsimp [C_T]; linarith
    calc |∑ b : Fin l, PowerSeries.coeff n
            ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
              polyMatToRealPS T_inv b j * toR (diagInvD b b))|
        ≤ ∑ b : Fin l, C₁ * weightedNorm rd.δ ((∑ a : Fin l, polyMatToRealPS T i a * polyMatToRealPS E_L a b) *
            polyMatToRealPS T_inv b j) * (rd.δ⁻¹) ^ n := hsum_bd
      _ ≤ ∑ b : Fin l, C₁ * ((∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) *
            weightedNorm rd.δ (polyMatToRealPS E_L a b)) *
            weightedNorm rd.δ (polyMatToRealPS T_inv b j)) * (rd.δ⁻¹) ^ n := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hwn_b b) (le_of_lt hC₁_pos)) (pow_nonneg (le_of_lt hδinv0) n)
      _ = C₁ * (∑ b : Fin l, (∑ a : Fin l, weightedNorm rd.δ (polyMatToRealPS T i a) *
            weightedNorm rd.δ (polyMatToRealPS E_L a b)) *
            weightedNorm rd.δ (polyMatToRealPS T_inv b j)) * (rd.δ⁻¹) ^ n := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ C₁ * (C_T * matWeightedNorm rd.δ (polyMatToRealPS E_L)) * (rd.δ⁻¹) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le_CT (le_of_lt hC₁_pos))
            (pow_nonneg (le_of_lt hδinv0) n)
      _ ≤ C₁ * (C_T * ε) * (rd.δ⁻¹) ^ n := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hE_wn) (le_of_lt hCT_pos))
              (le_of_lt hC₁_pos))
            (pow_nonneg (le_of_lt hδinv0) n)
      _ = (c₁ / 2) * (rd.δ⁻¹) ^ n := by
          dsimp [ε]; field_simp
  -- Step 6: Deduce nonnegativity, zero constant, lower bound, polynomial differences `Δ`, and `D * K i 0 ∈ S[X]`.
  have hK_nn : ∀ i j n, (0 : ℝ) ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ) := by
    intro i j n
    rw [hK_split i j, map_sub, AddSubgroupClass.coe_sub]
    by_cases hn : n ≤ L
    · rw [hMerr_van i j n hn, ZeroMemClass.coe_zero, sub_zero]
      exact hmain_nn i j n
    · have hn_ge : n₀ ≤ n := by omega
      have hlb := hmain_lb i j n hn_ge
      have hub := (abs_le.mp (hMerr_bound i j n)).2
      have hpos : 0 ≤ (c₁ / 2) * (rd.δ⁻¹) ^ n := mul_nonneg (by linarith) (pow_nonneg (le_of_lt hδinv0) n)
      linarith
  have hK_zero : ∀ i j, PowerSeries.coeff 0 (K i j) = 0 := by
    intro i j
    rw [hK_split i j, map_sub, hmain_zero i j, hMerr_van i j 0 (Nat.zero_le L), sub_self]
  have hK_lb : ∀ i j n, n₀ ≤ n → (c₁ / 2) * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ) := by
    intro i j n hn
    rw [hK_split i j, map_sub, AddSubgroupClass.coe_sub]
    have hlb := hmain_lb i j n hn
    have hub := (abs_le.mp (hMerr_bound i j n)).2
    linarith
  -- Polynomial differences `Δ i j`: expand `K i j` by separating column `b = 0` from `b ≠ 0`.
  let TP : Matrix (Fin l) (Fin l) S[X] := T * P_L
  let Δ : Matrix (Fin l) (Fin l) S[X] := Matrix.of fun i j =>
    ((if i = j then 1 else 0) - ∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b j) -
    Polynomial.X ^ (a_exp j) *
      ((if i = ⟨0, hl⟩ then 1 else 0) - ∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b ⟨0, hl⟩)
  have hK_expand : ∀ i j : Fin l,
      K i j = (((if i = j then (1 : S[X]) else 0) -
          ∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b j : S[X]) : PowerSeries S) -
        ((TP i ⟨0, hl⟩ * Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * polyInvOne D := by
    intro i j
    have hTP_map : T.map coePS * P_L.map coePS = TP.map coePS := by
      change coePS.mapMatrix T * coePS.mapMatrix P_L = coePS.mapMatrix TP
      rw [← map_mul]
    dsimp only [K, diagInvD]; rw [hTP_map, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hl⟩ : Fin l))]
    have h0term : TP.map coePS i ⟨0, hl⟩ * (if (⟨0, hl⟩ : Fin l).val = 0 then polyInvOne D else 1) *
        T_inv.map coePS ⟨0, hl⟩ j =
        ((TP i ⟨0, hl⟩ * Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * polyInvOne D := by
      simp only [↓reduceIte, Matrix.map_apply, hT_inv_row0 j, coePS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul]
      ring
    have hrest : ∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l),
        TP.map coePS i b * (if b.val = 0 then polyInvOne D else 1) * T_inv.map coePS b j =
        ((∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b j : S[X]) : PowerSeries S) := by
      change _ = coePS (∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
      simp [hb0, coePS]
    rw [h0term, hrest, Polynomial.coe_sub]
    have h1eq : (if i = j then (1 : PowerSeries S) else 0) =
        (((if i = j then (1 : S[X]) else 0) : S[X]) : PowerSeries S) := by split_ifs <;> simp
    rw [h1eq]; ring
  have hΔ : ∀ i j, K i j - ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * K i ⟨0, hl⟩ =
      (Δ i j : PowerSeries S) := by
    intro i j
    rw [hK_expand i j, hK_expand i ⟨0, hl⟩, ha_zero, pow_zero, mul_one]
    dsimp [Δ]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul]
    ring
  have hDK_poly : ∀ i : Fin l, ∃ Q : S[X], (Q : PowerSeries S) = (D : PowerSeries S) * K i ⟨0, hl⟩ := by
    intro i
    refine ⟨D * ((if i = ⟨0, hl⟩ then (1 : S[X]) else 0) -
        ∑ b ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), TP i b * T_inv b ⟨0, hl⟩) - TP i ⟨0, hl⟩, ?_⟩
    rw [hK_expand i ⟨0, hl⟩, ha_zero, pow_zero, mul_one, Polynomial.coe_sub, Polynomial.coe_mul, mul_sub]
    have hcancel : (D : PowerSeries S) * ((TP i ⟨0, hl⟩ : PowerSeries S) * polyInvOne D) =
        (TP i ⟨0, hl⟩ : PowerSeries S) := by
      calc (D : PowerSeries S) * ((TP i ⟨0, hl⟩ : PowerSeries S) * polyInvOne D)
          = (TP i ⟨0, hl⟩ : PowerSeries S) * ((D : PowerSeries S) * polyInvOne D) := by ring
        _ = (TP i ⟨0, hl⟩ : PowerSeries S) := by rw [poly_mul_polyInvOne hD_eval0, mul_one]
    rw [hcancel]
  exact ⟨hK_nn, hK_zero, hK_lb, ⟨Δ, hΔ⟩, hDK_poly⟩

/-- **Lemma 4.1 (`lemma_4_1_graph_mixing`, bundled witness form)**:
Instantiates `lemma_4_1_graph_mixing_eventually` along the normalized polynomial pencil sequence
from `proposition_3_1_polynomial_normalization_seq` to package a `GraphMixingData` witness for
Section 5 (`lemma_5_1_graph_assembly`) and Section 6. -/
theorem lemma_4_1_graph_mixing {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ β : ℝ} {N₀ : ℕ}
    (hσ0 : 0 ≤ σ)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (hδσ : rd.δ * σ < 1)
    (hδ_int : S = ⊥ → rd.δ < 1) :
    Nonempty (GraphMixingData S hl B rd) := by
  have hδ0 : 0 < rd.δ := lt_trans (div_pos one_pos hdom.1) rd.hδ_lo
  rcases lemma_4_1_graph_mixing_eventually hl B hdom.1 rd hδ_int with
    ⟨T, T_inv, a_exp, c_lb, n₀, hT, hT_inv, hT_mul, hT_inv_mul, ha_zero, hT_inv_row0, hc_lb, hev⟩
  rcases proposition_3_1_polynomial_normalization_seq hl B hσ0 hδ0 hδσ hδ_int hdom hsub with
    ⟨U_seq, V_seq, hUV_seq, _hdet_seq, hagree_seq, hlim_seq⟩
  let P_seq : ℕ → Matrix (Fin l) (Fin l) S[X] := fun L =>
    U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L
  have hP_ev := hev P_seq (Filter.Eventually.of_forall hagree_seq) hlim_seq
  rcases hP_ev.exists with ⟨L, hK_nn, hK_zero, hK_lb, ⟨Δ, hΔ⟩, hDK_poly⟩
  exact ⟨⟨U_seq L, V_seq L, (hUV_seq L).1, (hUV_seq L).2, T, T_inv, hT, hT_inv, hT_mul, hT_inv_mul,
    a_exp, ha_zero, hT_inv_row0, _, rfl, hK_nn, hK_zero, c_lb, hc_lb, n₀, hK_lb, Δ, hΔ, hDK_poly⟩⟩

/-! ### Part 3: Lemma 5.1 (Shared-Stage Assembly) -/

/-- Pure coefficient-level return-series input for Lemma 5.1 (`lemma_5_1_graph_assembly_abstract`),
decoupled from the matrix order `k` of `B` and from any unimodular realization `U_L, V_L, T`. -/
structure GraphReturnSeriesData (S : Subring ℝ) {k l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin k) (Fin k) S) {ρ β : ℝ} {N₀ : ℕ}
    (rd : ScalarRenewalData S B ρ β N₀) where
  a_exp : Fin l → ℕ
  ha_zero : a_exp ⟨0, hl⟩ = 0
  K : Matrix (Fin l) (Fin l) (PowerSeries S)
  hK_nn : ∀ i j n, (0 : ℝ) ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)
  hK_zero : ∀ i j, PowerSeries.coeff 0 (K i j) = 0
  c_lb : ℝ
  hc_lb : 0 < c_lb
  n₀ : ℕ
  hK_lb : ∀ i j n, n₀ ≤ n → c_lb * (rd.δ⁻¹) ^ n ≤ ((PowerSeries.coeff n (K i j) : S) : ℝ)
  Δ : Matrix (Fin l) (Fin l) S[X]
  hΔ : ∀ i j, K i j - ((Polynomial.X ^ (a_exp j) : S[X]) : PowerSeries S) * K i ⟨0, hl⟩ = (Δ i j : PowerSeries S)
  hDK_poly : ∀ i, ∃ Q : S[X], (Q : PowerSeries S) = (prefixProd rd.h rd.m : PowerSeries S) * K i ⟨0, hl⟩

/-- Forget the unimodular realization fields of `GraphMixingData` to obtain `GraphReturnSeriesData`. -/
def GraphMixingData.toReturnSeriesData {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} (gm : GraphMixingData S hl B rd) :
    GraphReturnSeriesData S hl B rd where
  a_exp := gm.a_exp
  ha_zero := gm.ha_zero
  K := gm.K
  hK_nn := gm.hK_nn
  hK_zero := gm.hK_zero
  c_lb := gm.c_lb
  hc_lb := gm.hc_lb
  n₀ := gm.n₀
  hK_lb := gm.hK_lb
  Δ := gm.Δ
  hΔ := gm.hΔ
  hDK_poly := gm.hDK_poly

/-- Output of the abstract coefficient-level Lemma 5.1 (`lemma_5_1_graph_assembly_abstract`). -/
structure GraphAssemblyAbstractData (S : Subring ℝ) {k l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin k) (Fin k) S) {ρ β : ℝ} {N₀ : ℕ}
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphReturnSeriesData S hl B rd) where
  G : Matrix (Fin l) (Fin l) S[X]
  H : Fin rd.m → Fin l → S[X]
  H_tilde : Fin rd.m → Fin l → S[X]
  hG_nn : ∀ i j n, (0 : ℝ) ≤ ((G i j).coeff n : ℝ)
  hG_zero : ∀ i j, (G i j).eval 0 = 0
  hH_nn : ∀ a i n, (0 : ℝ) ≤ ((H a i).coeff n : ℝ)
  hH_vanish : ∀ a i n, n ≤ a.val + 1 → (H a i).coeff n = 0
  hH_eq : ∀ a i, H a i = Polynomial.X ^ (a.val + 1) * H_tilde a i
  hH_tilde_nn : ∀ a i n, (0 : ℝ) ≤ ((H_tilde a i).coeff n : ℝ)
  hH_tilde_zero : ∀ a i, (H_tilde a i).eval 0 = 0
  hH_last_ne : ∀ i : Fin l, H_tilde ⟨rd.m - 1, by have := rd.hm; omega⟩ i ≠ 0
  hK_decomp : ∀ i j : Fin l,
    gm.K i j = (G i j : PowerSeries S) +
      ∑ a : Fin rd.m,
        ((H a i * Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) *
          polyInvOne (prefixProd rd.h (a.val + 1))

/-- Bundled output of Lemma 5.1 (`lemma_5_1_graph_assembly`) for `GraphMixingData`. -/
structure GraphAssemblyData (S : Subring ℝ) {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ} {N₀ : ℕ}
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphMixingData S hl B rd) where
  G : Matrix (Fin l) (Fin l) S[X]
  H : Fin rd.m → Fin l → S[X]
  H_tilde : Fin rd.m → Fin l → S[X]
  hG_nn : ∀ i j n, (0 : ℝ) ≤ ((G i j).coeff n : ℝ)
  hG_zero : ∀ i j, (G i j).eval 0 = 0
  hH_nn : ∀ a i n, (0 : ℝ) ≤ ((H a i).coeff n : ℝ)
  hH_vanish : ∀ a i n, n ≤ a.val + 1 → (H a i).coeff n = 0
  hH_eq : ∀ a i, H a i = Polynomial.X ^ (a.val + 1) * H_tilde a i
  hH_tilde_nn : ∀ a i n, (0 : ℝ) ≤ ((H_tilde a i).coeff n : ℝ)
  hH_tilde_zero : ∀ a i, (H_tilde a i).eval 0 = 0
  hH_last_ne : ∀ i : Fin l, H_tilde ⟨rd.m - 1, by have := rd.hm; omega⟩ i ≠ 0
  hK_decomp : ∀ i j : Fin l,
    gm.K i j = (G i j : PowerSeries S) +
      ∑ a : Fin rd.m,
        ((H a i * Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) *
          polyInvOne (prefixProd rd.h (a.val + 1))

/-- **Lemma 5.1 (`lemma_5_1_graph_assembly_abstract`, coefficient-level form)**:
For any `l ≥ 1` (independent of the order `k` of `B`) and any return-series matrix `K`
satisfying solely the coefficient nonnegativity, zero-constant, uniform exponential lower bound,
polynomial column-difference, and `D`-clearing hypotheses of Lemma 4.1, decomposes `K` into a
nonnegative zero-constant hub polynomial matrix `G` and shared-stage entrance columns
`H_a = t^{a+1} H̃_a` (`a < m`) with every entry of `H̃_{m-1}` nonzero. -/
theorem lemma_5_1_graph_assembly_abstract {S : Subring ℝ} {k l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin k) (Fin k) S) {ρ β : ℝ} {N₀ : ℕ}
    (hρ : 0 < ρ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphReturnSeriesData S hl B rd) :
    Nonempty (GraphAssemblyAbstractData S hl B rd gm) := by
  let D : S[X] := prefixProd rd.h rd.m
  let D_R : ℝ[X] := D.map (algebraMap S ℝ)
  have hδ0 : 0 < rd.δ := lt_trans (div_pos one_pos hρ) rd.hδ_lo
  have hδinv0 : 0 < rd.δ⁻¹ := inv_pos.mpr hδ0
  have hD_eval0 : D.eval 0 = 1 := prefixProd_eval_zero rd.h_eval_zero rd.m
  have hDR_eval0 : D_R.eval 0 = 1 := by
    dsimp [D_R]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hD_eval0, map_one]
  -- Show `D_j(δ) > 0` for every `j < rd.m` by comparing `rd.prefix_limit j` with `rd.prefix_limit 0`.
  have hDj_pos : ∀ j : ℕ, j < rd.m →
      0 < ((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ := by
    intro j hj
    let P_U : S[X] := D - revCharPoly B
    have hU_eq : (1 - (revCharPoly B : PowerSeries S) * polyInvOne D) =
        (P_U : PowerSeries S) * polyInvOne D := by
      dsimp [P_U]; rw [Polynomial.coe_sub, sub_mul, poly_mul_polyInvOne hD_eval0]
    have hlim_of : ∀ a : ℕ, a < rd.m →
        Tendsto (fun n : ℕ =>
          ((PowerSeries.coeff n ((prefixProd rd.h a : PowerSeries S) *
            (1 - (revCharPoly B : PowerSeries S) * polyInvOne D)) : S) : ℝ) / (rd.δ⁻¹) ^ n)
          atTop (nhds (- (((prefixProd rd.h a).map (algebraMap S ℝ) * P_U.map (algebraMap S ℝ)).eval rd.δ) /
            (rd.δ * D_R.derivative.eval rd.δ))) := by
      intro a _
      have h1 := (coeff_div_poly_tendsto_of_simple_dominant_root
        ((prefixProd rd.h a).map (algebraMap S ℝ) * P_U.map (algebraMap S ℝ)) D_R
        hDR_eval0 hδ0 rd.D_eval_δ rd.D_deriv_δ_ne rd.D_dominant_root).2
      have hcoeff : ∀ n : ℕ,
          PowerSeries.coeff n (((((prefixProd rd.h a).map (algebraMap S ℝ) * P_U.map (algebraMap S ℝ)) : ℝ[X]) : PowerSeries ℝ) *
            polyInvOne D_R) =
          ((PowerSeries.coeff n ((prefixProd rd.h a : PowerSeries S) *
            (1 - (revCharPoly B : PowerSeries S) * polyInvOne D)) : S) : ℝ) := by
        intro n
        rw [hU_eq, ← mul_assoc, ← Polynomial.coe_mul]
        have hmap : PowerSeries.map (algebraMap S ℝ)
            (((prefixProd rd.h a * P_U : S[X]) : PowerSeries S) * polyInvOne D) =
            ((((prefixProd rd.h a).map (algebraMap S ℝ) * P_U.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
              polyInvOne D_R) := by
          rw [map_mul, polyInvOne_map (algebraMap S ℝ) hD_eval0]
          congr 1
          ext k; simp
        have h2 := congrArg (PowerSeries.coeff n) hmap
        rw [PowerSeries.coeff_map] at h2; exact h2.symm
      simpa only [hcoeff] using h1
    rcases rd.prefix_limit 0 (by have := rd.hm; omega) with ⟨c0, hc0, hlim0⟩
    rcases rd.prefix_limit j hj with ⟨cj, hcj, hlimj⟩
    have heq0 : c0 = - (P_U.map (algebraMap S ℝ)).eval rd.δ / (rd.δ * D_R.derivative.eval rd.δ) := by
      have h0 := hlim_of 0 (by have := rd.hm; omega)
      simp only [prefixProd_zero, Polynomial.map_one, Polynomial.coe_one, one_mul] at h0
      have hlim0' : Tendsto (fun n : ℕ =>
          ((PowerSeries.coeff n (1 - (revCharPoly B : PowerSeries S) * polyInvOne D) : S) : ℝ) / (rd.δ⁻¹) ^ n)
          atTop (nhds c0) := by
        simpa [prefixProd_zero] using hlim0
      exact tendsto_nhds_unique hlim0' h0
    have heqj : cj = ((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * c0 := by
      have h1 := hlim_of j hj
      have h2 := tendsto_nhds_unique hlimj h1
      rw [h2, heq0, Polynomial.eval_mul]; ring
    have hmul_pos : 0 < ((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * c0 := by
      rw [← heqj]; exact hcj
    exact pos_of_mul_pos_left hmul_pos (le_of_lt hc0)
  -- Choose cutoff `k > rd.m` and strictly larger than every `(gm.Δ i j).natDegree`.
  let d_Δ : ℕ := Finset.univ.sup fun p : Fin l × Fin l => (gm.Δ p.1 p.2).natDegree
  let k : ℕ := max (rd.m + 1) (d_Δ + 1)
  have hk_Δ : ∀ i j : Fin l, (gm.Δ i j).natDegree < k := by
    intro i j
    have hle : (gm.Δ i j).natDegree ≤ d_Δ :=
      Finset.le_sup (f := fun p : Fin l × Fin l => (gm.Δ p.1 p.2).natDegree) (Finset.mem_univ (i, j))
    dsimp [k]; omega
  -- For each row `i`, split `K i 0 = G0_i0 + V_i` and apply `lemma_2_2_scalar_peeling` to `V_i`.
  have hrow_peel : ∀ i : Fin l,
      ∃ (G0_i : Fin l → S[X]) (P_i : Fin (rd.m + 1) → S[X]),
        (∀ j n, (0 : ℝ) ≤ ((G0_i j).coeff n : ℝ)) ∧
        (∀ j, (G0_i j).eval 0 = 0) ∧
        (∀ r n, (0 : ℝ) ≤ ((P_i r).coeff n : ℝ)) ∧
        (∀ n ≤ k, (P_i 0).coeff n = 0) ∧
        (∀ a : Fin rd.m, ∀ n ≤ a.val + 1, (P_i a.succ).coeff n = 0) ∧
        P_i (Fin.last rd.m) ≠ 0 ∧
        (∀ j : Fin l, gm.K i j = (G0_i j : PowerSeries S) +
          ((P_i 0 * Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) +
          ∑ a : Fin rd.m, ((P_i a.succ * Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) *
            polyInvOne (prefixProd rd.h (a.val + 1))) := by
    intro i
    let head_i : S[X] := ∑ n ∈ Finset.range (k + 1),
      Polynomial.C (PowerSeries.coeff n (gm.K i ⟨0, hl⟩)) * Polynomial.X ^ n
    let V_i : PowerSeries S := gm.K i ⟨0, hl⟩ - (head_i : PowerSeries S)
    have hhead_coeff : ∀ n : ℕ, head_i.coeff n = if n ≤ k then PowerSeries.coeff n (gm.K i ⟨0, hl⟩) else 0 := by
      intro n
      dsimp [head_i]
      rw [Polynomial.finsetSum_coeff]
      by_cases hn : n ≤ k
      · rw [if_pos hn, Finset.sum_eq_single n]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro m _ hmn; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hmn]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [if_neg hn]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmn : m ≠ n := by simp only [Finset.mem_range] at hm; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmn.symm]
    have hV_coeff : ∀ n : ℕ, PowerSeries.coeff n V_i = if n ≤ k then 0 else PowerSeries.coeff n (gm.K i ⟨0, hl⟩) := by
      intro n
      dsimp [V_i]; rw [map_sub, Polynomial.coeff_coe, hhead_coeff n]
      split_ifs <;> simp
    have hV_van : ∀ n ≤ k, PowerSeries.coeff n V_i = 0 := fun n hn => by rw [hV_coeff n, if_pos hn]
    have hV_nn : ∀ n : ℕ, (0 : ℝ) ≤ ((PowerSeries.coeff n V_i : S) : ℝ) := by
      intro n; rw [hV_coeff n]; split_ifs
      · simp
      · exact gm.hK_nn i ⟨0, hl⟩ n
    rcases gm.hDK_poly i with ⟨Q_K, hQK⟩
    let Q_V : S[X] := Q_K - D * head_i
    have hV_poly : (Q_V : PowerSeries S) = (D : PowerSeries S) * V_i := by
      dsimp [Q_V, V_i]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, mul_sub, hQK]
    have hV_pos : ∀ j : ℕ, j < rd.m → ∃ K_j : ℕ, ∀ n ≥ K_j,
        (0 : ℝ) < ((PowerSeries.coeff n ((prefixProd rd.h j : PowerSeries S) * V_i) : S) : ℝ) := by
      intro j hj
      have hV_frac : V_i = (Q_V : PowerSeries S) * polyInvOne D := by
        calc V_i = (polyInvOne D * (D : PowerSeries S)) * V_i := by rw [polyInvOne_mul_poly hD_eval0, one_mul]
          _ = polyInvOne D * ((D : PowerSeries S) * V_i) := by ring
          _ = (Q_V : PowerSeries S) * polyInvOne D := by rw [← hV_poly, mul_comm]
      have hlim_V : Tendsto (fun n : ℕ => ((PowerSeries.coeff n V_i : S) : ℝ) / (rd.δ⁻¹) ^ n)
          atTop (nhds (- (Q_V.map (algebraMap S ℝ)).eval rd.δ / (rd.δ * D_R.derivative.eval rd.δ))) := by
        have h1 := (coeff_div_poly_tendsto_of_simple_dominant_root
          (Q_V.map (algebraMap S ℝ)) D_R hDR_eval0 hδ0 rd.D_eval_δ rd.D_deriv_δ_ne rd.D_dominant_root).2
        have hcoeff : ∀ n : ℕ,
            PowerSeries.coeff n (((Q_V.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_R) =
            ((PowerSeries.coeff n V_i : S) : ℝ) := by
          intro n
          rw [hV_frac]
          have hmap : PowerSeries.map (algebraMap S ℝ) ((Q_V : PowerSeries S) * polyInvOne D) =
              ((Q_V.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_R := by
            rw [map_mul, polyInvOne_map (algebraMap S ℝ) hD_eval0]
            congr 1; ext m; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
          have h2 := congrArg (PowerSeries.coeff n) hmap
          rw [PowerSeries.coeff_map] at h2; exact h2.symm
        simpa only [hcoeff] using h1
      let L_V : ℝ := - (Q_V.map (algebraMap S ℝ)).eval rd.δ / (rd.δ * D_R.derivative.eval rd.δ)
      have hLV_ge : gm.c_lb ≤ L_V := by
        refine ge_of_tendsto hlim_V ?_
        filter_upwards [Filter.eventually_ge_atTop (max (k + 1) gm.n₀)] with n hn
        have hnk : ¬ n ≤ k := by omega
        rw [hV_coeff n, if_neg hnk]
        have hpow : 0 < (rd.δ⁻¹) ^ n := pow_pos hδinv0 n
        exact (le_div_iff₀ hpow).mpr (gm.hK_lb i ⟨0, hl⟩ n (by omega))
      have hLV_pos : 0 < L_V := lt_of_lt_of_le gm.hc_lb hLV_ge
      have hlim_DjV : Tendsto (fun n : ℕ =>
          ((PowerSeries.coeff n ((prefixProd rd.h j : PowerSeries S) * V_i) : S) : ℝ) / (rd.δ⁻¹) ^ n)
          atTop (nhds (((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * L_V)) := by
        have h1 := (coeff_div_poly_tendsto_of_simple_dominant_root
          ((prefixProd rd.h j).map (algebraMap S ℝ) * Q_V.map (algebraMap S ℝ)) D_R
          hDR_eval0 hδ0 rd.D_eval_δ rd.D_deriv_δ_ne rd.D_dominant_root).2
        have hcoeff : ∀ n : ℕ,
            PowerSeries.coeff n (((((prefixProd rd.h j).map (algebraMap S ℝ) * Q_V.map (algebraMap S ℝ)) : ℝ[X]) : PowerSeries ℝ) *
              polyInvOne D_R) =
            ((PowerSeries.coeff n ((prefixProd rd.h j : PowerSeries S) * V_i) : S) : ℝ) := by
          intro n
          rw [hV_frac, ← mul_assoc, ← Polynomial.coe_mul]
          have hmap : PowerSeries.map (algebraMap S ℝ)
              (((prefixProd rd.h j * Q_V : S[X]) : PowerSeries S) * polyInvOne D) =
              ((((prefixProd rd.h j).map (algebraMap S ℝ) * Q_V.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
                polyInvOne D_R) := by
            rw [map_mul, polyInvOne_map (algebraMap S ℝ) hD_eval0]
            congr 1; ext m; simp
          have h2 := congrArg (PowerSeries.coeff n) hmap
          rw [PowerSeries.coeff_map] at h2; exact h2.symm
        have hval : -(((prefixProd rd.h j).map (algebraMap S ℝ) * Q_V.map (algebraMap S ℝ)).eval rd.δ) /
            (rd.δ * D_R.derivative.eval rd.δ) =
            ((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * L_V := by
          dsimp [L_V]; rw [Polynomial.eval_mul]; ring
        rw [hval] at h1
        simpa only [hcoeff] using h1
      have hprod_pos : 0 < ((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * L_V :=
        mul_pos (hDj_pos j hj) hLV_pos
      rcases (Metric.tendsto_atTop.mp hlim_DjV)
        (((prefixProd rd.h j).map (algebraMap S ℝ)).eval rd.δ * L_V / 2) (by linarith) with ⟨K_j, hKj⟩
      refine ⟨K_j, fun n hn => ?_⟩
      have h1 := hKj n hn
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : 0 < ((PowerSeries.coeff n ((prefixProd rd.h j : PowerSeries S) * V_i) : S) : ℝ) / (rd.δ⁻¹) ^ n := by
        linarith
      exact (div_pos_iff_of_pos_right (pow_pos hδinv0 n)).mp h2
    rcases lemma_2_2_scalar_peeling rd.hm rd.h rd.h_eval_zero rd.h_nonneg k V_i hV_van hV_nn
        ⟨Q_V, hV_poly⟩ hV_pos with ⟨P_i, hPi_nn, hPi0_van, hPi_van, hPi_last_ne, hV_decomp⟩
    let G0_i : Fin l → S[X] := fun j => gm.Δ i j + Polynomial.X ^ (gm.a_exp j) * head_i
    have hG0_eq : ∀ j : Fin l, (G0_i j : PowerSeries S) =
        gm.K i j - ((Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) * V_i := by
      intro j
      dsimp [G0_i, V_i]
      rw [Polynomial.coe_add, Polynomial.coe_mul, ← gm.hΔ i j]
      ring
    have hG0_nn : ∀ j n, (0 : ℝ) ≤ ((G0_i j).coeff n : ℝ) := by
      intro j n
      by_cases hle : n ≤ k + gm.a_exp j
      · have hcoef := congrArg (PowerSeries.coeff n) (hG0_eq j)
        rw [Polynomial.coeff_coe, map_sub, Polynomial.coe_pow, Polynomial.coe_X,
          PowerSeries.coeff_X_pow_mul'] at hcoef
        have htail0 : (if gm.a_exp j ≤ n then PowerSeries.coeff (n - gm.a_exp j) V_i else 0) = 0 := by
          split_ifs with h1
          · exact hV_van (n - gm.a_exp j) (by omega)
          · rfl
        rw [htail0, sub_zero] at hcoef
        rw [hcoef]; exact gm.hK_nn i j n
      · have hdeg1 : (gm.Δ i j).coeff n = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hk_Δ i j) (by omega))
        have hdeg2 : (Polynomial.X ^ (gm.a_exp j) * head_i).coeff n = 0 := by
          rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), hhead_coeff (n - gm.a_exp j), if_neg (by omega)]
        dsimp [G0_i]; rw [Polynomial.coeff_add, hdeg1, hdeg2, add_zero, ZeroMemClass.coe_zero]
    have hG0_zero : ∀ j : Fin l, (G0_i j).eval 0 = 0 := by
      intro j
      rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe, hG0_eq j, map_sub, gm.hK_zero i j,
        Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1
      · rw [hV_van (0 - gm.a_exp j) (by omega), sub_self]
      · simp
    refine ⟨G0_i, P_i, hG0_nn, hG0_zero, hPi_nn, hPi0_van, hPi_van, hPi_last_ne, fun j => ?_⟩
    have h1 := hG0_eq j
    have hK_eq : gm.K i j = (G0_i j : PowerSeries S) +
        ((Polynomial.X ^ (gm.a_exp j) : S[X]) : PowerSeries S) * V_i := by
      rw [h1]; ring
    rw [hK_eq, hV_decomp, mul_add, Finset.mul_sum, ← add_assoc]
    congr 1
    · congr 1; rw [Polynomial.coe_mul, mul_comm]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Polynomial.coe_mul]; ring
  choose G0 P_mat hG0_nn hG0_zero hP_nn hP0_van hP_van hP_last_ne hK_row using hrow_peel
  let G : Matrix (Fin l) (Fin l) S[X] := Matrix.of fun i j => G0 i j + P_mat i 0 * Polynomial.X ^ (gm.a_exp j)
  let H : Fin rd.m → Fin l → S[X] := fun a i => P_mat i a.succ
  let H_tilde : Fin rd.m → Fin l → S[X] := fun a i => shiftDownPoly (a.val + 1) (H a i)
  have hG_nn : ∀ i j n, (0 : ℝ) ≤ ((G i j).coeff n : ℝ) := by
    intro i j n
    dsimp [G]; rw [Polynomial.coeff_add, AddMemClass.coe_add]
    have h2 : (0 : ℝ) ≤ ((P_mat i 0 * Polynomial.X ^ (gm.a_exp j)).coeff n : ℝ) := by
      rw [mul_comm, Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · exact hP_nn i 0 (n - gm.a_exp j)
      · simp
    exact add_nonneg (hG0_nn i j n) h2
  have hG_zero : ∀ i j, (G i j).eval 0 = 0 := by
    intro i j
    dsimp [G]
    rw [Polynomial.eval_add, hG0_zero i j, zero_add, Polynomial.eval_mul,
      ← Polynomial.coeff_zero_eq_eval_zero, hP0_van i 0 (Nat.zero_le k), zero_mul]
  have hH_eq : ∀ a i, H a i = Polynomial.X ^ (a.val + 1) * H_tilde a i := fun a i =>
    (X_pow_mul_shiftDownPoly fun n hn => hP_van i a n (by omega)).symm
  have hH_tilde_nn : ∀ a i n, (0 : ℝ) ≤ ((H_tilde a i).coeff n : ℝ) := fun a i n => by
    dsimp [H_tilde, H]; rw [coeff_shiftDownPoly]; exact hP_nn i a.succ (n + (a.val + 1))
  have hH_tilde_zero : ∀ a i, (H_tilde a i).eval 0 = 0 := fun a i => by
    dsimp [H_tilde, H]
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_shiftDownPoly, zero_add]
    exact hP_van i a (a.val + 1) le_rfl
  have hH_last_ne : ∀ i : Fin l, H_tilde ⟨rd.m - 1, by have := rd.hm; omega⟩ i ≠ 0 := by
    intro i h0
    have h1 := hH_eq ⟨rd.m - 1, by have := rd.hm; omega⟩ i
    rw [h0, mul_zero] at h1
    have hidx : (⟨rd.m - 1, by have := rd.hm; omega⟩ : Fin rd.m).succ = Fin.last rd.m := by
      ext; simp; have := rd.hm; omega
    dsimp only [H] at h1; rw [hidx] at h1
    exact hP_last_ne i h1
  refine ⟨⟨G, H, H_tilde, hG_nn, hG_zero, fun a i n => hP_nn i a.succ n,
    fun a i n hn => hP_van i a n hn, hH_eq, hH_tilde_nn, hH_tilde_zero, hH_last_ne, fun i j => ?_⟩⟩
  rw [hK_row i j]
  dsimp [G, H]; rw [Polynomial.coe_add]

/-- **Lemma 5.1 (`lemma_5_1_graph_assembly`, bundled `GraphMixingData` form)**:
Specializes `lemma_5_1_graph_assembly_abstract` to `gm : GraphMixingData S hl B rd`. -/
theorem lemma_5_1_graph_assembly {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ} {N₀ : ℕ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (rd : ScalarRenewalData S B ρ β N₀)
    (gm : GraphMixingData S hl B rd) :
    Nonempty (GraphAssemblyData S hl B rd gm) := by
  rcases lemma_5_1_graph_assembly_abstract hl B hdom.1 rd gm.toReturnSeriesData with ⟨ga⟩
  exact ⟨⟨ga.G, ga.H, ga.H_tilde, ga.hG_nn, ga.hG_zero, ga.hH_nn, ga.hH_vanish, ga.hH_eq,
    ga.hH_tilde_nn, ga.hH_tilde_zero, ga.hH_last_ne, ga.hK_decomp⟩⟩

/-! ### Part 4: Stage Delay Graph, Destination-Suffix Expansion, and Primitivity -/

/-- The `(l + m) × (l + m)` weighted delay polynomial matrix `W_stage` of the hub-and-stage graph:
- hubs `0 .. l - 1`, stages `l .. l + m - 1` (stage `a` is vertex `l + a`). -/
noncomputable def stageDelayGraph {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X] :=
  Matrix.of fun u v =>
    if hu : u.val < l then
      if hv : v.val < l then ga.G ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else ga.H_tilde ⟨v.val - l, by omega⟩ ⟨u.val, hu⟩
    else
      if hv : v.val < l then
        if u.val = l then Polynomial.X * Polynomial.X ^ (gm.a_exp ⟨v.val, hv⟩) else 0
      else
        if u.val = v.val then rd.h ⟨u.val - l, by omega⟩
        else if u.val = v.val + 1 then Polynomial.X
        else 0

lemma stageDelayGraph_nn {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) (u v : Fin (l + rd.m)) (n : ℕ) :
    (0 : ℝ) ≤ ((stageDelayGraph ga u v).coeff n : ℝ) := by
  dsimp [stageDelayGraph]
  split_ifs
  · exact ga.hG_nn _ _ n
  · exact ga.hH_tilde_nn _ _ n
  · rw [← pow_succ', Polynomial.coeff_X_pow]
    split_ifs <;> simp
  · simp
  · exact rd.h_nonneg _ n
  · rw [Polynomial.coeff_X]; split_ifs <;> simp
  · simp

lemma stageDelayGraph_eval_zero {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) (u v : Fin (l + rd.m)) :
    (stageDelayGraph ga u v).eval 0 = 0 := by
  dsimp [stageDelayGraph]
  split_ifs
  · exact ga.hG_zero _ _
  · exact ga.hH_tilde_zero _ _
  · simp
  · simp
  · exact rd.h_eval_zero _
  · simp
  · simp

lemma stageDelayGraph_has_incoming {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) (v : Fin (l + rd.m)) :
    ∃ u : Fin (l + rd.m), stageDelayGraph ga u v ≠ 0 := by
  by_cases hv : v.val < l
  · refine ⟨⟨l, by have := rd.hm; omega⟩, ?_⟩
    dsimp [stageDelayGraph]
    rw [dif_neg (by omega), dif_pos hv, if_pos rfl, ← pow_succ']
    exact pow_ne_zero _ Polynomial.X_ne_zero
  · by_cases hlast : v.val + 1 < l + rd.m
    · refine ⟨⟨v.val + 1, hlast⟩, ?_⟩
      dsimp [stageDelayGraph]
      rw [dif_neg (by omega), dif_neg hv, if_neg (by omega), if_pos rfl]
      exact Polynomial.X_ne_zero
    · refine ⟨⟨0, by have := rd.hm; omega⟩, ?_⟩
      dsimp [stageDelayGraph]
      rw [dif_pos (by omega : 0 < l), dif_neg hv]
      have hidx : (⟨v.val - l, by omega⟩ : Fin rd.m) = ⟨rd.m - 1, by have := rd.hm; omega⟩ := by
        ext; dsimp; have := v.isLt; omega
      rw [hidx]
      exact ga.hH_last_ne ⟨0, hl⟩

/-- Maximum incoming polynomial degree at destination `u` (at least `1` when `u` has an incoming edge). -/
noncomputable def inDeg {R : Type*} [CommRing R] {M : ℕ} (W : Matrix (Fin M) (Fin M) R[X])
    (u : Fin M) : ℕ :=
  Finset.univ.sup fun v : Fin M => (W v u).natDegree

lemma inDeg_pos_of_incoming {R : Type*} [CommRing R] {M : ℕ}
    {W : Matrix (Fin M) (Fin M) R[X]}
    (h0 : ∀ u v, (W u v).eval 0 = 0) {u : Fin M} (hin : ∃ v, W v u ≠ 0) :
    1 ≤ inDeg W u := by
  rcases hin with ⟨v, hv⟩
  have hdeg : 1 ≤ (W v u).natDegree := by
    by_contra hlt
    have hd0 : (W v u).natDegree = 0 := by omega
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : (W v u).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0 v u]
    rw [hc0, map_zero] at hconst
    exact hv hconst
  exact hdeg.trans (Finset.le_sup (f := fun x : Fin M => (W x u).natDegree) (Finset.mem_univ v))

lemma exists_incoming_achieving_inDeg {S : Subring ℝ} {M : ℕ}
    {W : Matrix (Fin M) (Fin M) S[X]}
    (hnn : ∀ u v n, (0 : ℝ) ≤ ((W u v).coeff n : ℝ))
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    {u : Fin M} (hin : ∃ v, W v u ≠ 0) :
    ∃ v : Fin M, (0 : ℝ) < ((W v u).coeff (inDeg W u) : ℝ) := by
  have hpos : 1 ≤ inDeg W u := inDeg_pos_of_incoming h0 hin
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := by rcases hin with ⟨v, _⟩; exact ⟨v, Finset.mem_univ v⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne (fun v : Fin M => (W v u).natDegree) with ⟨v, _, hv_eq⟩
  have hv_deg : (W v u).natDegree = inDeg W u := hv_eq.symm
  have hv_ne : W v u ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hv_deg; omega
  have hlc_ne : (W v u).coeff (inDeg W u) ≠ 0 := by
    rw [← hv_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hv_ne
  refine ⟨v, lt_of_le_of_ne (hnn v u (inDeg W u)) ?_⟩
  intro hzero
  exact hlc_ne (Subtype.ext hzero.symm)

/-- Expanded vertex type `Σ u : Fin M, Fin (inDeg W u)` for destination-suffix expansion. -/
abbrev ExpandVert {R : Type*} [CommRing R] {M : ℕ} (W : Matrix (Fin M) (Fin M) R[X]) :=
  Σ u : Fin M, Fin (inDeg W u)

/-- Destination-suffix expanded ordinary matrix on `ExpandVert W`. -/
noncomputable def expandMatSigma {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : Matrix (ExpandVert W) (ExpandVert W) R :=
  Matrix.of fun x y =>
    if x.2.val = 0 then (W x.1 y.1).coeff (y.2.val + 1)
    else if x.1 = y.1 ∧ y.2.val + 1 = x.2.val then 1
    else 0

/-- Number of vertices in the destination-suffix expansion. -/
noncomputable def expandOrder {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : ℕ :=
  Fintype.card (ExpandVert W)

/-- Canonical bijection `ExpandVert W ≃ Fin (expandOrder W)`. -/
noncomputable def expandEquiv {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : ExpandVert W ≃ Fin (expandOrder W) :=
  Fintype.equivFin (ExpandVert W)

/-- Expanded ordinary matrix indexed by `Fin (expandOrder W)`. -/
noncomputable def expandMat {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) R :=
  (expandMatSigma W).reindex (expandEquiv W) (expandEquiv W)

lemma expandMatSigma_nonneg {S : Subring ℝ} {M : ℕ} {W : Matrix (Fin M) (Fin M) S[X]}
    (hnn : ∀ u v n, (0 : ℝ) ≤ ((W u v).coeff n : ℝ)) (x y : ExpandVert W) :
    (0 : ℝ) ≤ ((expandMatSigma W x y : S) : ℝ) := by
  dsimp [expandMatSigma]
  split_ifs
  · exact hnn x.1 y.1 (y.2.val + 1)
  · simp
  · simp

lemma mat_pow_nonneg {S : Subring ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι S} (hnn : ∀ i j, (0 : ℝ) ≤ (A i j : ℝ)) :
    ∀ k : ℕ, ∀ i j : ι, (0 : ℝ) ≤ ((A ^ k) i j : ℝ) := by
  intro k
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_nonneg fun x _ => by
      rw [MulMemClass.coe_mul]; exact mul_nonneg (ih i x) (hnn x j)

lemma mat_pow_mul_pos {S : Subring ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι S} (hnn : ∀ i j, (0 : ℝ) ≤ (A i j : ℝ))
    {k₁ k₂ : ℕ} {i x j : ι}
    (h1 : (0 : ℝ) < ((A ^ k₁) i x : ℝ)) (h2 : (0 : ℝ) < ((A ^ k₂) x j : ℝ)) :
    (0 : ℝ) < ((A ^ (k₁ + k₂)) i j : ℝ) := by
  rw [pow_add, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
  have hsingle : (0 : ℝ) < (((A ^ k₁) i x * (A ^ k₂) x j : S) : ℝ) := by
    rw [MulMemClass.coe_mul]; exact mul_pos h1 h2
  have hle : (((A ^ k₁) i x * (A ^ k₂) x j : S) : ℝ) ≤
      ∑ y : ι, (((A ^ k₁) i y * (A ^ k₂) y j : S) : ℝ) :=
    Finset.single_le_sum (f := fun y : ι => (((A ^ k₁) i y * (A ^ k₂) y j : S) : ℝ))
      (fun y _ => by
        rw [MulMemClass.coe_mul]; exact mul_nonneg (mat_pow_nonneg hnn k₁ i y) (mat_pow_nonneg hnn k₂ y j))
      (Finset.mem_univ x)
  exact lt_of_lt_of_le hsingle hle

/-- Standard graph primitivity criterion: a nonnegative matrix on a nonempty finite vertex set
that is strongly connected and has two consecutive positive self-return lengths `d, d + 1` at
some vertex `v₀` is primitive. -/
theorem isPrimitive_of_stronglyConnected_consec_cycles {S : Subring ℝ} {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) S}
    (hnn : ∀ i j, (0 : ℝ) ≤ (A i j : ℝ))
    (hconn : ∀ i j : Fin N, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A ^ k) i j : ℝ))
    {v₀ : Fin N} {d : ℕ} (hd : 1 ≤ d)
    (hcyc1 : (0 : ℝ) < ((A ^ d) v₀ v₀ : ℝ))
    (hcyc2 : (0 : ℝ) < ((A ^ (d + 1)) v₀ v₀ : ℝ)) :
    IsPrimitive A := by
  refine ⟨hN, hnn, ?_⟩
  -- Every `m ≥ d * d` can be written `a * d + b * (d + 1)`, hence `(A^m) v₀ v₀ > 0`.
  have hloop_comb : ∀ a b : ℕ, 1 ≤ a + b → (0 : ℝ) < ((A ^ (a * d + b * (d + 1))) v₀ v₀ : ℝ) := by
    intro a
    induction a with
    | zero =>
      intro b hb
      cases b with
      | zero => omega
      | succ b =>
        clear hb
        induction b with
        | zero => simpa using hcyc2
        | succ b ih =>
          have heq : 0 * d + (b + 1 + 1) * (d + 1) = (0 * d + (b + 1) * (d + 1)) + (d + 1) := by ring
          rw [heq]; exact mat_pow_mul_pos hnn ih hcyc2
    | succ a iha =>
      intro b _
      by_cases hab : a + b = 0
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        subst ha0; subst hb0; simpa using hcyc1
      · have heq : (a + 1) * d + b * (d + 1) = (a * d + b * (d + 1)) + d := by ring
        rw [heq]; exact mat_pow_mul_pos hnn (iha b (by omega)) hcyc1
  have hloop_all : ∀ m ≥ d * d, (0 : ℝ) < ((A ^ m) v₀ v₀ : ℝ) := by
    intro m hm
    let q := m / d
    let rem := m % d
    have hrem_lt : rem < d := Nat.mod_lt m (by omega)
    have hq_ge : d ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hm
    have hm_eq : m = (q - rem) * d + rem * (d + 1) := by
      have hdiv := (Nat.div_add_mod m d).symm
      have h1 : (q - rem) * d + rem * (d + 1) = q * d + rem := by
        zify [show rem ≤ q by omega]; ring
      rw [h1, mul_comm]; exact hdiv
    rw [hm_eq]
    exact hloop_comb (q - rem) rem (by omega)
  choose p_to hp_ge hp_pos using fun i : Fin N => hconn i v₀
  choose p_from hpf_ge hpf_pos using fun j : Fin N => hconn v₀ j
  let P_max : ℕ := Finset.univ.sup p_to
  let Q_max : ℕ := Finset.univ.sup p_from
  let K : ℕ := P_max + d * d + Q_max
  refine ⟨K, by have : 1 ≤ d * d := Nat.mul_pos hd hd; omega, fun i j => ?_⟩
  have hpi : p_to i ≤ P_max := Finset.le_sup (Finset.mem_univ i)
  have hqj : p_from j ≤ Q_max := Finset.le_sup (Finset.mem_univ j)
  let mid : ℕ := K - p_to i - p_from j
  have hmid : d * d ≤ mid := by dsimp [mid, K]; omega
  have hK_eq : K = p_to i + mid + p_from j := by dsimp [mid, K]; omega
  rw [hK_eq]
  exact mat_pow_mul_pos hnn (mat_pow_mul_pos hnn (hp_pos i) (hloop_all mid hmid)) (hpf_pos j)

/-- Primitivity of the destination-suffix expansion `expandMat W` for any strongly connected
nonnegative zero-constant polynomial matrix `W` with two consecutive positive self-loop terms
at some vertex `u₀`. -/
theorem isPrimitive_expandMat {S : Subring ℝ} {M : ℕ} (hM : 0 < M)
    {W : Matrix (Fin M) (Fin M) S[X]}
    (hnn : ∀ u v n, (0 : ℝ) ≤ ((W u v).coeff n : ℝ))
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hin : ∀ u : Fin M, ∃ v, W v u ≠ 0)
    (hreach : ∀ u v : Fin M, ∃ path : List (Fin M),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0)
    {u₀ : Fin M} {d : ℕ} (hd : 1 ≤ d)
    (hc1 : (0 : ℝ) < ((W u₀ u₀).coeff d : ℝ))
    (hc2 : (0 : ℝ) < ((W u₀ u₀).coeff (d + 1) : ℝ)) :
    IsPrimitive (expandMat W) := by
  let A_s := expandMatSigma W
  have hA_nn : ∀ x y : ExpandVert W, (0 : ℝ) ≤ (A_s x y : ℝ) := expandMatSigma_nonneg hnn
  have hdeg_pos : ∀ u : Fin M, 1 ≤ inDeg W u := fun u => inDeg_pos_of_incoming h0 (hin u)
  -- Walking down a suffix chain: `(u, s)` reaches `(u, s')` in `s - s'` steps when `s' ≤ s`.
  have hchain : ∀ (u : Fin M) (s s' : Fin (inDeg W u)), s'.val ≤ s.val →
      (0 : ℝ) < ((A_s ^ (s.val - s'.val)) ⟨u, s⟩ ⟨u, s'⟩ : ℝ) := by
    intro u s s' hle
    obtain ⟨t, ht⟩ : ∃ t : ℕ, s.val = s'.val + t := ⟨s.val - s'.val, by omega⟩
    have hsub : s.val - s'.val = t := by omega
    rw [hsub]
    induction t generalizing s with
    | zero =>
      have heq : s = s' := Fin.ext (by omega)
      subst heq; simp
    | succ t iht =>
      let prev : Fin (inDeg W u) := ⟨s'.val + t, by have := s.isLt; omega⟩
      have hstep : (0 : ℝ) < ((A_s ^ 1) ⟨u, s⟩ ⟨u, prev⟩ : ℝ) := by
        rw [pow_one]
        dsimp [A_s, expandMatSigma, prev]
        rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩]; norm_num
      have hrest := iht prev (by dsimp [prev]; omega) (by dsimp [prev]) (by dsimp [prev]; omega)
      have heq : t + 1 = 1 + t := by omega
      rw [heq]; exact mat_pow_mul_pos hA_nn hstep hrest
  -- A single nonzero polynomial edge `W u v ≠ 0` gives a positive walk `(u, 0) →* (v, 0)` of length `k ≥ 1`.
  have hedge_walk : ∀ {u v : Fin M} {k : ℕ}, 1 ≤ k →
      (0 : ℝ) < ((W u v).coeff k : ℝ) →
      (0 : ℝ) < ((A_s ^ k) ⟨u, ⟨0, hdeg_pos u⟩⟩ ⟨v, ⟨0, hdeg_pos v⟩⟩ : ℝ) := by
    intro u v k hk hpos
    have hkle : k ≤ inDeg W v := by
      have hcne : (W u v).coeff k ≠ 0 := fun h => by
        rw [h, ZeroMemClass.coe_zero] at hpos; exact lt_irrefl 0 hpos
      have h1 : k ≤ (W u v).natDegree := Polynomial.le_natDegree_of_ne_zero hcne
      exact h1.trans (Finset.le_sup (f := fun x : Fin M => (W x v).natDegree) (Finset.mem_univ u))
    let entry : Fin (inDeg W v) := ⟨k - 1, by omega⟩
    have hstep1 : (0 : ℝ) < ((A_s ^ 1) ⟨u, ⟨0, hdeg_pos u⟩⟩ ⟨v, entry⟩ : ℝ) := by
      rw [pow_one]
      dsimp [A_s, expandMatSigma, entry]
      rw [Nat.sub_add_cancel hk]
      exact hpos
    have hdown := hchain v entry ⟨0, hdeg_pos v⟩ (Nat.zero_le _)
    have hlen : 1 + (entry.val - 0) = k := by dsimp [entry]; omega
    rw [← hlen]; exact mat_pow_mul_pos hA_nn hstep1 hdown
  have hedge_any : ∀ {u v : Fin M}, W u v ≠ 0 →
      ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A_s ^ k) ⟨u, ⟨0, hdeg_pos u⟩⟩ ⟨v, ⟨0, hdeg_pos v⟩⟩ : ℝ) := by
    intro u v hne
    have hdeg1 : 1 ≤ (W u v).natDegree := by
      by_contra hlt
      have hd0 : (W u v).natDegree = 0 := by omega
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : (W u v).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0 u v]
      rw [hc0, map_zero] at hconst; exact hne hconst
    have hlc_ne : (W u v).coeff (W u v).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hlc_pos : (0 : ℝ) < ((W u v).coeff (W u v).natDegree : ℝ) :=
      lt_of_le_of_ne (hnn u v _) (fun h => hlc_ne (Subtype.ext h.symm))
    exact ⟨(W u v).natDegree, hdeg1, hedge_walk hdeg1 hlc_pos⟩
  -- Strong connectivity between main vertices `(u, 0)` and `(v, 0)` (allow `0` steps if `u = v`, then make `≥ 1` via incoming edge).
  have hmain_reach0 : ∀ u v : Fin M, ∃ k : ℕ,
      (0 : ℝ) < ((A_s ^ k) ⟨u, ⟨0, hdeg_pos u⟩⟩ ⟨v, ⟨0, hdeg_pos v⟩⟩ : ℝ) := by
    intro u v
    rcases hreach u v with ⟨path, hhead, hlast, hedges⟩
    induction path generalizing u with
    | nil => simp at hhead
    | cons a rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact ⟨0, by simp⟩
      | cons b rest' =>
        have hlen : 0 + 1 < (a :: b :: rest').length := by simp
        have hab : W a b ≠ 0 := hedges 0 hlen
        rcases hedge_any hab with ⟨k1, _, hk1⟩
        have hlast' : (b :: rest').getLast? = some v := by simpa using hlast
        have hedges' : ∀ k : ℕ, (hk : k + 1 < (b :: rest').length) →
            W ((b :: rest')[k]'(by omega)) ((b :: rest')[k + 1]'hk) ≠ 0 := fun k hk =>
          hedges (k + 1) (by simpa using hk)
        rcases ih b rfl hlast' hedges' with ⟨k2, hk2⟩
        exact ⟨k1 + k2, mat_pow_mul_pos hA_nn hk1 hk2⟩
  -- Strong connectivity for ALL pairs `x, y : ExpandVert W` with step count `k ≥ 1`.
  have hconn_s : ∀ x y : ExpandVert W, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A_s ^ k) x y : ℝ) := by
    intro x y
    -- `x →* (x.1, 0)` in `x.2.val` steps; `(x.1, 0) →* (v_in, 0)` in `k_mid` steps;
    -- `(v_in, 0) → (y.1, inDeg y.1 - 1) →* y` in `1 + (inDeg y.1 - 1 - y.2.val)` steps!
    have hx_down := hchain x.1 x.2 ⟨0, hdeg_pos x.1⟩ (Nat.zero_le _)
    rcases exists_incoming_achieving_inDeg hnn h0 (hin y.1) with ⟨v_in, hv_in⟩
    rcases hmain_reach0 x.1 v_in with ⟨k_mid, hk_mid⟩
    let top_y : Fin (inDeg W y.1) := ⟨inDeg W y.1 - 1, by have := hdeg_pos y.1; omega⟩
    have hstep_in : (0 : ℝ) < ((A_s ^ 1) ⟨v_in, ⟨0, hdeg_pos v_in⟩⟩ ⟨y.1, top_y⟩ : ℝ) := by
      rw [pow_one]
      dsimp [A_s, expandMatSigma, top_y]
      rw [Nat.sub_add_cancel (hdeg_pos y.1)]
      exact hv_in
    have hy_down := hchain y.1 top_y y.2 (by dsimp [top_y]; have := y.2.isLt; omega)
    refine ⟨(x.2.val - 0) + k_mid + (1 + (top_y.val - y.2.val)), by omega, ?_⟩
    exact mat_pow_mul_pos hA_nn (mat_pow_mul_pos hA_nn hx_down hk_mid)
      (mat_pow_mul_pos hA_nn hstep_in hy_down)
  -- Transfer via `expandEquiv W` to `expandMat W`!
  let e := expandEquiv W
  have hN_pos : 0 < expandOrder W := by
    dsimp [expandOrder]
    have : Nonempty (ExpandVert W) := ⟨⟨⟨0, hM⟩, ⟨0, hdeg_pos ⟨0, hM⟩⟩⟩⟩
    exact Fintype.card_pos
  have hmul_reindex : ∀ X Y : Matrix (ExpandVert W) (ExpandVert W) S,
      (X * Y).reindex e e = X.reindex e e * Y.reindex e e := by
    intro X Y; funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun k => X (e.symm i) k * Y k (e.symm j)).symm
  have hpow_reindex : ∀ k : ℕ, (expandMat W) ^ k = (A_s ^ k).reindex e e := by
    intro k
    induction k with
    | zero => funext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, expandMat, ← hmul_reindex]
  have hnn_fin : ∀ i j : Fin (expandOrder W), (0 : ℝ) ≤ (expandMat W i j : ℝ) := fun i j => by
    simp only [expandMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hA_nn (e.symm i) (e.symm j)
  have hconn_fin : ∀ i j : Fin (expandOrder W), ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < (((expandMat W) ^ k) i j : ℝ) := by
    intro i j
    rcases hconn_s (e.symm i) (e.symm j) with ⟨k, hk1, hkpos⟩
    refine ⟨k, hk1, ?_⟩
    rw [hpow_reindex k]; simpa [Matrix.reindex_apply] using hkpos
  let v₀ : Fin (expandOrder W) := e ⟨u₀, ⟨0, hdeg_pos u₀⟩⟩
  have hcyc1_fin : (0 : ℝ) < (((expandMat W) ^ d) v₀ v₀ : ℝ) := by
    rw [hpow_reindex d]; simpa [v₀, Matrix.reindex_apply] using hedge_walk hd hc1
  have hcyc2_fin : (0 : ℝ) < (((expandMat W) ^ (d + 1)) v₀ v₀ : ℝ) := by
    rw [hpow_reindex (d + 1)]; simpa [v₀, Matrix.reindex_apply] using hedge_walk (by omega) hc2
  exact isPrimitive_of_stronglyConnected_consec_cycles hN_pos hnn_fin hconn_fin hd hcyc1_fin hcyc2_fin

/-- Strong connectivity of the delay graph `stageDelayGraph ga`. -/
lemma stageDelayGraph_stronglyConnected {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    ∀ u v : Fin (l + rd.m), ∃ path : List (Fin (l + rd.m)),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        stageDelayGraph ga (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0 := by
  let W := stageDelayGraph ga
  -- Helper: stage `a` reaches stage `0` via descending chain of `X` edges.
  have hdesc : ∀ (a : ℕ) (ha : a < rd.m),
      ∃ p : List (Fin (l + rd.m)),
        p.head? = some ⟨l + a, by omega⟩ ∧
        p.getLast? = some ⟨l, by have := rd.hm; omega⟩ ∧
        ∀ k : ℕ, (hk : k + 1 < p.length) → W (p[k]'(by omega)) (p[k + 1]'hk) ≠ 0 := by
    intro a
    induction a with
    | zero =>
      intro ha
      exact ⟨[⟨l, by omega⟩], rfl, rfl, fun k hk => by simp at hk⟩
    | succ a iha =>
      intro ha
      rcases iha (by omega) with ⟨p, hhead, hlast, hedges⟩
      refine ⟨⟨l + (a + 1), by omega⟩ :: p, rfl, ?_, ?_⟩
      · cases p with
        | nil => simp at hhead
        | cons x xs => simpa using hlast
      · intro k hk
        cases k with
        | zero =>
          cases p with
          | nil => simp at hhead
          | cons x xs =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            dsimp [W, stageDelayGraph]
            rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
            exact Polynomial.X_ne_zero
        | succ k => exact hedges k (by simpa using hk)
  -- Helper: concatenate two paths sharing endpoint.
  have hconcat : ∀ {u v w : Fin (l + rd.m)} (p₁ p₂ : List (Fin (l + rd.m))),
      p₁.head? = some u → p₁.getLast? = some v →
      (∀ k : ℕ, (hk : k + 1 < p₁.length) → W (p₁[k]'(by omega)) (p₁[k + 1]'hk) ≠ 0) →
      p₂.head? = some v → p₂.getLast? = some w →
      (∀ k : ℕ, (hk : k + 1 < p₂.length) → W (p₂[k]'(by omega)) (p₂[k + 1]'hk) ≠ 0) →
      ∃ p : List (Fin (l + rd.m)), p.head? = some u ∧ p.getLast? = some w ∧
        ∀ k : ℕ, (hk : k + 1 < p.length) → W (p[k]'(by omega)) (p[k + 1]'hk) ≠ 0 := by
    intro u v w p₁ p₂ h1h h1l h1e h2h h2l h2e
    cases p₂ with
    | nil => simp at h2h
    | cons b bs =>
      simp only [List.head?_cons, Option.some.injEq] at h2h
      subst h2h
      refine ⟨p₁ ++ bs, ?_, ?_, ?_⟩
      · cases p₁ with
        | nil => simp at h1h
        | cons x xs => simpa using h1h
      · cases bs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at h2l
          subst h2l; simpa using h1l
        | cons c cs =>
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)]
          simpa using h2l
      · intro k hk
        rw [List.length_append] at hk
        by_cases hk1 : k + 1 < p₁.length
        · have h_l : (p₁ ++ bs)[k]'(by rw [List.length_append]; omega) = p₁[k]'(by omega) :=
            List.getElem_append_left (by omega)
          have h_r : (p₁ ++ bs)[k + 1]'(by rw [List.length_append]; omega) = p₁[k + 1]'hk1 :=
            List.getElem_append_left hk1
          rw [h_l, h_r]; exact h1e k hk1
        · by_cases hkeq : k + 1 = p₁.length
          · have h_l : (p₁ ++ bs)[k]'(by rw [List.length_append]; omega) = b := by
              rw [List.getElem_append_left (by omega)]
              have hp1ne : p₁ ≠ [] := by intro h; subst h; simp at h1h
              have hgl := List.getLast?_eq_some_getLast hp1ne
              rw [h1l, Option.some.injEq] at hgl
              rw [hgl, List.getLast_eq_getElem]
              congr 1; omega
            have h_r : (p₁ ++ bs)[k + 1]'(by rw [List.length_append]; omega) = bs[0]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [h_l, h_r]
            exact h2e 0 (by simp; omega)
          · have h_l : (p₁ ++ bs)[k]'(by rw [List.length_append]; omega) = bs[k - p₁.length]'(by omega) :=
              List.getElem_append_right (by omega)
            have h_r : (p₁ ++ bs)[k + 1]'(by rw [List.length_append]; omega) = bs[k + 1 - p₁.length]'(by omega) :=
              List.getElem_append_right (by omega)
            rw [h_l, h_r]
            have h2step := h2e (k - p₁.length + 1) (by simp; omega)
            have heq1 : (b :: bs)[k - p₁.length + 1]'(by simp; omega) = bs[k - p₁.length]'(by omega) := rfl
            have heq2 : (b :: bs)[k - p₁.length + 1 + 1]'(by simp; omega) = bs[k + 1 - p₁.length]'(by omega) := by
              simp only [List.getElem_cons_succ]; congr 1; omega
            rw [heq1, heq2] at h2step; exact h2step
  -- Every vertex reaches stage `0` (`⟨l, _⟩`), and stage `0` reaches every vertex!
  let st0 : Fin (l + rd.m) := ⟨l, by have := rd.hm; omega⟩
  let stLast : Fin (l + rd.m) := ⟨l + (rd.m - 1), by have := rd.hm; omega⟩
  have hub_to_stLast : ∀ i : Fin l, W ⟨i.val, by omega⟩ stLast ≠ 0 := by
    intro i
    dsimp [W, stageDelayGraph, stLast]
    rw [dif_pos i.isLt, dif_neg (by omega)]
    have hidx : (⟨l + (rd.m - 1) - l, by have := rd.hm; omega⟩ : Fin rd.m) = ⟨rd.m - 1, by have := rd.hm; omega⟩ := by
      ext; dsimp; omega
    rw [hidx]; exact ga.hH_last_ne i
  have st0_to_hub : ∀ j : Fin l, W st0 ⟨j.val, by omega⟩ ≠ 0 := by
    intro j
    dsimp [W, stageDelayGraph, st0]
    rw [dif_neg (by omega), if_pos j.isLt, if_pos rfl, ← pow_succ']
    exact pow_ne_zero _ Polynomial.X_ne_zero
  have hto_st0 : ∀ u : Fin (l + rd.m), ∃ p : List (Fin (l + rd.m)),
      p.head? = some u ∧ p.getLast? = some st0 ∧
      ∀ k : ℕ, (hk : k + 1 < p.length) → W (p[k]'(by omega)) (p[k + 1]'hk) ≠ 0 := by
    intro u
    by_cases hu : u.val < l
    · rcases hdesc (rd.m - 1) (by have := rd.hm; omega) with ⟨p2, h2h, h2l, h2e⟩
      have h1 : ∃ p1 : List (Fin (l + rd.m)), p1.head? = some u ∧ p1.getLast? = some stLast ∧
          ∀ k : ℕ, (hk : k + 1 < p1.length) → W (p1[k]'(by omega)) (p1[k + 1]'hk) ≠ 0 := by
        refine ⟨[u, stLast], rfl, rfl, fun k hk => ?_⟩
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0; exact hub_to_stLast ⟨u.val, hu⟩
      rcases h1 with ⟨p1, h1h, h1l, h1e⟩
      exact hconcat p1 p2 h1h h1l h1e h2h h2l h2e
    · have hidx : u = ⟨l + (u.val - l), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hdesc (u.val - l) (by have := u.isLt; omega)
  have hfrom_st0 : ∀ v : Fin (l + rd.m), ∃ p : List (Fin (l + rd.m)),
      p.head? = some st0 ∧ p.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < p.length) → W (p[k]'(by omega)) (p[k + 1]'hk) ≠ 0 := by
    intro v
    by_cases hv : v.val < l
    · refine ⟨[st0, v], rfl, rfl, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact st0_to_hub ⟨v.val, hv⟩
    · -- `st0 → hub 0 → stLast →* v`!
      have hstep1 : ∃ p1 : List (Fin (l + rd.m)), p1.head? = some st0 ∧ p1.getLast? = some stLast ∧
          ∀ k : ℕ, (hk : k + 1 < p1.length) → W (p1[k]'(by omega)) (p1[k + 1]'hk) ≠ 0 := by
        refine ⟨[st0, ⟨0, by have := rd.hm; omega⟩, stLast], rfl, rfl, fun k hk => ?_⟩
        have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases hk2 with rfl | rfl
        · exact st0_to_hub ⟨0, hl⟩
        · exact hub_to_stLast ⟨0, hl⟩
      have hdesc_to : ∀ (a b : ℕ) (ha : a < rd.m) (hba : b ≤ a),
          ∃ p : List (Fin (l + rd.m)),
            p.head? = some ⟨l + a, by omega⟩ ∧ p.getLast? = some ⟨l + b, by omega⟩ ∧
            ∀ k : ℕ, (hk : k + 1 < p.length) → W (p[k]'(by omega)) (p[k + 1]'hk) ≠ 0 := by
        intro a b ha hba
        obtain ⟨t, ht⟩ : ∃ t : ℕ, a = b + t := ⟨a - b, by omega⟩
        subst ht
        induction t with
        | zero => exact ⟨[⟨l + b, by omega⟩], rfl, rfl, fun k hk => by simp at hk⟩
        | succ t iht =>
          rcases iht (by omega) (by omega) with ⟨p, hph, hpl, hpe⟩
          refine ⟨⟨l + (b + (t + 1)), by omega⟩ :: p, rfl, ?_, ?_⟩
          · cases p with
            | nil => simp at hph
            | cons x xs => simpa using hpl
          · intro k hk
            cases k with
            | zero =>
              cases p with
              | nil => simp at hph
              | cons x xs =>
                simp only [List.head?_cons, Option.some.injEq] at hph
                subst hph
                dsimp [W, stageDelayGraph]
                rw [dif_neg (by omega), dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
                exact Polynomial.X_ne_zero
            | succ k => exact hpe k (by simpa using hk)
      rcases hstep1 with ⟨p1, h1h, h1l, h1e⟩
      rcases hdesc_to (rd.m - 1) (v.val - l) (by have := rd.hm; omega) (by have := v.isLt; omega) with
        ⟨p2, h2h, h2l, h2e⟩
      have hv_eq : (⟨l + (v.val - l), by omega⟩ : Fin (l + rd.m)) = v := Fin.ext (by dsimp; omega)
      rw [hv_eq] at h2l
      exact hconcat p1 p2 h1h h1l h1e h2h h2l h2e
  have hreach : ∀ u v : Fin (l + rd.m), ∃ path : List (Fin (l + rd.m)),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0 := by
    intro u v
    rcases hto_st0 u with ⟨p1, h1h, h1l, h1e⟩
    rcases hfrom_st0 v with ⟨p2, h2h, h2l, h2e⟩
    exact hconcat p1 p2 h1h h1l h1e h2h h2l h2e
  exact hreach

/-- Primitivity of the destination-suffix expanded graph matrix for Sections 4–5. -/
theorem isPrimitive_stageExpandGraph {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    IsPrimitive (expandMat (stageDelayGraph ga)) := by
  let W := stageDelayGraph ga
  have hM : 0 < l + rd.m := by have := rd.hm; omega
  let stLast : Fin (l + rd.m) := ⟨l + (rd.m - 1), by have := rd.hm; omega⟩
  have hloop_eq : W stLast stLast = rd.h ⟨rd.m - 1, by have := rd.hm; omega⟩ := by
    dsimp [W, stageDelayGraph, stLast]
    rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl]
    congr 1; ext; dsimp; omega
  have hc1 : (0 : ℝ) < ((W stLast stLast).coeff (rd.N + 1) : ℝ) := by
    rw [hloop_eq]; exact (rd.h_last_support (rd.N + 1)).mpr ⟨le_rfl, by omega⟩
  have hc2 : (0 : ℝ) < ((W stLast stLast).coeff (rd.N + 2) : ℝ) := by
    have hN1 : 1 ≤ rd.N := le_trans hN₀ rd.hN
    rw [hloop_eq]; exact (rd.h_last_support (rd.N + 2)).mpr ⟨by omega, by omega⟩
  exact isPrimitive_expandMat hM (stageDelayGraph_nn ga) (stageDelayGraph_eval_zero ga)
    (stageDelayGraph_has_incoming ga) (stageDelayGraph_stronglyConnected ga)
    (u₀ := stLast) (d := rd.N + 1) (by omega) hc1 hc2

/-! ### Part 5: Private-Path Subdivision (Literal Section 5–6 Construction) -/

/-- Maximum polynomial degree across all entries of a delay matrix `W`. -/
noncomputable def maxEdgeDeg {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : ℕ :=
  Finset.univ.sup fun p : Fin M × Fin M => (W p.1 p.2).natDegree

/-- Internal vertices of private-path subdivision: each monomial edge `c t^d` (`d ≥ 2`, `c ≠ 0`)
from `u` to `v` receives a private chain of `d - 1` internal vertices `s = 0, ..., d - 2`. -/
abbrev PrivInternal {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) :=
  { x : Fin M × Fin M × Fin (maxEdgeDeg W + 1) × Fin (maxEdgeDeg W) //
      2 ≤ x.2.2.1.val ∧ (W x.1 x.2.1).coeff x.2.2.1.val ≠ 0 ∧
      x.2.2.2.val + 1 < x.2.2.1.val }

/-- Vertex set of private-path subdivision: the `M` original vertices plus all private chains. -/
abbrev PrivVert {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) :=
  Fin M ⊕ PrivInternal W

/-- Private-path adjacency matrix on `Fin M ⊕ PrivInternal W`:
parallel degree-1 edges add directly in the `(inl, inl)` block, and each monomial `c t^d`
(`d ≥ 2`, `c ≠ 0`) of `W u v` is realized by the private path of `d` edges with weights
`c, 1, ..., 1` from `inl u` through `s = 0, ..., d - 2` to `inl v`. -/
noncomputable def privMatSum {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : Matrix (PrivVert W) (PrivVert W) R :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl u, Sum.inl v => (W u v).coeff 1
    | Sum.inl u, Sum.inr y =>
      if y.1.1 = u ∧ y.1.2.2.2.val = 0 then (W u y.1.2.1).coeff y.1.2.2.1.val else 0
    | Sum.inr x, Sum.inl v =>
      if x.1.2.1 = v ∧ x.1.2.2.2.val + 2 = x.1.2.2.1.val then 1 else 0
    | Sum.inr x, Sum.inr y =>
      if x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.1.2.2.1 = y.1.2.2.1 ∧
         x.1.2.2.2.val + 1 = y.1.2.2.2.val then 1 else 0

/-- Canonical `Fintype` structure on `PrivVert W` (finite since it is a subtype of a finite product). -/
@[instance_reducible] noncomputable def privFintype {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : Fintype (PrivVert W) :=
  Fintype.ofFinite (PrivVert W)

/-- Total number of vertices in the private-path subdivision of `W`. -/
noncomputable def privOrder {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : ℕ :=
  @Fintype.card (PrivVert W) (privFintype W)

/-- Canonical bijection `PrivVert W ≃ Fin (privOrder W)`. -/
noncomputable def privEquiv {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : PrivVert W ≃ Fin (privOrder W) :=
  @Fintype.equivFin (PrivVert W) (privFintype W)

/-- Private-path subdivided adjacency matrix indexed by `Fin (privOrder W)`. -/
noncomputable def privMat {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : Matrix (Fin (privOrder W)) (Fin (privOrder W)) R :=
  (privMatSum W).reindex (privEquiv W) (privEquiv W)

lemma privMatSum_nonneg {S : Subring ℝ} {M : ℕ} {W : Matrix (Fin M) (Fin M) S[X]}
    (hnn : ∀ u v n, (0 : ℝ) ≤ ((W u v).coeff n : ℝ)) (a b : PrivVert W) :
    (0 : ℝ) ≤ ((privMatSum W a b : S) : ℝ) := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact hnn u v 1
    | inr y =>
      dsimp [privMatSum]
      split_ifs
      · exact hnn u y.1.2.1 y.1.2.2.1.val
      · simp
  | inr x =>
    cases b with
    | inl v =>
      dsimp [privMatSum]; split_ifs <;> simp
    | inr y =>
      dsimp [privMatSum]; split_ifs <;> simp

/-- General primitivity theorem for private-path subdivision of a strongly connected
nonnegative zero-constant delay graph with two consecutive self-loop degrees. -/
theorem isPrimitive_privMat {S : Subring ℝ} {M : ℕ} (hM : 0 < M)
    {W : Matrix (Fin M) (Fin M) S[X]}
    (hnn : ∀ u v n, (0 : ℝ) ≤ ((W u v).coeff n : ℝ))
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hreach : ∀ u v : Fin M, ∃ path : List (Fin M),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0)
    {u₀ : Fin M} {d : ℕ} (hd : 1 ≤ d)
    (hc1 : (0 : ℝ) < ((W u₀ u₀).coeff d : ℝ))
    (hc2 : (0 : ℝ) < ((W u₀ u₀).coeff (d + 1) : ℝ)) :
    IsPrimitive (privMat W) := by
  let _ : Fintype (PrivVert W) := privFintype W
  let _ : DecidableEq (PrivVert W) := Classical.decEq (PrivVert W)
  let A_s : Matrix (PrivVert W) (PrivVert W) S := privMatSum W
  have hA_nn : ∀ a b, (0 : ℝ) ≤ (A_s a b : ℝ) := privMatSum_nonneg hnn
  have hchain : ∀ (u v : Fin M) (deg : Fin (maxEdgeDeg W + 1))
      (hdeg2 : 2 ≤ deg.val) (hc_ne : (W u v).coeff deg.val ≠ 0)
      (s₁ s₂ : Fin (maxEdgeDeg W)) (hs₁ : s₁.val + 1 < deg.val) (hs₂ : s₂.val + 1 < deg.val)
      (hle : s₁.val ≤ s₂.val),
      (0 : ℝ) < ((A_s ^ (s₂.val - s₁.val))
        (Sum.inr ⟨(u, v, deg, s₁), hdeg2, hc_ne, hs₁⟩)
        (Sum.inr ⟨(u, v, deg, s₂), hdeg2, hc_ne, hs₂⟩) : ℝ) := by
    intro u v deg hdeg2 hc_ne s₁ s₂ hs₁ hs₂ hle
    obtain ⟨t, ht⟩ : ∃ t : ℕ, s₂.val = s₁.val + t := ⟨s₂.val - s₁.val, by omega⟩
    have hsub : s₂.val - s₁.val = t := by omega
    rw [hsub]
    induction t generalizing s₂ with
    | zero =>
      have hs_eq : s₁ = s₂ := Fin.ext (by omega)
      subst hs_eq
      simp
    | succ t ih =>
      let sprev : Fin (maxEdgeDeg W) := ⟨s₁.val + t, by omega⟩
      have hsprev : sprev.val + 1 < deg.val := by dsimp [sprev]; omega
      have hstep1 := ih sprev hsprev (by dsimp [sprev]; omega) rfl (by dsimp [sprev]; omega)
      have hstep2 : (0 : ℝ) < ((A_s ^ 1)
          (Sum.inr ⟨(u, v, deg, sprev), hdeg2, hc_ne, hsprev⟩)
          (Sum.inr ⟨(u, v, deg, s₂), hdeg2, hc_ne, hs₂⟩) : ℝ) := by
        rw [pow_one]
        dsimp [A_s, privMatSum, sprev]
        rw [if_pos ⟨rfl, rfl, rfl, by omega⟩]
        norm_num
      exact mat_pow_mul_pos hA_nn hstep1 hstep2
  have hedge_walk : ∀ {u v : Fin M} {deg : ℕ}, 1 ≤ deg →
      (0 : ℝ) < ((W u v).coeff deg : ℝ) →
      (0 : ℝ) < ((A_s ^ deg) (Sum.inl u) (Sum.inl v) : ℝ) := by
    intro u v deg hdeg1 hcpos
    by_cases h1 : deg = 1
    · subst h1; rw [pow_one]; exact hcpos
    · have hdeg2 : 2 ≤ deg := by omega
      have hc_ne : (W u v).coeff deg ≠ 0 := by
        intro hz; rw [hz] at hcpos; simp at hcpos
      have hdeg_le_nat : deg ≤ (W u v).natDegree := Polynomial.le_natDegree_of_ne_zero hc_ne
      have hdeg_le_max : deg ≤ maxEdgeDeg W :=
        hdeg_le_nat.trans (Finset.le_sup (f := fun p : Fin M × Fin M => (W p.1 p.2).natDegree)
          (Finset.mem_univ (u, v)))
      let dfin : Fin (maxEdgeDeg W + 1) := ⟨deg, by omega⟩
      let s0 : Fin (maxEdgeDeg W) := ⟨0, by omega⟩
      let slast : Fin (maxEdgeDeg W) := ⟨deg - 2, by omega⟩
      have hs0 : s0.val + 1 < dfin.val := by dsimp [s0, dfin]; omega
      have hslast : slast.val + 1 < dfin.val := by dsimp [slast, dfin]; omega
      have hfirst : (0 : ℝ) < ((A_s ^ 1) (Sum.inl u)
          (Sum.inr ⟨(u, v, dfin, s0), hdeg2, hc_ne, hs0⟩) : ℝ) := by
        rw [pow_one]; dsimp [A_s, privMatSum, s0, dfin]
        rw [if_pos ⟨rfl, rfl⟩]; exact hcpos
      have hmid := hchain u v dfin hdeg2 hc_ne s0 slast hs0 hslast (Nat.zero_le _)
      have hexit : (0 : ℝ) < ((A_s ^ 1)
          (Sum.inr ⟨(u, v, dfin, slast), hdeg2, hc_ne, hslast⟩) (Sum.inl v) : ℝ) := by
        rw [pow_one]; dsimp [A_s, privMatSum, slast, dfin]
        rw [if_pos ⟨rfl, by omega⟩]; norm_num
      have htot := mat_pow_mul_pos hA_nn (mat_pow_mul_pos hA_nn hfirst hmid) hexit
      have hexp : 1 + (slast.val - s0.val) + 1 = deg := by dsimp [slast, s0]; omega
      rwa [hexp] at htot
  have hedge_any : ∀ {u v : Fin M}, W u v ≠ 0 →
      ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A_s ^ k) (Sum.inl u) (Sum.inl v) : ℝ) := by
    intro u v hne
    have hdeg1 : 1 ≤ (W u v).natDegree := by
      by_contra hlt
      have hd0 : (W u v).natDegree = 0 := by omega
      have hconst := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hc0 : (W u v).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0 u v]
      rw [hc0, map_zero] at hconst
      exact hne hconst
    have hlc_ne : (W u v).coeff (W u v).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    have hlc_pos : (0 : ℝ) < ((W u v).coeff (W u v).natDegree : ℝ) :=
      lt_of_le_of_ne (hnn u v _) (fun h => hlc_ne (Subtype.ext h.symm))
    exact ⟨(W u v).natDegree, hdeg1, hedge_walk hdeg1 hlc_pos⟩
  have hmain_reach0 : ∀ u v : Fin M, ∃ k : ℕ,
      (0 : ℝ) < ((A_s ^ k) (Sum.inl u) (Sum.inl v) : ℝ) := by
    intro u v
    rcases hreach u v with ⟨path, hhead, hlast, hedges⟩
    induction path generalizing u with
    | nil => simp at hhead
    | cons a rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact ⟨0, by simp⟩
      | cons b rest' =>
        have hlen : 0 + 1 < (a :: b :: rest').length := by simp
        have hab : W a b ≠ 0 := hedges 0 hlen
        rcases hedge_any hab with ⟨k1, _, hk1⟩
        have hlast' : (b :: rest').getLast? = some v := by simpa using hlast
        have hedges' : ∀ k : ℕ, (hk : k + 1 < (b :: rest').length) →
            W ((b :: rest')[k]'(by omega)) ((b :: rest')[k + 1]'hk) ≠ 0 := fun k hk =>
          hedges (k + 1) (by simpa using hk)
        rcases ih b rfl hlast' hedges' with ⟨k2, hk2⟩
        exact ⟨k1 + k2, mat_pow_mul_pos hA_nn hk1 hk2⟩
  have hto_main : ∀ a : PrivVert W, ∃ (u : Fin M) (k : ℕ),
      (0 : ℝ) < ((A_s ^ k) a (Sum.inl u) : ℝ) := by
    intro a
    cases a with
    | inl u => exact ⟨u, 0, by simp⟩
    | inr x =>
      rcases x with ⟨⟨u, v, deg, s⟩, hdeg2, hc_ne, hs⟩
      dsimp only at hdeg2 hc_ne hs
      let slast : Fin (maxEdgeDeg W) := ⟨deg.val - 2, by have := deg.isLt; omega⟩
      have hslast : slast.val + 1 < deg.val := by dsimp [slast]; omega
      have hmid := hchain u v deg hdeg2 hc_ne s slast hs hslast (by dsimp [slast]; omega)
      have hexit : (0 : ℝ) < ((A_s ^ 1)
          (Sum.inr ⟨(u, v, deg, slast), hdeg2, hc_ne, hslast⟩) (Sum.inl v) : ℝ) := by
        rw [pow_one]; dsimp [A_s, privMatSum, slast]
        rw [if_pos ⟨rfl, by omega⟩]; norm_num
      exact ⟨v, (slast.val - s.val) + 1, mat_pow_mul_pos hA_nn hmid hexit⟩
  have hfrom_main : ∀ b : PrivVert W, ∃ (u : Fin M) (k : ℕ),
      (0 : ℝ) < ((A_s ^ k) (Sum.inl u) b : ℝ) := by
    intro b
    cases b with
    | inl v => exact ⟨v, 0, by simp⟩
    | inr y =>
      rcases y with ⟨⟨u, v, deg, s⟩, hdeg2, hc_ne, hs⟩
      dsimp only at hdeg2 hc_ne hs
      have hcpos : (0 : ℝ) < ((W u v).coeff deg.val : ℝ) :=
        lt_of_le_of_ne (hnn u v deg.val) (fun h => hc_ne (Subtype.ext h.symm))
      let s0 : Fin (maxEdgeDeg W) := ⟨0, by have := deg.isLt; omega⟩
      have hs0 : s0.val + 1 < deg.val := by dsimp [s0]; omega
      have hfirst : (0 : ℝ) < ((A_s ^ 1) (Sum.inl u)
          (Sum.inr ⟨(u, v, deg, s0), hdeg2, hc_ne, hs0⟩) : ℝ) := by
        rw [pow_one]; dsimp [A_s, privMatSum, s0]
        rw [if_pos ⟨rfl, rfl⟩]; exact hcpos
      have hmid := hchain u v deg hdeg2 hc_ne s0 s hs0 hs (Nat.zero_le _)
      exact ⟨u, 1 + (s.val - s0.val), mat_pow_mul_pos hA_nn hfirst hmid⟩
  have hcyc1 : (0 : ℝ) < ((A_s ^ d) (Sum.inl u₀) (Sum.inl u₀) : ℝ) := hedge_walk hd hc1
  have hcyc2 : (0 : ℝ) < ((A_s ^ (d + 1)) (Sum.inl u₀) (Sum.inl u₀) : ℝ) := hedge_walk (by omega) hc2
  have hconn_s : ∀ a b : PrivVert W, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A_s ^ k) a b : ℝ) := by
    intro a b
    rcases hto_main a with ⟨ua, ka, hka⟩
    rcases hmain_reach0 ua u₀ with ⟨k1, hk1⟩
    rcases hfrom_main b with ⟨ub, kb, hkb⟩
    rcases hmain_reach0 u₀ ub with ⟨k2, hk2⟩
    refine ⟨ka + k1 + d + k2 + kb, by omega, ?_⟩
    exact mat_pow_mul_pos hA_nn
      (mat_pow_mul_pos hA_nn
        (mat_pow_mul_pos hA_nn (mat_pow_mul_pos hA_nn hka hk1) hcyc1) hk2) hkb
  let e := privEquiv W
  have hN_pos : 0 < privOrder W := by
    dsimp [privOrder]
    have : Nonempty (PrivVert W) := ⟨Sum.inl ⟨0, hM⟩⟩
    exact Fintype.card_pos
  have hmul_reindex : ∀ X Y : Matrix (PrivVert W) (PrivVert W) S,
      (X * Y).reindex e e = X.reindex e e * Y.reindex e e := by
    intro X Y; funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp e.symm fun k => X (e.symm i) k * Y k (e.symm j)).symm
  have hpow_reindex : ∀ k : ℕ, (privMat W) ^ k = (A_s ^ k).reindex e e := by
    intro k
    induction k with
    | zero => funext i j; simp [Matrix.one_apply, Matrix.reindex_apply]
    | succ k ih => rw [pow_succ, pow_succ, ih, privMat, ← hmul_reindex]
  have hnn_fin : ∀ i j : Fin (privOrder W), (0 : ℝ) ≤ (privMat W i j : ℝ) := fun i j => by
    simp only [privMat, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hA_nn (e.symm i) (e.symm j)
  have hconn_fin : ∀ i j : Fin (privOrder W), ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < (((privMat W) ^ k) i j : ℝ) := by
    intro i j
    rcases hconn_s (e.symm i) (e.symm j) with ⟨k, hk1, hkpos⟩
    refine ⟨k, hk1, ?_⟩
    rw [hpow_reindex k]; simpa [Matrix.reindex_apply] using hkpos
  let v₀ : Fin (privOrder W) := e (Sum.inl u₀)
  have hcyc1_fin : (0 : ℝ) < (((privMat W) ^ d) v₀ v₀ : ℝ) := by
    rw [hpow_reindex d]; simpa [v₀, Matrix.reindex_apply] using hcyc1
  have hcyc2_fin : (0 : ℝ) < (((privMat W) ^ (d + 1)) v₀ v₀ : ℝ) := by
    rw [hpow_reindex (d + 1)]; simpa [v₀, Matrix.reindex_apply] using hcyc2
  exact isPrimitive_of_stronglyConnected_consec_cycles hN_pos hnn_fin hconn_fin hd hcyc1_fin hcyc2_fin

/-- Primitivity of the literal private-path subdivided graph matrix for Sections 5–6. -/
theorem isPrimitive_stagePrivGraph {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    IsPrimitive (privMat (stageDelayGraph ga)) := by
  let W := stageDelayGraph ga
  have hM : 0 < l + rd.m := by have := rd.hm; omega
  let stLast : Fin (l + rd.m) := ⟨l + (rd.m - 1), by have := rd.hm; omega⟩
  have hloop_eq : W stLast stLast = rd.h ⟨rd.m - 1, by have := rd.hm; omega⟩ := by
    dsimp [W, stageDelayGraph, stLast]
    rw [dif_neg (by omega), dif_neg (by omega), if_pos rfl]
    congr 1; ext; dsimp; omega
  have hc1 : (0 : ℝ) < ((W stLast stLast).coeff (rd.N + 1) : ℝ) := by
    rw [hloop_eq]; exact (rd.h_last_support (rd.N + 1)).mpr ⟨le_rfl, by omega⟩
  have hc2 : (0 : ℝ) < ((W stLast stLast).coeff (rd.N + 2) : ℝ) := by
    have hN1 : 1 ≤ rd.N := le_trans hN₀ rd.hN
    rw [hloop_eq]; exact (rd.h_last_support (rd.N + 2)).mpr ⟨by omega, by omega⟩
  exact isPrimitive_privMat hM (stageDelayGraph_nn ga) (stageDelayGraph_eval_zero ga)
    (stageDelayGraph_stronglyConnected ga) (u₀ := stLast) (d := rd.N + 1) (by omega) hc1 hc2

end GeneralizedSpectralConjecture
