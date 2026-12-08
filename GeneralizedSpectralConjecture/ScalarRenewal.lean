import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GeneralizedSpectralConjecture.WeightedSeries

/-!
# Section 2: Scalar Renewal Series with a Dominant Simple Pole

This file formalizes Section 2 of the manuscript:
* **Lemma 2.2 (`lemma_2_2_scalar_peeling`)**: Finite polynomial tail peeling
  `U = P_0 + ∑_{i=1}^m P_i / D_i`.
* **Proposition 2.1 (`proposition_2_1_scalar_renewal_dense` and
  `proposition_2_1_scalar_renewal_int`)**: Construction of `h_1, ..., h_m ∈ t S[t]`
  with nonnegative coefficients, `D = ∏ (1 - h_i)`, `R_* = 1 - p / D`,
  strict positivity of `R_*` above degree `N`, unique simple smallest-modulus zero
  `δ ∈ (1/ρ, 1/(ρ β))`, bounded coefficients of `D⁻¹` relative to `μ^n = δ^{-n}`,
  and positive normalized limits `[t^n](D_j R_*) / μ^n → c_j > 0` for `0 ≤ j < m`.
-/

open scoped BigOperators Polynomial
open Filter Topology

namespace GeneralizedSpectralConjecture

/-! ### Helper: Polynomial Prefix Products, Truncation, and Scaling -/

private lemma coe_finset_prod_ps {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) :
    ((∏ i ∈ s, f i : R[X]) : PowerSeries R) = ∏ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.coe_mul, ih, Finset.prod_insert ha]

private lemma coeff_comp_C_mul_X {R : Type*} [CommRing R] (P : R[X]) (c : R) (k : ℕ) :
    (P.comp (Polynomial.C c * Polynomial.X)).coeff k = P.coeff k * c ^ k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial d a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow]
    conv_lhs =>
      rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Polynomial.coeff_monomial]
    by_cases h : k = d
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Truncation of a power series `U : PowerSeries R` through degree `K` as a polynomial. -/
noncomputable def psTrunc {R : Type*} [CommRing R] (K : ℕ) (U : PowerSeries R) : R[X] :=
  ∑ n ∈ Finset.range (K + 1), Polynomial.C (PowerSeries.coeff n U) * Polynomial.X ^ n

lemma coeff_psTrunc {R : Type*} [CommRing R] (K : ℕ) (U : PowerSeries R) (n : ℕ) :
    (psTrunc K U).coeff n = if n ≤ K then PowerSeries.coeff n U else 0 := by
  unfold psTrunc
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ≤ K
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hkn
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hkn), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hn, Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma coeff_sub_psTrunc_eq_zero {R : Type*} [CommRing R] (K : ℕ) (U : PowerSeries R)
    {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (U - (psTrunc K U : PowerSeries R)) = 0 := by
  rw [map_sub, Polynomial.coeff_coe, coeff_psTrunc, if_pos hn, sub_self]

lemma coeff_sub_psTrunc_of_gt {R : Type*} [CommRing R] (K : ℕ) (U : PowerSeries R)
    {n : ℕ} (hn : K < n) :
    PowerSeries.coeff n (U - (psTrunc K U : PowerSeries R)) = PowerSeries.coeff n U := by
  rw [map_sub, Polynomial.coeff_coe, coeff_psTrunc, if_neg (by omega), sub_zero]

lemma coeff_mul_eq_zero_of_vanish_right {R : Type*} [CommRing R] {f g : PowerSeries R}
    {K : ℕ} (hg : ∀ n ≤ K, PowerSeries.coeff n g = 0) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hg p.2 (by omega), mul_zero]

/-- Prefix product `D_j = ∏_{i < j} (1 - h_i)` for `h : Fin m → R[X]`. -/
noncomputable def prefixProd {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) (j : ℕ) : R[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), (1 - h i)

lemma prefixProd_zero {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) :
    prefixProd h 0 = 1 := by
  simp [prefixProd]

lemma prefixProd_full {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) :
    prefixProd h m = ∏ i : Fin m, (1 - h i) := by
  unfold prefixProd
  have hfilt : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
    ext i; simp
  rw [hfilt]

lemma prefixProd_succ {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X])
    {j : ℕ} (hj : j < m) :
    prefixProd h (j + 1) = prefixProd h j * (1 - h ⟨j, hj⟩) := by
  unfold prefixProd
  have hdisj : (⟨j, hj⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m => i.val < j) := by
    simp
  have hins : Finset.univ.filter (fun i : Fin m => i.val < j + 1) =
      insert (⟨j, hj⟩ : Fin m) (Finset.univ.filter (fun i : Fin m => i.val < j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.prod_insert hdisj, mul_comm]

lemma prefixProd_eval_zero {R : Type*} [CommRing R] {m : ℕ} {h : Fin m → R[X]}
    (hh0 : ∀ i, (h i).eval 0 = 0) (j : ℕ) :
    (prefixProd h j).eval 0 = 1 := by
  unfold prefixProd
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [hh0 i]

lemma prefixProd_cons_succ {R : Type*} [CommRing R] {m : ℕ} (h : Fin (m + 1) → R[X]) (j : ℕ) :
    prefixProd h (j + 1) = (1 - h 0) * prefixProd (fun i : Fin m => h i.succ) j := by
  induction j with
  | zero =>
    rw [prefixProd_succ h (Nat.succ_pos m), prefixProd_zero, one_mul, prefixProd_zero, mul_one]
    rfl
  | succ j ih =>
    by_cases hj : j + 1 < m + 1
    · have hj' : j < m := by omega
      rw [prefixProd_succ h hj, ih, prefixProd_succ (fun i : Fin m => h i.succ) hj', mul_assoc]
      rfl
    · have hL : prefixProd h (j + 2) = prefixProd h (j + 1) := by
        unfold prefixProd; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.isLt; omega
      have hR : prefixProd (fun i : Fin m => h i.succ) (j + 1) =
          prefixProd (fun i : Fin m => h i.succ) j := by
        unfold prefixProd; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.isLt; omega
      rw [hL, hR, ih]

/-! ### Lemma 2.2: Finite Polynomial Tail Peeling (`lem:scalar-peeling`) -/

private lemma poly_nonneg_mul {S : Subring ℝ} {p q : S[X]}
    (hp : ∀ n, (0 : ℝ) ≤ (p.coeff n : ℝ)) (hq : ∀ n, (0 : ℝ) ≤ (q.coeff n : ℝ)) (n : ℕ) :
    (0 : ℝ) ≤ ((p * q).coeff n : ℝ) := by
  rw [Polynomial.coeff_mul]
  push_cast
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k.1) (hq k.2)

private lemma scalar_peeling_aux {S : Subring ℝ} :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (h : Fin m → S[X])
      (_hh0 : ∀ i, (h i).eval 0 = 0)
      (_hh_nn : ∀ i n, (0 : ℝ) ≤ ((h i).coeff n : ℝ))
      (K₀ d₀ : ℕ) (U : PowerSeries S)
      (_hU_van : ∀ n ≤ d₀, PowerSeries.coeff n U = 0)
      (_hU_nn : ∀ n, (0 : ℝ) ≤ ((PowerSeries.coeff n U : S) : ℝ))
      (_hpoly : ∃ Q : S[X], (Q : PowerSeries S) = (prefixProd h m : PowerSeries S) * U)
      (_hpos : ∀ j : ℕ, j < m → ∃ K : ℕ, ∀ n ≥ K,
        (0 : ℝ) < ((PowerSeries.coeff n ((prefixProd h j : PowerSeries S) * U) : S) : ℝ)),
      ∃ P : Fin (m + 1) → S[X],
        (∀ i n, (0 : ℝ) ≤ ((P i).coeff n : ℝ)) ∧
        (∀ n ≤ d₀, (P 0).coeff n = 0) ∧
        (∀ i : Fin m, ∀ n ≤ K₀ + i.val, (P i.succ).coeff n = 0) ∧
        P (Fin.last m) ≠ 0 ∧
        U = (P 0 : PowerSeries S) +
          ∑ i : Fin m, (P i.succ : PowerSeries S) * polyInvOne (prefixProd h (i.val + 1)) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ h hh0 hh_nn K₀ d₀ U hU_van hU_nn hpoly hpos
    cases m with
    | zero =>
      rcases hpoly with ⟨Q, hQ⟩
      rcases hpos 0 (Nat.succ_pos 0) with ⟨K_pos, hK_pos⟩
      have hK_pos' : ∀ n ≥ K_pos, (0 : ℝ) < ((PowerSeries.coeff n U : S) : ℝ) := by
        intro n hn
        have h1 := hK_pos n hn
        rw [prefixProd_zero, Polynomial.coe_one, one_mul] at h1
        exact h1
      let K₁ : ℕ := max (max K₀ K_pos) (Q.natDegree + 1)
      let P₀ : S[X] := psTrunc K₁ U
      have hD1 : prefixProd h 1 = 1 - h 0 := by
        rw [prefixProd_succ h (Nat.succ_pos 0), prefixProd_zero, one_mul]; rfl
      let P₁ : S[X] := Q - (1 - h 0) * P₀
      have hP1_ps : (P₁ : PowerSeries S) =
          ((1 - h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S)) := by
        rw [show P₁ = Q - (1 - h 0) * P₀ from rfl, Polynomial.coe_sub, Polynomial.coe_mul,
          hQ, hD1, mul_sub]
      have hP₀_nn : ∀ n, (0 : ℝ) ≤ (P₀.coeff n : ℝ) := by
        intro n; rw [coeff_psTrunc]; split_ifs
        · exact hU_nn n
        · simp
      have hP₀_van : ∀ n ≤ d₀, P₀.coeff n = 0 := by
        intro n hn; rw [coeff_psTrunc]; split_ifs
        · exact hU_van n hn
        · rfl
      have hP₁_van : ∀ n ≤ K₁, P₁.coeff n = 0 := by
        intro n hn
        rw [← Polynomial.coeff_coe, hP1_ps]
        exact coeff_mul_eq_zero_of_vanish_right (fun k hk => coeff_sub_psTrunc_eq_zero K₁ U hk) hn
      have hP₁_nn : ∀ n, (0 : ℝ) ≤ (P₁.coeff n : ℝ) := by
        intro n
        by_cases hn : n ≤ K₁
        · rw [hP₁_van n hn]; simp
        · have hQ0 : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hP₀0 : P₀.coeff n = 0 := by rw [coeff_psTrunc, if_neg hn]
          have hcoef : P₁.coeff n = (h 0 * P₀).coeff n := by
            show (Q - (1 - h 0) * P₀).coeff n = (h 0 * P₀).coeff n
            rw [sub_mul, one_mul, sub_sub_eq_add_sub, Polynomial.coeff_sub,
              Polynomial.coeff_add, hQ0, hP₀0, zero_add, sub_zero]
          rw [hcoef]
          exact poly_nonneg_mul (hh_nn 0) hP₀_nn n
      have hP₁_ne : P₁ ≠ 0 := by
        have hpos_next : (0 : ℝ) < (P₁.coeff (K₁ + 1) : ℝ) := by
          have h1 : P₁.coeff (K₁ + 1) = PowerSeries.coeff (K₁ + 1) U := by
            rw [← Polynomial.coeff_coe, hP1_ps, Polynomial.coe_sub, Polynomial.coe_one,
              sub_mul, one_mul, map_sub, coeff_sub_psTrunc_of_gt K₁ U (by omega)]
            have hzero : PowerSeries.coeff (K₁ + 1)
                (((h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S))) = 0 := by
              rw [PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              rw [Finset.mem_antidiagonal] at hp
              by_cases hp1 : p.1 = 0
              · rw [hp1, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, hh0 0, zero_mul]
              · rw [coeff_sub_psTrunc_eq_zero K₁ U (by omega), mul_zero]
            rw [hzero, sub_zero]
          rw [h1]
          exact hK_pos' (K₁ + 1) (by omega)
        intro hzero
        rw [hzero, Polynomial.coeff_zero] at hpos_next
        exact lt_irrefl 0 hpos_next
      refine ⟨Fin.cons P₀ (Fin.cons P₁ Fin.elim0), ?_, ?_, ?_, ?_, ?_⟩
      · intro i n
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j => Fin.elim0 j) i') i
        · exact hP₀_nn n
        · exact hP₁_nn n
      · intro n hn; exact hP₀_van n hn
      · intro i n hn
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        exact hP₁_van n (by dsimp [K₁] at *; omega)
      · exact hP₁_ne
      · simp only [Fin.cons_zero, Fin.cons_succ]
        rw [Fin.sum_univ_one]
        simp only [Fin.cons_zero, Fin.val_zero, zero_add, hD1]
        have h10 : (1 - h 0).eval 0 = 1 := by simp [hh0 0]
        calc U = (P₀ : PowerSeries S) + (U - (P₀ : PowerSeries S)) := by ring
          _ = (P₀ : PowerSeries S) +
                (((1 - h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S))) *
                  polyInvOne (1 - h 0) := by
                congr 1
                calc U - (P₀ : PowerSeries S)
                    = (U - (P₀ : PowerSeries S)) * 1 := (mul_one _).symm
                  _ = (U - (P₀ : PowerSeries S)) * (((1 - h 0 : S[X]) : PowerSeries S) *
                        polyInvOne (1 - h 0)) := by rw [poly_mul_polyInvOne h10]
                  _ = (((1 - h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S))) *
                        polyInvOne (1 - h 0) := by ring
          _ = (P₀ : PowerSeries S) + (P₁ : PowerSeries S) * polyInvOne (1 - h 0) := by
                rw [hP1_ps]
    | succ m' =>
      let h' : Fin (m' + 1) → S[X] := fun i => h i.succ
      have hD1 : prefixProd h 1 = 1 - h 0 := by
        rw [prefixProd_succ h (Nat.succ_pos _), prefixProd_zero, one_mul]; rfl
      rcases hpos 1 (by omega) with ⟨K_pos1, hK_pos1⟩
      rw [hD1] at hK_pos1
      let K₁ : ℕ := max (K₀ + 1) K_pos1
      let P₀ : S[X] := psTrunc K₁ U
      let U' : PowerSeries S := ((1 - h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S))
      have hP₀_nn : ∀ n, (0 : ℝ) ≤ (P₀.coeff n : ℝ) := by
        intro n; rw [coeff_psTrunc]; split_ifs
        · exact hU_nn n
        · simp
      have hP₀_van : ∀ n ≤ d₀, P₀.coeff n = 0 := by
        intro n hn; rw [coeff_psTrunc]; split_ifs
        · exact hU_van n hn
        · rfl
      have hU'_van : ∀ n ≤ K₁, PowerSeries.coeff n U' = 0 :=
        fun n hn => coeff_mul_eq_zero_of_vanish_right (fun k hk => coeff_sub_psTrunc_eq_zero K₁ U hk) hn
      have hU'_gt_pos : ∀ n > K₁, (0 : ℝ) < ((PowerSeries.coeff n U' : S) : ℝ) := by
        intro n hn
        have hdecomp : U' = ((1 - h 0 : S[X]) : PowerSeries S) * U -
            (P₀ : PowerSeries S) + ((h 0 * P₀ : S[X]) : PowerSeries S) := by
          dsimp [U']
          rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one]
          ring
        have hP₀0 : PowerSeries.coeff n (P₀ : PowerSeries S) = 0 := by
          rw [Polynomial.coeff_coe, coeff_psTrunc, if_neg (by omega)]
        rw [hdecomp, map_add, map_sub, hP₀0, sub_zero, Polynomial.coeff_coe]
        push_cast
        have h1 : (0 : ℝ) < ((PowerSeries.coeff n (((1 - h 0 : S[X]) : PowerSeries S) * U) : S) : ℝ) :=
          hK_pos1 n (by omega)
        rw [Polynomial.coe_sub, Polynomial.coe_one] at h1
        have h2 : (0 : ℝ) ≤ ((h 0 * P₀).coeff n : ℝ) := poly_nonneg_mul (hh_nn 0) hP₀_nn n
        linarith
      have hU'_nn : ∀ n, (0 : ℝ) ≤ ((PowerSeries.coeff n U' : S) : ℝ) := by
        intro n
        by_cases hn : n ≤ K₁
        · rw [hU'_van n hn]; simp
        · exact (hU'_gt_pos n (by omega)).le
      have hU'_poly : ∃ Q' : S[X], (Q' : PowerSeries S) = (prefixProd h' (m' + 1) : PowerSeries S) * U' := by
        rcases hpoly with ⟨Q, hQ⟩
        refine ⟨Q - prefixProd h (m' + 2) * P₀, ?_⟩
        rw [Polynomial.coe_sub, Polynomial.coe_mul, hQ]
        have hfac := prefixProd_cons_succ h (m' + 1)
        dsimp [U', h']
        rw [hfac, Polynomial.coe_mul]
        ring
      have hU'_pos : ∀ j : ℕ, j < m' + 1 → ∃ K : ℕ, ∀ n ≥ K,
          (0 : ℝ) < ((PowerSeries.coeff n ((prefixProd h' j : PowerSeries S) * U') : S) : ℝ) := by
        intro j hj
        rcases hpos (j + 1) (by omega) with ⟨Kj, hKj⟩
        let Rj : S[X] := prefixProd h (j + 1) * P₀
        refine ⟨max Kj (Rj.natDegree + 1), fun n hn => ?_⟩
        have hfac := prefixProd_cons_succ h j
        have hident : (prefixProd h' j : PowerSeries S) * U' =
            (prefixProd h (j + 1) : PowerSeries S) * U - (Rj : PowerSeries S) := by
          dsimp [U', Rj, h']
          rw [hfac]
          push_cast
          ring
        rw [hident, map_sub, Polynomial.coeff_coe,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Rj.natDegree < n), sub_zero]
        exact hKj n (by omega)
      rcases ih (Nat.succ_pos m') h' (fun i => hh0 i.succ) (fun i => hh_nn i.succ)
        (K₀ + 1) K₁ U' hU'_van hU'_nn hU'_poly hU'_pos with
        ⟨P', hP'_nn, hP'0_van, hP's_van, hP'_last_ne, hU'_eq⟩
      refine ⟨Fin.cons P₀ P', ?_, ?_, ?_, ?_, ?_⟩
      · intro i n
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact hP₀_nn n
        · exact hP'_nn i' n
      · intro n hn; exact hP₀_van n hn
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · intro n hn
          simp only [Fin.cons_succ, Fin.val_zero, add_zero] at hn ⊢
          exact hP'0_van n (by dsimp [K₁] at *; omega)
        · intro n hn
          simp only [Fin.cons_succ, Fin.val_succ] at hn ⊢
          exact hP's_van i' n (by omega)
      · rw [show Fin.last (m' + 1 + 1) = (Fin.last (m' + 1)).succ from rfl, Fin.cons_succ]
        exact hP'_last_ne
      · have h10 : (1 - h 0).eval 0 = 1 := by simp [hh0 0]
        have hU_recover : U = (P₀ : PowerSeries S) + U' * polyInvOne (1 - h 0) := by
          dsimp [U']
          calc U = (P₀ : PowerSeries S) + (U - (P₀ : PowerSeries S)) * 1 := by ring
            _ = (P₀ : PowerSeries S) + (U - (P₀ : PowerSeries S)) *
                  (((1 - h 0 : S[X]) : PowerSeries S) * polyInvOne (1 - h 0)) := by
                  rw [poly_mul_polyInvOne h10]
            _ = (P₀ : PowerSeries S) +
                  (((1 - h 0 : S[X]) : PowerSeries S) * (U - (P₀ : PowerSeries S))) *
                    polyInvOne (1 - h 0) := by ring
        rw [hU_recover, hU'_eq, add_mul, Finset.sum_mul, Fin.cons_zero]
        conv_rhs => rw [Fin.sum_univ_succ]
        simp only [Fin.cons_succ, Fin.val_zero, zero_add, hD1, Fin.val_succ, add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfac := prefixProd_cons_succ h (i.val + 1)
        have hD'0 : (prefixProd h' (i.val + 1)).eval 0 = 1 :=
          prefixProd_eval_zero (fun k => hh0 k.succ) (i.val + 1)
        rw [← add_assoc, hfac, polyInvOne_mul h10 hD'0]
        ring

/-- **Lemma 2.2 (`lem:scalar-peeling`, Finite polynomial tails)**. -/
theorem lemma_2_2_scalar_peeling {S : Subring ℝ} {m : ℕ} (hm : 1 ≤ m)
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
        ∑ i : Fin m, (P i.succ : PowerSeries S) * polyInvOne (prefixProd h (i.val + 1)) := by
  rcases scalar_peeling_aux m hm h hh0 hh_nn 1 d₀ U hU_van hU_nn hpoly hpos with
    ⟨P, hnn, h0, hs, hlast, heq⟩
  exact ⟨P, hnn, h0, fun i n hn => hs i n (by omega), hlast, heq⟩

/-! ### Section 2 Spectral Setup and Exponential Representation of `f(x) = p(x / ρ)` -/

section SpectralSetup

variable {S : Subring ℝ} {l : ℕ}

/-- The scaled normalized trace `s_n = tr(B^n) / ρ^n`. -/
noncomputable def normTrace (B : Matrix (Fin l) (Fin l) S) (ρ : ℝ) (n : ℕ) : ℝ :=
  ((tracePow B n : S) : ℝ) / ρ ^ n

/-- The scaled reversed characteristic polynomial `f(x) = p(x / ρ)` over `ℝ`. -/
noncomputable def scaledRevCharPoly (B : Matrix (Fin l) (Fin l) S) (ρ : ℝ) : ℝ[X] :=
  ((revCharPoly B).map (algebraMap S ℝ)).comp (Polynomial.C ρ⁻¹ * Polynomial.X)

lemma scaledRevCharPoly_eval (B : Matrix (Fin l) (Fin l) S) (ρ x : ℝ) :
    (scaledRevCharPoly B ρ).eval x = ((revCharPoly B).map (algebraMap S ℝ)).eval (x / ρ) := by
  unfold scaledRevCharPoly
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    div_eq_inv_mul]

lemma scaledRevCharPoly_eval_zero (B : Matrix (Fin l) (Fin l) S) (ρ : ℝ) :
    (scaledRevCharPoly B ρ).eval 0 = 1 := by
  rw [scaledRevCharPoly_eval, zero_div]
  have h1 : (revCharPoly B).eval 0 = 1 := by
    unfold revCharPoly
    change (Polynomial.evalRingHom (0 : S)) _ = 1
    rw [RingHom.map_det]
    have hmat : ((Polynomial.evalRingHom (0 : S)).mapMatrix
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)) =
        (1 : Matrix (Fin l) (Fin l) S) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hmat, Matrix.det_one]
  change ((revCharPoly B).map (algebraMap S ℝ)).eval (algebraMap S ℝ 0) = 1
  rw [Polynomial.eval_map_apply, h1, map_one]

/-- Exact complex factorization, trace bounds, formal log-exp identity, and negativity on `(1, 1/a)`
for `scaledRevCharPoly B ρ`. -/
lemma spectral_setup (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β) :
    ∃ (k : ℕ) (a : ℝ), 1 ≤ k ∧ 0 ≤ a ∧ a < β ∧
      (∀ n : ℕ, 1 ≤ n → |normTrace B ρ n - 1| ≤ ((k - 1 : ℕ) : ℝ) * a ^ n) ∧
      (∀ n : ℕ, 1 ≤ n → |normTrace B ρ n| ≤ (k : ℝ)) ∧
      ((scaledRevCharPoly B ρ : PowerSeries ℝ) =
        psExp (PowerSeries.mk fun n => if n = 0 then 0 else - normTrace B ρ n / (n : ℝ))) ∧
      (∀ y : ℝ, 1 < y → a * y < 1 → (scaledRevCharPoly B ρ).eval y < 0) := by
  rcases hdom with ⟨hρ_pos, hcount, _⟩
  set BC : Matrix (Fin l) (Fin l) ℂ := toComplexMatrix B
  set Λ : Multiset ℂ := BC.charpoly.roots.filter (· ≠ 0)
  have hρ_ne0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  have hρ_mem_roots : (ρ : ℂ) ∈ BC.charpoly.roots :=
    Multiset.count_pos.mp (by rw [hcount]; exact Nat.one_pos)
  have hρ_mem_Λ : (ρ : ℂ) ∈ Λ := Multiset.mem_filter.mpr ⟨hρ_mem_roots, hρ_ne0⟩
  set Λ' : Multiset ℂ := Λ.erase (ρ : ℂ)
  have hΛ_eq : Λ = (ρ : ℂ) ::ₘ Λ' := (Multiset.cons_erase hρ_mem_Λ).symm
  have hΛ'_lt : ∀ μ ∈ Λ', ‖μ‖ / ρ < β := by
    intro μ hμ
    have hμ_Λ : μ ∈ Λ := Multiset.mem_of_mem_erase hμ
    have hμ_roots : μ ∈ BC.charpoly.roots := (Multiset.mem_filter.mp hμ_Λ).1
    have hμ_ne : μ ≠ (ρ : ℂ) := by
      intro heq; subst heq
      have hc : Λ.count (ρ : ℂ) = 1 := by
        dsimp [Λ]; rw [Multiset.count_filter, if_pos hρ_ne0]; exact hcount
      have hc' : Λ'.count (ρ : ℂ) = 0 := by
        dsimp [Λ']; rw [Multiset.count_erase_self, hc]
      exact (Multiset.count_pos.mpr hμ).ne' hc'
    exact hβ_gt μ hμ_roots hμ_ne
  have ha_ex : ∃ a : ℝ, 0 ≤ a ∧ a < β ∧ ∀ μ ∈ Λ', ‖μ‖ / ρ ≤ a := by
    by_cases h0 : Λ'.toFinset = ∅
    · refine ⟨0, le_rfl, hβ_pos, fun μ hμ => ?_⟩
      have hmem : μ ∈ Λ'.toFinset := Multiset.mem_toFinset.mpr hμ
      rw [h0] at hmem; exact absurd hmem (Finset.notMem_empty μ)
    · have hne : Λ'.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr h0
      set a := Λ'.toFinset.sup' hne (fun μ => ‖μ‖ / ρ)
      refine ⟨a, ?_, ?_, ?_⟩
      · rcases hne with ⟨μ, hμ⟩
        exact le_trans (div_nonneg (norm_nonneg μ) hρ_pos.le) (Finset.le_sup' (fun μ => ‖μ‖ / ρ) hμ)
      · rw [Finset.sup'_lt_iff]
        intro μ hμ
        exact hΛ'_lt μ (Multiset.mem_toFinset.mp hμ)
      · intro μ hμ
        exact Finset.le_sup' (fun μ => ‖μ‖ / ρ) (Multiset.mem_toFinset.mpr hμ)
  rcases ha_ex with ⟨a, ha0, haβ, ha_le⟩
  have ha1 : a < 1 := haβ.trans hβ_lt1
  have hk_ge : 1 ≤ Λ.card := by rw [hΛ_eq, Multiset.card_cons]; omega
  have hΛ'_card : Λ'.card = Λ.card - 1 := by rw [hΛ_eq, Multiset.card_cons]; omega
  have hfC_poly : (scaledRevCharPoly B ρ).map (algebraMap ℝ ℂ) =
      (Λ.map (fun μ : ℂ => (1 : ℂ[X]) - Polynomial.C (μ / (ρ : ℂ)) * Polynomial.X)).prod := by
    unfold scaledRevCharPoly
    rw [Polynomial.map_comp, Polynomial.map_map]
    have hcomp_ring : (algebraMap ℝ ℂ).comp (algebraMap S ℝ) = Complex.ofRealHom.comp S.subtype := rfl
    rw [hcomp_ring, revCharPoly_map, show B.map (Complex.ofRealHom.comp S.subtype) = BC from rfl,
      revCharPoly_eq_prod_nonzero_roots BC]
    have hmap_lin : (Polynomial.C ρ⁻¹ * Polynomial.X : ℝ[X]).map (algebraMap ℝ ℂ) =
        Polynomial.C ((ρ : ℂ)⁻¹) * Polynomial.X := by simp
    rw [hmap_lin]
    have hcomp_prod : ∀ s : Multiset ℂ,
        (s.map (fun μ : ℂ => (1 : ℂ[X]) - Polynomial.C μ * Polynomial.X)).prod.comp
            (Polynomial.C ((ρ : ℂ)⁻¹) * Polynomial.X) =
        (s.map (fun μ : ℂ => (1 : ℂ[X]) - Polynomial.C (μ / (ρ : ℂ)) * Polynomial.X)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons μ s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih,
          Multiset.map_cons, Multiset.prod_cons]
        congr 1
        simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
          div_eq_mul_inv, mul_assoc]
    exact hcomp_prod Λ
  have htr_C : ∀ n : ℕ, 1 ≤ n →
      ((normTrace B ρ n : ℝ) : ℂ) = (Λ.map (fun μ : ℂ => (μ / (ρ : ℂ)) ^ n)).sum := by
    intro n hn
    have htr := trace_pow_eq_sum_roots_charpoly BC n
    have hmap : ((tracePow B n : S) : ℂ) = (BC ^ n).trace := by
      unfold tracePow BC toComplexMatrix
      simp only [Matrix.trace, Matrix.diag]
      have hpow : (B ^ n).map (Complex.ofRealHom.comp S.subtype) =
          (B.map (Complex.ofRealHom.comp S.subtype)) ^ n := by
        clear hn htr
        induction n with
        | zero => ext i j; by_cases hij : i = j <;> simp [hij]
        | succ n ih =>
          rw [pow_succ, pow_succ, ← ih]
          ext i j; simp [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]
      rw [← hpow]
      simp
    have hroots_nz : (BC.charpoly.roots.map (fun μ : ℂ => μ ^ n)).sum =
        (Λ.map (fun μ : ℂ => μ ^ n)).sum := by
      have hsplit : BC.charpoly.roots = Λ + BC.charpoly.roots.filter (· = 0) := by
        simpa [Λ, not_not] using (Multiset.filter_add_not (fun μ : ℂ => μ ≠ 0) BC.charpoly.roots).symm
      conv_lhs => rw [hsplit]
      rw [Multiset.map_add, Multiset.sum_add]
      have hz : ((BC.charpoly.roots.filter (· = 0)).map (fun μ : ℂ => μ ^ n)).sum = 0 := by
        refine Multiset.sum_eq_zero fun x hx => ?_
        rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
        rw [(Multiset.mem_filter.mp hμ).2, zero_pow (by omega)]
      rw [hz, add_zero]
    unfold normTrace
    push_cast
    rw [hmap, htr, hroots_nz, div_eq_mul_inv, ← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    simp [div_eq_mul_inv, mul_pow, inv_pow]
  have htr_split : ∀ n : ℕ, 1 ≤ n →
      ((normTrace B ρ n - 1 : ℝ) : ℂ) = (Λ'.map (fun μ : ℂ => (μ / (ρ : ℂ)) ^ n)).sum := by
    intro n hn
    push_cast
    rw [htr_C n hn, hΛ_eq, Multiset.map_cons, Multiset.sum_cons,
      div_self hρ_ne0, one_pow, add_sub_cancel_left]
  refine ⟨Λ.card, a, hk_ge, ha0, haβ, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h1 : |normTrace B ρ n - 1| = ‖((normTrace B ρ n - 1 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, htr_split n hn]
    have hnorm_sum : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ ≤ a ^ n) → ‖s.sum‖ ≤ (s.card : ℝ) * a ^ n := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons x s ih =>
        intro hs
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        calc ‖x + s.sum‖ ≤ ‖x‖ + ‖s.sum‖ := norm_add_le _ _
          _ ≤ a ^ n + (s.card : ℝ) * a ^ n := add_le_add (hs x (Multiset.mem_cons_self _ _))
                (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
          _ = (s.card : ℝ) * a ^ n + a ^ n := add_comm _ _
    have hbd := hnorm_sum (Λ'.map (fun μ : ℂ => (μ / (ρ : ℂ)) ^ n)) (by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg μ) hρ_pos.le) (ha_le μ hμ) n)
    simpa [hΛ'_card] using hbd
  · intro n hn
    have h1 : |normTrace B ρ n| = ‖((normTrace B ρ n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, htr_C n hn]
    have hnorm_sum : ∀ s : Multiset ℂ, (∀ μ ∈ s, ‖μ‖ ≤ 1) → ‖s.sum‖ ≤ (s.card : ℝ) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons x s ih =>
        intro hs
        rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
        calc ‖x + s.sum‖ ≤ ‖x‖ + ‖s.sum‖ := norm_add_le _ _
          _ ≤ 1 + (s.card : ℝ) := add_le_add (hs x (Multiset.mem_cons_self _ _))
                (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
          _ = (s.card : ℝ) + 1 := add_comm _ _
    have hbd := hnorm_sum (Λ.map (fun μ : ℂ => (μ / (ρ : ℂ)) ^ n)) (by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
      have hle1 : ‖μ‖ / ρ ≤ 1 := by
        rw [hΛ_eq, Multiset.mem_cons] at hμ
        rcases hμ with rfl | hμ'
        · rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, div_self hρ_pos.ne']
        · exact (ha_le μ hμ').trans ha1.le
      exact pow_le_one₀ (div_nonneg (norm_nonneg μ) hρ_pos.le) hle1)
    simpa using hbd
  · obtain ⟨L, hL⟩ := Quotient.exists_rep Λ
    have hΛ_list : Λ = (L : Multiset ℂ) := hL.symm
    have hps_C : PowerSeries.map (algebraMap ℝ ℂ) (scaledRevCharPoly B ρ : PowerSeries ℝ) =
        psExp (PowerSeries.mk fun n =>
          if n = 0 then (0 : ℂ) else - ((normTrace B ρ n : ℝ) : ℂ) / (n : ℂ)) := by
      have hcoe_map : PowerSeries.map (algebraMap ℝ ℂ) (scaledRevCharPoly B ρ : PowerSeries ℝ) =
          (((scaledRevCharPoly B ρ).map (algebraMap ℝ ℂ) : ℂ[X]) : PowerSeries ℂ) := by
        ext n; simp [PowerSeries.coeff_map]
      rw [hcoe_map, hfC_poly, hΛ_list]
      have hlist_prod : ((L : Multiset ℂ).map (fun μ : ℂ =>
            (1 : ℂ[X]) - Polynomial.C (μ / (ρ : ℂ)) * Polynomial.X)).prod =
          ∏ i : Fin L.length, ((1 : ℂ[X]) - Polynomial.C (L.get i / (ρ : ℂ)) * Polynomial.X) := by
        rw [Multiset.map_coe, Multiset.prod_coe, ← List.prod_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      have hprod_fin : ((((L : Multiset ℂ).map (fun μ : ℂ =>
            (1 : ℂ[X]) - Polynomial.C (μ / (ρ : ℂ)) * Polynomial.X)).prod : ℂ[X]) : PowerSeries ℂ) =
          ∏ i : Fin L.length, (1 - PowerSeries.C (L.get i / (ρ : ℂ)) * PowerSeries.X ^ 1) := by
        rw [hlist_prod, coe_finset_prod_ps]
        refine Finset.prod_congr rfl fun i _ => by simp [pow_one]
      rw [hprod_fin, prod_one_sub_eq_psExp Finset.univ _ (fun _ => 1) (fun _ _ => le_rfl)]
      congr 1
      ext n
      rw [map_sum, PowerSeries.coeff_mk]
      cases n with
      | zero => simp [psLogOneSub]
      | succ n =>
        rw [if_neg (Nat.succ_ne_zero n), htr_C (n + 1) (Nat.succ_pos n), hΛ_list]
        have hsum_fin : ((L : Multiset ℂ).map (fun μ : ℂ => (μ / (ρ : ℂ)) ^ (n + 1))).sum =
            ∑ i : Fin L.length, (L.get i / (ρ : ℂ)) ^ (n + 1) := by
          rw [Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
          congr 1
          refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
        rw [hsum_fin, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp [psLogOneSub, neg_div]
    ext n
    apply Complex.ofReal_injective
    have h1 := congrArg (PowerSeries.coeff n) hps_C
    rw [PowerSeries.coeff_map] at h1
    change ((PowerSeries.coeff n (scaledRevCharPoly B ρ : PowerSeries ℝ) : ℝ) : ℂ) = _ at h1
    rw [h1, coeff_psExp, coeff_psExp]
    push_cast
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hpow_map : PowerSeries.map (algebraMap ℝ ℂ)
        ((PowerSeries.mk fun k : ℕ => if k = 0 then (0 : ℝ) else -normTrace B ρ k / (k : ℝ)) ^ m) =
        (PowerSeries.mk fun k : ℕ => if k = 0 then (0 : ℂ) else -((normTrace B ρ k : ℝ) : ℂ) / (k : ℂ)) ^ m := by
      rw [map_pow]
      congr 1
      ext k
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs <;> simp
    have hc := congrArg (PowerSeries.coeff n) hpow_map
    rw [PowerSeries.coeff_map] at hc
    exact hc.symm
  · intro y hy1 hay
    have hroot1 : (scaledRevCharPoly B ρ).eval 1 = 0 := by
      apply Complex.ofReal_injective
      change algebraMap ℝ ℂ ((scaledRevCharPoly B ρ).eval 1) = 0
      rw [← Polynomial.eval_map_apply, hfC_poly, hΛ_eq, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, div_self hρ_ne0, map_one, mul_one, sub_self, zero_mul]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot1 with ⟨g₀, hg₀⟩
    let g : ℝ[X] := -g₀
    have hfac_R : scaledRevCharPoly B ρ = (1 - Polynomial.X) * g := by
      dsimp [g]; rw [hg₀, map_one]; ring
    have hg0 : g.eval 0 = 1 := by
      have := congrArg (Polynomial.eval 0) hfac_R
      rw [scaledRevCharPoly_eval_zero, Polynomial.eval_mul] at this
      simpa using this.symm
    have hgevalC : ∀ t : ℝ, ((g.eval t : ℝ) : ℂ) =
        (Λ'.map (fun μ : ℂ => (1 : ℂ) - (μ / (ρ : ℂ)) * (t : ℂ))).prod := by
      have hpoly_eq : (1 - Polynomial.X : ℂ[X]) * g.map (algebraMap ℝ ℂ) =
          (1 - Polynomial.X : ℂ[X]) *
            (Λ'.map (fun μ : ℂ => (1 : ℂ[X]) - Polynomial.C (μ / (ρ : ℂ)) * Polynomial.X)).prod := by
        have h1 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hfac_R
        rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at h1
        rw [← h1, hfC_poly, hΛ_eq, Multiset.map_cons, Multiset.prod_cons, div_self hρ_ne0,
          map_one, one_mul]
      have h1x_ne : (1 - Polynomial.X : ℂ[X]) ≠ 0 := by
        intro h; have := congrArg (Polynomial.eval 0) h; simp at this
      have hgC := mul_left_cancel₀ h1x_ne hpoly_eq
      intro t
      change algebraMap ℝ ℂ (g.eval t) = _
      rw [← Polynomial.eval_map_apply, hgC, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun μ _ => by simp
    have hg_ne0 : ∀ x ∈ Set.Icc (0 : ℝ) y, g.eval x ≠ 0 := by
      intro x hx hgx
      have h0 : (Λ'.map (fun μ : ℂ => (1 : ℂ) - (μ / (ρ : ℂ)) * (x : ℂ))).prod = 0 := by
        rw [← hgevalC x, hgx, Complex.ofReal_zero]
      rw [Multiset.prod_eq_zero_iff] at h0
      rcases Multiset.mem_map.mp h0 with ⟨μ, hμ, hμ0⟩
      have heq1 : (μ / (ρ : ℂ)) * (x : ℂ) = 1 := (sub_eq_zero.mp hμ0).symm
      have hnorm1 : ‖(μ / (ρ : ℂ)) * (x : ℂ)‖ = 1 := by rw [heq1, norm_one]
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, Real.norm_of_nonneg hx.1] at hnorm1
      have hle : ‖μ‖ / ρ * x ≤ a * y := mul_le_mul (ha_le μ hμ) hx.2 hx.1 ha0
      linarith
    have hgy_pos : 0 < g.eval y := by
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g.eval y) (g.eval 0) := ⟨hle, by linarith⟩
      rcases intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ y)
        g.continuous.continuousOn h0_mem with ⟨x, hx, hgx⟩
      exact hg_ne0 x hx hgx
    rw [hfac_R, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    nlinarith

end SpectralSetup

/-! ### Prefix Product `H(x)` Construction (Dense and Integer Cases) -/

/-- Logarithmic coefficient `c_n = ∑_{(d, w) ∈ ws, d ∣ n} d * w^(n / d)` of `∏ (1 - w x^d)`. -/
noncomputable def prefixLogCoeff (ws : List (ℕ × ℝ)) (n : ℕ) : ℝ :=
  (ws.map fun p => if p.1 ∣ n then (p.1 : ℝ) * p.2 ^ (n / p.1) else 0).sum

/-- Polynomial `H(x) = ∏_{(d, w) ∈ ws} (1 - w x^d)` over `ℝ`. -/
noncomputable def prefixPolyR (ws : List (ℕ × ℝ)) : ℝ[X] :=
  (ws.map fun p => (1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).prod

lemma prefixPolyR_eval_zero (ws : List (ℕ × ℝ)) (hpos : ∀ p ∈ ws, 1 ≤ p.1) :
    (prefixPolyR ws).eval 0 = 1 := by
  induction ws with
  | nil => simp [prefixPolyR]
  | cons p ws ih =>
    simp only [prefixPolyR, List.map_cons, List.prod_cons, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hd : 1 ≤ p.1 := hpos p List.mem_cons_self
    rw [zero_pow (by omega), mul_zero, sub_zero, one_mul]
    exact ih fun q hq => hpos q (List.mem_cons_of_mem _ hq)

lemma prefixPolyR_eq_psExp (ws : List (ℕ × ℝ)) (hpos : ∀ p ∈ ws, 1 ≤ p.1) :
    (prefixPolyR ws : PowerSeries ℝ) =
      psExp (PowerSeries.mk fun n => if n = 0 then 0 else - prefixLogCoeff ws n / (n : ℝ)) := by
  have hprod_fin : (prefixPolyR ws : PowerSeries ℝ) =
      ∏ i : Fin ws.length, (1 - PowerSeries.C (ws.get i).2 * PowerSeries.X ^ (ws.get i).1) := by
    have h1 : prefixPolyR ws =
        ∏ i : Fin ws.length, ((1 : ℝ[X]) - Polynomial.C (ws.get i).2 * Polynomial.X ^ (ws.get i).1) := by
      unfold prefixPolyR
      rw [← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [h1, coe_finset_prod_ps]
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hprod_fin, prod_one_sub_eq_psExp Finset.univ (fun i => (ws.get i).2)
    (fun i => (ws.get i).1) (fun i _ => hpos (ws.get i) (List.get_mem ws i))]
  congr 1
  ext n
  rw [map_sum, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [psLogOneSub]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    have hsum_fin : prefixLogCoeff ws (n + 1) =
        ∑ i : Fin ws.length,
          if (ws.get i).1 ∣ (n + 1) then ((ws.get i).1 : ℝ) * (ws.get i).2 ^ ((n + 1) / (ws.get i).1)
          else 0 := by
      unfold prefixLogCoeff
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hsum_fin, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : 1 ≤ (ws.get i).1 := hpos (ws.get i) (List.get_mem ws i)
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    simp only [psLogOneSub, PowerSeries.coeff_mk]
    by_cases hdvd : (ws.get i).1 ∣ (n + 1)
    · rw [if_pos ⟨hdvd, hne⟩, if_pos hdvd]
      have hqpos : 0 < (n + 1) / (ws.get i).1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hd
      have hqne : (((n + 1) / (ws.get i).1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
      have hmul : (((n + 1) / (ws.get i).1 : ℕ) : ℝ) * ((ws.get i).1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [← hmul]
      field_simp [hqne, (Nat.cast_ne_zero.mpr (by omega : (ws.get i).1 ≠ 0))]
    · rw [if_neg (fun h => hdvd h.1), if_neg hdvd, zero_div, neg_zero]

lemma coeff_prefix_sub_scaled {S : Subring ℝ} {l : ℕ} (B : Matrix (Fin l) (Fin l) S) {ρ : ℝ}
    (hf_exp : (scaledRevCharPoly B ρ : PowerSeries ℝ) =
      psExp (PowerSeries.mk fun k => if k = 0 then 0 else - normTrace B ρ k / (k : ℝ)))
    (ws : List (ℕ × ℝ)) (hpos : ∀ p ∈ ws, 1 ≤ p.1)
    {n : ℕ} (hn : 1 ≤ n)
    (hmatch : ∀ m, 1 ≤ m → m < n → prefixLogCoeff ws m = normTrace B ρ m) :
    (∀ m < n, (prefixPolyR ws - scaledRevCharPoly B ρ).coeff m = 0) ∧
    (prefixPolyR ws - scaledRevCharPoly B ρ).coeff n =
      (normTrace B ρ n - prefixLogCoeff ws n) / (n : ℝ) := by
  let uH : PowerSeries ℝ := PowerSeries.mk fun k => if k = 0 then 0 else - prefixLogCoeff ws k / (k : ℝ)
  let uf : PowerSeries ℝ := PowerSeries.mk fun k => if k = 0 then 0 else - normTrace B ρ k / (k : ℝ)
  let uDiff : PowerSeries ℝ := uH - uf
  have huH0 : PowerSeries.constantCoeff uH = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
  have huf0 : PowerSeries.constantCoeff uf = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
  have huDiff0 : PowerSeries.constantCoeff uDiff = 0 := by simp [uDiff, huH0, huf0]
  have hH_eq : (prefixPolyR ws : PowerSeries ℝ) = (scaledRevCharPoly B ρ : PowerSeries ℝ) * psExp uDiff := by
    rw [prefixPolyR_eq_psExp ws hpos, hf_exp, ← psExp_add huf0 huDiff0]
    congr 1; dsimp [uDiff]; ring
  have huDiff_van : ∀ k < n, PowerSeries.coeff k uDiff = 0 := by
    intro k hk
    dsimp [uDiff, uH, uf]
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    cases k with
    | zero => simp
    | succ k => rw [if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k), hmatch (k + 1) (Nat.succ_pos k) hk, sub_self]
  have hexp_van : ∀ k < n, PowerSeries.coeff k (psExp uDiff - 1) = 0 := by
    intro k hk
    exact psExp_vanish_tail (N := n - 1) (fun j hj => huDiff_van j (by omega)) (by omega)
  have hdiff_ps : ((prefixPolyR ws - scaledRevCharPoly B ρ : ℝ[X]) : PowerSeries ℝ) =
      (scaledRevCharPoly B ρ : PowerSeries ℝ) * (psExp uDiff - 1) := by
    rw [Polynomial.coe_sub, hH_eq]; ring
  constructor
  · intro m hm
    rw [← Polynomial.coeff_coe, hdiff_ps]
    exact coeff_mul_eq_zero_of_vanish_right (K := n - 1)
      (fun j hj => hexp_van j (by omega)) (by omega)
  · rw [← Polynomial.coeff_coe, hdiff_ps, PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
    · have hf0 : PowerSeries.coeff 0 (scaledRevCharPoly B ρ : PowerSeries ℝ) = 1 := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, scaledRevCharPoly_eval_zero]
      rw [hf0, one_mul, map_sub, PowerSeries.coeff_one, if_neg (by omega : n ≠ 0), sub_zero,
        coeff_psExp, Finset.sum_eq_single 1]
      · simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul, uDiff, uH, uf,
          map_sub, PowerSeries.coeff_mk, if_neg (by omega : n ≠ 0)]
        ring
      · intro m _ hm1
        cases m with
        | zero =>
          rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega : n ≠ 0), mul_zero]
        | succ m =>
          cases m with
          | zero => exact absurd rfl hm1
          | succ m =>
            have hpow0 : PowerSeries.coeff n (uDiff ^ (m + 2)) = 0 := by
              rw [show m + 2 = (m + 1) + 1 by omega, pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun p hp => ?_
              rw [Finset.mem_antidiagonal] at hp
              by_cases hp2 : p.2 < n
              · rw [huDiff_van p.2 hp2, mul_zero]
              · have hp1 : p.1 = 0 := by omega
                rw [hp1, coeff_pow_eq_zero_of_lt huDiff0 (by omega), zero_mul]
            rw [hpow0, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 < n := by
        by_contra hge
        apply hpne; ext <;> omega
      rw [hexp_van p.2 hp2, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

lemma coeff_prefixPolyR_mem {S : Subring ℝ} (ρ : ℝ)
    (ws : List (ℕ × ℝ)) (hmem : ∀ p ∈ ws, p.2 * ρ ^ p.1 ∈ S) (n : ℕ) :
    (prefixPolyR ws).coeff n * ρ ^ n ∈ S := by
  induction ws generalizing n with
  | nil =>
    simp only [prefixPolyR, List.map_nil, List.prod_nil, Polynomial.coeff_one]
    split_ifs with h
    · subst h; simp [S.one_mem]
    · simp [S.zero_mem]
  | cons p ws ih =>
    simp only [prefixPolyR, List.map_cons, List.prod_cons, Polynomial.coeff_mul]
    rw [Finset.sum_mul]
    refine S.sum_mem fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    have hp_mem : p.2 * ρ ^ p.1 ∈ S := hmem p List.mem_cons_self
    have hws_mem : ∀ q ∈ ws, q.2 * ρ ^ q.1 ∈ S := fun q hq => hmem q (List.mem_cons_of_mem _ hq)
    have h1 : ((1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).coeff ab.1 * ρ ^ ab.1 ∈ S := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h0 : ab.1 = 0
      · rw [if_pos h0, h0, pow_zero, mul_one]
        by_cases hd : 0 = p.1
        · rw [if_pos hd, mul_one]
          exact S.sub_mem S.one_mem (by simpa [← hd] using hp_mem)
        · rw [if_neg hd, mul_zero, sub_zero]; exact S.one_mem
      · rw [if_neg h0, zero_sub, neg_mul]
        by_cases hd : ab.1 = p.1
        · rw [if_pos hd, mul_one, hd]; exact S.neg_mem hp_mem
        · rw [if_neg hd, mul_zero, zero_mul, neg_zero]; exact S.zero_mem
    have h2 : (prefixPolyR ws).coeff ab.2 * ρ ^ ab.2 ∈ S := ih hws_mem ab.2
    have hprod := S.mul_mem h1 h2
    have heq : (((1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).coeff ab.1 *
          (prefixPolyR ws).coeff ab.2) * ρ ^ n =
        (((1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).coeff ab.1 * ρ ^ ab.1) *
          ((prefixPolyR ws).coeff ab.2 * ρ ^ ab.2) := by
      rw [← hab, pow_add]; ring
    dsimp only [prefixPolyR] at heq hprod
    rw [heq]; exact hprod

lemma coeff_scaledRevCharPoly_mem {S : Subring ℝ} {l : ℕ} (B : Matrix (Fin l) (Fin l) S)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    (scaledRevCharPoly B ρ).coeff n * ρ ^ n ∈ S := by
  have hcomp : (scaledRevCharPoly B ρ).coeff n =
      (((revCharPoly B).coeff n : S) : ℝ) * (ρ⁻¹) ^ n := by
    unfold scaledRevCharPoly
    rw [coeff_comp_C_mul_X, Polynomial.coeff_map]; rfl
  rw [hcomp, mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, mul_one]
  exact ((revCharPoly B).coeff n).2

lemma split_dense_pos {S : Subring ℝ} (hdense : Dense (S : Set ℝ)) {ρ η W : ℝ}
    (hρ : 0 < ρ) (hη : 0 < η) (hW : 0 < W) (n : ℕ) (hWS : W * ρ ^ n ∈ S) :
    ∃ ws : List ℝ, (∀ w ∈ ws, 0 < w ∧ w ≤ η ^ n ∧ w * ρ ^ n ∈ S) ∧ ws.sum = W := by
  by_cases hle : W ≤ η ^ n
  · exact ⟨[W], by simp [hW, hle, hWS], by simp⟩
  · have hρn : 0 < ρ ^ n := pow_pos hρ n
    have hbound : 0 < η ^ n * ρ ^ n := mul_pos (pow_pos hη n) hρn
    have hne : (Set.Ioo (0 : ℝ) (η ^ n * ρ ^ n)).Nonempty := ⟨η ^ n * ρ ^ n / 2, by linarith, by linarith⟩
    rcases hdense.inter_open_nonempty _ isOpen_Ioo hne with ⟨ε₀, ⟨hε0_pos, hε0_lt⟩, hε0S⟩
    let ε : ℝ := ε₀ / ρ ^ n
    have hε_pos : 0 < ε := div_pos hε0_pos hρn
    have hε_lt : ε < η ^ n := (div_lt_iff₀ hρn).mpr hε0_lt
    have hε_S : ε * ρ ^ n ∈ S := by simpa [ε, div_mul_cancel₀ _ hρn.ne'] using hε0S
    let q : ℕ := Nat.floor (W / ε)
    have hq_le : (q : ℝ) ≤ W / ε := Nat.floor_le (div_nonneg hW.le hε_pos.le)
    have hlt_q1 : W / ε < (q : ℝ) + 1 := Nat.lt_floor_add_one (W / ε)
    let r : ℝ := W - (q : ℝ) * ε
    have hr_nn : 0 ≤ r := by
      dsimp [r]; have := (le_div_iff₀ hε_pos).mp hq_le; linarith
    have hr_lt : r < ε := by
      dsimp [r]; have := (div_lt_iff₀ hε_pos).mp hlt_q1; linarith
    have hr_S : r * ρ ^ n ∈ S := by
      have : r * ρ ^ n = W * ρ ^ n - (q : ℝ) * (ε * ρ ^ n) := by dsimp [r]; ring
      rw [this]
      exact S.sub_mem hWS (S.mul_mem (natCast_mem S q) hε_S)
    by_cases hr0 : r = 0
    · refine ⟨List.replicate q ε, ?_, ?_⟩
      · intro w hw
        rw [(List.mem_replicate.mp hw).2]
        exact ⟨hε_pos, hε_lt.le, hε_S⟩
      · rw [List.sum_replicate, nsmul_eq_mul]
        dsimp [r] at hr0; linarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      refine ⟨r :: List.replicate q ε, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨hr_pos, (hr_lt.trans hε_lt).le, hr_S⟩
        · rw [(List.mem_replicate.mp hw').2]
          exact ⟨hε_pos, hε_lt.le, hε_S⟩
      · rw [List.sum_cons, List.sum_replicate, nsmul_eq_mul]
        dsimp [r]; ring

/-- **Dense prefix product `H(x)`** (first part of Proposition 2.1 proof for dense `S`). -/
lemma exists_prefix_product_dense {S : Subring ℝ} (hdense : Dense (S : Set ℝ)) {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) {ρ a β : ℝ} (k : ℕ)
    (hρ : 0 < ρ) (hk : 1 ≤ k) (ha0 : 0 ≤ a) (haβ : a < β) (hβ1 : β < 1)
    (hB_tr : DenseTraceCondition B)
    (hs_lim : ∀ n : ℕ, 1 ≤ n → |normTrace B ρ n - 1| ≤ ((k - 1 : ℕ) : ℝ) * a ^ n)
    (hs_bd : ∀ n : ℕ, 1 ≤ n → |normTrace B ρ n| ≤ (k : ℝ))
    (hf_exp : (scaledRevCharPoly B ρ : PowerSeries ℝ) =
      psExp (PowerSeries.mk fun n => if n = 0 then 0 else - normTrace B ρ n / (n : ℝ))) :
    ∃ η : ℝ, 0 < η ∧ η < β ^ 2 ∧
      ∀ N : ℕ, ∃ ws : List (ℕ × ℝ),
        (∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 ≤ η ^ p.1 ∧ p.2 * ρ ^ p.1 ∈ S) ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N → prefixLogCoeff ws n = normTrace B ρ n) ∧
        (∀ n : ℕ, N < n → prefixLogCoeff ws n ≤ (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt ha0 haβ
  have hs_nn : ∀ n, 1 ≤ n → 0 ≤ normTrace B ρ n := fun n hn =>
    div_nonneg (hB_tr.1 n hn) (pow_nonneg hρ.le n)
  have hs_inf : ∃ c_min : ℝ, 0 < c_min ∧ ∀ n : ℕ, 2 ≤ n → 0 < normTrace B ρ n → c_min ≤ normTrace B ρ n := by
    have htend : Tendsto (fun n : ℕ => ((k - 1 : ℕ) : ℝ) * a ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 (haβ.trans hβ1)).const_mul ((k - 1 : ℕ) : ℝ)
    rw [Metric.tendsto_atTop] at htend
    rcases htend (1 / 2) (by norm_num) with ⟨N₁, hN₁⟩
    let S_fin := (Finset.range (N₁ + 2)).filter (fun n => 2 ≤ n ∧ 0 < normTrace B ρ n)
    by_cases hempty : S_fin = ∅
    · refine ⟨1 / 2, by norm_num, fun n hn2 hpos => ?_⟩
      by_cases hlt : n < N₁ + 2
      · exfalso
        have hmem : n ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn2, hpos⟩
        rw [hempty] at hmem; exact Finset.notMem_empty n hmem
      · have h1 := hN₁ n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 n))] at h1
        have h2 := hs_lim n (by omega)
        rw [abs_le] at h2
        linarith
    · have hne : S_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      set m0 := S_fin.inf' hne (fun n => normTrace B ρ n)
      have hm0_pos : 0 < m0 := by
        rw [Finset.lt_inf'_iff]; intro n hn; exact (Finset.mem_filter.mp hn).2.2
      refine ⟨min (1 / 2) m0, lt_min (by norm_num) hm0_pos, fun n hn2 hpos => ?_⟩
      by_cases hlt : n < N₁ + 2
      · have hmem : n ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn2, hpos⟩
        exact (min_le_right _ _).trans (Finset.inf'_le (fun j => normTrace B ρ j) hmem)
      · have h1 := hN₁ n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 n))] at h1
        have h2 := hs_lim n (by omega)
        rw [abs_le] at h2
        exact (min_le_left _ _).trans (by linarith)
  rcases hs_inf with ⟨c_min, hc_min_pos, hc_min_le⟩
  let t₀ : ℝ := min (min (β / 2) (1 / 2)) (Real.sqrt (c_min / (4 * (k : ℝ))))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₀_pos : 0 < t₀ := by
    refine lt_min (lt_min (by linarith) (by norm_num)) ?_
    exact Real.sqrt_pos.mpr (div_pos hc_min_pos (by positivity))
  have ht₀_lt_β : t₀ < β := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have ht₀_le_half : t₀ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have ht₀_sq : t₀ ^ 2 ≤ c_min / (4 * (k : ℝ)) := by
    have h1 : t₀ ≤ Real.sqrt (c_min / (4 * (k : ℝ))) := min_le_right _ _
    calc t₀ ^ 2 ≤ (Real.sqrt (c_min / (4 * (k : ℝ)))) ^ 2 := pow_le_pow_left₀ ht₀_pos.le h1 2
      _ = c_min / (4 * (k : ℝ)) := Real.sq_sqrt (div_nonneg hc_min_pos.le (by positivity))
  let η : ℝ := t₀ ^ 2
  have hη_pos : 0 < η := pow_pos ht₀_pos 2
  have hη_lt_β2 : η < β ^ 2 := by nlinarith
  have hsqrt_η : Real.sqrt η = t₀ := Real.sqrt_sq ht₀_pos.le
  have hsmall : ∀ n : ℕ, 2 ≤ n → (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n < c_min := by
    intro n hn2
    rw [hsqrt_η]
    have hnat : n ≤ 2 ^ (n - 1) := by
      have hgen : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := by
        intro m; induction m with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      have := hgen (n - 2)
      rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at this
    have hn_half : (n : ℝ) * t₀ ^ (n - 2) ≤ 2 := by
      calc (n : ℝ) * t₀ ^ (n - 2)
          ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (n - 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀_pos.le ht₀_le_half _) (Nat.cast_nonneg n)
        _ ≤ (2 ^ (n - 1) : ℝ) * (1 / 2 : ℝ) ^ (n - 2) := by
              have hcast : (n : ℝ) ≤ (2 ^ (n - 1) : ℝ) := by exact_mod_cast hnat
              exact mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = 2 := by
              rw [show n - 1 = (n - 2) + 1 by omega, pow_succ', mul_assoc, ← mul_pow]
              norm_num
    have hpow : t₀ ^ n = t₀ ^ (n - 2) * t₀ ^ 2 := by
      rw [← pow_add, show n - 2 + 2 = n by omega]
    calc (k : ℝ) * (n : ℝ) * t₀ ^ n
        = (k : ℝ) * ((n : ℝ) * t₀ ^ (n - 2)) * t₀ ^ 2 := by rw [hpow]; ring
      _ ≤ (k : ℝ) * 2 * (c_min / (4 * (k : ℝ))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hn_half hk_pos.le) ht₀_sq
              (pow_nonneg ht₀_pos.le 2) (by positivity)
      _ = c_min / 2 := by field_simp [hk_pos.ne']; ring
      _ < c_min := by linarith
  have hdiv_bound : ∀ (ws : List (ℕ × ℝ)) (M : ℕ)
      (hws_prop : ∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ M ∧ 0 < p.2 ∧ p.2 ≤ η ^ p.1)
      (hws_deg : ∀ d : ℕ, 1 ≤ d → d ≤ M →
        (d : ℝ) * ((ws.filter (fun p => p.1 = d)).map Prod.snd).sum ≤ normTrace B ρ d)
      (n : ℕ) (hn : M < n),
      prefixLogCoeff ws n ≤ (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n := by
    intro ws M hws_prop hws_deg n hn
    have hgroup : prefixLogCoeff ws n =
        ∑ d ∈ (Finset.Icc 1 M).filter (· ∣ n),
          ((ws.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum := by
      unfold prefixLogCoeff
      have hgen : ∀ L : List (ℕ × ℝ), (∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ M) →
          (L.map fun p => if p.1 ∣ n then (p.1 : ℝ) * p.2 ^ (n / p.1) else 0).sum =
          ∑ d ∈ (Finset.Icc 1 M).filter (· ∣ n),
            ((L.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons p L ih =>
          intro hL
          have hp := hL p List.mem_cons_self
          have hL' : ∀ q ∈ L, 1 ≤ q.1 ∧ q.1 ≤ M := fun q hq => hL q (List.mem_cons_of_mem _ hq)
          rw [List.map_cons, List.sum_cons, ih hL']
          have hsplit : ∀ d ∈ (Finset.Icc 1 M).filter (· ∣ n),
              (((p :: L).filter (fun q => q.1 = d)).map fun q => (d : ℝ) * q.2 ^ (n / d)).sum =
              (if p.1 = d then (d : ℝ) * p.2 ^ (n / d) else 0) +
              ((L.filter (fun q => q.1 = d)).map fun q => (d : ℝ) * q.2 ^ (n / d)).sum := by
            intro d _
            simp only [List.filter_cons]
            by_cases hpd : p.1 = d <;> simp [hpd]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          congr 1
          by_cases hdvd : p.1 ∣ n
          · rw [if_pos hdvd, Finset.sum_eq_single p.1]
            · simp
            · intro d _ hdp; rw [if_neg (Ne.symm hdp)]
            · intro h
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp, hdvd⟩) h
          · rw [if_neg hdvd, Finset.sum_eq_zero]
            intro d hd
            have hdn : d ∣ n := (Finset.mem_filter.mp hd).2
            have hne : p.1 ≠ d := fun heq => hdvd (heq ▸ hdn)
            rw [if_neg hne]
      exact hgen ws fun p hp => ⟨(hws_prop p hp).1, (hws_prop p hp).2.1⟩
    rw [hgroup]
    have hterm : ∀ d ∈ (Finset.Icc 1 M).filter (· ∣ n),
        ((ws.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum ≤
          (k : ℝ) * (Real.sqrt η) ^ n := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd with ⟨⟨hd1, hdM⟩, hdvd⟩
      have hq_ge2 : 2 ≤ n / d := by
        have hlt : d < n := lt_of_le_of_lt hdM hn
        have hqpos : 1 ≤ n / d := Nat.div_pos (by omega) hd1
        have hne1 : n / d ≠ 1 := by
          intro h1
          have := Nat.div_mul_cancel hdvd
          rw [h1, one_mul] at this
          omega
        omega
      have hpow_le : ∀ p ∈ ws.filter (fun p => p.1 = d),
          (d : ℝ) * p.2 ^ (n / d) ≤ ((d : ℝ) * p.2) * η ^ (n - d) := by
        intro p hp
        rcases List.mem_filter.mp hp with ⟨hpws, hpd⟩
        have hpd_eq : p.1 = d := by simpa using hpd
        rcases hws_prop p hpws with ⟨_, _, hp2_pos, hp2_le⟩
        rw [hpd_eq] at hp2_le
        have hsplit : p.2 ^ (n / d) = p.2 * p.2 ^ (n / d - 1) := by
          rw [← pow_succ', show n / d - 1 + 1 = n / d by omega]
        rw [hsplit]
        have hmul_sub : d * (n / d - 1) = n - d := by
          have := Nat.mul_div_cancel' hdvd
          have h1 : d * (n / d - 1) + d = d * (n / d) := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
            exact Nat.le_mul_of_pos_right d (by omega)
          omega
        calc (d : ℝ) * (p.2 * p.2 ^ (n / d - 1))
            = ((d : ℝ) * p.2) * p.2 ^ (n / d - 1) := by ring
          _ ≤ ((d : ℝ) * p.2) * (η ^ d) ^ (n / d - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp2_pos.le hp2_le _)
                  (mul_nonneg (Nat.cast_nonneg d) hp2_pos.le)
          _ = ((d : ℝ) * p.2) * η ^ (n - d) := by rw [← pow_mul, hmul_sub]
      have hsum_le : ((ws.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum ≤
          ((d : ℝ) * ((ws.filter (fun p => p.1 = d)).map Prod.snd).sum) * η ^ (n - d) := by
        have hgen : ∀ L : List (ℕ × ℝ), (∀ p ∈ L, (d : ℝ) * p.2 ^ (n / d) ≤ ((d : ℝ) * p.2) * η ^ (n - d)) →
            (L.map fun p => (d : ℝ) * p.2 ^ (n / d)).sum ≤ ((d : ℝ) * (L.map Prod.snd).sum) * η ^ (n - d) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons p L ih =>
            intro hL
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, add_mul]
            exact add_le_add (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
        exact hgen _ hpow_le
      have h2nd : n ≤ 2 * (n - d) := by
        have h2d : 2 * d ≤ n := by
          have := Nat.mul_div_cancel' hdvd
          nlinarith
        omega
      have hη_le : η ^ (n - d) ≤ (Real.sqrt η) ^ n := by
        conv_lhs => rw [← Real.sq_sqrt hη_pos.le, ← pow_mul]
        have hsqrt_le1 : Real.sqrt η ≤ 1 := by
          rw [hsqrt_η]; exact ht₀_le_half.trans (by norm_num)
        exact pow_le_pow_of_le_one (Real.sqrt_nonneg η) hsqrt_le1 (by omega)
      have hsd_le : normTrace B ρ d ≤ (k : ℝ) := (le_abs_self _).trans (hs_bd d hd1)
      calc ((ws.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum
          ≤ ((d : ℝ) * ((ws.filter (fun p => p.1 = d)).map Prod.snd).sum) * η ^ (n - d) := hsum_le
        _ ≤ normTrace B ρ d * η ^ (n - d) :=
              mul_le_mul_of_nonneg_right (hws_deg d hd1 hdM) (pow_nonneg hη_pos.le _)
        _ ≤ (k : ℝ) * (Real.sqrt η) ^ n :=
              mul_le_mul hsd_le hη_le (pow_nonneg hη_pos.le _) hk_pos.le
    have hcard_le : (((Finset.Icc 1 M).filter (· ∣ n)).card : ℝ) ≤ (n : ℝ) := by
      have hsub : (Finset.Icc 1 M).filter (· ∣ n) ⊆ Finset.Icc 1 n := by
        intro d hd; rw [Finset.mem_filter, Finset.mem_Icc] at hd; rw [Finset.mem_Icc]; omega
      have h1 : ((Finset.Icc 1 M).filter (· ∣ n)).card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : ((Finset.Icc 1 M).filter (· ∣ n)).card ≤ n)
    calc ∑ d ∈ (Finset.Icc 1 M).filter (· ∣ n),
            ((ws.filter (fun p => p.1 = d)).map fun p => (d : ℝ) * p.2 ^ (n / d)).sum
        ≤ ∑ _d ∈ (Finset.Icc 1 M).filter (· ∣ n), (k : ℝ) * (Real.sqrt η) ^ n :=
            Finset.sum_le_sum hterm
      _ = (((Finset.Icc 1 M).filter (· ∣ n)).card : ℝ) * ((k : ℝ) * (Real.sqrt η) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((k : ℝ) * (Real.sqrt η) ^ n) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n := by ring
  refine ⟨η, hη_pos, hη_lt_β2, ?_⟩
  have hind : ∀ N : ℕ, ∃ ws : List (ℕ × ℝ),
      (∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 ≤ η ^ p.1 ∧ p.2 * ρ ^ p.1 ∈ S) ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ N →
        (d : ℝ) * ((ws.filter (fun p => p.1 = d)).map Prod.snd).sum ≤ normTrace B ρ d) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → prefixLogCoeff ws n = normTrace B ρ n) := by
    intro N
    induction N with
    | zero => exact ⟨[], by simp, fun d hd1 hd0 => by omega, fun n hn1 hn0 => by omega⟩
    | succ N ih =>
      rcases ih with ⟨ws, hws_prop, hws_deg, hws_match⟩
      let n := N + 1
      have hpos_ws : ∀ p ∈ ws, 1 ≤ p.1 := fun p hp => (hws_prop p hp).1
      have hWn_eq := (coeff_prefix_sub_scaled B hf_exp ws hpos_ws (n := n) (by omega)
        (fun m hm1 hmn => hws_match m hm1 (by omega))).2
      let W : ℝ := (normTrace B ρ n - prefixLogCoeff ws n) / (n : ℝ)
      have hWS : W * ρ ^ n ∈ S := by
        rw [show W = (prefixPolyR ws - scaledRevCharPoly B ρ).coeff n from hWn_eq.symm,
          Polynomial.coeff_sub, sub_mul]
        exact S.sub_mem (coeff_prefixPolyR_mem ρ ws (fun p hp => (hws_prop p hp).2.2.2.2) n)
          (coeff_scaledRevCharPoly_mem B hρ n)
      by_cases hsn0 : normTrace B ρ n = 0
      · have hcn0 : prefixLogCoeff ws n = 0 := by
          unfold prefixLogCoeff
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨p, hpws, rfl⟩
          split_ifs with hdvd
          · exfalso
            have hp := hws_prop p hpws
            have hsd_pos : 0 < normTrace B ρ p.1 := by
              have hle := hws_deg p.1 hp.1 hp.2.1
              have hmem_filt : p.2 ∈ (ws.filter (fun q => q.1 = p.1)).map Prod.snd :=
                List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hpws, by simp⟩, rfl⟩
              have hsum_pos : 0 < ((ws.filter (fun q => q.1 = p.1)).map Prod.snd).sum := by
                have hgen : ∀ (L : List ℝ), (∀ y ∈ L, 0 ≤ y) → ∀ y ∈ L, 0 < y → 0 < L.sum := by
                  intro L; induction L with
                  | nil => intro _ _ h; simp at h
                  | cons a L ihL =>
                    intro hnn y hy hypos
                    rw [List.sum_cons]
                    rcases List.mem_cons.mp hy with rfl | hyL
                    · have : 0 ≤ L.sum := List.sum_nonneg fun z hz => hnn z (List.mem_cons_of_mem _ hz)
                      linarith
                    · have : 0 ≤ a := hnn a List.mem_cons_self
                      have := ihL (fun z hz => hnn z (List.mem_cons_of_mem _ hz)) y hyL hypos
                      linarith
                exact hgen _ (fun y hy => by
                  rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
                  exact (hws_prop q (List.mem_filter.mp hq).1).2.2.1.le) p.2 hmem_filt hp.2.2.1
              have hd_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.1
              nlinarith
            rcases hdvd with ⟨q, hq⟩
            have hq1 : 1 ≤ q := by
              by_contra hq0; have : q = 0 := by omega
              rw [this, mul_zero] at hq; omega
            have htr_d : (0 : ℝ) < ((tracePow B p.1 : S) : ℝ) := by
              unfold normTrace at hsd_pos
              exact (div_pos_iff_of_pos_right (pow_pos hρ p.1)).mp hsd_pos
            have htr_n : (0 : ℝ) < ((tracePow B n : S) : ℝ) := by
              rw [hq, mul_comm]
              exact hB_tr.2 q p.1 hq1 hp.1 htr_d
            have hsn_pos : 0 < normTrace B ρ n := div_pos htr_n (pow_pos hρ n)
            linarith
          · rfl
        refine ⟨ws, fun p hp => ?_, fun d hd1 hdN => ?_, fun m hm1 hmN => ?_⟩
        · rcases hws_prop p hp with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, by omega, h3, h4, h5⟩
        · by_cases hd : d ≤ N
          · exact hws_deg d hd1 hd
          · have hdn : d = n := by omega
            subst hdn
            have hfilt_nil : ws.filter (fun p => p.1 = n) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; have := (hws_prop p hp).2.1; simp; omega
            rw [hfilt_nil]; simp [hs_nn n hd1]
        · by_cases hm : m ≤ N
          · exact hws_match m hm1 hm
          · have hmn : m = n := by omega
            subst hmn; rw [hcn0, hsn0]
      · have hsn_pos : 0 < normTrace B ρ n := lt_of_le_of_ne (hs_nn n (by omega)) (Ne.symm hsn0)
        have hcn_lt : prefixLogCoeff ws n < normTrace B ρ n := by
          cases N with
          | zero =>
            have hws_nil : ws = [] := by
              cases ws with
              | nil => rfl
              | cons p _ => exfalso; have := hws_prop p List.mem_cons_self; omega
            rw [hws_nil]; simp [prefixLogCoeff, hsn_pos]
          | succ N' =>
            have hbd := hdiv_bound ws (N' + 1)
              (fun p hp => let h := hws_prop p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
              hws_deg n (by omega)
            have hlt1 := hsmall n (by omega)
            have hle2 := hc_min_le n (by omega) hsn_pos
            linarith
        have hW_pos : 0 < W := div_pos (sub_pos.mpr hcn_lt) (Nat.cast_pos.mpr (by omega))
        rcases split_dense_pos hdense hρ hη_pos hW_pos n hWS with ⟨new_ws, hnew_prop, hnew_sum⟩
        let ws' : List (ℕ × ℝ) := ws ++ new_ws.map (fun w => (n, w))
        have hcn_nn : 0 ≤ prefixLogCoeff ws n := by
          unfold prefixLogCoeff
          refine List.sum_nonneg fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨p, hpws, rfl⟩
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hws_prop p hpws).2.2.1.le _)
          · exact le_rfl
        refine ⟨ws', ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · rcases hws_prop p h1 with ⟨a1, a2, a3, a4, a5⟩
            exact ⟨a1, by omega, a3, a4, a5⟩
          · rcases List.mem_map.mp h2 with ⟨w, hw, rfl⟩
            rcases hnew_prop w hw with ⟨b1, b2, b3⟩
            exact ⟨by omega, le_rfl, b1, b2, b3⟩
        · intro d hd1 hdN
          by_cases hd : d ≤ N
          · have hfilt_new : (new_ws.map (fun w => (n, w))).filter (fun p => p.1 = d) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; simp; omega
            rw [List.filter_append, hfilt_new, List.append_nil]
            exact hws_deg d hd1 hd
          · have hdn : d = n := by omega
            subst hdn
            have hfilt_old : ws.filter (fun p => p.1 = n) = [] := by
              rw [List.filter_eq_nil_iff]
              intro p hp; have := (hws_prop p hp).2.1; simp; omega
            have hfilt_new : (new_ws.map (fun w => (n, w))).filter (fun p => p.1 = n) =
                new_ws.map (fun w => (n, w)) := by
              rw [List.filter_eq_self]; intro p hp; rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; simp
            rw [List.filter_append, hfilt_old, List.nil_append, hfilt_new, List.map_map]
            have hcomp : (Prod.snd ∘ fun w : ℝ => (n, w)) = id := rfl
            rw [hcomp, List.map_id, hnew_sum]
            dsimp [W]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_div_cancel₀ _ hn_ne]
            linarith
        · intro m hm1 hmN
          have hadd : prefixLogCoeff ws' m =
              prefixLogCoeff ws m + prefixLogCoeff (new_ws.map (fun w => (n, w))) m := by
            unfold prefixLogCoeff
            rw [List.map_append, List.sum_append]
          rw [hadd]
          by_cases hm : m ≤ N
          · have h0 : prefixLogCoeff (new_ws.map (fun w => (n, w))) m = 0 := by
              unfold prefixLogCoeff
              refine List.sum_eq_zero fun x hx => ?_
              rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
              rcases List.mem_map.mp hp with ⟨w, _, rfl⟩
              have hnd : ¬ (n ∣ m) := fun h => by have := Nat.le_of_dvd (by omega) h; omega
              rw [if_neg hnd]
            rw [h0, add_zero]
            exact hws_match m hm1 hm
          · have hmn : m = n := by omega
            subst hmn
            have hnew_c : prefixLogCoeff (new_ws.map (fun w => (n, w))) n = (n : ℝ) * W := by
              unfold prefixLogCoeff
              rw [List.map_map]
              have hfn : ((fun p : ℕ × ℝ => if p.1 ∣ n then (p.1 : ℝ) * p.2 ^ (n / p.1) else 0) ∘
                  fun w : ℝ => (n, w)) = fun w : ℝ => (n : ℝ) * w := by
                ext w; simp [Nat.div_self (by omega : 0 < n)]
              rw [hfn]
              have hsum_mul : ∀ L : List ℝ, (L.map (fun w => (n : ℝ) * w)).sum = (n : ℝ) * L.sum := by
                intro L; induction L with
                | nil => simp
                | cons a L ih => simp [ih, mul_add]
              rw [hsum_mul, hnew_sum]
            rw [hnew_c]
            dsimp [W]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_div_cancel₀ _ hn_ne]
            ring
  intro N
  rcases hind N with ⟨ws, hprop, hdeg, hmatch⟩
  refine ⟨ws, hprop, hmatch, fun n hn => ?_⟩
  exact hdiv_bound ws N (fun p hp => let h := hprop p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hdeg n hn

/-- **Integer prefix product `H(x)`** (second part of Proposition 2.1 proof for `S = ℤ`, `ρ > 1`). -/
lemma exists_prefix_product_int {l : ℕ} (B : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ))
    {ρ : ℝ} (k : ℕ) (hρ1 : 1 < ρ)
    (hB_tr : SubringIntegerTraceCondition B)
    (hs_bd : ∀ n : ℕ, 1 ≤ n → |normTrace B ρ n| ≤ (k : ℝ))
    (hf_exp : (scaledRevCharPoly B ρ : PowerSeries ℝ) =
      psExp (PowerSeries.mk fun n => if n = 0 then 0 else - normTrace B ρ n / (n : ℝ))) :
    ∀ N : ℕ, ∃ ws : List (ℕ × ℝ),
      (∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 ≤ ρ⁻¹ ^ p.1 ∧ p.2 * ρ ^ p.1 ∈ (⊥ : Subring ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → prefixLogCoeff ws n = normTrace B ρ n) ∧
      (∀ n : ℕ, N < n → prefixLogCoeff ws n ≤ (k : ℝ) * (n : ℝ) * (Real.sqrt ρ⁻¹) ^ n) := by
  have hρ_pos : 0 < ρ := by linarith
  let T : ℕ → ℝ := fun n => ((tracePow B n : (⊥ : Subring ℝ)) : ℝ)
  let mobSum : ℕ → ℝ := fun n =>
    ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (n / e) : ℝ) * T e
  have hmob_inv : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, mobSum d = T n := by
    have hiff := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := mobSum) (g := T)
    intro n hn
    apply (hiff.mpr ?_) n (by omega)
    intro m _
    dsimp [mobSum]
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℝ) * T b)]
  have hind : ∀ N : ℕ, ∃ (b : ℕ → ℕ) (ws : List (ℕ × ℝ)),
      (∀ d, 1 ≤ d → d ≤ N → ((d * b d : ℕ) : ℝ) = mobSum d) ∧
      (∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 ≤ ρ⁻¹ ^ p.1 ∧ p.2 * ρ ^ p.1 ∈ (⊥ : Subring ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n → prefixLogCoeff ws n =
        (∑ d ∈ n.divisors.filter (· ≤ N), ((d * b d : ℕ) : ℝ)) / ρ ^ n) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ => 0, [], fun d hd1 hd0 => by omega, by simp, fun n _ => ?_⟩
      simp [prefixLogCoeff]
    | succ N ih =>
      rcases ih with ⟨b, ws, hb_eq, hws_prop, hws_log⟩
      let n := N + 1
      have hpos_ws : ∀ p ∈ ws, 1 ≤ p.1 := fun p hp => (hws_prop p hp).1
      have hws_match : ∀ m, 1 ≤ m → m < n → prefixLogCoeff ws m = normTrace B ρ m := by
        intro m hm1 hmn
        rw [hws_log m hm1]
        have hfilt : m.divisors.filter (· ≤ N) = m.divisors := by
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
          intro hd; have := Nat.le_of_dvd (by omega) hd.1; omega
        rw [hfilt]
        have hsum : ∑ d ∈ m.divisors, ((d * b d : ℕ) : ℝ) = T m := by
          rw [← hmob_inv m hm1]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdm := (Nat.mem_divisors.mp hd).1
          exact hb_eq d (Nat.pos_of_dvd_of_pos hdm (by omega))
            (le_trans (Nat.le_of_dvd (by omega) hdm) (by omega))
        rw [hsum]; rfl
      have hdiff := (coeff_prefix_sub_scaled B hf_exp ws hpos_ws (n := n) (by omega) hws_match).2
      have hmem_bot : (prefixPolyR ws - scaledRevCharPoly B ρ).coeff n * ρ ^ n ∈ (⊥ : Subring ℝ) := by
        rw [Polynomial.coeff_sub, sub_mul]
        exact (⊥ : Subring ℝ).sub_mem
          (coeff_prefixPolyR_mem ρ ws (fun p hp => (hws_prop p hp).2.2.2.2) n)
          (coeff_scaledRevCharPoly_mem B hρ_pos n)
      have hmob_n : ((normTrace B ρ n - prefixLogCoeff ws n) / (n : ℝ)) * ρ ^ n = mobSum n / (n : ℝ) := by
        rw [hws_log n (by omega)]
        have hfilt_eq : n.divisors.filter (· ≤ N) = n.divisors.erase n := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hdvd, hne⟩, hle⟩; exact ⟨by omega, hdvd, hne⟩
          · rintro ⟨hdne, hdvd, hne⟩
            have hle := Nat.le_of_dvd (by omega) hdvd
            exact ⟨⟨hdvd, hne⟩, by omega⟩
        have hsum_er : ∑ d ∈ n.divisors.filter (· ≤ N), ((d * b d : ℕ) : ℝ) = T n - mobSum n := by
          rw [hfilt_eq]
          have htot := hmob_inv n (by omega)
          have hmem_n : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
          rw [← Finset.add_sum_erase _ _ hmem_n] at htot
          have heq_er : ∑ d ∈ n.divisors.erase n, ((d * b d : ℕ) : ℝ) =
              ∑ d ∈ n.divisors.erase n, mobSum d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hdne : d ≠ n := (Finset.mem_erase.mp hd).1
            have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
            exact hb_eq d (Nat.pos_of_dvd_of_pos hdn (by omega))
              (by have := Nat.le_of_dvd (by omega) hdn; omega)
          rw [heq_er]; linarith
        rw [hsum_er]
        unfold normTrace
        have hρn_ne : ρ ^ n ≠ 0 := (pow_pos hρ_pos n).ne'
        change ((T n / ρ ^ n - (T n - mobSum n) / ρ ^ n) / (n : ℝ)) * ρ ^ n = mobSum n / (n : ℝ)
        field_simp [hρn_ne, (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))]
        ring
      rw [hdiff, hmob_n] at hmem_bot
      have hmob_nn : 0 ≤ mobSum n := hB_tr n (by omega)
      obtain ⟨z, hz⟩ := (Subring.mem_bot (R := ℝ)).mp hmem_bot
      have hz_nn : (0 : ℤ) ≤ z := by
        have h1 : (0 : ℝ) ≤ (z : ℝ) := by rw [hz]; exact div_nonneg hmob_nn (Nat.cast_nonneg n)
        exact_mod_cast h1
      let bn : ℕ := z.toNat
      have hbn_eq : (bn : ℝ) = mobSum n / (n : ℝ) := by
        have : (bn : ℤ) = z := Int.toNat_of_nonneg hz_nn
        exact_mod_cast (by rw [this]; exact hz : ((bn : ℤ) : ℝ) = mobSum n / (n : ℝ))
      let b' : ℕ → ℕ := fun d => if d = n then bn else b d
      let ws' : List (ℕ × ℝ) := ws ++ List.replicate bn (n, ρ⁻¹ ^ n)
      refine ⟨b', ws', ?_, ?_, ?_⟩
      · intro d hd1 hdN
        by_cases hdn : d = n
        · subst hdn
          simp only [b', ↓reduceIte, Nat.cast_mul, hbn_eq]
          exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
        · simp only [b', if_neg hdn]
          exact hb_eq d hd1 (by omega)
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · rcases hws_prop p h1 with ⟨a1, a2, a3, a4, a5⟩
          exact ⟨a1, by omega, a3, a4, a5⟩
        · have heq := (List.mem_replicate.mp h2).2
          subst heq
          refine ⟨by omega, le_rfl, pow_pos (inv_pos.mpr hρ_pos) n, le_rfl, ?_⟩
          rw [← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow]
          exact (⊥ : Subring ℝ).one_mem
      · intro m hm1
        have hadd : prefixLogCoeff ws' m =
            prefixLogCoeff ws m + prefixLogCoeff (List.replicate bn (n, ρ⁻¹ ^ n)) m := by
          unfold prefixLogCoeff
          rw [List.map_append, List.sum_append]
        rw [hadd, hws_log m hm1]
        have hrep : prefixLogCoeff (List.replicate bn (n, ρ⁻¹ ^ n)) m =
            if n ∣ m then ((n * bn : ℕ) : ℝ) / ρ ^ m else 0 := by
          unfold prefixLogCoeff
          rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
          split_ifs with hdvd
          · rw [← pow_mul, Nat.mul_div_cancel' hdvd, inv_pow, div_eq_mul_inv, Nat.cast_mul]; ring
          · rw [mul_zero]
        rw [hrep]
        have hsum_old : ∑ d ∈ m.divisors.filter (· ≤ N), ((d * b d : ℕ) : ℝ) =
            ∑ d ∈ m.divisors.filter (· ≤ N), ((d * b' d : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdN := (Finset.mem_filter.mp hd).2
          have hne : d ≠ n := by omega
          simp [b', hne]
        rw [hsum_old]
        by_cases hdvd : n ∣ m
        · rw [if_pos hdvd, ← add_div]
          congr 1
          have hnot_old : n ∉ m.divisors.filter (· ≤ N) := by simp; omega
          have hins : m.divisors.filter (· ≤ n) = insert n (m.divisors.filter (· ≤ N)) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hdn : d = n
              · exact Or.inl hdn
              · exact Or.inr ⟨h1, by omega⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨⟨hdvd, by omega⟩, le_rfl⟩
              · exact ⟨h1, by omega⟩
          rw [hins, Finset.sum_insert hnot_old, add_comm]
          simp [b']
        · rw [if_neg hdvd, add_zero]
          congr 1
          have hfilt_eq : m.divisors.filter (· ≤ N) = m.divisors.filter (· ≤ n) := by
            ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
            · rintro ⟨h1, h2⟩
              have hne : d ≠ n := fun h => hdvd (h ▸ h1.1)
              exact ⟨h1, by omega⟩
          rw [hfilt_eq]
  intro N
  rcases hind N with ⟨b, ws, hb_eq, hws_prop, hws_log⟩
  refine ⟨ws, hws_prop, ?_, ?_⟩
  · intro n hn1 hnN
    rw [hws_log n hn1]
    have hfilt : n.divisors.filter (· ≤ N) = n.divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, and_iff_left_iff_imp]
      intro hd; exact le_trans (Nat.le_of_dvd (by omega) hd.1) hnN
    rw [hfilt]
    have hsum : ∑ d ∈ n.divisors, ((d * b d : ℕ) : ℝ) = T n := by
      rw [← hmob_inv n hn1]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn := (Nat.mem_divisors.mp hd).1
      exact hb_eq d (Nat.pos_of_dvd_of_pos hdn (by omega))
        (le_trans (Nat.le_of_dvd (by omega) hdn) hnN)
    rw [hsum]; rfl
  · intro n hn
    rw [hws_log n (by omega)]
    have hterm : ∀ d ∈ n.divisors.filter (· ≤ N), ((d * b d : ℕ) : ℝ) / ρ ^ n ≤
        (k : ℝ) * (Real.sqrt ρ⁻¹) ^ n := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rcases hd with ⟨⟨hdvd, _⟩, hdN⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have h2d : 2 * d ≤ n := by
        have hlt : d < n := lt_of_le_of_lt hdN hn
        rcases hdvd with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by
          by_contra hlt2
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl <;> omega
        nlinarith
      have hdb_le_Td : ((d * b d : ℕ) : ℝ) ≤ T d := by
        rw [hb_eq d hd1 hdN, ← hmob_inv d hd1]
        exact Finset.single_le_sum (fun e he =>
          hB_tr e (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)))
          (Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩)
      have hTd_le : T d ≤ (k : ℝ) * ρ ^ d := by
        have h1 := (le_abs_self _).trans (hs_bd d hd1)
        unfold normTrace at h1
        exact (div_le_iff₀ (pow_pos hρ_pos d)).mp h1
      have hρ_ratio : ρ ^ d / ρ ^ n ≤ (Real.sqrt ρ⁻¹) ^ n := by
        have hsq : ρ ^ d / ρ ^ n = (ρ⁻¹) ^ (n - d) := by
          rw [inv_pow, div_eq_mul_inv]
          have hpow : ρ ^ n = ρ ^ d * ρ ^ (n - d) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hρ_pos d).ne', one_mul]
        conv_lhs => rw [hsq, ← Real.sq_sqrt (inv_nonneg.mpr hρ_pos.le), ← pow_mul]
        have hle1 : Real.sqrt ρ⁻¹ ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hρ1.le)
        exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hle1 (by omega : n ≤ 2 * (n - d))
      calc ((d * b d : ℕ) : ℝ) / ρ ^ n
          ≤ ((k : ℝ) * ρ ^ d) / ρ ^ n :=
              div_le_div_of_nonneg_right (hdb_le_Td.trans hTd_le) (pow_nonneg hρ_pos.le n)
        _ = (k : ℝ) * (ρ ^ d / ρ ^ n) := mul_div_assoc _ _ _
        _ ≤ (k : ℝ) * (Real.sqrt ρ⁻¹) ^ n :=
              mul_le_mul_of_nonneg_left hρ_ratio (Nat.cast_nonneg k)
    rw [Finset.sum_div]
    have hcard_le : ((n.divisors.filter (· ≤ N)).card : ℝ) ≤ (n : ℝ) := by
      have hsub : n.divisors.filter (· ≤ N) ⊆ Finset.Icc 1 n := by
        intro d hd
        have hdn := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos hdn (by omega), Nat.le_of_dvd (by omega) hdn⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : (n.divisors.filter (· ≤ N)).card ≤ n)
    calc ∑ d ∈ n.divisors.filter (· ≤ N), ((d * b d : ℕ) : ℝ) / ρ ^ n
        ≤ ∑ _d ∈ n.divisors.filter (· ≤ N), (k : ℝ) * (Real.sqrt ρ⁻¹) ^ n :=
            Finset.sum_le_sum hterm
      _ = ((n.divisors.filter (· ≤ N)).card : ℝ) * ((k : ℝ) * (Real.sqrt ρ⁻¹) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((k : ℝ) * (Real.sqrt ρ⁻¹) ^ n) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (k : ℝ) * (n : ℝ) * (Real.sqrt ρ⁻¹) ^ n := by ring

/-! ### Modular Helpers for Renewal Core (`G, F, b`, `Q, V, y`) -/

private lemma renewal_G_F_b (N : ℕ) (hN : 1 ≤ N) :
    let uG : PowerSeries ℝ := PowerSeries.mk fun n => if 1 ≤ n ∧ n ≤ N then (1 : ℝ) / (n : ℝ) else 0
    let G : PowerSeries ℝ := psExp uG
    let F : PowerSeries ℝ := (1 - PowerSeries.X) * G
    let b : PowerSeries ℝ := 1 - F
    (PowerSeries.constantCoeff uG = 0) ∧
    (∀ n ≤ N, PowerSeries.coeff n b = 0) ∧
    (∀ n : ℕ, 0 ≤ PowerSeries.coeff n b) ∧
    (∀ n : ℕ, N + 1 ≤ n → n ≤ 2 * N + 1 → PowerSeries.coeff n b = 1 / (n : ℝ)) := by
  intro uG G F b
  have huG0 : PowerSeries.constantCoeff uG = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
  have hb_deriv : PowerSeries.derivative ℝ b = PowerSeries.X ^ N * G := by
    have huG_deriv : (1 - PowerSeries.X) * PowerSeries.derivative ℝ uG = 1 - PowerSeries.X ^ N := by
      ext n
      have huG'_c : ∀ j : ℕ, PowerSeries.coeff j (PowerSeries.derivative ℝ uG) =
          if j < N then 1 else 0 := by
        intro j
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
        by_cases hj : j < N
        · rw [if_pos hj, if_pos ⟨by omega, by omega⟩]
          have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hne]
        · rw [if_neg hj, if_neg (by omega), zero_mul]
      rw [sub_mul, one_mul, map_sub, map_sub, huG'_c n, PowerSeries.coeff_one,
        PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
      cases n with
      | zero =>
        rw [if_pos (by omega : 0 < N), PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, sub_zero, if_pos rfl,
          if_neg (by omega : (0 : ℕ) ≠ N), sub_zero]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, huG'_c n, if_neg (Nat.succ_ne_zero n), zero_sub]
        by_cases h1 : n + 1 < N
        · rw [if_pos h1, if_pos (by omega : n < N), if_neg (by omega : n + 1 ≠ N), sub_self, neg_zero]
        · by_cases h2 : n + 1 = N
          · rw [if_neg h1, if_pos (by omega : n < N), if_pos h2, zero_sub]
          · rw [if_neg h1, if_neg (by omega : ¬ n < N), if_neg h2, sub_self, neg_zero]
    have hF_deriv : PowerSeries.derivative ℝ F = - (PowerSeries.X ^ N * G) := by
      dsimp [F, G]
      rw [Derivation.leibniz, derivative_psExp huG0]
      have h1X' : PowerSeries.derivative ℝ (1 - PowerSeries.X) = -1 := by
        rw [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X, zero_sub]
      rw [h1X']
      simp only [smul_eq_mul]
      calc (1 - PowerSeries.X) * (PowerSeries.derivative ℝ uG * psExp uG) + psExp uG * -1
          = ((1 - PowerSeries.X) * PowerSeries.derivative ℝ uG) * psExp uG - psExp uG := by ring
        _ = (1 - PowerSeries.X ^ N) * psExp uG - psExp uG := by rw [huG_deriv]
        _ = -(PowerSeries.X ^ N * psExp uG) := by ring
    dsimp [b]
    rw [map_sub, Derivation.map_one_eq_zero, hF_deriv, zero_sub, neg_neg]
  have hG_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n G := by
    have hpow_nn : ∀ m n : ℕ, 0 ≤ PowerSeries.coeff n (uG ^ m) := by
      intro m
      induction m with
      | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
      | succ m ih =>
        intro n; rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_nonneg fun p _ => mul_nonneg (ih p.1) ?_
        dsimp [uG]; rw [PowerSeries.coeff_mk]; split_ifs <;> positivity
    intro n
    dsimp [G]; rw [coeff_psExp]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hpow_nn m n)
  have hb_van : ∀ n ≤ N, PowerSeries.coeff n b = 0 := by
    intro n hn
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [b, F, G, psExp_constantCoeff]
    | succ n =>
      have h1 := congrArg (PowerSeries.coeff n) hb_deriv
      rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_eq, PowerSeries.coeff_mul] at h1
      have h0 : ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.monomial N (1 : ℝ)) * PowerSeries.coeff p.2 G = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [PowerSeries.coeff_monomial, if_neg (by omega), zero_mul]
      rw [h0] at h1
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_right hne
  have hb_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n b := by
    intro n
    cases n with
    | zero => rw [hb_van 0 (Nat.zero_le N)]
    | succ n =>
      have h1 := congrArg (PowerSeries.coeff n) hb_deriv
      rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_eq, PowerSeries.coeff_mul] at h1
      have hr_nn : 0 ≤ ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.monomial N (1 : ℝ)) * PowerSeries.coeff p.2 G := by
        refine Finset.sum_nonneg fun p _ => ?_
        rw [PowerSeries.coeff_monomial]; split_ifs
        · rw [one_mul]; exact hG_nn p.2
        · rw [zero_mul]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith
  have hG_one : ∀ j ≤ N, PowerSeries.coeff j G = 1 := by
    intro j hj
    induction j with
    | zero => rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact psExp_constantCoeff uG
    | succ j ih =>
      have hFb : PowerSeries.coeff (j + 1) F = 0 := by
        have h1 := hb_van (j + 1) hj
        dsimp [b] at h1
        rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j), zero_sub, neg_eq_zero] at h1
        exact h1
      dsimp [F] at hFb
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, sub_eq_zero] at hFb
      rw [hFb, ih (by omega)]
  have hb_mid : ∀ n : ℕ, N + 1 ≤ n → n ≤ 2 * N + 1 → PowerSeries.coeff n b = 1 / (n : ℝ) := by
    intro n hlo hhi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := congrArg (PowerSeries.coeff m) hb_deriv
    rw [PowerSeries.coeff_derivative, PowerSeries.X_pow_eq, PowerSeries.coeff_mul,
      Finset.sum_eq_single (N, m - N)] at h1
    · rw [PowerSeries.coeff_monomial, if_pos rfl, one_mul, hG_one (m - N) (by omega)] at h1
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]; linarith
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ N := by intro h; apply hne; ext; exact h; omega
      rw [PowerSeries.coeff_monomial, if_neg hp1, zero_mul]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  exact ⟨huG0, hb_van, hb_nn, hb_mid⟩

private lemma renewal_Q_V_y {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ1 : β < 1)
    (b : PowerSeries ℝ)
    (hb_van : ∀ n ≤ N, PowerSeries.coeff n b = 0)
    (hb_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n b)
    (hb_mid : ∀ n : ℕ, N + 1 ≤ n → n ≤ 2 * N + 1 → PowerSeries.coeff n b = 1 / (n : ℝ))
    (hβ_dec : ∀ n > N, 2 * β ^ n < 1 / (2 * (n : ℝ)))
    (q : ℕ → ℝ)
    (hq_in : ∀ j, N + 1 ≤ j → j ≤ 2 * N + 1 → β ^ j < q j ∧ q j < 2 * β ^ j)
    (hq_out : ∀ j, ¬ (N + 1 ≤ j ∧ j ≤ 2 * N + 1) → q j = 0) :
    let Q : ℝ[X] := ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), Polynomial.C (q j) * Polynomial.X ^ j
    let V : PowerSeries ℝ := (b - (Q : PowerSeries ℝ)) * polyInvOne (1 - Q)
    (∀ j, Q.coeff j = q j) ∧
    (Q.eval 0 = 0) ∧
    (∀ n, 0 ≤ PowerSeries.coeff n V) ∧
    (∀ n ≤ N, PowerSeries.coeff n V = 0) ∧
    (∀ s > N, β ^ s ≤ PowerSeries.coeff s V) ∧
    (∀ s > N, ∀ n ≥ s, β ^ s * PowerSeries.coeff (n - s) V ≤ PowerSeries.coeff n V) ∧
    ∃ y : ℝ, 1 < y ∧ y < β⁻¹ ∧ Q.eval y = 1 ∧ 0 < Q.derivative.eval y ∧
      (∀ z : ℂ, ((1 - Q).map (algebraMap ℝ ℂ)).eval z = 0 → z ≠ (y : ℂ) → y < ‖z‖) := by
  intro Q V
  have hQ_coeff : ∀ j : ℕ, Q.coeff j = q j := by
    intro j
    dsimp [Q]; rw [Polynomial.finsetSum_coeff]
    by_cases hj : N + 1 ≤ j ∧ j ≤ 2 * N + 1
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hij; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hij), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr hj) h
    · rw [hq_out j hj, Finset.sum_eq_zero]
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ Finset.mem_Icc.mp hi)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  have hQ0 : Q.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff 0, hq_out 0 (by omega)]
  have h1Q0 : (1 - Q).eval 0 = 1 := by simp [hQ0]
  have hbQ_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (b - (Q : PowerSeries ℝ)) := by
    intro n
    rw [map_sub, Polynomial.coeff_coe, hQ_coeff n]
    by_cases hn : N + 1 ≤ n ∧ n ≤ 2 * N + 1
    · rw [hb_mid n hn.1 hn.2]
      have h1 := (hq_in n hn.1 hn.2).2
      have h2 := hβ_dec n (by omega)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hhalf : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) :=
        one_div_lt_one_div_of_lt hn_pos (by linarith)
      linarith
    · rw [hq_out n hn, sub_zero]; exact hb_nn n
  have hbQ_mid : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N + 1 →
      β ^ j < PowerSeries.coeff j (b - (Q : PowerSeries ℝ)) := by
    intro j h1 h2
    rw [map_sub, Polynomial.coeff_coe, hQ_coeff j, hb_mid j h1 h2]
    have hq_lt := (hq_in j h1 h2).2
    have hdecay := hβ_dec j (by omega)
    have h4 : 4 * β ^ j < 1 / (j : ℝ) := by
      have : 1 / (2 * (j : ℝ)) = (1 / (j : ℝ)) / 2 := by ring
      linarith
    have hβj_pos : 0 < β ^ j := pow_pos hβ_pos j
    linarith
  have hV_rec : V = (b - (Q : PowerSeries ℝ)) + (Q : PowerSeries ℝ) * V := by
    have hmul : ((1 - Q : ℝ[X]) : PowerSeries ℝ) * V = b - (Q : PowerSeries ℝ) := by
      dsimp [V]
      calc ((1 - Q : ℝ[X]) : PowerSeries ℝ) * ((b - (Q : PowerSeries ℝ)) * polyInvOne (1 - Q))
          = (b - (Q : PowerSeries ℝ)) * (((1 - Q : ℝ[X]) : PowerSeries ℝ) * polyInvOne (1 - Q)) := by ring
        _ = b - (Q : PowerSeries ℝ) := by rw [poly_mul_polyInvOne h1Q0, mul_one]
    rw [Polynomial.coe_sub, Polynomial.coe_one, sub_mul, one_mul] at hmul
    linear_combination hmul
  have hV_nn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n V := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      conv_rhs => rw [hV_rec]
      rw [map_add, PowerSeries.coeff_mul]
      refine add_nonneg (hbQ_nn n) (Finset.sum_nonneg fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      rw [Polynomial.coeff_coe, hQ_coeff p.1]
      by_cases hp1 : N + 1 ≤ p.1 ∧ p.1 ≤ 2 * N + 1
      · exact mul_nonneg (lt_trans (pow_pos hβ_pos p.1) (hq_in p.1 hp1.1 hp1.2).1).le (ih p.2 (by omega))
      · rw [hq_out p.1 hp1, zero_mul]
  have hV_van : ∀ n ≤ N, PowerSeries.coeff n V = 0 := by
    intro n hn
    conv_lhs => rw [hV_rec]
    rw [map_add, map_sub, hb_van n hn, Polynomial.coeff_coe, hQ_coeff n, hq_out n (by omega),
      sub_self, zero_add, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [Polynomial.coeff_coe, hQ_coeff p.1, hq_out p.1 (by omega), zero_mul]
  have hV_step : ∀ (j n : ℕ), N + 1 ≤ j → j ≤ 2 * N + 1 → j ≤ n →
      β ^ j * PowerSeries.coeff (n - j) V ≤ PowerSeries.coeff n V := by
    intro j n hj1 hj2 hjn
    conv_rhs => rw [hV_rec, map_add, PowerSeries.coeff_mul]
    have hmem : (j, n - j) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
    have hterm_le : q j * PowerSeries.coeff (n - j) V ≤
        ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 (Q : PowerSeries ℝ) * PowerSeries.coeff p.2 V := by
      have hle := Finset.single_le_sum (f := fun p : ℕ × ℕ =>
          PowerSeries.coeff p.1 (Q : PowerSeries ℝ) * PowerSeries.coeff p.2 V)
        (fun p _ => by
          rw [Polynomial.coeff_coe, hQ_coeff p.1]
          by_cases hp1 : N + 1 ≤ p.1 ∧ p.1 ≤ 2 * N + 1
          · exact mul_nonneg (lt_trans (pow_pos hβ_pos p.1) (hq_in p.1 hp1.1 hp1.2).1).le (hV_nn p.2)
          · rw [hq_out p.1 hp1, zero_mul]) hmem
      simpa [Polynomial.coeff_coe, hQ_coeff j] using hle
    have h1 : β ^ j * PowerSeries.coeff (n - j) V ≤ q j * PowerSeries.coeff (n - j) V :=
      mul_le_mul_of_nonneg_right (hq_in j hj1 hj2).1.le (hV_nn (n - j))
    linarith [hbQ_nn n]
  have hV_seed : ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N + 1 → β ^ j ≤ PowerSeries.coeff j V := by
    intro j hj1 hj2
    conv_rhs => rw [hV_rec]
    rw [map_add]
    have hQV_nn : 0 ≤ PowerSeries.coeff j ((Q : PowerSeries ℝ) * V) := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_nonneg fun p _ => ?_
      rw [Polynomial.coeff_coe, hQ_coeff p.1]
      by_cases hp1 : N + 1 ≤ p.1 ∧ p.1 ≤ 2 * N + 1
      · exact mul_nonneg (lt_trans (pow_pos hβ_pos p.1) (hq_in p.1 hp1.1 hp1.2).1).le (hV_nn p.2)
      · rw [hq_out p.1 hp1, zero_mul]
    linarith [hbQ_mid j hj1 hj2]
  have hV_lb : ∀ s : ℕ, N < s → β ^ s ≤ PowerSeries.coeff s V := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      by_cases hle : s ≤ 2 * N + 1
      · exact hV_seed s (by omega) hle
      · have hstep := hV_step (N + 1) s le_rfl (by omega) (by omega)
        have hrec := ih (s - (N + 1)) (by omega) (by omega)
        calc β ^ s = β ^ (N + 1) * β ^ (s - (N + 1)) := by
                rw [← pow_add, show N + 1 + (s - (N + 1)) = s by omega]
          _ ≤ β ^ (N + 1) * PowerSeries.coeff (s - (N + 1)) V :=
                mul_le_mul_of_nonneg_left hrec (pow_nonneg hβ_pos.le _)
          _ ≤ PowerSeries.coeff s V := hstep
  have hV_shift : ∀ s : ℕ, N < s → ∀ n : ℕ, s ≤ n →
      β ^ s * PowerSeries.coeff (n - s) V ≤ PowerSeries.coeff n V := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs n hsn
      by_cases hle : s ≤ 2 * N + 1
      · exact hV_step s n (by omega) hle hsn
      · have hstep := hV_step (N + 1) n le_rfl (by omega) (by omega)
        have hrec := ih (s - (N + 1)) (by omega) (by omega) (n - (N + 1)) (by omega)
        have hsub : n - (N + 1) - (s - (N + 1)) = n - s := by omega
        rw [hsub] at hrec
        calc β ^ s * PowerSeries.coeff (n - s) V
            = β ^ (N + 1) * (β ^ (s - (N + 1)) * PowerSeries.coeff (n - s) V) := by
                rw [← mul_assoc, ← pow_add, show N + 1 + (s - (N + 1)) = s by omega]
          _ ≤ β ^ (N + 1) * PowerSeries.coeff (n - (N + 1)) V :=
                mul_le_mul_of_nonneg_left hrec (pow_nonneg hβ_pos.le _)
          _ ≤ PowerSeries.coeff n V := hstep
  have hQ_at1 : Q.eval 1 < 1 := by
    dsimp [Q]; rw [Polynomial.eval_finsetSum]
    have hle : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), (Polynomial.C (q j) * Polynomial.X ^ j).eval 1 <
        ∑ _j ∈ Finset.Icc (N + 1) (2 * N + 1), 1 / (2 * ((N + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr (by omega)) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
      have h1 := (hq_in j hj.1 hj.2).2
      have h2 := hβ_dec j (by omega)
      have h3 : 1 / (2 * (j : ℝ)) ≤ 1 / (2 * ((N + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by
          have : ((N + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
          linarith)
      linarith
    rw [Finset.sum_const, Nat.card_Icc, show 2 * N + 1 + 1 - (N + 1) = N + 1 by omega, nsmul_eq_mul] at hle
    have hhalf : ((N + 1 : ℕ) : ℝ) * (1 / (2 * ((N + 1 : ℕ) : ℝ))) = 1 / 2 := by
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  have hQ_at_βinv : 1 < Q.eval β⁻¹ := by
    dsimp [Q]; rw [Polynomial.eval_finsetSum]
    have hgt : ∑ _j ∈ Finset.Icc (N + 1) (2 * N + 1), (1 : ℝ) <
        ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), (Polynomial.C (q j) * Polynomial.X ^ j).eval β⁻¹ := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr (by omega)) fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h1 := (hq_in j hj.1 hj.2).1
      rw [inv_pow]
      have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr (pow_pos hβ_pos j))
      rwa [mul_inv_cancel₀ (pow_pos hβ_pos j).ne'] at h2
    rw [Finset.sum_const, Nat.card_Icc, show 2 * N + 1 + 1 - (N + 1) = N + 1 by omega,
      nsmul_eq_mul, mul_one] at hgt
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
    linarith
  have hy_ex : ∃ y : ℝ, 1 < y ∧ y < β⁻¹ ∧ Q.eval y = 1 := by
    have h1_lt : (1 : ℝ) < β⁻¹ := (one_lt_inv₀ hβ_pos).mpr hβ1
    have hmem : (1 : ℝ) ∈ Set.Icc (Q.eval 1) (Q.eval β⁻¹) := ⟨hQ_at1.le, hQ_at_βinv.le⟩
    rcases intermediate_value_Icc h1_lt.le Q.continuous.continuousOn hmem with ⟨y, ⟨hy1, hy2⟩, hQy⟩
    have hy1' : 1 < y := lt_of_le_of_ne hy1 (fun h => by subst h; linarith)
    have hy2' : y < β⁻¹ := lt_of_le_of_ne hy2 (fun h => by subst h; linarith)
    exact ⟨y, hy1', hy2', hQy⟩
  rcases hy_ex with ⟨y, hy1, hy_lt_βinv, hQy⟩
  have hy_pos : 0 < y := by linarith
  have hQ'_pos : 0 < Q.derivative.eval y := by
    dsimp [Q]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_pos (fun j hj => ?_) (Finset.nonempty_Icc.mpr (by omega))
    rw [Finset.mem_Icc] at hj
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hqpos : 0 < q j := lt_trans (pow_pos hβ_pos j) (hq_in j hj.1 hj.2).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h1Q_dom : ∀ z : ℂ, ((1 - Q).map (algebraMap ℝ ℂ)).eval z = 0 → z ≠ (y : ℂ) → y < ‖z‖ := by
    intro z hz hzne
    have hQz : (Q.map (algebraMap ℝ ℂ)).eval z = 1 := by
      rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_one] at hz
      exact (sub_eq_zero.mp hz).symm
    have hQz_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), ((q j : ℝ) : ℂ) * z ^ j = 1 := by
      dsimp [Q] at hQz
      rw [Polynomial.map_sum, Polynomial.eval_finsetSum] at hQz
      simpa [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X] using hQz
    by_contra hle
    push Not at hle
    have hnorm_le : ‖∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), ((q j : ℝ) : ℂ) * z ^ j‖ ≤
        ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * ‖z‖ ^ j := by
      calc ‖∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), ((q j : ℝ) : ℂ) * z ^ j‖
          ≤ ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), ‖((q j : ℝ) : ℂ) * z ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * ‖z‖ ^ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Icc] at hj
              have hqpos : 0 < q j := lt_trans (pow_pos hβ_pos j) (hq_in j hj.1 hj.2).1
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hqpos.le]
    have hQy_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * y ^ j = 1 := by
      dsimp [Q] at hQy
      rw [Polynomial.eval_finsetSum] at hQy
      simpa using hQy
    by_cases hlt : ‖z‖ < y
    · have hstrict : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * ‖z‖ ^ j <
          ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * y ^ j := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr (by omega)) fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have hqpos : 0 < q j := lt_trans (pow_pos hβ_pos j) (hq_in j hj.1 hj.2).1
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg z) (by omega)) hqpos
      rw [hQz_sum, norm_one] at hnorm_le
      linarith
    · have hnorm_eq : ‖z‖ = y := le_antisymm hle (not_lt.mp hlt)
      have hre_sum : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * (y ^ j - (z ^ j).re) = 0 := by
        have hre1 : (∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), ((q j : ℝ) : ℂ) * z ^ j).re = 1 := by
          rw [hQz_sum, Complex.one_re]
        rw [Complex.re_sum] at hre1
        have hre2 : ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), q j * (z ^ j).re = 1 := by
          simpa [Complex.mul_re] using hre1
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hQy_sum, hre2, sub_self]
      have hre_eq : ∀ j ∈ Finset.Icc (N + 1) (2 * N + 1), (z ^ j).re = y ^ j := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by
          rw [Finset.mem_Icc] at hj
          have hqpos : 0 < q j := lt_trans (pow_pos hβ_pos j) (hq_in j hj.1 hj.2).1
          have hle_re : (z ^ j).re ≤ y ^ j := by
            calc (z ^ j).re ≤ ‖z ^ j‖ := Complex.re_le_norm _
              _ = y ^ j := by rw [norm_pow, hnorm_eq]
          exact mul_nonneg hqpos.le (sub_nonneg.mpr hle_re))).mp hre_sum
        intro j hj
        have hqj0 := h0 j hj
        rw [Finset.mem_Icc] at hj
        have hqpos : 0 < q j := lt_trans (pow_pos hβ_pos j) (hq_in j hj.1 hj.2).1
        have hsub0 : y ^ j - (z ^ j).re = 0 := (mul_eq_zero.mp hqj0).resolve_left hqpos.ne'
        linarith
      have hpow_eq : ∀ j ∈ Finset.Icc (N + 1) (2 * N + 1), z ^ j = ((y ^ j : ℝ) : ℂ) := by
        intro j hj
        have hre := hre_eq j hj
        have hnsq : (z ^ j).re ^ 2 + (z ^ j).im ^ 2 = (y ^ j) ^ 2 := by
          have h1 := Complex.sq_norm (z ^ j)
          rw [Complex.normSq_apply, norm_pow, hnorm_eq] at h1
          nlinarith
        have him_sq : (z ^ j).im ^ 2 = 0 := by rw [hre] at hnsq; linarith
        have him0 : (z ^ j).im = 0 := sq_eq_zero_iff.mp him_sq
        apply Complex.ext
        · rw [Complex.ofReal_re]; exact hre
        · rw [Complex.ofReal_im]; exact him0
      have h1 := hpow_eq (N + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have h2 := hpow_eq (N + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [pow_succ, h1] at h2
      have hy_pow_ne : ((y ^ (N + 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_pos hy_pos _).ne'
      have hzy : z = (y : ℂ) := by
        apply mul_left_cancel₀ hy_pow_ne
        rw [h2]; push_cast; rw [pow_succ]
      exact hzne hzy
  exact ⟨hQ_coeff, hQ0, hV_nn, hV_van, hV_lb, hV_shift, y, hy1, hy_lt_βinv, hQy, hQ'_pos, h1Q_dom⟩

private lemma renewal_thresholds {a β η : ℝ} (k : ℕ)
    (ha0 : 0 ≤ a) (haβ : a < β) (hβ1 : β < 1) (hη_lt_β2 : η < β ^ 2) :
    (∃ N₁ : ℕ, ∀ N ≥ N₁,
      Real.exp (∑' n : ℕ, if n ≤ N then (0 : ℝ) else
        (((k : ℝ) * (a / β) ^ n) + ((k : ℝ) * (Real.sqrt η / β) ^ n))) - 1 < 1 / 4) ∧
    (∃ N₂ : ℕ, ∀ n > N₂, 2 * β ^ n < 1 / (2 * (n : ℝ))) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt ha0 haβ
  have hsqrt_η_lt_β : Real.sqrt η < β := by
    rw [Real.sqrt_lt' hβ_pos]; exact hη_lt_β2
  constructor
  · have h1 : Summable (fun n : ℕ => (k : ℝ) * (a / β) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg ha0 hβ_pos.le) ((div_lt_one hβ_pos).mpr haβ)).mul_left _
    have h2 : Summable (fun n : ℕ => (k : ℝ) * (Real.sqrt η / β) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg (Real.sqrt_nonneg η) hβ_pos.le)
        ((div_lt_one hβ_pos).mpr hsqrt_η_lt_β)).mul_left _
    have hsum := h1.add h2
    have htend : Tendsto (fun N : ℕ =>
        ∑' n : ℕ, if n ≤ N then (0 : ℝ) else ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n))
        atTop (nhds 0) := by
      have hsub : ∀ N : ℕ, (∑' n : ℕ, if n ≤ N then (0 : ℝ) else
          ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) =
          (∑' n : ℕ, ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) -
          ∑ n ∈ Finset.range (N + 1), ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n) := by
        intro N
        have hsplit := hsum.sum_add_tsum_nat_add (N + 1)
        have hshift : (∑' n : ℕ, if n ≤ N then (0 : ℝ) else
            ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) =
            ∑' n : ℕ, ((k : ℝ) * (a / β) ^ (n + (N + 1)) + (k : ℝ) * (Real.sqrt η / β) ^ (n + (N + 1))) := by
          have hfin_sum : Summable (fun n : ℕ => if n ≤ N then (0 : ℝ) else
              ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) := by
            refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
              split_ifs; positivity; exact le_rfl) hsum
          have h := hfin_sum.sum_add_tsum_nat_add (N + 1)
          have hz : ∑ i ∈ Finset.range (N + 1), (if i ≤ N then (0 : ℝ) else
              ((k : ℝ) * (a / β) ^ i + (k : ℝ) * (Real.sqrt η / β) ^ i)) = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [if_pos (by rw [Finset.mem_range] at hi; omega)]
          rw [hz, zero_add] at h
          rw [← h]
          refine tsum_congr fun i => by rw [if_neg (by omega)]
        rw [hshift]; linarith
      simp_rw [hsub]
      have hconv := hsum.hasSum.tendsto_sum_nat
      have hcomp := hconv.comp (tendsto_add_atTop_nat 1)
      have hlim : Tendsto (fun x : ℕ =>
          (∑' n : ℕ, ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) -
          ∑ n ∈ Finset.range (x + 1), ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n))
          atTop (nhds ((∑' n : ℕ, ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) -
            (∑' n : ℕ, ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)))) :=
        tendsto_const_nhds.sub hcomp
      simpa [sub_self] using hlim
    have hexp_tend : Tendsto (fun N : ℕ =>
        Real.exp (∑' n : ℕ, if n ≤ N then (0 : ℝ) else
          ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) - 1) atTop (nhds 0) := by
      simpa using (Real.continuous_exp.tendsto 0 |>.comp htend).sub_const 1
    rw [Metric.tendsto_atTop] at hexp_tend
    rcases hexp_tend (1 / 4) (by norm_num) with ⟨N₁, hN₁⟩
    refine ⟨N₁, fun N hN => ?_⟩
    have hlt := hN₁ N hN
    rw [Real.dist_eq, sub_zero] at hlt
    exact lt_of_le_of_lt (le_abs_self _) hlt
  · let ε : ℝ := β⁻¹ - 1
    have hε : 0 < ε := sub_pos.mpr ((one_lt_inv₀ hβ_pos).mpr hβ1)
    have h1β : β⁻¹ = 1 + ε := by dsimp [ε]; ring
    have hquad : ∀ n : ℕ, 2 ≤ n → ((n : ℝ) * ((n : ℝ) - 1) / 2) * ε ^ 2 ≤ (β⁻¹) ^ n := by
      intro n hn2
      rw [show β⁻¹ = ε + 1 by linarith, add_pow]
      have h2le : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun i => ε ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ))
        (fun i _ => by positivity) h2le
      have hch2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have hdiv : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
        have h1 : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdiv
        have h2 : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        linarith
      simp only [one_pow, mul_one] at hle ⊢
      rw [hch2] at hle
      linarith
    refine ⟨Nat.ceil (8 / ε ^ 2) + 2, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : 8 / ε ^ 2 + 1 < (n : ℝ) := by
      have h1 : 8 / ε ^ 2 ≤ (Nat.ceil (8 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil (8 / ε ^ 2) + 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn
      push_cast at h2; linarith
    have h4n_lt : 4 * (n : ℝ) < (β⁻¹) ^ n := by
      have hq := hquad n (by omega)
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have h1 : 8 < ((n : ℝ) - 1) * ε ^ 2 := by
        have := (div_lt_iff₀ hε2).mp (by linarith : 8 / ε ^ 2 < (n : ℝ) - 1)
        linarith
      nlinarith
    have hβn_pos : 0 < β ^ n := pow_pos hβ_pos n
    rw [inv_pow] at h4n_lt
    rw [lt_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
    have : 2 * β ^ n * (2 * (n : ℝ)) = 4 * (n : ℝ) * β ^ n := by ring
    rw [this]
    have h1 := mul_lt_mul_of_pos_right h4n_lt hβn_pos
    rwa [inv_mul_cancel₀ hβn_pos.ne'] at h1

/-! ### Proposition 2.1 (`prop:scalar-renewal`) -/

/-- Output package of **Proposition 2.1 (`prop:scalar-renewal`)**. -/
structure ScalarRenewalData (S : Subring ℝ) {l : ℕ} (B : Matrix (Fin l) (Fin l) S)
    (ρ β : ℝ) (N₀ : ℕ) where
  N : ℕ
  hN : N₀ ≤ N
  m : ℕ
  hm : 1 ≤ m
  h : Fin m → S[X]
  h_eval_zero : ∀ i, (h i).eval 0 = 0
  h_nonneg : ∀ i n, (0 : ℝ) ≤ ((h i).coeff n : ℝ)
  h_short_monomial : ∀ i : Fin m, i.val + 1 < m →
    ∃ d : ℕ, 1 ≤ d ∧ ∃ c : S, (0 : ℝ) < (c : ℝ) ∧ h i = Polynomial.C c * Polynomial.X ^ d
  h_last_support : ∀ n : ℕ,
    (0 : ℝ) < ((h ⟨m - 1, by omega⟩).coeff n : ℝ) ↔ N + 1 ≤ n ∧ n ≤ 2 * N + 1
  δ : ℝ
  hδ_lo : 1 / ρ < δ
  hδ_hi : δ < 1 / (ρ * β)
  D_eval_δ : ((prefixProd h m).map (algebraMap S ℝ)).eval δ = 0
  D_deriv_δ_ne : ((prefixProd h m).map (algebraMap S ℝ)).derivative.eval δ ≠ 0
  D_dominant_root : ∀ z : ℂ,
    (((prefixProd h m).map (algebraMap S ℝ)).map (algebraMap ℝ ℂ)).eval z = 0 →
    z ≠ (δ : ℂ) → δ < ‖z‖
  R_star_vanish : ∀ n ≤ N,
    PowerSeries.coeff n (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd h m)) = 0
  R_star_pos : ∀ n > N,
    (0 : ℝ) < ((PowerSeries.coeff n (1 - (revCharPoly B : PowerSeries S) *
      polyInvOne (prefixProd h m)) : S) : ℝ)
  D_inv_bound : ∃ C > 0, ∀ n : ℕ,
    |PowerSeries.coeff n (polyInvOne ((prefixProd h m).map (algebraMap S ℝ)))| ≤ C * (δ⁻¹) ^ n
  prefix_limit : ∀ j : ℕ, j < m → ∃ c > 0,
    Tendsto (fun n : ℕ =>
      ((PowerSeries.coeff n ((prefixProd h j : PowerSeries S) *
        (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd h m))) : S) : ℝ) / (δ⁻¹) ^ n)
      atTop (nhds c)

/-- Shared renewal assembly from the prefix product `H`. -/
private lemma build_scalar_renewal_from_prefix {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) {ρ a β η : ℝ} (k N₀ : ℕ)
    (hρ : 0 < ρ) (ha0 : 0 ≤ a) (haβ : a < β) (hβ1 : β < 1)
    (hη_pos : 0 < η) (hη_lt_β2 : η < β ^ 2)
    (hs_lim : ∀ n : ℕ, 1 ≤ n → |normTrace B ρ n - 1| ≤ ((k - 1 : ℕ) : ℝ) * a ^ n)
    (hf_exp : (scaledRevCharPoly B ρ : PowerSeries ℝ) =
      psExp (PowerSeries.mk fun n => if n = 0 then 0 else - normTrace B ρ n / (n : ℝ)))
    (hf_neg : ∀ y : ℝ, 1 < y → a * y < 1 → (scaledRevCharPoly B ρ).eval y < 0)
    (hprefix : ∀ N : ℕ, ∃ ws : List (ℕ × ℝ),
      (∀ p ∈ ws, 1 ≤ p.1 ∧ p.1 ≤ N ∧ 0 < p.2 ∧ p.2 ≤ η ^ p.1 ∧ p.2 * ρ ^ p.1 ∈ S) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → prefixLogCoeff ws n = normTrace B ρ n) ∧
      (∀ n : ℕ, N < n → prefixLogCoeff ws n ≤ (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n))
    (hQ_pick : ∃ N_Q : ℕ, ∀ N ≥ N_Q, ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N + 1 →
      ∃ Qj : ℝ, β ^ j < Qj ∧ Qj < 2 * β ^ j ∧ Qj * ρ ^ j ∈ S) :
    Nonempty (ScalarRenewalData S B ρ β N₀) := by
  have hβ_pos : 0 < β := lt_of_le_of_lt ha0 haβ
  have hsqrt_η_lt_β : Real.sqrt η < β := by
    rw [Real.sqrt_lt' hβ_pos]; exact hη_lt_β2
  rcases renewal_thresholds k ha0 haβ hβ1 hη_lt_β2 with ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩
  rcases hQ_pick with ⟨N_Q, hN_Q⟩
  let N : ℕ := max (max N₀ N_Q) (max (max N₁ N₂) 1)
  rcases hprefix N with ⟨ws, hws_prop, hws_match, hws_tail⟩
  have hpos_ws : ∀ p ∈ ws, 1 ≤ p.1 := fun p hp => (hws_prop p hp).1
  -- Construct `G, F, b` via `renewal_G_F_b`:
  let uG : PowerSeries ℝ := PowerSeries.mk fun n => if 1 ≤ n ∧ n ≤ N then (1 : ℝ) / (n : ℝ) else 0
  let G : PowerSeries ℝ := psExp uG
  let F : PowerSeries ℝ := (1 - PowerSeries.X) * G
  let b : PowerSeries ℝ := 1 - F
  rcases renewal_G_F_b N (by omega) with ⟨huG0, hb_van, hb_nn, hb_mid⟩
  -- Error series `uE`, `e = psExp uE - 1`:
  let uE : PowerSeries ℝ := PowerSeries.mk fun n =>
    if n ≤ N then 0 else - (normTrace B ρ n - 1 - prefixLogCoeff ws n) / (n : ℝ)
  have huE0 : PowerSeries.constantCoeff uE = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
  let e : PowerSeries ℝ := psExp uE - 1
  have he_van : ∀ n ≤ N, PowerSeries.coeff n e = 0 :=
    fun n hn => psExp_vanish_tail (N := N) (fun j hj => by simp [uE, hj]) hn
  have hf_eq_HFe : (scaledRevCharPoly B ρ : PowerSeries ℝ) =
      (prefixPolyR ws : PowerSeries ℝ) * F * (1 + e) := by
    have h1e : 1 + e = psExp uE := by dsimp [e]; ring
    have h1X : (1 - PowerSeries.X : PowerSeries ℝ) = psExp (psLogOneSub 1 1) := by
      simpa using (psExp_psLogOneSub (1 : ℝ) le_rfl).symm
    have hF_exp : F = psExp (psLogOneSub 1 1 + uG) := by
      dsimp [F, G]; rw [h1X, psExp_add (psLogOneSub_constantCoeff 1 1) huG0]
    have huH0 : PowerSeries.constantCoeff (PowerSeries.mk fun n =>
        if n = 0 then (0 : ℝ) else - prefixLogCoeff ws n / (n : ℝ)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    have huG0' : PowerSeries.constantCoeff uG = 0 := huG0
    have huF0 : PowerSeries.constantCoeff (psLogOneSub 1 1 + uG) = 0 := by
      rw [map_add, psLogOneSub_constantCoeff, huG0', add_zero]
    rw [h1e, prefixPolyR_eq_psExp ws hpos_ws, hF_exp, ← psExp_add huH0 huF0,
      ← psExp_add (by simp [huH0, huF0]) huE0, hf_exp]
    congr 1
    ext n
    simp only [map_add, PowerSeries.coeff_mk, psLogOneSub, uG, uE]
    cases n with
    | zero => simp
    | succ n =>
      have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hne, ↓reduceIte, one_dvd, Nat.div_one, one_pow, true_and]
      rw [if_pos hne]
      by_cases hle : n + 1 ≤ N
      · rw [if_pos ⟨Nat.succ_pos n, hle⟩, if_pos hle,
          hws_match (n + 1) (Nat.succ_pos n) hle]
        ring
      · rw [if_neg (fun h => hle h.2), if_neg hle]
        ring
  have hβinv_nn : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ_pos.le
  have huE_wn_le : HasWeightedNorm β⁻¹ uE ∧
      weightedNorm β⁻¹ uE ≤ ∑' n : ℕ, if n ≤ N then (0 : ℝ) else
        ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n) := by
    have hmaj_sum : Summable (fun n : ℕ => if n ≤ N then (0 : ℝ) else
        ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) := by
      have h1 : Summable (fun n : ℕ => (k : ℝ) * (a / β) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg ha0 hβ_pos.le) ((div_lt_one hβ_pos).mpr haβ)).mul_left _
      have h2 : Summable (fun n : ℕ => (k : ℝ) * (Real.sqrt η / β) ^ n) :=
        (summable_geometric_of_lt_one (div_nonneg (Real.sqrt_nonneg η) hβ_pos.le)
          ((div_lt_one hβ_pos).mpr hsqrt_η_lt_β)).mul_left _
      exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs; positivity; exact le_rfl) (h1.add h2)
    have hpt : ∀ n : ℕ, ‖PowerSeries.coeff n uE‖ * β⁻¹ ^ n ≤
        if n ≤ N then (0 : ℝ) else ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n) := by
      intro n
      dsimp [uE]; rw [PowerSeries.coeff_mk]
      by_cases hle : n ≤ N
      · simp [hle]
      · have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_pos (Nat.cast_pos.mpr (by omega : 0 < n))
        rw [if_neg hle, if_neg hle, abs_div, abs_neg, hn_abs]
        have hcn_nn : 0 ≤ prefixLogCoeff ws n := by
          unfold prefixLogCoeff
          refine List.sum_nonneg fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨p, hpws, rfl⟩
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hws_prop p hpws).2.2.1.le _)
          · exact le_rfl
        have htri : |normTrace B ρ n - 1 - prefixLogCoeff ws n| ≤
            ((k : ℝ) * a ^ n) + ((k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n) := by
          calc |normTrace B ρ n - 1 - prefixLogCoeff ws n|
              ≤ |normTrace B ρ n - 1| + |prefixLogCoeff ws n| := abs_sub _ _
            _ ≤ ((k - 1 : ℕ) : ℝ) * a ^ n + (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n := by
                  rw [abs_of_nonneg hcn_nn]
                  exact add_le_add (hs_lim n (by omega)) (hws_tail n (by omega))
            _ ≤ (k : ℝ) * a ^ n + (k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n := by
                  have hkm : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
                  gcongr
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        calc |normTrace B ρ n - 1 - prefixLogCoeff ws n| / (n : ℝ) * β⁻¹ ^ n
            ≤ (((k : ℝ) * a ^ n) + ((k : ℝ) * (n : ℝ) * (Real.sqrt η) ^ n)) / (n : ℝ) * β⁻¹ ^ n :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htri hn_pos.le) (pow_nonneg hβinv_nn n)
          _ = ((k : ℝ) * (a / β) ^ n) / (n : ℝ) + (k : ℝ) * (Real.sqrt η / β) ^ n := by
                rw [add_div, add_mul, div_pow, div_pow]
                have h1 : (k : ℝ) * a ^ n / (n : ℝ) * β⁻¹ ^ n = (k : ℝ) * (a ^ n / β ^ n) / (n : ℝ) := by
                  rw [inv_pow]; field_simp [hn_pos.ne', (pow_pos hβ_pos n).ne']
                have h2 : (k : ℝ) * (n : ℝ) * Real.sqrt η ^ n / (n : ℝ) * β⁻¹ ^ n =
                    (k : ℝ) * (Real.sqrt η ^ n / β ^ n) := by
                  rw [inv_pow]; field_simp [hn_pos.ne', (pow_pos hβ_pos n).ne']
                rw [h1, h2]
          _ ≤ (k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n := by
                have hdiv_le : ((k : ℝ) * (a / β) ^ n) / (n : ℝ) ≤ (k : ℝ) * (a / β) ^ n :=
                  div_le_self (by positivity) hn_ge1
                linarith
    have hsum_uE : HasWeightedNorm β⁻¹ uE :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hβinv_nn n))
        hpt hmaj_sum
    exact ⟨hsum_uE, hsum_uE.tsum_le_tsum hpt hmaj_sum⟩
  have he_wn := hasWeightedNorm_psExp_sub_one hβinv_nn huE0 huE_wn_le.1
  have he_lt : weightedNorm β⁻¹ e < 1 / 4 := by
    calc weightedNorm β⁻¹ e
        ≤ Real.exp (weightedNorm β⁻¹ uE) - 1 := he_wn.2
      _ ≤ Real.exp (∑' n : ℕ, if n ≤ N then (0 : ℝ) else
            ((k : ℝ) * (a / β) ^ n + (k : ℝ) * (Real.sqrt η / β) ^ n)) - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr huE_wn_le.2) 1
      _ < 1 / 4 := hN₁ N (by omega)
  -- Pick `q` on `I_N = {N+1, ..., 2N+1}` and construct `Q, V, y` via `renewal_Q_V_y`!
  have hQ_ex : ∃ q : ℕ → ℝ,
      (∀ j, N + 1 ≤ j → j ≤ 2 * N + 1 → β ^ j < q j ∧ q j < 2 * β ^ j ∧ q j * ρ ^ j ∈ S) ∧
      (∀ j, ¬ (N + 1 ≤ j ∧ j ≤ 2 * N + 1) → q j = 0) := by
    choose q_raw hq_raw using fun j : {j : ℕ // N + 1 ≤ j ∧ j ≤ 2 * N + 1} =>
      hN_Q N (by omega) j.1 j.2.1 j.2.2
    refine ⟨fun j => if h : N + 1 ≤ j ∧ j ≤ 2 * N + 1 then q_raw ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j h1 h2; simp only [dif_pos (And.intro h1 h2)]; exact hq_raw ⟨j, h1, h2⟩
    · intro j h; exact dif_neg h
  rcases hQ_ex with ⟨q, hq_in, hq_out⟩
  let Q : ℝ[X] := ∑ j ∈ Finset.Icc (N + 1) (2 * N + 1), Polynomial.C (q j) * Polynomial.X ^ j
  let V : PowerSeries ℝ := (b - (Q : PowerSeries ℝ)) * polyInvOne (1 - Q)
  rcases renewal_Q_V_y (by omega : 1 ≤ N) hβ_pos hβ1 b hb_van hb_nn hb_mid (fun n hn => hN₂ n (by omega))
    q (fun j h1 h2 => ⟨(hq_in j h1 h2).1, (hq_in j h1 h2).2.1⟩) hq_out with
    ⟨hQ_coeff, hQ0, hV_nn, hV_van, hV_lb, hV_shift, y, hy1, hy_lt_βinv, hQy, hQ'_pos, h1Q_dom⟩
  have h1Q0 : (1 - Q).eval 0 = 1 := by
    dsimp [Q]; rw [Polynomial.eval_sub, Polynomial.eval_one, hQ0, sub_zero]
  have hy_pos : 0 < y := by linarith
  -- Return series `R_x = 1 - f / (H * (1 - Q)) = V - e + V * e`:
  let D_x : ℝ[X] := prefixPolyR ws * (1 - Q)
  have hH0 : (prefixPolyR ws).eval 0 = 1 := prefixPolyR_eval_zero ws hpos_ws
  have hDx0 : D_x.eval 0 = 1 := by simp [D_x, hH0, h1Q0]
  let R_x : PowerSeries ℝ := 1 - (scaledRevCharPoly B ρ : PowerSeries ℝ) * polyInvOne D_x
  have hRx_eq : R_x = V - e + V * e := by
    have hFQ : F * polyInvOne (1 - Q) = 1 - V := by
      dsimp [V, b]
      have h1 : (1 - F - (Q : PowerSeries ℝ)) = ((1 - Q : ℝ[X]) : PowerSeries ℝ) - F := by
        rw [Polynomial.coe_sub, Polynomial.coe_one]; ring
      rw [h1, sub_mul, poly_mul_polyInvOne h1Q0]; ring
    dsimp [R_x, D_x]
    rw [polyInvOne_mul hH0 h1Q0, hf_eq_HFe]
    have hcancel : (prefixPolyR ws : PowerSeries ℝ) * F * (1 + e) *
          (polyInvOne (prefixPolyR ws) * polyInvOne (1 - Q)) =
        (F * polyInvOne (1 - Q)) * (1 + e) := by
      calc (prefixPolyR ws : PowerSeries ℝ) * F * (1 + e) *
              (polyInvOne (prefixPolyR ws) * polyInvOne (1 - Q))
          = ((prefixPolyR ws : PowerSeries ℝ) * polyInvOne (prefixPolyR ws)) *
              (F * polyInvOne (1 - Q)) * (1 + e) := by ring
        _ = (F * polyInvOne (1 - Q)) * (1 + e) := by rw [poly_mul_polyInvOne hH0, one_mul]
    rw [hcancel, hFQ]; ring
  have hRx_van : ∀ n ≤ N, PowerSeries.coeff n R_x = 0 := by
    intro n hn
    rw [hRx_eq, map_add, map_sub, hV_van n hn, he_van n hn, sub_self, zero_add]
    exact coeff_mul_eq_zero_of_vanish_right he_van hn
  have hRx_pos : ∀ n > N, 0 < PowerSeries.coeff n R_x := by
    intro n hn
    rw [hRx_eq, map_add, map_sub]
    have he_n : |PowerSeries.coeff n e| ≤ weightedNorm β⁻¹ e * β ^ n := by
      have hle := norm_coeff_mul_pow_le_weightedNorm hβinv_nn he_wn.1 n
      rw [Real.norm_eq_abs] at hle
      calc |PowerSeries.coeff n e|
          = (|PowerSeries.coeff n e| * β⁻¹ ^ n) * β ^ n := by
              rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hβ_pos.ne', one_pow, mul_one]
        _ ≤ weightedNorm β⁻¹ e * β ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg hβ_pos.le n)
    have hVn_pos : 0 < PowerSeries.coeff n V := lt_of_lt_of_le (pow_pos hβ_pos n) (hV_lb n hn)
    have he_n_le : |PowerSeries.coeff n e| ≤ weightedNorm β⁻¹ e * PowerSeries.coeff n V :=
      he_n.trans (mul_le_mul_of_nonneg_left (hV_lb n hn) (weightedNorm_nonneg hβinv_nn e))
    have hVe_le : |PowerSeries.coeff n (V * e)| ≤ weightedNorm β⁻¹ e * PowerSeries.coeff n V := by
      rw [PowerSeries.coeff_mul]
      calc |∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 V * PowerSeries.coeff p.2 e|
          ≤ ∑ p ∈ Finset.antidiagonal n, |PowerSeries.coeff p.1 V * PowerSeries.coeff p.2 e| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Finset.antidiagonal n, (|PowerSeries.coeff p.2 e| * β⁻¹ ^ p.2) * PowerSeries.coeff n V := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_antidiagonal] at hp
              rw [abs_mul, abs_of_nonneg (hV_nn p.1)]
              by_cases hp2 : p.2 ≤ N
              · rw [he_van p.2 hp2, abs_zero, mul_zero, zero_mul, zero_mul]
              · have hsh := hV_shift p.2 (by omega) n (by omega)
                rw [show n - p.2 = p.1 by omega] at hsh
                calc PowerSeries.coeff p.1 V * |PowerSeries.coeff p.2 e|
                    = (|PowerSeries.coeff p.2 e| * β⁻¹ ^ p.2) * (β ^ p.2 * PowerSeries.coeff p.1 V) := by
                        rw [mul_assoc, ← mul_assoc (β⁻¹ ^ p.2), ← mul_pow,
                          inv_mul_cancel₀ hβ_pos.ne', one_pow, one_mul, mul_comm]
                  _ ≤ (|PowerSeries.coeff p.2 e| * β⁻¹ ^ p.2) * PowerSeries.coeff n V :=
                        mul_le_mul_of_nonneg_left hsh (by positivity)
        _ = (∑ p ∈ Finset.antidiagonal n, |PowerSeries.coeff p.2 e| * β⁻¹ ^ p.2) * PowerSeries.coeff n V :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ weightedNorm β⁻¹ e * PowerSeries.coeff n V := by
              refine mul_le_mul_of_nonneg_right ?_ hVn_pos.le
              have hreidx : ∑ p ∈ Finset.antidiagonal n, |PowerSeries.coeff p.2 e| * β⁻¹ ^ p.2 =
                  ∑ j ∈ Finset.range (n + 1), ‖PowerSeries.coeff j e‖ * β⁻¹ ^ j := by
                rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun _ j => |PowerSeries.coeff j e| * β⁻¹ ^ j)]
                conv_rhs => rw [← Finset.sum_range_reflect (fun j => ‖PowerSeries.coeff j e‖ * β⁻¹ ^ j) (n + 1)]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                rw [show n + 1 - 1 - j = n - j by omega, Real.norm_eq_abs]
              rw [hreidx]
              exact he_wn.1.sum_le_tsum _ fun j _ => mul_nonneg (norm_nonneg _) (pow_nonneg hβinv_nn j)
    have h1 := (abs_le.mp he_n_le).2
    have h2 := (abs_le.mp hVe_le).1
    nlinarith
  have hws_pos_y : ∀ p ∈ ws, 0 < 1 - p.2 * y ^ p.1 := by
    intro p hp
    rcases hws_prop p hp with ⟨hd1, _, _, hp2_le, _⟩
    have hy_η : η * y < 1 := by
      have h1 : η * y < β ^ 2 * β⁻¹ := mul_lt_mul' hη_lt_β2.le hy_lt_βinv hy_pos.le (by positivity)
      have h2 : β ^ 2 * β⁻¹ = β := by field_simp [hβ_pos.ne']
      linarith
    have hpow_lt : (η * y) ^ p.1 < 1 := pow_lt_one₀ (by positivity) hy_η (by omega)
    have hle : p.2 * y ^ p.1 ≤ (η * y) ^ p.1 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hp2_le (pow_nonneg hy_pos.le p.1)
    linarith
  have hws_roots_gt : ∀ p ∈ ws, ∀ z : ℂ,
      (((1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).map (algebraMap ℝ ℂ)).eval z = 0 →
      y < ‖z‖ := by
    intro p hp z hz
    rcases hws_prop p hp with ⟨_, _, hp2_pos, _, _⟩
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hz
    have h1 : ((p.2 : ℝ) : ℂ) * z ^ p.1 = 1 := (sub_eq_zero.mp hz).symm
    have hn1 : p.2 * ‖z‖ ^ p.1 = 1 := by
      have := congrArg norm h1
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp2_pos.le] using this
    by_contra hle; push Not at hle
    have hy_pos_f := hws_pos_y p hp
    have hbound : p.2 * ‖z‖ ^ p.1 ≤ p.2 * y ^ p.1 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hle p.1) hp2_pos.le
    linarith
  -- Pull back to `t = x / ρ`!
  let m : ℕ := ws.length + 1
  let hLast : S[X] :=
    ∑ j ∈ (Finset.Icc (N + 1) (2 * N + 1)).attach,
      Polynomial.C ⟨q j.1 * ρ ^ j.1, (hq_in j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2).2.2⟩ *
        Polynomial.X ^ j.1
  let hFin : Fin m → S[X] := fun i =>
    if hi : i.val < ws.length then
      let p := ws.get ⟨i.val, hi⟩
      Polynomial.C ⟨p.2 * ρ ^ p.1, (hws_prop p (List.get_mem ws _)).2.2.2.2⟩ * Polynomial.X ^ p.1
    else hLast
  have hhLast_coeff : ∀ n : ℕ, ((hLast.coeff n : S) : ℝ) = q n * ρ ^ n := by
    intro n
    dsimp [hLast]
    rw [Polynomial.finsetSum_coeff]
    push_cast
    by_cases hn : N + 1 ≤ n ∧ n ≤ 2 * N + 1
    · rw [Finset.sum_eq_single ⟨n, Finset.mem_Icc.mpr hn⟩]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hjn
        have hne : j.1 ≠ n := fun h => hjn (Subtype.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [hq_out n hn, zero_mul, Finset.sum_eq_zero]
      intro j _
      have hne : j.1 ≠ n := fun h => hn (h ▸ Finset.mem_Icc.mp j.2)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
  have hh_eval_zero : ∀ i : Fin m, (hFin i).eval 0 = 0 := by
    intro i
    dsimp [hFin]
    split_ifs with hi
    · have hd1 : 1 ≤ ws[i.val].1 := (hws_prop _ (List.getElem_mem hi)).1
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow (by omega), mul_zero]
    · apply Subtype.ext
      change (((hLast.eval 0 : S) : ℝ)) = 0
      rw [← Polynomial.coeff_zero_eq_eval_zero, hhLast_coeff 0, hq_out 0 (by omega), zero_mul]
  have hh_nn : ∀ i : Fin m, ∀ n : ℕ, (0 : ℝ) ≤ ((hFin i).coeff n : ℝ) := by
    intro i n
    dsimp [hFin]
    split_ifs with hi
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · rw [mul_one]
        exact mul_nonneg (hws_prop _ (List.get_mem ws _)).2.2.1.le (pow_nonneg hρ.le _)
      · simp
    · rw [hhLast_coeff n]
      by_cases hn : N + 1 ≤ n ∧ n ≤ 2 * N + 1
      · exact mul_nonneg (lt_trans (pow_pos hβ_pos n) (hq_in n hn.1 hn.2).1).le (pow_nonneg hρ.le n)
      · rw [hq_out n hn, zero_mul]
  have hLast_map_comp : (hLast.map (algebraMap S ℝ)).comp (Polynomial.C ρ⁻¹ * Polynomial.X) = Q := by
    ext n
    rw [coeff_comp_C_mul_X, Polynomial.coeff_map, hQ_coeff n]
    change ((hLast.coeff n : S) : ℝ) * ρ⁻¹ ^ n = q n
    rw [hhLast_coeff n, mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
  have hshort_map_comp : ∀ (i : Fin m) (hi : i.val < ws.length),
      ((1 - hFin i).map (algebraMap S ℝ)).comp (Polynomial.C ρ⁻¹ * Polynomial.X) =
        1 - Polynomial.C (ws.get ⟨i.val, hi⟩).2 * Polynomial.X ^ (ws.get ⟨i.val, hi⟩).1 := by
    intro i hi
    simp only [hFin, dif_pos hi, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
    congr 1
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    congr 1; congr 1
    change (ws.get ⟨i.val, hi⟩).2 * ρ ^ (ws.get ⟨i.val, hi⟩).1 * ρ⁻¹ ^ (ws.get ⟨i.val, hi⟩).1 = _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
  have hD_comp : ((prefixProd hFin m).map (algebraMap S ℝ)).comp (Polynomial.C ρ⁻¹ * Polynomial.X) = D_x := by
    rw [prefixProd_succ hFin (by omega : ws.length < m)]
    have hlast_eq : hFin ⟨ws.length, by omega⟩ = hLast := by simp [hFin]
    rw [hlast_eq, Polynomial.map_mul, Polynomial.mul_comp, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.sub_comp, Polynomial.one_comp, hLast_map_comp]
    congr 1
    unfold prefixProd prefixPolyR
    rw [Polynomial.map_prod, Polynomial.prod_comp]
    have hprod_fin : (ws.map fun p => (1 : ℝ[X]) - Polynomial.C p.2 * Polynomial.X ^ p.1).prod =
        ∏ i : Fin ws.length, ((1 : ℝ[X]) - Polynomial.C (ws.get i).2 * Polynomial.X ^ (ws.get i).1) := by
      rw [← List.prod_ofFn]
      congr 1; refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hprod_fin]
    refine Finset.prod_bij (fun (i : Fin m) (hi : i ∈ Finset.univ.filter (fun i : Fin m => i.val < ws.length)) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin ws.length)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := ws.length)) h)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩
    · intro i hi; exact hshort_map_comp i (Finset.mem_filter.mp hi).2
  let D_t : ℝ[X] := (prefixProd hFin m).map (algebraMap S ℝ)
  have hDt_eval : ∀ x : ℝ, D_t.eval (x / ρ) = D_x.eval x := by
    intro x
    dsimp [D_t]
    rw [← hD_comp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      div_eq_inv_mul]
  have hDt_eval_C : ∀ z : ℂ, (D_t.map (algebraMap ℝ ℂ)).eval (z / (ρ : ℂ)) =
      (D_x.map (algebraMap ℝ ℂ)).eval z := by
    intro z
    have h1 : (D_t.map (algebraMap ℝ ℂ)).comp (Polynomial.C ((ρ : ℂ)⁻¹) * Polynomial.X) =
        D_x.map (algebraMap ℝ ℂ) := by
      have h := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hD_comp
      simpa [D_t, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using h
    rw [← h1, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      div_eq_inv_mul]
  have hDt0 : D_t.eval 0 = 1 := by
    have := hDt_eval 0; rwa [zero_div, hDx0] at this
  let δ : ℝ := y / ρ
  have hδ_pos : 0 < δ := div_pos hy_pos hρ
  have hδ_lo : 1 / ρ < δ := div_lt_div_of_pos_right hy1 hρ
  have hδ_hi : δ < 1 / (ρ * β) := by
    dsimp [δ]
    rw [div_lt_div_iff₀ hρ (mul_pos hρ hβ_pos)]
    have h1 : y * β < 1 := by
      have := mul_lt_mul_of_pos_right hy_lt_βinv hβ_pos
      rwa [inv_mul_cancel₀ hβ_pos.ne'] at this
    nlinarith
  have hDt_root : D_t.eval δ = 0 := by
    rw [show δ = y / ρ from rfl, hDt_eval y]
    dsimp [D_x, Q]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, hQy, sub_self, mul_zero]
  have hH_pos_y : 0 < (prefixPolyR ws).eval y := by
    have hgen : ∀ L : List (ℕ × ℝ), (∀ p ∈ L, 0 < 1 - p.2 * y ^ p.1) →
        0 < (prefixPolyR L).eval y := by
      intro L; induction L with
      | nil => intro _; simp [prefixPolyR]
      | cons p L ih =>
        intro hL
        simp only [prefixPolyR, List.map_cons, List.prod_cons, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X]
        exact mul_pos (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))
    exact hgen ws hws_pos_y
  have hDx_deriv : D_x.derivative.eval y = - (prefixPolyR ws).eval y * Q.derivative.eval y := by
    dsimp [D_x]
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, hQy, sub_self, mul_zero, zero_add,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, Polynomial.eval_neg]
    ring
  have hDt_deriv : D_t.derivative.eval δ = ρ * D_x.derivative.eval y := by
    have hder := congrArg Polynomial.derivative hD_comp
    rw [Polynomial.derivative_comp] at hder
    have hlin' : (Polynomial.C ρ⁻¹ * Polynomial.X).derivative = Polynomial.C ρ⁻¹ := by
      simp [Polynomial.derivative_mul]
    rw [hlin'] at hder
    have hev := congrArg (Polynomial.eval y) hder
    rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at hev
    calc D_t.derivative.eval δ = ρ * (ρ⁻¹ * D_t.derivative.eval (ρ⁻¹ * y)) := by
            dsimp [δ]; rw [div_eq_inv_mul]; field_simp [hρ.ne']
      _ = ρ * D_x.derivative.eval y := by dsimp [D_t]; rw [hev]
  have hDt_deriv_neg : D_t.derivative.eval δ < 0 := by
    rw [hDt_deriv, hDx_deriv]
    nlinarith [mul_pos hH_pos_y hQ'_pos]
  have hDt_dom : ∀ z : ℂ, (D_t.map (algebraMap ℝ ℂ)).eval z = 0 → z ≠ (δ : ℂ) → δ < ‖z‖ := by
    intro z hz hzne
    have h1 : (D_x.map (algebraMap ℝ ℂ)).eval ((ρ : ℂ) * z) = 0 := by
      have h := hDt_eval_C ((ρ : ℂ) * z)
      rw [mul_div_cancel_left₀ z (Complex.ofReal_ne_zero.mpr hρ.ne')] at h
      rw [← h, hz]
    dsimp [D_x] at h1
    rw [Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at h1
    have hρz_gt : y < ‖(ρ : ℂ) * z‖ := by
      rcases h1 with hH0' | h1Q0'
      · have hgen : ∀ L : List (ℕ × ℝ), (∀ p ∈ L, p ∈ ws) →
            ((prefixPolyR L).map (algebraMap ℝ ℂ)).eval ((ρ : ℂ) * z) = 0 → y < ‖(ρ : ℂ) * z‖ := by
          intro L; induction L with
          | nil => intro _ h; simp [prefixPolyR] at h
          | cons p L ih =>
            intro hL h0
            simp only [prefixPolyR, List.map_cons, List.prod_cons, Polynomial.map_mul,
              Polynomial.eval_mul, mul_eq_zero] at h0
            rcases h0 with hp0 | hL0
            · exact hws_roots_gt p (hL p List.mem_cons_self) _ hp0
            · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) hL0
        exact hgen ws (fun _ h => h) hH0'
      · have hρz_ne : (ρ : ℂ) * z ≠ (y : ℂ) := by
          intro heq
          apply hzne
          have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
          apply mul_left_cancel₀ hρC
          rw [heq]; dsimp [δ]; push_cast; field_simp [hρC]
        exact h1Q_dom ((ρ : ℂ) * z) h1Q0' hρz_ne
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hρz_gt
    exact (div_lt_iff₀' hρ).mpr hρz_gt
  have hscale_series : ∀ (P : ℝ[X]) (n : ℕ),
      PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D_t) =
        ρ ^ n * PowerSeries.coeff n (((P.comp (Polynomial.C ρ⁻¹ * Polynomial.X) : ℝ[X]) : PowerSeries ℝ) *
          polyInvOne D_x) := by
    let scale : PowerSeries ℝ → PowerSeries ℝ := fun f =>
      PowerSeries.mk fun n => ρ ^ n * PowerSeries.coeff n f
    have hscale_mul : ∀ f g : PowerSeries ℝ, scale (f * g) = scale f * scale g := by
      intro f g; ext n
      simp only [scale, PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rw [← hp, pow_add]; ring
    have hscale_one : scale 1 = 1 := by
      ext n; simp only [scale, PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs with h
      · subst h; simp
      · simp
    have hscale_poly : ∀ P : ℝ[X],
        scale ((P.comp (Polynomial.C ρ⁻¹ * Polynomial.X) : ℝ[X]) : PowerSeries ℝ) = (P : PowerSeries ℝ) := by
      intro P; ext n
      simp only [scale, PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_comp_C_mul_X]
      rw [mul_comm (P.coeff n), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
    have hscale_inv : scale (polyInvOne D_x) = polyInvOne D_t := by
      apply polyInvOne_unique hDt0
      have h1 : scale ((D_x : PowerSeries ℝ) * polyInvOne D_x) = scale 1 := by
        rw [poly_mul_polyInvOne hDx0]
      rw [hscale_mul, hscale_one] at h1
      conv_lhs at h1 => arg 1; rw [← hD_comp]
      rw [hscale_poly] at h1
      exact h1
    intro P n
    have h1 := congrArg (PowerSeries.coeff n)
      (by rw [hscale_mul, hscale_poly, hscale_inv] :
        scale (((P.comp (Polynomial.C ρ⁻¹ * Polynomial.X) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_x) =
        (P : PowerSeries ℝ) * polyInvOne D_t)
    simpa [scale] using h1.symm
  have hRstar_coeff : ∀ n : ℕ,
      ((PowerSeries.coeff n (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd hFin m)) : S) : ℝ) =
      ρ ^ n * PowerSeries.coeff n R_x := by
    intro n
    have hmap : PowerSeries.map (algebraMap S ℝ)
        (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd hFin m)) =
        1 - (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_t := by
      rw [map_sub, map_one, map_mul, polyInvOne_map (algebraMap S ℝ) (prefixProd_eval_zero hh_eval_zero m)]
      congr 2; ext k; simp [PowerSeries.coeff_map]
    have hc : ((PowerSeries.coeff n (1 - (revCharPoly B : PowerSeries S) *
          polyInvOne (prefixProd hFin m)) : S) : ℝ) =
        PowerSeries.coeff n (1 - (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
          polyInvOne D_t) := by
      rw [← hmap, PowerSeries.coeff_map]; rfl
    rw [hc, map_sub, PowerSeries.coeff_one, hscale_series ((revCharPoly B).map (algebraMap S ℝ)) n]
    dsimp [R_x, scaledRevCharPoly]
    rw [map_sub, PowerSeries.coeff_one, mul_sub]
    split_ifs with h
    · subst h; simp
    · simp
  have hasymp_1 := coeff_div_poly_tendsto_of_simple_dominant_root 1 D_t hDt0 hδ_pos hDt_root
    hDt_deriv_neg.ne hDt_dom
  refine ⟨⟨N, le_trans (le_max_left _ _) (le_max_left _ _), m, Nat.succ_pos _, hFin, hh_eval_zero, hh_nn,
    ?_, ?_, δ, hδ_lo, hδ_hi, hDt_root, hDt_deriv_neg.ne, hDt_dom, ?_, ?_, hasymp_1.1, ?_⟩⟩
  · intro i hi
    have hi' : i.val < ws.length := by dsimp [m] at hi; omega
    let p := ws.get ⟨i.val, hi'⟩
    have hp := hws_prop p (List.get_mem ws ⟨i.val, hi'⟩)
    refine ⟨p.1, hp.1, ⟨p.2 * ρ ^ p.1, hp.2.2.2.2⟩, mul_pos hp.2.2.1 (pow_pos hρ p.1), ?_⟩
    simp [hFin, dif_pos hi', p]
  · intro n
    have hlast_eq : hFin ⟨m - 1, by omega⟩ = hLast := by
      dsimp [hFin, m]; rw [dif_neg (by omega)]
    rw [hlast_eq, hhLast_coeff n]
    constructor
    · intro hpos
      by_contra hnot
      rw [hq_out n hnot, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨h1, h2⟩
      exact mul_pos (lt_trans (pow_pos hβ_pos n) (hq_in n h1 h2).1) (pow_pos hρ n)
  · intro n hn
    apply Subtype.ext
    rw [hRstar_coeff n, hRx_van n hn, mul_zero]; rfl
  · intro n hn
    rw [hRstar_coeff n]
    exact mul_pos (pow_pos hρ n) (hRx_pos n hn)
  · intro j hj
    let P_j : ℝ[X] := ((prefixProd hFin j).map (algebraMap S ℝ)) *
      (D_t - (revCharPoly B).map (algebraMap S ℝ))
    have hasymp_j := coeff_div_poly_tendsto_of_simple_dominant_root P_j D_t hDt0 hδ_pos hDt_root
      hDt_deriv_neg.ne hDt_dom
    have hDj_pos : 0 < ((prefixProd hFin j).map (algebraMap S ℝ)).eval δ := by
      unfold prefixProd
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_pos fun i hi => ?_
      have hi_lt : i.val < ws.length := by
        have := (Finset.mem_filter.mp hi).2; dsimp [m] at hj; omega
      have hcomp := hshort_map_comp i hi_lt
      have hev := congrArg (Polynomial.eval y) hcomp
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        ← div_eq_inv_mul] at hev
      rw [show δ = y / ρ from rfl, hev]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact hws_pos_y _ (List.get_mem ws ⟨i.val, hi_lt⟩)
    have hp_neg : ((revCharPoly B).map (algebraMap S ℝ)).eval δ < 0 := by
      have hay : a * y < 1 := by
        have h1 : a * y < β * β⁻¹ := mul_lt_mul' haβ.le hy_lt_βinv hy_pos.le hβ_pos
        rwa [mul_inv_cancel₀ hβ_pos.ne'] at h1
      have := hf_neg y hy1 hay
      rwa [scaledRevCharPoly_eval] at this
    have hPj_pos : 0 < P_j.eval δ := by
      dsimp [P_j]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, hDt_root, zero_sub, mul_neg]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hDj_pos hp_neg)
    have hc_pos : 0 < -P_j.eval δ / (δ * D_t.derivative.eval δ) :=
      div_pos_of_neg_of_neg (neg_lt_zero.mpr hPj_pos) (mul_neg_of_pos_of_neg hδ_pos hDt_deriv_neg)
    refine ⟨-P_j.eval δ / (δ * D_t.derivative.eval δ), hc_pos, ?_⟩
    have hcoeff_eq : ∀ n : ℕ,
        ((PowerSeries.coeff n ((prefixProd hFin j : PowerSeries S) *
          (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd hFin m))) : S) : ℝ) =
        PowerSeries.coeff n ((P_j : PowerSeries ℝ) * polyInvOne D_t) := by
      intro n
      have hmap : PowerSeries.map (algebraMap S ℝ)
          ((prefixProd hFin j : PowerSeries S) *
            (1 - (revCharPoly B : PowerSeries S) * polyInvOne (prefixProd hFin m))) =
          (P_j : PowerSeries ℝ) * polyInvOne D_t := by
        rw [map_mul, map_sub, map_one, map_mul,
          polyInvOne_map (algebraMap S ℝ) (prefixProd_eval_zero hh_eval_zero m)]
        have hcoe1 : PowerSeries.map (algebraMap S ℝ) (prefixProd hFin j : PowerSeries S) =
            (((prefixProd hFin j).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) := by
          ext r; simp [PowerSeries.coeff_map]
        have hcoe2 : PowerSeries.map (algebraMap S ℝ) (revCharPoly B : PowerSeries S) =
            (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) := by
          ext r; simp [PowerSeries.coeff_map]
        rw [hcoe1, hcoe2]
        dsimp [P_j]
        rw [Polynomial.coe_mul, Polynomial.coe_sub]
        calc (((prefixProd hFin j).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
              (1 - (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_t)
            = (((prefixProd hFin j).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
                (((D_t : PowerSeries ℝ) * polyInvOne D_t) -
                  (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) * polyInvOne D_t) := by
                  rw [poly_mul_polyInvOne hDt0]
          _ = (((prefixProd hFin j).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) *
                ((D_t : PowerSeries ℝ) - (((revCharPoly B).map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ)) *
                polyInvOne D_t := by ring
      rw [← hmap, PowerSeries.coeff_map]; rfl
    simpa [hcoeff_eq] using hasymp_j.2

/-- **Proposition 2.1 (`prop:scalar-renewal`, Dense case)**. -/
theorem proposition_2_1_scalar_renewal_dense {S : Subring ℝ} (hdense : Dense (S : Set ℝ)) {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) {ρ β : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hB_tr : DenseTraceCondition B)
    (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β)
    (N₀ : ℕ) :
    Nonempty (ScalarRenewalData S B ρ β N₀) := by
  have hρ : 0 < ρ := hdom.1
  rcases spectral_setup B hdom hβ_pos hβ_lt1 hβ_gt with
    ⟨k, a, hk, ha0, haβ, hs_lim, hs_bd, hf_exp, hf_neg⟩
  rcases exists_prefix_product_dense hdense B k hρ hk ha0 haβ hβ_lt1 hB_tr hs_lim hs_bd hf_exp with
    ⟨η, hη_pos, hη_lt_β2, hprefix⟩
  have hQ_pick : ∃ N_Q : ℕ, ∀ N ≥ N_Q, ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N + 1 →
      ∃ Qj : ℝ, β ^ j < Qj ∧ Qj < 2 * β ^ j ∧ Qj * ρ ^ j ∈ S := by
    refine ⟨0, fun N _ j _ _ => ?_⟩
    have hρj : 0 < ρ ^ j := pow_pos hρ j
    have hβj : 0 < β ^ j := pow_pos hβ_pos j
    have hne : (Set.Ioo (β ^ j * ρ ^ j) (2 * β ^ j * ρ ^ j)).Nonempty :=
      ⟨3 / 2 * β ^ j * ρ ^ j, by nlinarith, by nlinarith⟩
    rcases hdense.inter_open_nonempty _ isOpen_Ioo hne with ⟨c, ⟨hc1, hc2⟩, hcS⟩
    refine ⟨c / ρ ^ j, (lt_div_iff₀ hρj).mpr hc1, (div_lt_iff₀ hρj).mpr hc2, ?_⟩
    simpa [div_mul_cancel₀ _ hρj.ne'] using hcS
  exact build_scalar_renewal_from_prefix B k N₀ hρ ha0 haβ hβ_lt1 hη_pos hη_lt_β2
    hs_lim hf_exp hf_neg hprefix hQ_pick

/-- **Proposition 2.1 (`prop:scalar-renewal`, Integer case `S = ⊥ ≃ ℤ`, `ρ > 1`)**. -/
theorem proposition_2_1_scalar_renewal_int {l : ℕ}
    (B : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ)) {ρ β : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hρ1 : 1 < ρ)
    (hB_tr : SubringIntegerTraceCondition B)
    (hβ_lt1 : β < 1)
    (hβ_sqrt : Real.sqrt ρ⁻¹ < β)
    (hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β)
    (N₀ : ℕ) :
    Nonempty (ScalarRenewalData (⊥ : Subring ℝ) B ρ β N₀) := by
  have hρ : 0 < ρ := by linarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (Real.sqrt_nonneg _) hβ_sqrt
  have hη_pos : 0 < ρ⁻¹ := inv_pos.mpr hρ
  have hη_lt_β2 : ρ⁻¹ < β ^ 2 := (Real.sqrt_lt' hβ_pos).mp hβ_sqrt
  rcases spectral_setup B hdom hβ_pos hβ_lt1 hβ_gt with
    ⟨k, a, _, ha0, haβ, hs_lim, hs_bd, hf_exp, hf_neg⟩
  have hprefix := exists_prefix_product_int B k hρ1 hB_tr hs_bd hf_exp
  have hQ_pick : ∃ N_Q : ℕ, ∀ N ≥ N_Q, ∀ j : ℕ, N + 1 ≤ j → j ≤ 2 * N + 1 →
      ∃ Qj : ℝ, β ^ j < Qj ∧ Qj < 2 * β ^ j ∧ Qj * ρ ^ j ∈ (⊥ : Subring ℝ) := by
    have hρβ_gt1 : 1 < ρ * β := by
      have hβ_gt_inv : ρ⁻¹ < β := lt_trans hη_lt_β2 (by nlinarith)
      have := mul_lt_mul_of_pos_left hβ_gt_inv hρ
      rwa [mul_inv_cancel₀ hρ.ne'] at this
    refine ⟨0, fun N _ j hj1 _ => ?_⟩
    have hρj : 0 < ρ ^ j := pow_pos hρ j
    have hx_gt1 : 1 < (ρ * β) ^ j := one_lt_pow₀ hρβ_gt1 (by omega)
    let x : ℝ := (ρ * β) ^ j
    let m : ℕ := Nat.floor x + 1
    have hm_gt : x < (m : ℝ) := by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one x
    have hm_lt : (m : ℝ) < 2 * x := by
      dsimp [m]; push_cast
      have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le (by linarith)
      linarith
    refine ⟨(m : ℝ) / ρ ^ j, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hρj]
      simpa [x, mul_pow, mul_comm] using hm_gt
    · rw [div_lt_iff₀ hρj]
      have : 2 * β ^ j * ρ ^ j = 2 * x := by dsimp [x]; rw [mul_pow]; ring
      rw [this]; exact hm_lt
    · rw [div_mul_cancel₀ _ hρj.ne']
      exact natCast_mem (⊥ : Subring ℝ) m
  exact build_scalar_renewal_from_prefix B k N₀ hρ ha0 haβ hβ_lt1 hη_pos hη_lt_β2
    hs_lim hf_exp hf_neg hprefix hQ_pick

end GeneralizedSpectralConjecture
