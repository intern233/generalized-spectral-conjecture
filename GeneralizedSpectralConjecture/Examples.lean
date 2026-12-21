import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.ShiftEquivAlgebra
import GeneralizedSpectralConjecture.Necessity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Exact Examples and Minimum-Order Theorems (§8, Part 1)

This module formalizes the algebraic theorems and exact minimality obstructions of Section 8:
* **Proposition 8.1 (`proposition_8_1_order_three_family`)**: For every `q : ℕ`, `h = 9 q + 5`,
  `B_h = F G_h` has minimum nonnegative integral shift-equivalence order `3` (attained by the
  primitive matrix `A_h = G_h F`), while its irrational quadratic nonzero spectrum is realized
  by a primitive matrix of order `2`.
* **Proposition 8.2 (`proposition_8_2_rank_two_trace_bound`)**: Every primitive nonnegative
  integer matrix `B` of ordinary rank `2` with `d` positive diagonal entries is elementarily
  strongly shift equivalent over the nonnegative integers to a primitive integral matrix of
  order at most `d + 2 ≤ tr B + 2`.
* **Historical 1993 example (`example_bh1993_optimal_order4`)**: Optimal `4 × 4` primitive
  realization `A₀` and exact lag-2 witnesses `X, Y` for Boyle–Handelman's 1993 matrix
  `B₀ = !![2, 3; 3, -1]`.
* **Proposition 8.3 (`proposition_8_3_minimum_order_four_family`)**: For every `h ≥ 1`,
  `m = 4 h - 1`, `B_h = !![2 h, m; m, 1 - 2 h]`, `k = (5 m^2 - 1)/4`, the minimum order of a
  nonnegative integral matrix shift equivalent (or strongly shift equivalent) over `ℤ` to `B_h`
  is `4`, attained by an explicit primitive matrix, while the nonzero spectrum alone is realized
  by the primitive order-2 companion of `z^2 - z - k`.
* **Benchmark matrix `M` (`example_M_optimal_order3`)**: For `M = !![3, 5; 7, -2]`, exact
  optimal order-3 primitive realization `G F` (`F G = M`) and mod-5 quadratic form obstruction
  excluding order `≤ 2`.
-/

open scoped Matrix Polynomial BigOperators

namespace GeneralizedSpectralConjecture

/-! ### Shared Helpers for Reversed Characteristic Polynomials and Padding -/

private lemma revCharPoly_fin0 (C : Matrix (Fin 0) (Fin 0) ℤ) :
    revCharPoly C = 1 := by
  simp [revCharPoly]

private lemma revCharPoly_fin1 (C : Matrix (Fin 1) (Fin 1) ℤ) :
    revCharPoly C = 1 - Polynomial.C (C 0 0) * Polynomial.X := by
  simp [revCharPoly, mul_comm]

private lemma revCharPoly_fin2 (C : Matrix (Fin 2) (Fin 2) ℤ) :
    revCharPoly C = 1 - Polynomial.C (C 0 0 + C 1 1) * Polynomial.X +
      Polynomial.C (C 0 0 * C 1 1 - C 0 1 * C 1 0) * Polynomial.X ^ 2 := by
  dsimp [revCharPoly]
  rw [Matrix.det_fin_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, ↓reduceIte, Fin.zero_ne_one, h10, map_add, map_sub, map_mul]
  ring

private lemma revCharPoly_fin3_diag100 (C : Matrix (Fin 3) (Fin 3) ℤ)
    (h00 : C 0 0 = 1) (h11 : C 1 1 = 0) (h22 : C 2 2 = 0) :
    revCharPoly C =
      1 - Polynomial.X -
      Polynomial.C (C 0 1 * C 1 0 + C 0 2 * C 2 0 + C 1 2 * C 2 1) * Polynomial.X ^ 2 -
      Polynomial.C (C 0 1 * C 1 2 * C 2 0 + C 0 2 * C 2 1 * C 1 0 - C 1 2 * C 2 1) * Polynomial.X ^ 3 := by
  dsimp [revCharPoly]
  rw [Matrix.det_fin_three]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, ↓reduceIte, h01, h02, h10, h12, h20, h21, h00, h11, h22,
    map_zero, map_one, map_add, map_sub, map_mul]
  ring

/-- Padding a nonnegative `N × N` matrix (`N ≤ 3`) with zeros to a `3 × 3` matrix preserves
nonnegativity and is elementarily strongly shift equivalent (hence shift equivalent) over `ℤ`. -/
private lemma exists_nonneg_pad3 {N : ℕ} (hN : N ≤ 3) (C : Matrix (Fin N) (Fin N) ℤ)
    (hnn : ∀ i j, 0 ≤ C i j) :
    ∃ C₃ : Matrix (Fin 3) (Fin 3) ℤ, (∀ i j, 0 ≤ C₃ i j) ∧ ShiftEquivalent C₃ C := by
  let P : Matrix (Fin 3) (Fin N) ℤ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  let Q : Matrix (Fin N) (Fin 3) ℤ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  have hQP : Q * P = 1 := by
    funext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hmem : (⟨i.val, by omega⟩ : Fin 3) ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
    · simp only [Q, P, Matrix.of_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [Q, hne]
    · intro h; exact absurd hmem h
  let C₃ : Matrix (Fin 3) (Fin 3) ℤ := P * C * Q
  refine ⟨C₃, fun i j => ?_, ?_⟩
  · dsimp [C₃]; rw [Matrix.mul_apply]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (by dsimp [Q]; split_ifs <;> omega)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (by dsimp [P]; split_ifs <;> omega) (hnn r k)
  · refine ⟨1, le_rfl, P * C, Q, ?_, ?_, ?_, ?_⟩
    · dsimp [C₃]; calc P * C * Q * (P * C) = P * C * (Q * P) * C := by simp only [Matrix.mul_assoc]
        _ = P * C * C := by rw [hQP, Matrix.mul_one]
    · simp only [C₃, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
    · simp only [C₃, pow_one, Matrix.mul_assoc]
    · simp only [pow_one, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Simultaneous permutation conjugation preserves nonnegativity and shift equivalence. -/
private lemma shiftEquivalent_perm_conj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (σ : Equiv.Perm (Fin n)) :
    ShiftEquivalent (C.submatrix σ σ) C ∧
    ((∀ i j, 0 ≤ C i j) → ∀ i j, 0 ≤ (C.submatrix σ σ) i j) := by
  let P : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if σ i = j then 1 else 0
  let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i = σ j then 1 else 0
  have hPQ : P * Q = 1 := by
    funext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [P, Q, Matrix.of_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · intro k _ hk; simp [P, Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQP : Q * P = 1 := by
    funext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [P, Q, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [Q, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : C.submatrix σ σ = P * C * Q := by
    funext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [P, Q]
      · intro r _ hr; simp [P, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Q, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨⟨1, le_rfl, P * C, Q, ?_, ?_, ?_, ?_⟩, fun hnn i j => hnn (σ i) (σ j)⟩
  · rw [hconj]; calc P * C * Q * (P * C) = P * C * (Q * P) * C := by simp only [Matrix.mul_assoc]
      _ = P * C * C := by rw [hQP, Matrix.mul_one]
  · rw [hconj]; simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · rw [hconj, pow_one]
  · rw [pow_one, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

/-- Any `2 × 2` integral matrix with `charpoly = X^2 - a X - k` (`a ≥ 1, k ≥ 1`) has simple
positive dominant eigenvalue `(a + √(a^2 + 4 k)) / 2`. -/
private lemma hasDominant_quadratic_int (B : Matrix (Fin 2) (Fin 2) ℤ) {a k : ℤ}
    (ha : 1 ≤ a) (hk : 1 ≤ k) (htr : B.trace = a) (hdet : B.det = -k) :
    let ρ : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * (k : ℝ))) / 2
    HasDominantSimplePositiveEigenvalueInt B ρ := by
  intro ρ
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdisc_pos : (0 : ℝ) < (a : ℝ) ^ 2 + 4 * (k : ℝ) := by nlinarith
  have hsq : Real.sqrt ((a : ℝ) ^ 2 + 4 * (k : ℝ)) ^ 2 = (a : ℝ) ^ 2 + 4 * (k : ℝ) :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  have hsqrt_gt : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4 * (k : ℝ)) := by
    have : (a : ℝ) ^ 2 < (a : ℝ) ^ 2 + 4 * (k : ℝ) := by linarith
    exact (Real.lt_sqrt (by linarith)).mpr this
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let lam : ℝ := ((a : ℝ) - Real.sqrt ((a : ℝ) ^ 2 + 4 * (k : ℝ))) / 2
  have hsum : ρ + lam = (a : ℝ) := by dsimp [ρ, lam]; ring
  have hprod : ρ * lam = -(k : ℝ) := by dsimp [ρ, lam]; nlinarith [hsq]
  have hchar : (intToComplexMatrix B).charpoly =
      (Polynomial.X - Polynomial.C (ρ : ℂ)) * (Polynomial.X - Polynomial.C (lam : ℂ)) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have htrC : (B 0 0 : ℂ) + (B 1 1 : ℂ) = (ρ : ℂ) + (lam : ℂ) := by
      have h1 : B 0 0 + B 1 1 = a := by rw [← htr, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
      have h2 : (B 0 0 : ℝ) + (B 1 1 : ℝ) = ρ + lam := by rw [hsum]; exact_mod_cast h1
      exact_mod_cast h2
    have hdetC : (B 0 0 : ℂ) * (B 1 1 : ℂ) - (B 0 1 : ℂ) * (B 1 0 : ℂ) = (ρ : ℂ) * (lam : ℂ) := by
      have h1 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = -k := by rw [← Matrix.det_fin_two, hdet]
      have h2 : (B 0 0 : ℝ) * (B 1 1 : ℝ) - (B 0 1 : ℝ) * (B 1 0 : ℝ) = ρ * lam := by rw [hprod]; exact_mod_cast h1
      exact_mod_cast h2
    have htrP := congrArg Polynomial.C htrC
    have hdetP := congrArg Polynomial.C hdetC
    simp only [intToComplexMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.scalar_apply, ↓reduceIte,
      Fin.zero_ne_one, h10, Int.coe_castRingHom, map_add, map_sub, map_mul] at htrP hdetP ⊢
    linear_combination -Polynomial.X * htrP + hdetP
  have hroots : (intToComplexMatrix B).charpoly.roots = {(ρ : ℂ), (lam : ℂ)} := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hne : (lam : ℂ) ≠ (ρ : ℂ) := by
    intro h; have := Complex.ofReal_injective h; dsimp [ρ, lam] at this; linarith
  refine ⟨hρ_pos, ?_, ?_⟩
  · rw [hroots]
    change Multiset.count (ρ : ℂ) ((ρ : ℂ) ::ₘ {(lam : ℂ)}) = 1
    rw [Multiset.count_cons_self, Multiset.count_singleton, if_neg hne.symm]
  · intro z hz hz_ne
    rw [hroots] at hz
    change z ∈ ((ρ : ℂ) ::ₘ {(lam : ℂ)}) at hz
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact absurd rfl hz_ne
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      dsimp [ρ, lam]; constructor <;> linarith

/-! ### Part 1: Proposition 8.1 (Order-3 vs. Order-2 Irrational Quadratic Family) -/

/-- **Proposition 8.1 (`proposition_8_1_order_three_family`)**:
For each `q : ℕ`, set `h = 9 q + 5`, `F = !![1, 0, 2; 0, 1, -1]`,
`G_h = !![1, 1; 2, 0; h, 2 h]`, `B_h = F G_h`, and `A_h = G_h F`.
1. `A_h` is primitive (`A_h^2 > 0`) and elementarily strongly shift equivalent (hence strongly
   shift equivalent and shift equivalent) over `ℤ` to `B_h`.
2. No nonnegative integral matrix of order `≤ 2` is shift equivalent over `ℤ` to `B_h` (so
   order `3` is minimal).
3. `B_h` has an irrational simple positive dominant eigenvalue `ρ = (1 + √(9(1 + 4 h))) / 2`,
   and its nonzero spectrum (`revCharPoly`) is realized by the primitive order-2 companion
   `!![1, 9 h + 2; 1, 0]`. -/
theorem proposition_8_1_order_three_family (q : ℕ) :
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
    revCharPoly C₂ = revCharPoly B := by
  intro h F G B A C₂ ρ
  have hh_ge5 : 5 ≤ h := by dsimp [h]; omega
  have hB_eq : B = !![1 + 2 * h, 1 + 4 * h; 2 - h, -2 * h] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [B, F, G] <;> ring
  have hA_eq : A = !![1, 1, 1; 2, 0, 4; h, 2 * h, 0] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, F, G]; try ring)
  have hprim_A : IsPrimitiveInt A := by
    refine ⟨by omega, fun i j => by rw [hA_eq]; fin_cases i <;> fin_cases j <;> simp <;> omega,
      2, by omega, fun i j => ?_⟩
    rw [sq, hA_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> omega
  have hESSE : ElemStrongShiftEquivalent A B := ⟨G, F, rfl, rfl⟩
  have hSSE : StrongShiftEquivalent A B := Relation.ReflTransGen.single hESSE
  have hSE : ShiftEquivalent A B := hSSE.toShiftEquivalent
  have hB_tr : B.trace = 1 := by
    rw [hB_eq, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
  have hB_det : B.det = -(9 * h + 2) := by
    rw [hB_eq, Matrix.det_fin_two]; simp; ring
  have hrev_B : revCharPoly B = 1 - Polynomial.X - Polynomial.C (9 * h + 2) * Polynomial.X ^ 2 := by
    rw [revCharPoly_fin2, hB_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 + 2 * h) + -2 * h = 1 := by ring
    have h2 : (1 + 2 * h) * (-2 * h) - (1 + 4 * h) * (2 - h) = -(9 * h + 2) := by ring
    rw [h1, h2, map_one, map_neg]; ring
  have hrev_C2 : revCharPoly C₂ = revCharPoly B := by
    rw [hrev_B, revCharPoly_fin2]
    simp [C₂]; ring
  have hprim_C2 : IsPrimitiveInt C₂ := by
    refine ⟨by omega, fun i j => by fin_cases i <;> fin_cases j <;> (simp [C₂]; try omega),
      2, by omega, fun i j => ?_⟩
    rw [sq]; fin_cases i <;> fin_cases j <;> simp [C₂, Matrix.mul_apply, Fin.sum_univ_two] <;> omega
  have hdom : HasDominantSimplePositiveEigenvalueInt B ρ := by
    have h0 := hasDominant_quadratic_int B (by omega : (1 : ℤ) ≤ 1) (by omega : 1 ≤ 9 * h + 2) hB_tr hB_det
    have hρ_eq : (((1 : ℤ) : ℝ) + Real.sqrt (((1 : ℤ) : ℝ) ^ 2 + 4 * ((9 * h + 2 : ℤ) : ℝ))) / 2 = ρ := by
      dsimp [ρ]; rw [show (((1 : ℤ) : ℝ) ^ 2 + 4 * ((9 * h + 2 : ℤ) : ℝ)) = 9 * (1 + 4 * (h : ℝ)) by push_cast; ring]; simp
    simpa only [hρ_eq] using h0
  have hirr : Irrational ρ := by
    rintro ⟨r, hr⟩
    have hsqR : (2 * (r : ℝ) - 1) ^ 2 = 9 * (1 + 4 * (h : ℝ)) := by
      have hr' : (r : ℝ) = ρ := hr
      rw [hr']; dsimp [ρ]
      have hnn : (0 : ℝ) ≤ 9 * (1 + 4 * (h : ℝ)) := by
        have : (5 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge5
        linarith
      have hsq := Real.sq_sqrt hnn
      linarith
    have hsqQ : (2 * r - 1) ^ 2 = (27 * (12 * (q : ℤ) + 7) : ℚ) := by
      have h1 : ((2 * r - 1) ^ 2 : ℝ) = ((27 * (12 * (q : ℤ) + 7) : ℚ) : ℝ) := by
        push_cast; rw [hsqR]; dsimp [h]; push_cast; ring
      exact_mod_cast h1
    let aZ : ℤ := 2 * r.num - (r.den : ℤ)
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hrat_eq : 2 * r - 1 = (aZ : ℚ) / (r.den : ℚ) := by
      rw [eq_div_iff hden_ne]; dsimp [aZ]; push_cast; rw [sub_mul, mul_assoc, Rat.mul_den_eq_num]; ring
    rw [hrat_eq, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hsqQ
    have hZ : aZ ^ 2 = 27 * (12 * (q : ℤ) + 7) * (r.den : ℤ) ^ 2 := by exact_mod_cast hsqQ
    have hN : aZ.natAbs ^ 2 = 3 ^ 3 * (12 * q + 7) * r.den ^ 2 := by
      have h1 : (aZ.natAbs ^ 2 : ℤ) = aZ ^ 2 := by exact_mod_cast Int.natAbs_sq aZ
      have h2 : ((3 ^ 3 * (12 * q + 7) * r.den ^ 2 : ℕ) : ℤ) = 27 * (12 * (q : ℤ) + 7) * (r.den : ℤ) ^ 2 := by
        push_cast; ring
      exact_mod_cast (h1.trans (hZ.trans h2.symm))
    have hne_lhs : aZ.natAbs ≠ 0 := by
      intro hz; rw [hz] at hN; have : 0 < 3 ^ 3 * (12 * q + 7) * r.den ^ 2 := by positivity [r.pos]
      omega
    have hfac := congrArg (fun n : ℕ => n.factorization 3) hN
    have hndvd : ¬ (3 ∣ (12 * q + 7)) := by omega
    have hfac_mid : (12 * q + 7).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (by positivity) (pow_ne_zero 2 r.pos.ne'),
      Nat.factorization_mul (by norm_num) (by omega),
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, hfac_mid, Nat.Prime.factorization_self (by decide : Nat.Prime 3)] at hfac
    omega
  have hmin : ∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B := by
    intro N hN C hnn hSE_C
    have hrev := shiftEquivalent_revCharPoly_eq_int hSE_C
    rw [hrev_B] at hrev
    have hN012 : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN012 with rfl | rfl | rfl
    · rw [revCharPoly_fin0] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
    · rw [revCharPoly_fin1] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
      omega
    · have htrC : C.trace = 1 := by
        have h1 := shiftEquivalent_tracePow_eq_int hSE_C le_rfl
        simpa [tracePow, hB_tr] using h1
      have hdiag_sum : C 0 0 + C 1 1 = 1 := by
        rw [← htrC, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
      rcases hSE_C with ⟨d, hd, X, Y, h1, _, _, h4⟩
      let f3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
      let C3 := C.map f3
      let B3 := B.map f3
      let X3 := X.map f3
      let Y3 := Y.map f3
      have hB3 : B3 = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
        have hh3 : (h : ZMod 3) = 2 := by
          dsimp [h]; push_cast
          have h9 : (9 : ZMod 3) = 0 := by decide
          rw [h9, zero_mul, zero_add]; decide
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [B3, f3, hB_eq, hh3] <;> decide
      have hCX3 : C3 * X3 = X3 * B3 := by
        change f3.mapMatrix C * f3.mapMatrix X = f3.mapMatrix X * f3.mapMatrix B
        rw [← map_mul, ← map_mul, h1]
      have hYX3 : Y3 * X3 = B3 ^ d := by
        change f3.mapMatrix Y * f3.mapMatrix X = (f3.mapMatrix B) ^ d
        rw [← map_mul, ← map_pow, h4]
      have hdetX3 : IsUnit X3.det := by
        have hdet_eq : Y3.det * X3.det = ((2 : ZMod 3) ^ d) ^ 2 := by
          rw [← Matrix.det_mul, hYX3, hB3, smul_pow, one_pow, Matrix.det_smul, Fintype.card_fin,
            Matrix.det_one, mul_one]
        have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
        have hu : IsUnit (Y3.det * X3.det) := by rw [hdet_eq]; exact (hu2.pow d).pow 2
        exact isUnit_of_mul_isUnit_right hu
      rcases (Matrix.isUnit_iff_isUnit_det X3).mpr hdetX3 with ⟨uX, huX⟩
      have hC3 : C3 = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
        have hstep : C3 * X3 = ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * X3 := by
          rw [hCX3, hB3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        calc C3 = C3 * (uX.val * uX.inv) := by rw [uX.val_inv, Matrix.mul_one]
          _ = (C3 * X3) * uX.inv := by rw [← Matrix.mul_assoc, huX]
          _ = (((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * X3) * uX.inv := by rw [hstep]
          _ = ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * (uX.val * uX.inv) := by
                rw [Matrix.mul_assoc, ← huX]
          _ = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by rw [uX.val_inv, Matrix.mul_one]
      have h00_3 : (C 0 0 : ZMod 3) = 2 := by simpa [C3, f3] using congrFun (congrFun hC3 0) 0
      have h11_3 : (C 1 1 : ZMod 3) = 2 := by simpa [C3, f3] using congrFun (congrFun hC3 1) 1
      have hge2 : ∀ z : ℤ, 0 ≤ z → (z : ZMod 3) = 2 → 2 ≤ z := by
        intro z hz0 hz3
        by_contra hlt
        have h01 : z = 0 ∨ z = 1 := by omega
        rcases h01 with rfl | rfl <;> exact absurd hz3 (by decide)
      have hc00 := hge2 (C 0 0) (hnn 0 0) h00_3
      have hc11 := hge2 (C 1 1) (hnn 1 1) h11_3
      omega
  exact ⟨hprim_A, hESSE, hSSE, hSE, hmin, hdom, hirr, hprim_C2, hrev_C2⟩

/-- **Proposition 8.1 (General `h ≡ 2 (mod 3)` order-3 minimality remark)**:
For every `r : ℕ`, setting `h = 3 r + 2` (so `h` ranges over all positive integers congruent to
`2 mod 3`), `B_h = F G` is elementarily strongly shift equivalent (hence SSE and SE) over `ℤ`
to the primitive order-3 matrix `A_h = G F`, no nonnegative integral matrix of order `≤ 2` is
shift equivalent over `ℤ` to `B_h`, and its reversed characteristic polynomial is realized by
the primitive order-2 companion `!![1, 9 h + 2; 1, 0]`. -/
theorem proposition_8_1_order_three_all_mod3 (r : ℕ) :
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
    revCharPoly C₂ = revCharPoly B := by
  intro h F G B A C₂
  have hh_ge2 : (2 : ℤ) ≤ h := by dsimp [h]; omega
  have hB_eq : B = !![1 + 2 * h, 1 + 4 * h; 2 - h, -2 * h] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [B, F, G] <;> ring
  have hA_eq : A = !![1, 1, 1; 2, 0, 4; h, 2 * h, 0] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, F, G]; try ring)
  have hprim_A : IsPrimitiveInt A := by
    refine ⟨by omega, fun i j => by rw [hA_eq]; fin_cases i <;> fin_cases j <;> simp <;> omega,
      2, by omega, fun i j => ?_⟩
    rw [sq, hA_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> omega
  have hESSE : ElemStrongShiftEquivalent A B := ⟨G, F, rfl, rfl⟩
  have hSSE : StrongShiftEquivalent A B := Relation.ReflTransGen.single hESSE
  have hSE : ShiftEquivalent A B := hSSE.toShiftEquivalent
  have hB_tr : B.trace = 1 := by
    rw [hB_eq, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
  have hrev_B : revCharPoly B = 1 - Polynomial.X - Polynomial.C (9 * h + 2) * Polynomial.X ^ 2 := by
    rw [revCharPoly_fin2, hB_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 + 2 * h) + -2 * h = 1 := by ring
    have h2 : (1 + 2 * h) * (-2 * h) - (1 + 4 * h) * (2 - h) = -(9 * h + 2) := by ring
    rw [h1, h2, map_one, map_neg]; ring
  have hrev_C2 : revCharPoly C₂ = revCharPoly B := by
    rw [hrev_B, revCharPoly_fin2]
    simp [C₂]; ring
  have hprim_C2 : IsPrimitiveInt C₂ := by
    refine ⟨by omega, fun i j => by fin_cases i <;> fin_cases j <;> (simp [C₂]; try omega),
      2, by omega, fun i j => ?_⟩
    rw [sq]; fin_cases i <;> fin_cases j <;> simp [C₂, Matrix.mul_apply, Fin.sum_univ_two] <;> omega
  have hmin : ∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B := by
    intro N hN C hnn hSE_C
    have hrev := shiftEquivalent_revCharPoly_eq_int hSE_C
    rw [hrev_B] at hrev
    have hN012 : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN012 with rfl | rfl | rfl
    · rw [revCharPoly_fin0] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
    · rw [revCharPoly_fin1] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
      omega
    · have htrC : C.trace = 1 := by
        have h1 := shiftEquivalent_tracePow_eq_int hSE_C le_rfl
        simpa [tracePow, hB_tr] using h1
      have hdiag_sum : C 0 0 + C 1 1 = 1 := by
        rw [← htrC, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
      rcases hSE_C with ⟨d, _hd, X, Y, h1, _, _, h4⟩
      let f3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
      let C3 := C.map f3
      let B3 := B.map f3
      let X3 := X.map f3
      let Y3 := Y.map f3
      have hB3 : B3 = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
        have hh3 : (h : ZMod 3) = 2 := by
          dsimp [h]; push_cast
          have h3 : (3 : ZMod 3) = 0 := by decide
          rw [h3, zero_mul, zero_add]
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [B3, f3, hB_eq, hh3] <;> decide
      have hCX3 : C3 * X3 = X3 * B3 := by
        change f3.mapMatrix C * f3.mapMatrix X = f3.mapMatrix X * f3.mapMatrix B
        rw [← map_mul, ← map_mul, h1]
      have hYX3 : Y3 * X3 = B3 ^ d := by
        change f3.mapMatrix Y * f3.mapMatrix X = (f3.mapMatrix B) ^ d
        rw [← map_mul, ← map_pow, h4]
      have hdetX3 : IsUnit X3.det := by
        have hdet_eq : Y3.det * X3.det = ((2 : ZMod 3) ^ d) ^ 2 := by
          rw [← Matrix.det_mul, hYX3, hB3, smul_pow, one_pow, Matrix.det_smul, Fintype.card_fin,
            Matrix.det_one, mul_one]
        have hu2 : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
        have hu : IsUnit (Y3.det * X3.det) := by rw [hdet_eq]; exact (hu2.pow d).pow 2
        exact isUnit_of_mul_isUnit_right hu
      rcases (Matrix.isUnit_iff_isUnit_det X3).mpr hdetX3 with ⟨uX, huX⟩
      have hC3 : C3 = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
        have hstep : C3 * X3 = ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * X3 := by
          rw [hCX3, hB3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        calc C3 = C3 * (uX.val * uX.inv) := by rw [uX.val_inv, Matrix.mul_one]
          _ = (C3 * X3) * uX.inv := by rw [← Matrix.mul_assoc, huX]
          _ = (((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * X3) * uX.inv := by rw [hstep]
          _ = ((2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) * (uX.val * uX.inv) := by
                rw [Matrix.mul_assoc, ← huX]
          _ = (2 : ZMod 3) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) := by rw [uX.val_inv, Matrix.mul_one]
      have h00_3 : (C 0 0 : ZMod 3) = 2 := by simpa [C3, f3] using congrFun (congrFun hC3 0) 0
      have h11_3 : (C 1 1 : ZMod 3) = 2 := by simpa [C3, f3] using congrFun (congrFun hC3 1) 1
      have hge2 : ∀ z : ℤ, 0 ≤ z → (z : ZMod 3) = 2 → 2 ≤ z := by
        intro z hz0 hz3
        by_contra hlt
        have h01 : z = 0 ∨ z = 1 := by omega
        rcases h01 with rfl | rfl <;> exact absurd hz3 (by decide)
      have hc00 := hge2 (C 0 0) (hnn 0 0) h00_3
      have hc11 := hge2 (C 1 1) (hnn 1 1) h11_3
      omega
  exact ⟨hprim_A, hESSE, hSSE, hSE, hmin, hprim_C2, hrev_C2⟩

/-! ### Part 2: Proposition 8.2 (Rank-2 Positive-Diagonal Order Bound) -/

/-- Helper: two proportional nonzero nonnegative integer vectors have the exact same primitive
coordinate-gcd normalization, so the first is a positive integer multiple of the second's primitive
ray generator. -/
private lemma prop_nat_vec_gcd_eq {N : ℕ} (u w : Fin N → ℕ)
    (hu : ∃ i, 0 < u i) (hw : ∃ i, 0 < w i)
    (hprop : ∀ i r : Fin N, u i * w r = u r * w i) :
    let gu := Finset.univ.gcd u
    let gw := Finset.univ.gcd w
    0 < gu ∧ 0 < gw ∧ ∀ i : Fin N, u i = gu * (w i / gw) := by
  intro gu gw
  have hgu_pos : 0 < gu := by
    rcases hu with ⟨i, hi⟩
    exact Nat.pos_of_ne_zero fun h0 => by
      have hdvd : gu ∣ u i := Finset.gcd_dvd (Finset.mem_univ i)
      rw [h0, zero_dvd_iff] at hdvd; omega
  have hgw_pos : 0 < gw := by
    rcases hw with ⟨i, hi⟩
    exact Nat.pos_of_ne_zero fun h0 => by
      have hdvd : gw ∣ w i := Finset.gcd_dvd (Finset.mem_univ i)
      rw [h0, zero_dvd_iff] at hdvd; omega
  let u' : Fin N → ℕ := fun i => u i / gu
  let w' : Fin N → ℕ := fun i => w i / gw
  have hu_mul : ∀ i, gu * u' i = u i := fun i =>
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hw_mul : ∀ i, gw * w' i = w i := fun i =>
    Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
  have hgcd_u' : Finset.univ.gcd u' = 1 := by
    have hmul : gu * Finset.univ.gcd u' = gu := by
      calc gu * Finset.univ.gcd u'
          = Finset.univ.gcd (fun i => gu * u' i) := by rw [Finset.gcd_mul_left]; simp
        _ = Finset.univ.gcd u := Finset.gcd_congr rfl fun i _ => hu_mul i
        _ = gu := rfl
    exact mul_left_cancel₀ hgu_pos.ne' (hmul.trans (mul_one gu).symm)
  have hgcd_w' : Finset.univ.gcd w' = 1 := by
    have hmul : gw * Finset.univ.gcd w' = gw := by
      calc gw * Finset.univ.gcd w'
          = Finset.univ.gcd (fun i => gw * w' i) := by rw [Finset.gcd_mul_left]; simp
        _ = Finset.univ.gcd w := Finset.gcd_congr rfl fun i _ => hw_mul i
        _ = gw := rfl
    exact mul_left_cancel₀ hgw_pos.ne' (hmul.trans (mul_one gw).symm)
  have hprop' : ∀ i r : Fin N, u' i * w' r = u' r * w' i := by
    intro i r
    have h1 : (gu * gw) * (u' i * w' r) = (gu * gw) * (u' r * w' i) := by
      calc (gu * gw) * (u' i * w' r) = (gu * u' i) * (gw * w' r) := by ring
        _ = u i * w r := by rw [hu_mul, hw_mul]
        _ = u r * w i := hprop i r
        _ = (gu * u' r) * (gw * w' i) := by rw [hu_mul, hw_mul]
        _ = (gu * gw) * (u' r * w' i) := by ring
    exact mul_left_cancel₀ (Nat.mul_ne_zero hgu_pos.ne' hgw_pos.ne') h1
  have hu'_eq_w' : ∀ i : Fin N, u' i = w' i := by
    intro i
    have hd1 : w' i ∣ u' i := by
      have hdall : ∀ r ∈ (Finset.univ : Finset (Fin N)), w' i ∣ u' i * w' r := fun r _ => by
        rw [hprop' i r]; exact dvd_mul_left (w' i) (u' r)
      have hdg := Finset.dvd_gcd hdall
      rw [Finset.gcd_mul_left, hgcd_w', mul_one] at hdg
      simpa using hdg
    have hd2 : u' i ∣ w' i := by
      have hdall : ∀ r ∈ (Finset.univ : Finset (Fin N)), u' i ∣ w' i * u' r := fun r _ => by
        rw [mul_comm, ← hprop' i r, mul_comm]; exact dvd_mul_left (u' i) (w' r)
      have hdg := Finset.dvd_gcd hdall
      rw [Finset.gcd_mul_left, hgcd_u', mul_one] at hdg
      simpa using hdg
    exact Nat.dvd_antisymm hd2 hd1
  exact ⟨hgu_pos, hgw_pos, fun i => by change u i = gu * w' i; rw [← hu'_eq_w' i, hu_mul i]⟩

/-- **Proposition 8.2 (`proposition_8_2_rank_two_trace_bound`)**:
Let `B` be a primitive nonnegative integer matrix of ordinary rank `2` (over `ℝ`). If `d`
diagonal entries of `B` are positive, then `B` is elementarily strongly shift equivalent over
the nonnegative integers to a primitive integer matrix `A` of order `M ≤ d + 2 ≤ B.trace.toNat + 2`. -/
theorem proposition_8_2_rank_two_trace_bound {N : ℕ} (B : Matrix (Fin N) (Fin N) ℤ)
    (hprim : IsPrimitiveInt B) (hrank : (B.map (Int.castRingHom ℝ)).rank = 2) :
    let d : ℕ := (Finset.univ.filter fun i : Fin N => 0 < B i i).card
    ∃ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℤ),
      M ≤ d + 2 ∧ d + 2 ≤ B.trace.toNat + 2 ∧ (d : ℤ) + 2 ≤ B.trace + 2 ∧ M ≤ B.trace.toNat + 2 ∧
      IsPrimitiveInt A ∧ ElemStrongShiftEquivalentNonnegInt B A := by
  intro d
  rcases hprim with ⟨hN_pos, hB_nn, m_pow, hm_pos, hBm_pos⟩
  have hd_le_tr : d ≤ B.trace.toNat := by
    have htr_nn : 0 ≤ B.trace := Finset.sum_nonneg fun i _ => hB_nn i i
    have hle : (d : ℤ) ≤ B.trace := by
      dsimp [d, Matrix.trace, Matrix.diag]
      calc ((Finset.univ.filter fun i : Fin N => 0 < B i i).card : ℤ)
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin N => 0 < B i i), (1 : ℤ) := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => 0 < B i i), B i i :=
            Finset.sum_le_sum fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
        _ ≤ ∑ i : Fin N, B i i :=
            Finset.sum_le_univ_sum_of_nonneg fun i => hB_nn i i
    omega
  -- Every row and every column of `B` is nonzero (by primitivity)!
  have hcol_pos : ∀ j : Fin N, ∃ i : Fin N, 0 < B i j := by
    intro j
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin N, B i j = 0 := fun i => le_antisymm (hnone i) (hB_nn i j)
    have hpow0 : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin N, (B ^ k) i j = 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro i; rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ => by rw [hzero r, mul_zero]
    have hpos := hBm_pos ⟨0, hN_pos⟩ j
    rw [hpow0 m_pow hm_pos] at hpos; omega
  have hrow_pos : ∀ i : Fin N, ∃ j : Fin N, 0 < B i j := by
    intro i
    by_contra hnone
    push Not at hnone
    have hzero : ∀ j : Fin N, B i j = 0 := fun j => le_antisymm (hnone j) (hB_nn i j)
    have hpow0 : ∀ k : ℕ, 1 ≤ k → ∀ j : Fin N, (B ^ k) i j = 0 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro j; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun r _ => by rw [hzero r, zero_mul]
    have hpos := hBm_pos i ⟨0, hN_pos⟩
    rw [hpow0 m_pow hm_pos] at hpos; omega
  -- Extract two linearly independent columns `c j₁, c j₂` spanning the column space `H`!
  let BR : Matrix (Fin N) (Fin N) ℝ := B.map (Int.castRingHom ℝ)
  let col : Fin N → (Fin N → ℝ) := fun j i => BR i j
  have hrange_eq : LinearMap.range BR.mulVecLin = Submodule.span ℝ (Set.range col) := by
    ext v; constructor
    · rintro ⟨x, rfl⟩
      have hv : BR.mulVecLin x = ∑ j : Fin N, x j • col j := by
        funext i; simp [Matrix.mulVec, dotProduct, col, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro hv
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
        (fun y₁ y₂ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩)
        (fun a y _ ⟨x, hx⟩ => ⟨a • x, by rw [map_smul, hx]⟩) hv
      rcases hy with ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      funext i; simp [Matrix.mulVec, dotProduct, col, Pi.single_apply]
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ (Set.range col)) = 2 := by
    rw [← hrange_eq]; exact hrank
  -- Pick `j₁, j₂ : Fin N` with `col j₁, col j₂` linearly independent!
  have hex_j12 : ∃ j₁ j₂ : Fin N, LinearIndependent ℝ ![col j₁, col j₂] := by
    have hne0 : ∃ j₁ : Fin N, col j₁ ≠ 0 := by
      rcases hcol_pos ⟨0, hN_pos⟩ with ⟨i, hi⟩
      refine ⟨⟨0, hN_pos⟩, fun hz => ?_⟩
      have h0 := congrFun hz i
      have hpos : (0 : ℝ) < (B i ⟨0, hN_pos⟩ : ℝ) := by exact_mod_cast hi
      simp [col, BR] at h0; linarith
    rcases hne0 with ⟨j₁, hj₁⟩
    have hex2 : ∃ j₂ : Fin N, col j₂ ∉ Submodule.span ℝ ({col j₁} : Set (Fin N → ℝ)) := by
      by_contra hall
      push Not at hall
      have hsub : Submodule.span ℝ (Set.range col) ≤ Submodule.span ℝ ({col j₁} : Set (Fin N → ℝ)) :=
        Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hall j)
      have hle := Submodule.finrank_mono hsub
      have hle1 : Module.finrank ℝ (Submodule.span ℝ ({col j₁} : Set (Fin N → ℝ))) ≤ 1 :=
        le_of_eq (finrank_span_singleton hj₁)
      omega
    rcases hex2 with ⟨j₂, hj₂⟩
    refine ⟨j₁, j₂, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmem : col j₂ ∈ Submodule.span ℝ ({col j₁} : Set (Fin N → ℝ)) := by
        have hcol2 : col j₂ = (-(c 0 / c 1)) • col j₁ := by
          have : c 1 • col j₂ = (-c 0) • col j₁ := by
            funext i; have hi := congrFun hc i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
            linarith
          calc col j₂ = (c 1)⁻¹ • (c 1 • col j₂) := by rw [inv_smul_smul₀ h1]
            _ = (c 1)⁻¹ • ((-c 0) • col j₁) := by rw [this]
            _ = (-(c 0 / c 1)) • col j₁ := by rw [smul_smul]; congr 1; ring
        rw [hcol2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      exact hj₂ hmem
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hj₁
    intro i; fin_cases i <;> assumption
  rcases hex_j12 with ⟨j₁, j₂, hli12⟩
  -- Every column `col j` lies in `span {col j₁, col j₂}` (since `finrank = 2`)!
  have hspan_eq : Submodule.span ℝ ({col j₁, col j₂} : Set (Fin N → ℝ)) =
      Submodule.span ℝ (Set.range col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      rintro _ (rfl | rfl) <;> exact Submodule.subset_span ⟨_, rfl⟩
    · rw [hfinrank]
      have hrange12 : Set.range ![col j₁, col j₂] = ({col j₁, col j₂} : Set (Fin N → ℝ)) := by
        ext v; simp; tauto
      rw [← hrange12, finrank_span_eq_card hli12, Fintype.card_fin]
  -- Pick two rows `i₁, i₂ : Fin N` such that `BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂ ≠ 0`!
  have hex_i12 : ∃ i₁ i₂ : Fin N, BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hcol_pos j₁ with ⟨i₁, hi₁⟩
    have hne1 : BR i₁ j₁ ≠ 0 := by
      have : (0 : ℝ) < (B i₁ j₁ : ℝ) := by exact_mod_cast hi₁
      simpa [BR] using ne_of_gt this
    have hdep : (BR i₁ j₂) • col j₁ + (-BR i₁ j₁) • col j₂ = 0 := by
      funext i₂
      have h0 := hall i₁ i₂
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, col]
      linarith
    have hlin := (Fintype.linearIndependent_iff.mp hli12) ![BR i₁ j₂, -BR i₁ j₁] (by
      rw [Fin.sum_univ_two]; exact hdep) 1
    simp at hlin; exact hne1 hlin
  rcases hex_i12 with ⟨i₁, i₂, hdet_ne⟩
  -- Projection `π(v) = (v i₁, v i₂)` is injective on `span {col j₁, col j₂}`!
  have hπ_inj : ∀ v w : Fin N → ℝ,
      v ∈ Submodule.span ℝ (Set.range col) → w ∈ Submodule.span ℝ (Set.range col) →
      v i₁ = w i₁ → v i₂ = w i₂ → v = w := by
    intro v w hv hw h1 h2
    have hsub : v - w ∈ Submodule.span ℝ ({col j₁, col j₂} : Set (Fin N → ℝ)) := by
      rw [hspan_eq]; exact Submodule.sub_mem _ hv hw
    rw [Submodule.mem_span_pair] at hsub
    rcases hsub with ⟨α, β, hαβ⟩
    have he1 : α * BR i₁ j₁ + β * BR i₁ j₂ = 0 := by
      have := congrFun hαβ i₁; simp [col] at this; linarith
    have he2 : α * BR i₂ j₁ + β * BR i₂ j₂ = 0 := by
      have := congrFun hαβ i₂; simp [col] at this; linarith
    have hα : α = 0 := by
      have : α * (BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂) = 0 := by
        linear_combination BR i₂ j₂ * he1 - BR i₁ j₂ * he2
      exact (mul_eq_zero.mp this).resolve_right hdet_ne
    have hβ : β = 0 := by
      have : β * (BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂) = 0 := by
        linear_combination -BR i₂ j₁ * he1 + BR i₁ j₁ * he2
      exact (mul_eq_zero.mp this).resolve_right hdet_ne
    rw [hα, hβ, zero_smul, zero_smul, add_zero] at hαβ
    exact sub_eq_zero.mp hαβ.symm
  -- Every column `col j` has `BR i₁ j + BR i₂ j > 0`!
  have hsum_pos : ∀ j : Fin N, 0 < BR i₁ j + BR i₂ j := by
    intro j
    have hnn1 : 0 ≤ BR i₁ j := by simpa [BR] using (show (0 : ℝ) ≤ (B i₁ j : ℝ) by exact_mod_cast hB_nn i₁ j)
    have hnn2 : 0 ≤ BR i₂ j := by simpa [BR] using (show (0 : ℝ) ≤ (B i₂ j : ℝ) by exact_mod_cast hB_nn i₂ j)
    by_contra hle
    have hz1 : BR i₁ j = 0 := by linarith
    have hz2 : BR i₂ j = 0 := by linarith
    have hcj0 : col j = 0 := hπ_inj (col j) 0 (Submodule.subset_span ⟨j, rfl⟩) (Submodule.zero_mem _) hz1 hz2
    rcases hcol_pos j with ⟨r, hr⟩
    have h0 := congrFun hcj0 r
    have hpos : (0 : ℝ) < (B r j : ℝ) := by exact_mod_cast hr
    simp [col, BR] at h0; linarith
  -- Boundary rays: minimize and maximize slope `s j = BR i₂ j / (BR i₁ j + BR i₂ j)`!
  let slope : Fin N → ℝ := fun j => BR i₂ j / (BR i₁ j + BR i₂ j)
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  obtain ⟨b₁, _, hb₁_min⟩ := Finset.exists_min_image Finset.univ slope huniv_ne
  obtain ⟨b₂, _, hb₂_max⟩ := Finset.exists_max_image Finset.univ slope huniv_ne
  have hΔ_pos : 0 < BR i₁ b₁ * BR i₂ b₂ - BR i₂ b₁ * BR i₁ b₂ := by
    have hle : slope b₁ ≤ slope b₂ := hb₁_min b₂ (Finset.mem_univ b₂)
    have hne : slope b₁ ≠ slope b₂ := by
      intro heq
      have hall_eq : ∀ j : Fin N, slope j = slope b₁ := fun j =>
        le_antisymm (le_trans (hb₂_max j (Finset.mem_univ j)) (le_of_eq heq.symm)) (hb₁_min j (Finset.mem_univ j))
      have hcr : ∀ j : Fin N, BR i₁ b₁ * BR i₂ j = BR i₂ b₁ * BR i₁ j := fun j => by
        have hj := hall_eq j
        dsimp [slope] at hj
        rw [div_eq_div_iff (ne_of_gt (hsum_pos j)) (ne_of_gt (hsum_pos b₁))] at hj
        linarith
      have h0 : BR i₁ b₁ * (BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂) = 0 := by
        linear_combination BR i₁ j₁ * hcr j₂ - BR i₁ j₂ * hcr j₁
      have h0' : BR i₂ b₁ * (BR i₁ j₁ * BR i₂ j₂ - BR i₂ j₁ * BR i₁ j₂) = 0 := by
        linear_combination BR i₂ j₁ * hcr j₂ - BR i₂ j₂ * hcr j₁
      have h1 : BR i₁ b₁ = 0 := (mul_eq_zero.mp h0).resolve_right hdet_ne
      have h2 : BR i₂ b₁ = 0 := (mul_eq_zero.mp h0').resolve_right hdet_ne
      linarith [hsum_pos b₁]
    have hlt : slope b₁ < slope b₂ := lt_of_le_of_ne hle hne
    dsimp [slope] at hlt
    rw [div_lt_div_iff₀ (hsum_pos b₁) (hsum_pos b₂)] at hlt
    linarith
  -- Every column `col j` is a nonnegative combination `α j • col b₁ + β j • col b₂`!
  let Δ : ℝ := BR i₁ b₁ * BR i₂ b₂ - BR i₂ b₁ * BR i₁ b₂
  let α : Fin N → ℝ := fun j => (BR i₁ j * BR i₂ b₂ - BR i₂ j * BR i₁ b₂) / Δ
  let β : Fin N → ℝ := fun j => (BR i₁ b₁ * BR i₂ j - BR i₂ b₁ * BR i₁ j) / Δ
  have hα_nn : ∀ j : Fin N, 0 ≤ α j := fun j => by
    have hle := hb₂_max j (Finset.mem_univ j)
    dsimp [slope] at hle
    rw [div_le_div_iff₀ (hsum_pos j) (hsum_pos b₂)] at hle
    exact div_nonneg (by linarith) (le_of_lt hΔ_pos)
  have hβ_nn : ∀ j : Fin N, 0 ≤ β j := fun j => by
    have hle := hb₁_min j (Finset.mem_univ j)
    dsimp [slope] at hle
    rw [div_le_div_iff₀ (hsum_pos b₁) (hsum_pos j)] at hle
    exact div_nonneg (by linarith) (le_of_lt hΔ_pos)
  have hcol_cone : ∀ j : Fin N, col j = α j • col b₁ + β j • col b₂ := fun j => by
    refine hπ_inj (col j) (α j • col b₁ + β j • col b₂)
      (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b₁, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b₂, rfl⟩))) ?_ ?_
    · have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col, α, β]
      field_simp [hΔ_ne]; dsimp [Δ]; ring
    · have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ_pos
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col, α, β]
      field_simp [hΔ_ne]; dsimp [Δ]; ring
  -- Every zero-diagonal index `j` lies on ray `b₁` (`β j = 0`) OR ray `b₂` (`α j = 0`)!
  have hzero_diag_ray : ∀ j : Fin N, B j j = 0 → β j = 0 ∨ α j = 0 := by
    intro j hj0
    rcases hrow_pos j with ⟨k, hk⟩
    have hk_eq := congrFun (hcol_cone k) j
    have hk_pos : 0 < BR j k := by simpa [BR] using (show (0 : ℝ) < (B j k : ℝ) by exact_mod_cast hk)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col] at hk_eq
    have hnn_b1 : 0 ≤ BR j b₁ := by simpa [BR] using (show (0 : ℝ) ≤ (B j b₁ : ℝ) by exact_mod_cast hB_nn j b₁)
    have hnn_b2 : 0 ≤ BR j b₂ := by simpa [BR] using (show (0 : ℝ) ≤ (B j b₂ : ℝ) by exact_mod_cast hB_nn j b₂)
    have hpos_b : 0 < BR j b₁ ∨ 0 < BR j b₂ := by
      by_contra hnone; push Not at hnone
      have z1 : BR j b₁ = 0 := le_antisymm hnone.1 hnn_b1
      have z2 : BR j b₂ = 0 := le_antisymm hnone.2 hnn_b2
      rw [z1, z2] at hk_eq; linarith
    have hjj_eq := congrFun (hcol_cone j) j
    have hjj0 : BR j j = 0 := by simpa [BR] using (show (B j j : ℝ) = 0 by exact_mod_cast hj0)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col, hjj0] at hjj_eq
    rcases hpos_b with hb1p | hb2p
    · right; nlinarith [hα_nn j, hβ_nn j, hnn_b2]
    · left; nlinarith [hα_nn j, hβ_nn j, hnn_b1]
  -- Group indices into at most `d + 2` ray classes in `Fin (N + 2)`!
  let grp : Fin N → Fin (N + 2) := fun j =>
    if 0 < B j j then ⟨j.val, by omega⟩
    else if β j = 0 then ⟨N, by omega⟩
    else ⟨N + 1, by omega⟩
  let G : Finset (Fin (N + 2)) := Finset.univ.image grp
  have hG_le : G.card ≤ d + 2 := by
    let posImg : Finset (Fin (N + 2)) :=
      (Finset.univ.filter fun j : Fin N => 0 < B j j).image fun j => ⟨j.val, by omega⟩
    have hsub : G ⊆ posImg ∪ {⟨N, by omega⟩, ⟨N + 1, by omega⟩} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      dsimp [grp]
      split_ifs with hpos hβ
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, rfl⟩)
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
    calc G.card ≤ (posImg ∪ {⟨N, by omega⟩, ⟨N + 1, by omega⟩}).card := Finset.card_le_card hsub
      _ ≤ posImg.card + ({⟨N, by omega⟩, ⟨N + 1, by omega⟩} : Finset (Fin (N + 2))).card :=
          Finset.card_union_le _ _
      _ ≤ d + 2 := Nat.add_le_add Finset.card_image_le (Finset.card_le_two)
  -- Ray representative vector for each `g : Fin (N + 2)`!
  let rayRep : Fin (N + 2) → Fin N := fun g =>
    if hg : g.val < N then ⟨g.val, hg⟩
    else if g.val = N then b₁
    else b₂
  have hcol_prop_rep : ∀ j : Fin N, ∀ i r : Fin N,
      (B i j).toNat * (B r (rayRep (grp j))).toNat = (B r j).toNat * (B i (rayRep (grp j))).toNat := by
    intro j i r
    have hnat_mul : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → ((a.toNat * b.toNat : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) := by
      intro a b ha hb; rw [Nat.cast_mul, ← Int.cast_natCast a.toNat, ← Int.cast_natCast b.toNat, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    have hR : (B i j : ℝ) * (B r (rayRep (grp j)) : ℝ) = (B r j : ℝ) * (B i (rayRep (grp j)) : ℝ) := by
      by_cases hpos : 0 < B j j
      · have hgrp : grp j = ⟨j.val, by omega⟩ := by dsimp [grp]; rw [if_pos hpos]
        have hrep : rayRep (grp j) = j := by rw [hgrp]; dsimp [rayRep]; simp [j.isLt]
        rw [hrep]; ring
      · by_cases hβ : β j = 0
        · have hgrp : grp j = ⟨N, by omega⟩ := by dsimp [grp]; rw [if_neg hpos, if_pos hβ]
          have hrep : rayRep (grp j) = b₁ := by rw [hgrp]; dsimp [rayRep]; simp
          rw [hrep]
          have hi := congrFun (hcol_cone j) i
          have hr := congrFun (hcol_cone j) r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col, BR, Matrix.map_apply,
            Int.coe_castRingHom, hβ, zero_mul, add_zero] at hi hr
          rw [hi, hr]; ring
        · have hgrp : grp j = ⟨N + 1, by omega⟩ := by dsimp [grp]; rw [if_neg hpos, if_neg hβ]
          have hrep : rayRep (grp j) = b₂ := by
            rw [hgrp]; dsimp [rayRep]
            simp [show ¬ (N + 1 < N) by omega]
          rw [hrep]
          have hj0 : B j j = 0 := le_antisymm (not_lt.mp hpos) (hB_nn j j)
          have hα0 : α j = 0 := (hzero_diag_ray j hj0).resolve_left hβ
          have hi := congrFun (hcol_cone j) i
          have hr := congrFun (hcol_cone j) r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col, BR, Matrix.map_apply,
            Int.coe_castRingHom, hα0, zero_mul, zero_add] at hi hr
          rw [hi, hr]; ring
    have h1 := hnat_mul (B i j) (B r (rayRep (grp j))) (hB_nn i j) (hB_nn r _)
    have h2 := hnat_mul (B r j) (B i (rayRep (grp j))) (hB_nn r j) (hB_nn i _)
    exact_mod_cast (h1.trans (hR.trans h2.symm))
  -- Build nonnegative integral matrices `X : N × M` and `Y : M × N` with `B = X * Y`!
  let M := G.card
  let eG : Fin M ≃ G := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let colGcd : Fin N → ℕ := fun j => Finset.univ.gcd fun i : Fin N => (B i j).toNat
  let X : Matrix (Fin N) (Fin M) ℤ := Matrix.of fun i a =>
    (((B i (rayRep (eG a).1)).toNat / colGcd (rayRep (eG a).1) : ℕ) : ℤ)
  let Y : Matrix (Fin M) (Fin N) ℤ := Matrix.of fun a j =>
    if grp j = (eG a).1 then (colGcd j : ℤ) else 0
  have hX_nn : ∀ i a, 0 ≤ X i a := fun i a => Nat.cast_nonneg _
  have hY_nn : ∀ a j, 0 ≤ Y a j := fun a j => by dsimp [Y]; split_ifs <;> positivity
  have hXY : B = X * Y := by
    funext i j
    rw [Matrix.mul_apply]
    let a₀ : Fin M := eG.symm ⟨grp j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_eq_single a₀]
    · have ha₀ : (eG a₀).1 = grp j := by simp [a₀]
      simp only [X, Y, Matrix.of_apply, ha₀, ↓reduceIte]
      have hu : ∃ r, 0 < (B r j).toNat := by
        rcases hcol_pos j with ⟨r, hr⟩; exact ⟨r, by omega⟩
      have hw : ∃ r, 0 < (B r (rayRep (grp j))).toNat := by
        rcases hcol_pos (rayRep (grp j)) with ⟨r, hr⟩; exact ⟨r, by omega⟩
      have hgcd := prop_nat_vec_gcd_eq (fun r => (B r j).toNat) (fun r => (B r (rayRep (grp j))).toNat)
        hu hw (hcol_prop_rep j)
      have hnat : (B i j).toNat = colGcd j * ((B i (rayRep (grp j))).toNat / colGcd (rayRep (grp j))) := hgcd.2.2 i
      have hint : B i j = ((B i j).toNat : ℤ) := (Int.toNat_of_nonneg (hB_nn i j)).symm
      rw [hint, hnat]; push_cast; ring
    · intro a _ ha
      have hne : grp j ≠ (eG a).1 := fun heq => ha (by
        apply eG.injective; exact Subtype.ext (by simp [a₀, heq]))
      simp [Y, hne]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  -- Primitivity of `A = Y * X` via `(Y * X)^(m_pow + 1) = Y * B^m_pow * X > 0`!
  let A : Matrix (Fin M) (Fin M) ℤ := Y * X
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨grp ⟨0, hN_pos⟩, Finset.mem_image.mpr ⟨⟨0, hN_pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hX_col_pos : ∀ a : Fin M, ∃ i : Fin N, 0 < X i a := by
    intro a
    let r0 := rayRep (eG a).1
    rcases hcol_pos r0 with ⟨i, hi⟩
    have hgu_pos : 0 < colGcd r0 := by
      exact Nat.pos_of_ne_zero fun h0 => by
        have hdvd : colGcd r0 ∣ (B i r0).toNat := Finset.gcd_dvd (Finset.mem_univ i)
        rw [h0, zero_dvd_iff] at hdvd; omega
    have hmul : colGcd r0 * ((B i r0).toNat / colGcd r0) = (B i r0).toNat :=
      Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))
    have hdiv_pos : 0 < (B i r0).toNat / colGcd r0 := by
      by_contra h0
      have hz : (B i r0).toNat / colGcd r0 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, mul_zero] at hmul; omega
    refine ⟨i, ?_⟩
    change 0 < (((B i r0).toNat / colGcd r0 : ℕ) : ℤ); exact_mod_cast hdiv_pos
  have hY_row_pos : ∀ a : Fin M, ∃ j : Fin N, 0 < Y a j := by
    intro a
    rcases Finset.mem_image.mp (eG a).2 with ⟨j, _, hj⟩
    refine ⟨j, ?_⟩
    dsimp [Y]; rw [if_pos hj]
    rcases hcol_pos j with ⟨i, hi⟩
    have hpos : 0 < colGcd j := Nat.pos_of_ne_zero fun h0 => by
      have hdvd : colGcd j ∣ (B i j).toNat := Finset.gcd_dvd (Finset.mem_univ i)
      rw [h0, zero_dvd_iff] at hdvd; omega
    exact_mod_cast hpos
  have hA_pow : ∀ k : ℕ, A ^ (k + 1) = Y * B ^ k * X := by
    intro k
    induction k with
    | zero => simp [A]
    | succ k ih =>
      calc A ^ (k + 2) = A ^ (k + 1) * (Y * X) := pow_succ A (k + 1)
        _ = (Y * B ^ k * X) * (Y * X) := by rw [ih]
        _ = Y * (B ^ k * (X * Y)) * X := by simp only [Matrix.mul_assoc]
        _ = Y * B ^ (k + 1) * X := by rw [← hXY, ← pow_succ]
  have hA_nn : ∀ a b, 0 ≤ A a b := fun a b => by
    dsimp [A]; rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun r _ => mul_nonneg (hY_nn a r) (hX_nn r b)
  have hprim_A : IsPrimitiveInt A := by
    refine ⟨hM_pos, hA_nn, m_pow + 1, by omega, fun a b => ?_⟩
    rw [hA_pow m_pow, Matrix.mul_apply]
    rcases hY_row_pos a with ⟨j₀, hj₀⟩
    rcases hX_col_pos b with ⟨i₀, hi₀⟩
    have hterm_nn : ∀ r : Fin N, 0 ≤ (Y * B ^ m_pow) a r * X r b := by
      intro r
      refine mul_nonneg ?_ (hX_nn r b)
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (hY_nn a s) (le_of_lt (hBm_pos s r))
    have hi₀_pos : 0 < (Y * B ^ m_pow) a i₀ * X i₀ b := by
      refine mul_pos ?_ hi₀
      rw [Matrix.mul_apply]
      have hsub_nn : ∀ s : Fin N, 0 ≤ Y a s * (B ^ m_pow) s i₀ := fun s =>
        mul_nonneg (hY_nn a s) (le_of_lt (hBm_pos s i₀))
      have hge := Finset.single_le_sum (fun s _ => hsub_nn s) (Finset.mem_univ j₀)
      have hpos0 : 0 < Y a j₀ * (B ^ m_pow) j₀ i₀ := mul_pos hj₀ (hBm_pos j₀ i₀)
      linarith
    have hge := Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_univ i₀)
    linarith
  have hd_le_trZ : (d : ℤ) ≤ B.trace := by
    dsimp [d, Matrix.trace, Matrix.diag]
    calc ((Finset.univ.filter fun i : Fin N => 0 < B i i).card : ℤ)
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin N => 0 < B i i), (1 : ℤ) := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => 0 < B i i), B i i :=
          Finset.sum_le_sum fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
      _ ≤ ∑ i : Fin N, B i i :=
          Finset.sum_le_univ_sum_of_nonneg fun i => hB_nn i i
  exact ⟨M, A, hG_le, by omega, by omega, by omega, hprim_A, ⟨X, Y, hX_nn, hY_nn, hXY, rfl⟩⟩

/-! ### Part 4: Proposition 8.3 (Infinite Family of Minimum Order Four) -/

set_option maxHeartbeats 600000 in
/-- **Proposition 8.3 (`proposition_8_3_minimum_order_four_family`)**:
For every integer `h ≥ 1`, set `m = 4 h - 1`, `B = !![2 h, m; m, 1 - 2 h]`,
and `k = (5 m^2 - 1) / 4 = 20 h^2 - 10 h + 1`.
1. The explicit `4 × 4` matrix `A` is primitive (`A^3 > 0`), shift equivalent over `ℤ` to `B`
   at lag `2`, and strongly shift equivalent over `ℤ` to `B`.
2. No nonnegative integral matrix of order `≤ 3` is shift equivalent (or strongly shift
   equivalent) over `ℤ` to `B` (so order `4` is minimal).
3. The nonzero spectrum alone is realized by the primitive order-2 companion `!![0, k; 1, 1]`. -/
theorem proposition_8_3_minimum_order_four_family (h : ℕ) (hh : 1 ≤ h) :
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
    revCharPoly C₂ = revCharPoly B := by
  intro m B k d b A X Y C₂
  have hhZ : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
  have hm_ge3 : 3 ≤ m := by dsimp [m]; omega
  have hk_rel : 4 * k = 5 * m ^ 2 - 1 := by dsimp [k, m]; ring
  have hk_pos : 1 ≤ k := by dsimp [k]; nlinarith
  have hd_pos : 4 ≤ d := by dsimp [d]; omega
  have hb_sub_pos : 2 ≤ b - (h : ℤ) := by dsimp [b]; nlinarith
  have hb_pos : 3 ≤ b := by dsimp [b]; nlinarith
  have hhd_pos : 4 ≤ (h : ℤ) * d := by nlinarith
  -- 1. Primitivity of `A`: `A ≥ 0` and every entry of `A^3` is strictly positive!
  have hprim_A : IsPrimitiveInt A := by
    refine ⟨by omega, fun i j => by fin_cases i <;> fin_cases j <;> simp [A] <;> omega,
      3, by omega, fun i j => ?_⟩
    rw [pow_succ, sq]
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith
  -- 2. Lag-2 shift equivalence `A ~ B` and strong shift equivalence!
  have hAX : A * X = X * B := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, X, m, d, b, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hYA : Y * A = B * Y := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Y, m, d, b, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hXY : X * Y = A ^ 2 := by
    funext i j; rw [sq]; fin_cases i <;> fin_cases j <;>
      simp [A, X, Y, d, b, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hYX : Y * X = B ^ 2 := by
    funext i j; rw [sq]; fin_cases i <;> fin_cases j <;>
      simp [B, X, Y, m, d, b, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have hSE_A : ShiftEquivalent A B := ⟨2, by omega, X, Y, hAX, hYA, hXY, hYX⟩
  have hSSE_A : StrongShiftEquivalent A B := strongShiftEquivalent_of_shiftEquivalent_int hSE_A
  -- 3. Reversed characteristic polynomial of `B` and order-2 primitive companion `C₂`!
  have hrev_B : revCharPoly B = 1 - Polynomial.X - Polynomial.C k * Polynomial.X ^ 2 := by
    rw [revCharPoly_fin2]
    have htr : 2 * (h : ℤ) + (1 - 2 * (h : ℤ)) = 1 := by ring
    have hdt : 2 * (h : ℤ) * (1 - 2 * (h : ℤ)) - m * m = -k := by dsimp [m, k]; ring
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, htr, hdt, map_one, map_neg]
    ring
  have hrev_C2 : revCharPoly C₂ = revCharPoly B := by
    rw [hrev_B, revCharPoly_fin2]
    simp [C₂]; ring
  have hprim_C2 : IsPrimitiveInt C₂ := by
    refine ⟨by omega, fun i j => by fin_cases i <;> fin_cases j <;> (simp [C₂]; try omega),
      2, by omega, fun i j => ?_⟩
    rw [sq]; fin_cases i <;> fin_cases j <;> simp [C₂, Matrix.mul_apply, Fin.sum_univ_two] <;> omega
  -- 4. Minimum order 4: no nonnegative integral matrix of order `≤ 3` is shift equivalent to `B`!
  have hmin_SE : ∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B := by
    intro N hN C₀ hnn₀ hSE₀
    -- Pad to `3 × 3` nonnegative `C₁` shift equivalent to `B`!
    rcases exists_nonneg_pad3 hN C₀ hnn₀ with ⟨C₁, hnn₁, hSE₁⟩
    have hSE₁B : ShiftEquivalent C₁ B := hSE₁.trans hSE₀
    have htr₁ : C₁ 0 0 + C₁ 1 1 + C₁ 2 2 = 1 := by
      have h1 := shiftEquivalent_tracePow_eq_int hSE₁B le_rfl
      have hBtr : B.trace = 1 := by rw [Matrix.trace]; simp [B, Matrix.diag, Fin.sum_univ_two]
      simp only [tracePow, pow_one, hBtr] at h1
      rw [Matrix.trace] at h1; simpa [Matrix.diag, Fin.sum_univ_three] using h1
    -- Permute diagonal of `C₁` so `C 0 0 = 1, C 1 1 = 0, C 2 2 = 0`!
    have hex_perm : ∃ σ : Equiv.Perm (Fin 3), C₁ (σ 0) (σ 0) = 1 ∧ C₁ (σ 1) (σ 1) = 0 ∧ C₁ (σ 2) (σ 2) = 0 := by
      have h0 := hnn₁ 0 0; have h1 := hnn₁ 1 1; have h2 := hnn₁ 2 2
      have hcases : (C₁ 0 0 = 1 ∧ C₁ 1 1 = 0 ∧ C₁ 2 2 = 0) ∨
          (C₁ 1 1 = 1 ∧ C₁ 0 0 = 0 ∧ C₁ 2 2 = 0) ∨
          (C₁ 2 2 = 1 ∧ C₁ 1 1 = 0 ∧ C₁ 0 0 = 0) := by omega
      rcases hcases with ⟨a0, a1, a2⟩ | ⟨a1, a0, a2⟩ | ⟨a2, a1, a0⟩
      · exact ⟨Equiv.refl _, a0, a1, a2⟩
      · exact ⟨Equiv.swap 0 1, by simp [a1], by simp [a0],
          by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact a2⟩
      · exact ⟨Equiv.swap 0 2, by simp [a2],
          by rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact a1, by simp [a0]⟩
    rcases hex_perm with ⟨σ, h00, h11, h22⟩
    let C : Matrix (Fin 3) (Fin 3) ℤ := C₁.submatrix σ σ
    have hnn : ∀ i j, 0 ≤ C i j := (shiftEquivalent_perm_conj C₁ σ).2 hnn₁
    have hSE : ShiftEquivalent C B := (shiftEquivalent_perm_conj C₁ σ).1.trans hSE₁B
    have hrevC : revCharPoly C = 1 - Polynomial.X - Polynomial.C k * Polynomial.X ^ 2 := by
      rw [shiftEquivalent_revCharPoly_eq_int hSE, hrev_B]
    rw [revCharPoly_fin3_diag100 C h00 h11 h22] at hrevC
    let u : ℤ := C 0 1 * C 1 0
    let v : ℤ := C 0 2 * C 2 0
    let r : ℤ := C 1 2 * C 2 1
    let L₁ : ℤ := C 0 1 * C 1 2 * C 2 0
    let L₂ : ℤ := C 0 2 * C 2 1 * C 1 0
    have hu_nn : 0 ≤ u := mul_nonneg (hnn 0 1) (hnn 1 0)
    have hv_nn : 0 ≤ v := mul_nonneg (hnn 0 2) (hnn 2 0)
    have hr_nn : 0 ≤ r := mul_nonneg (hnn 1 2) (hnn 2 1)
    have hsum_k : u + v + r = k := by
      have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hrevC
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
      dsimp [u, v, r]; linarith
    have hr_eq_L : r = L₁ + L₂ := by
      have hc := congrArg (fun p : ℤ[X] => p.coeff 3) hrevC
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
      dsimp [r, L₁, L₂]; linarith
    -- Exact Cayley–Hamilton identity `k • C = C ^ 2 * (C - 1)` via `Matrix.aeval_self_charpoly`!
    have hC00 : C 0 0 = 1 := h00
    have hC11 : C 1 1 = 0 := h11
    have hC22 : C 2 2 = 0 := h22
    have hCH : k • C = C ^ 2 * (C - 1) := by
      have hcharC : C.charpoly = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C k * Polynomial.X := by
        rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
        have h01 : (0 : Fin 3) ≠ 1 := by decide
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply,
          Matrix.scalar_apply, ↓reduceIte, h01, h02, h10, h12, h20, h21, hC00, hC11, hC22, map_zero, map_one]
        have hsumP := congrArg Polynomial.C hsum_k
        have hrP := congrArg Polynomial.C hr_eq_L
        simp only [u, v, r, L₁, L₂, map_add, map_mul] at hsumP hrP
        linear_combination -Polynomial.X * hsumP + hrP
      have hC3 : C ^ 3 - C ^ 2 - k • C = 0 := by
        have h := Matrix.aeval_self_charpoly C
        rw [hcharC, map_sub, map_sub, map_pow, map_pow, map_mul, Polynomial.aeval_X,
          Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h
        exact h
      rw [Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
      calc k • C = (C ^ 3 - C ^ 2) - (C ^ 3 - C ^ 2 - k • C) := by abel
        _ = C ^ 3 - C ^ 2 := by rw [hC3, sub_zero]
    -- Induction: `k ^ n • C = C ^ (n + 1) * (C - 1) ^ n`!
    have hCH_pow : ∀ n : ℕ, (k ^ n) • C = C ^ (n + 1) * (C - 1) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        calc (k ^ (n + 1)) • C = k ^ n • (k • C) := by rw [pow_succ, mul_smul]
          _ = k ^ n • (C * (C * (C - 1))) := by rw [hCH, sq, Matrix.mul_assoc]
          _ = (k ^ n • C) * (C * (C - 1)) := by rw [Matrix.smul_mul]
          _ = (C ^ (n + 1) * (C - 1) ^ n) * (C * (C - 1)) := by rw [ih]
          _ = C ^ (n + 2) * (C - 1) ^ (n + 1) := by
              have hcomm : Commute C (C - 1) := by
                dsimp [Commute, SemiconjBy]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
              have hcomm_n : (C - 1) ^ n * C = C * (C - 1) ^ n := (hcomm.symm.pow_left n).eq
              calc C ^ (n + 1) * (C - 1) ^ n * (C * (C - 1))
                  = C ^ (n + 1) * ((C - 1) ^ n * C) * (C - 1) := by simp only [Matrix.mul_assoc]
                _ = C ^ (n + 1) * (C * (C - 1) ^ n) * (C - 1) := by rw [hcomm_n]
                _ = (C ^ (n + 1) * C) * ((C - 1) ^ n * (C - 1)) := by simp only [Matrix.mul_assoc]
                _ = C ^ (n + 2) * (C - 1) ^ (n + 1) := by rw [← pow_succ, ← pow_succ]
    -- Use shift equivalence lag `e ≥ 1`: `m` divides every entry of `(C - (2 h) • 1) * C ^ e`!
    rcases hSE with ⟨e, he, J, K, hCJ, _, hJK, _⟩
    let s : ℤ := 2 * (h : ℤ)
    let M0 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, -1]
    have hB_mod : B - s • (1 : Matrix (Fin 2) (Fin 2) ℤ) = m • M0 := by
      funext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> (simp [B, M0, s, m]; try ring)
    have hmod_e : (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * C ^ e = m • (J * M0 * K) := by
      calc (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * C ^ e
          = (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * (J * K) := by rw [hJK]
        _ = (C * J - s • J) * K := by rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (J * B - J * (s • (1 : Matrix (Fin 2) (Fin 2) ℤ))) * K := by rw [hCJ, Matrix.mul_smul, Matrix.mul_one]
        _ = J * (B - s • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * K := by rw [← Matrix.mul_sub]
        _ = m • (J * M0 * K) := by rw [hB_mod, Matrix.mul_smul, Matrix.smul_mul]
    have hmod_C2 : ∀ i j : Fin 3, m ∣ (k ^ (e - 1) * ((C ^ 2 - s • C) i j)) := by
      let Qmat : Matrix (Fin 3) (Fin 3) ℤ := J * M0 * K * (C - 1) ^ (e - 1)
      have hprod : (k ^ (e - 1)) • (C ^ 2 - s • C) = m • Qmat := by
        have h1 : C ^ 2 - s • C = (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * C := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sq]
        calc (k ^ (e - 1)) • (C ^ 2 - s • C)
            = (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * ((k ^ (e - 1)) • C) := by rw [h1, Matrix.mul_smul]
          _ = (C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * (C ^ e * (C - 1) ^ (e - 1)) := by
                have heq : e - 1 + 1 = e := by omega
                rw [hCH_pow (e - 1), heq]
          _ = ((C - s • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * C ^ e) * (C - 1) ^ (e - 1) := by rw [Matrix.mul_assoc]
          _ = m • Qmat := by dsimp [Qmat]; rw [hmod_e, Matrix.smul_mul]
      intro i j
      have hij := congrFun (congrFun hprod i) j
      exact ⟨Qmat i j, by simpa using hij⟩
    have hcop_mk : IsCoprime m k := ⟨5 * m, -4, by linear_combination hk_rel⟩
    have hcop_pow : IsCoprime m (k ^ (e - 1)) := hcop_mk.pow_right
    have hdvd_C2 : ∀ i j : Fin 3, m ∣ (C ^ 2 - s • C) i j := fun i j =>
      hcop_pow.dvd_of_dvd_mul_left (hmod_C2 i j)
    -- Read the three diagonal divisibilities modulo `m`!
    have hd0 : m ∣ (1 + u + v - s) := by
      have heq : (C ^ 2 - s • C) 0 0 = 1 + u + v - s := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq, Matrix.mul_apply,
          Fin.sum_univ_three, hC00, u, v]; ring
      exact heq ▸ hdvd_C2 0 0
    have hd1 : m ∣ (u + r) := by
      have heq : (C ^ 2 - s • C) 1 1 = u + r := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq, Matrix.mul_apply,
          Fin.sum_univ_three, hC11, u, r]; ring
      exact heq ▸ hdvd_C2 1 1
    have hd2 : m ∣ (v + r) := by
      have heq : (C ^ 2 - s • C) 2 2 = v + r := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq, Matrix.mul_apply,
          Fin.sum_univ_three, hC22, v, r]; ring
      exact heq ▸ hdvd_C2 2 2
    have hcop_m4 : IsCoprime m 4 := ⟨-1, (h : ℤ), by dsimp [m]; ring⟩
    have hd_uv : m ∣ (u - v) := by
      have hcomb : u - v = (u + r) - (v + r) := by ring
      rw [hcomb]; exact dvd_sub hd1 hd2
    have hd_u : m ∣ (u + (h : ℤ)) := by
      have h4u : m ∣ 4 * (u + (h : ℤ)) := by
        have hcomb : 4 * (u + (h : ℤ)) = 2 * (1 + u + v - s) + 2 * (u - v) + 2 * m := by
          dsimp [s, m]; ring
        rw [hcomb]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd0 2) (dvd_mul_of_dvd_right hd_uv 2))
          (dvd_mul_left m 2)
      exact hcop_m4.dvd_of_dvd_mul_left h4u
    have hd_v : m ∣ (v + (h : ℤ)) := by
      have hcomb : v + (h : ℤ) = (u + (h : ℤ)) - (u - v) := by ring
      rw [hcomb]; exact dvd_sub hd_u hd_uv
    have hd_r : m ∣ (r - (h : ℤ)) := by
      have hcomb : r - (h : ℤ) = (u + r) - (u + (h : ℤ)) := by ring
      rw [hcomb]; exact dvd_sub hd1 hd_u
    have hu_ge : 3 * (h : ℤ) - 1 ≤ u := by
      rcases hd_u with ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by nlinarith [hu_nn, hhZ, hm_ge3]
      nlinarith [hm_ge3]
    have hv_ge : 3 * (h : ℤ) - 1 ≤ v := by
      rcases hd_v with ⟨t, ht⟩
      have ht_pos : 1 ≤ t := by nlinarith [hv_nn, hhZ, hm_ge3]
      nlinarith [hm_ge3]
    have hr_pos : 1 ≤ r := by
      by_contra hle
      have hr0 : r = 0 := by omega
      rw [hr0, zero_sub, dvd_neg] at hd_r
      rcases hd_r with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra hne
        have : |t| ≥ 1 := Int.one_le_abs hne
        have habs : |(h : ℤ)| = |m| * |t| := by rw [ht, abs_mul]
        rw [abs_of_pos (by omega : (0 : ℤ) < (h : ℤ)), abs_of_pos (by omega : (0 : ℤ) < m)] at habs
        dsimp [m] at habs; nlinarith
      rw [ht0, mul_zero] at ht; omega
    -- AM-GM from `r = L₁ + L₂` and `L₁ * L₂ = u * v * r` gives `r ≥ 4 u v`!
    have hL_prod : L₁ * L₂ = u * v * r := by dsimp [L₁, L₂, u, v, r]; ring
    have hr_ge_4uv : 4 * u * v ≤ r := by
      have hsq : 0 ≤ (L₁ - L₂) ^ 2 := sq_nonneg _
      have h1 : 4 * u * v * r ≤ r ^ 2 := by nlinarith [hr_eq_L, hL_prod, hsq]
      nlinarith [hr_pos]
    -- Final contradiction: `k = u + v + r ≥ 36 h^2 - 18 h + 2 > 20 h^2 - 10 h + 1 = k`!
    have h4uv : 4 * (3 * (h : ℤ) - 1) ^ 2 ≤ 4 * u * v := by
      have h0 : 0 ≤ 3 * (h : ℤ) - 1 := by linarith
      have hmul : (3 * (h : ℤ) - 1) * (3 * (h : ℤ) - 1) ≤ u * v := mul_le_mul hu_ge hv_ge h0 (by linarith)
      have hsq : (3 * (h : ℤ) - 1) ^ 2 = (3 * (h : ℤ) - 1) * (3 * (h : ℤ) - 1) := sq _
      linarith
    have h4_eq : 4 * (3 * (h : ℤ) - 1) ^ 2 = 36 * (h : ℤ) ^ 2 - 24 * (h : ℤ) + 4 := by ring
    have hsq_pos : 0 < (4 * (h : ℤ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hdiff : 16 * (h : ℤ) ^ 2 - 8 * (h : ℤ) + 1 = (4 * (h : ℤ) - 1) ^ 2 := by ring
    dsimp [k] at hsum_k
    linarith
  have hmin_SSE : ∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ StrongShiftEquivalent C B :=
    fun N hN C hnn hSSE => hmin_SE N hN C hnn hSSE.toShiftEquivalent
  exact ⟨hk_rel, hprim_A, hAX, hYA, hXY, hYX, hSE_A, hSSE_A, hmin_SE, hmin_SSE, hprim_C2, hrev_C2⟩

/-! ### Part 4b: Historical 1993 Example (Boyle–Handelman p. 147, Optimal Order 4) -/

/-- **Historical 1993 example (`example_bh1993_optimal_order4`)**:
For Boyle–Handelman's 1993 matrix `B₀ = !![2, 3; 3, -1]`:
1. The explicit `4 × 4` matrix `A₀` satisfies `A₀^3 ≥ 2` entrywise (hence `IsPrimitiveInt A₀`),
   exact lag-2 shift-equivalence identities with `X, Y`, and `StrongShiftEquivalent A₀ B₀`.
2. No nonnegative integral matrix of order `≤ 3` is shift equivalent or strongly shift equivalent
   over `ℤ` to `B₀` (so order `4` is minimal, matching `h = 1` of Proposition 8.3). -/
theorem example_bh1993_optimal_order4 :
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
    (∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ StrongShiftEquivalent C B₀) := by
  intro B₀ A₀ X Y
  have hA3 : ∀ i j, 2 ≤ (A₀ ^ 3) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A₀, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have hnn : ∀ i j, 0 ≤ A₀ i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have h1 : A₀ * X = X * B₀ := by decide
  have h2 : Y * A₀ = B₀ * Y := by decide
  have h3 : X * Y = A₀ ^ 2 := by decide
  have h4 : Y * X = B₀ ^ 2 := by decide
  have hprim : IsPrimitiveInt A₀ :=
    ⟨by omega, hnn, 3, by omega, fun i j => by have := hA3 i j; omega⟩
  have hSE : ShiftEquivalent A₀ B₀ := ⟨2, by omega, X, Y, h1, h2, h3, h4⟩
  rcases proposition_8_3_minimum_order_four_family 1 le_rfl with
    ⟨_, _, _, _, _, _, _, _, hnoSE_raw, hnoSSE_raw, _, _⟩
  have hB_eq : (!![2 * ((1 : ℕ) : ℤ), 4 * ((1 : ℕ) : ℤ) - 1;
      4 * ((1 : ℕ) : ℤ) - 1, 1 - 2 * ((1 : ℕ) : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) = B₀ := by
    decide
  have hnoSE : ∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ,
      (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C B₀ := by
    simpa [hB_eq] using hnoSE_raw
  have hnoSSE : ∀ (N : ℕ), N ≤ 3 → ∀ C : Matrix (Fin N) (Fin N) ℤ,
      (∀ i j, 0 ≤ C i j) → ¬ StrongShiftEquivalent C B₀ := by
    simpa [hB_eq] using hnoSSE_raw
  have hA3_min : ∃ i j, (A₀ ^ 3) i j = 2 := ⟨3, 2, by decide⟩
  exact ⟨hA3, hA3_min, hprim, h1, h2, h3, h4, hSE, strongShiftEquivalent_of_shiftEquivalent_int hSE, hnoSE, hnoSSE⟩

/-! ### Part 5: Benchmark Matrix `M = !![3, 5; 7, -2]` (Optimal Order 3) -/

/-- **Benchmark matrix `M = !![3, 5; 7, -2]` (`example_M_optimal_order3`)**:
1. `F G = M` and `A = G F = !![1, 1, 1; 1, 0, 2; 8, 16, 0]` is primitive (`A^2 > 0`) and
   elementarily strongly shift equivalent over `ℤ` to `M`.
2. No nonnegative integral matrix of order `≤ 2` is shift equivalent over `ℤ` to `M` (proved
   by the mod-5 quadratic form `Q_M(x, y) ≡ 2 x^2 (mod 5)` obstruction). -/
theorem example_M_optimal_order3 :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![3, 5; 7, -2]
    let F : Matrix (Fin 2) (Fin 3) ℤ := !![1, 2, 0; 0, -1, 1]
    let G : Matrix (Fin 3) (Fin 2) ℤ := !![1, 1; 1, 2; 8, 0]
    let A : Matrix (Fin 3) (Fin 3) ℤ := G * F
    M = F * G ∧
    IsPrimitiveInt A ∧
    ElemStrongShiftEquivalent A M ∧
    StrongShiftEquivalent A M ∧
    ShiftEquivalent A M ∧
    (∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C M) := by
  intro M F G A
  have hFG : M = F * G := by decide
  have hA2 : ∀ i j, 0 < (A ^ 2) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A, F, G, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A, F, G]
  have hprim : IsPrimitiveInt A := ⟨by omega, hAnn, 2, by omega, hA2⟩
  have hESSE : ElemStrongShiftEquivalent A M := ⟨G, F, rfl, hFG⟩
  have hSSE : StrongShiftEquivalent A M := Relation.ReflTransGen.single hESSE
  have hSE : ShiftEquivalent A M := hSSE.toShiftEquivalent
  have hrev_M : revCharPoly M = 1 - Polynomial.X - Polynomial.C 41 * Polynomial.X ^ 2 := by
    rw [revCharPoly_fin2]; simp [M, map_neg]; ring
  have hmin : ∀ (N : ℕ), N ≤ 2 → ∀ C : Matrix (Fin N) (Fin N) ℤ, (∀ i j, 0 ≤ C i j) → ¬ ShiftEquivalent C M := by
    intro N hN C₀ hnn₀ hSE₀
    have hrev := shiftEquivalent_revCharPoly_eq_int hSE₀
    rw [hrev_M] at hrev
    have hN012 : N = 0 ∨ N = 1 ∨ N = 2 := by omega
    rcases hN012 with rfl | rfl | rfl
    · rw [revCharPoly_fin0] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
    · rw [revCharPoly_fin1] at hrev
      have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hrev
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      simp at hc
    · rw [revCharPoly_fin2] at hrev
      have htr : C₀ 0 0 + C₀ 1 1 = 1 := by
        have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hrev
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        simp at hc; linarith
      have hdet : C₀ 0 0 * C₀ 1 1 - C₀ 0 1 * C₀ 1 0 = -41 := by
        have hc := congrArg (fun p : ℤ[X] => p.coeff 2) hrev
        simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
        simp at hc; linarith
      -- Permute so `C = !![1, r; s, 0]` with `r * s = 41`, `r, s ≥ 1`!
      have h0 := hnn₀ 0 0; have h1 := hnn₀ 1 1
      have hex_C : ∃ (r s : ℤ), 1 ≤ r ∧ 1 ≤ s ∧ r * s = 41 ∧
          ShiftEquivalent M !![1, r; s, 0] := by
        have h01 : (C₀ 0 0 = 1 ∧ C₀ 1 1 = 0) ∨ (C₀ 0 0 = 0 ∧ C₀ 1 1 = 1) := by omega
        rcases h01 with ⟨a0, a1⟩ | ⟨a0, a1⟩
        · have hrs : C₀ 0 1 * C₀ 1 0 = 41 := by nlinarith [hdet, a0, a1]
          have hC_eq : C₀ = !![1, C₀ 0 1; C₀ 1 0, 0] := by
            funext i j; fin_cases i <;> fin_cases j <;> simp [a0, a1]
          exact ⟨C₀ 0 1, C₀ 1 0, by nlinarith [hnn₀ 0 1, hnn₀ 1 0, hrs],
            by nlinarith [hnn₀ 0 1, hnn₀ 1 0, hrs], hrs, hC_eq ▸ hSE₀.symm⟩
        · let C' := C₀.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)
          have hSE' : ShiftEquivalent M C' := hSE₀.symm.trans (shiftEquivalent_perm_conj C₀ (Equiv.swap 0 1)).1.symm
          have hrs : C₀ 1 0 * C₀ 0 1 = 41 := by nlinarith [hdet, a0, a1]
          have hC_eq : C' = !![1, C₀ 1 0; C₀ 0 1, 0] := by
            funext i j; fin_cases i <;> fin_cases j <;> simp [C', a0, a1]
          exact ⟨C₀ 1 0, C₀ 0 1, by nlinarith [hnn₀ 0 1, hnn₀ 1 0, hrs],
            by nlinarith [hnn₀ 0 1, hnn₀ 1 0, hrs], hrs, hC_eq ▸ hSE'⟩
      rcases hex_C with ⟨r, s, hr1, hs1, hrs, ⟨d, hd, L, R, hML, _, hLR, _⟩⟩
      -- `s ∈ {1, 41}`, so `(s : ZMod 5) = 1`!
      have hs5 : (s : ZMod 5) = 1 := by
        have hs_le : s ≤ 41 := by nlinarith
        have hcases : s = 1 ∨ s = 41 := by
          have hdvd : s.natAbs ∣ 41 := ⟨r.natAbs, by
            have : (s.natAbs * r.natAbs : ℤ) = 41 := by
              rw [Int.natAbs_of_nonneg (by omega : 0 ≤ s), Int.natAbs_of_nonneg (by omega : 0 ≤ r)]; linarith
            exact_mod_cast this.symm⟩
          have hp41 : Nat.Prime 41 := by decide
          rcases hp41.eq_one_or_self_of_dvd s.natAbs hdvd with h1 | h41 <;> omega
        rcases hcases with rfl | rfl <;> decide
      -- `det L ∣ (-41) ^ d`, so `(det L : ZMod 5) = 1 ∨ (det L : ZMod 5) = 4`!
      have hdetL_dvd : L.det.natAbs ∣ 41 ^ d := by
        have hdet_eq : L.det * R.det = (-41) ^ d := by
          have hMdet : M.det = -41 := by decide
          rw [← Matrix.det_mul, hLR, Matrix.det_pow, hMdet]
        refine ⟨R.det.natAbs, ?_⟩
        have h1 : (L.det.natAbs * R.det.natAbs : ℤ) = (41 ^ d : ℤ) := by
          have h2 : |L.det * R.det| = |(-41 : ℤ) ^ d| := congrArg abs hdet_eq
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by omega : (0 : ℤ) < 41),
            Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
          exact_mod_cast h2
        exact_mod_cast h1.symm
      have hdetL5 : (L.det : ZMod 5) = 1 ∨ (L.det : ZMod 5) = 4 := by
        have hp41 : Nat.Prime 41 := by decide
        rcases (Nat.dvd_prime_pow hp41).mp hdetL_dvd with ⟨t, _, ht⟩
        have h41_5 : (41 : ZMod 5) = 1 := by decide
        have habs : L.det = (41 ^ t : ℤ) ∨ L.det = -(41 ^ t : ℤ) := by
          rcases Int.natAbs_eq L.det with hpos | hneg
          · left; rw [hpos, ht]; push_cast; rfl
          · right; rw [hneg, ht]; push_cast; rfl
        rcases habs with hpos | hneg
        · left; rw [hpos]; push_cast; rw [h41_5, one_pow]
        · right; rw [hneg]; push_cast; rw [h41_5, one_pow]; decide
      -- Quadratic form identity: `7 x^2 - 5 x y - 5 y^2 = s * det L` for `(x, y) = (L 0 0, L 1 0)`!
      let x : ℤ := L 0 0
      let y : ℤ := L 1 0
      have h00 := congrFun (congrFun hML 0) 0
      have h10 := congrFun (congrFun hML 1) 0
      simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h10
      have hQ : 7 * x ^ 2 - 5 * x * y - 5 * y ^ 2 = s * L.det := by
        rw [Matrix.det_fin_two]; dsimp [x, y]
        linear_combination x * h10 - y * h00
      have hQ5 : (2 : ZMod 5) * (x : ZMod 5) ^ 2 = (s : ZMod 5) * (L.det : ZMod 5) := by
        have h := congrArg (Int.castRingHom (ZMod 5)) hQ
        simp only [map_sub, map_mul, map_pow, Int.coe_castRingHom] at h
        simp only [Int.cast_ofNat] at h
        have h7 : (7 : ZMod 5) = 2 := by decide
        have h5 : (5 : ZMod 5) = 0 := by decide
        rw [h7, h5] at h
        simpa using h
      rw [hs5, one_mul] at hQ5
      have hno : ∀ z : ZMod 5, (2 : ZMod 5) * z ^ 2 ≠ 1 ∧ (2 : ZMod 5) * z ^ 2 ≠ 4 := by decide
      rcases hdetL5 with h1 | h4
      · exact (hno (x : ZMod 5)).1 (hQ5.trans h1)
      · exact (hno (x : ZMod 5)).2 (hQ5.trans h4)
  exact ⟨hFG, hprim, hESSE, hSSE, hSE, hmin⟩

end GeneralizedSpectralConjecture
