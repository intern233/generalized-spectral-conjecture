/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeneralizedSpectralConjecture.QuadraticDirect

/-!
# Section 8 (Part 2): Concrete Realization Certificates

This file formalizes the remaining explicit realization certificates from Section 8 of the paper:

1. **`example_uniform_family_order31`**: For every `u, v ∈ ℤ` with `u ≥ 3` and `v ≥ 3`, the
   `2 × 2` matrix `B_{u,v} = !![2, u; v, -1]` admits an explicit primitive integral realization of
   uniform order `31` that is strongly shift equivalent (and shift equivalent) over `ℤ` to
   `B_{u,v}`, constructed via the shared destination-suffix expansion of a `3 × 3` nonnegative
   bilinear polynomial delay graph with column degrees `(10, 10, 11)`.
2. **`example_M_order31_from_family`**: By the `SL_2(ℤ)` conjugacy
   `M = H * B_{3,13} * H⁻¹` (`H = !![-3, -1; -2, -1]`), the benchmark matrix `M = !![3, 5; 7, -2]`
   also admits a primitive order-31 realization directly from the uniform family.
3. **`example_forward_diag8_J2_order33`**: For the non-diagonalizable `3 × 3` integral matrix
   `B = diag(8, J_2(-1)) = !![8, 0, 0; 0, -1, 1; 0, 0, -1]`, the shared destination-suffix expansion
   of an explicit `4 × 4` nonnegative polynomial delay graph (column degrees `(8, 8, 8, 9)`) yields
   an explicit primitive `33 × 33` integral matrix strongly shift equivalent over `ℤ` to `B`.
4. **`example_nonfield_Z_sqrt2_half_order20`**: Over the dense nonfield real subring
   `S = ℤ[√2, 1/2] ⊂ ℝ`, an explicit `20 × 20` primitive matrix `A` with entries in `{0, 1, √2}`
   is similar over `S` to `B ⊕ J_3(0)` (`B = Comp(q) ⊕ Comp(f²) ⊕ Comp(f) ⊕ Comp(f)` of rank 17),
   shift equivalent over `S` to `B` with lag `3`, and has exact first seven power traces
   `0, 12√2, 3, 24, 0, 3 + 24√2, 14`.
-/

open scoped Polynomial

namespace GeneralizedSpectralConjecture

/-! ### Shared Computable Polynomial & Graph Expansion Helpers -/

private noncomputable def mkPoly (cs : List ℤ) : ℤ[X] :=
  cs.foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

private lemma coeff_mkPoly (cs : List ℤ) (n : ℕ) : (mkPoly cs).coeff n = cs.getD n 0 := by
  induction cs generalizing n with
  | nil => simp [mkPoly]
  | cons c t ih =>
    cases n with
    | zero => simp [mkPoly]
    | succ n =>
      dsimp [mkPoly]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_mul]
      exact ih n

private lemma eval_zero_mkPoly_of_head_zero (cs : List ℤ) (h : cs.getD 0 0 = 0) :
    (mkPoly cs).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_mkPoly, h]

private lemma coeff_mkPoly_nonneg (cs : List ℤ) (h : cs.Forall (fun c => 0 ≤ c)) (n : ℕ) :
    0 ≤ (mkPoly cs).coeff n := by
  rw [coeff_mkPoly]
  induction cs generalizing n with
  | nil => simp
  | cons c t ih =>
    rw [List.forall_cons] at h
    cases n with
    | zero => simpa using h.1
    | succ n => simpa using ih h.2 n

private lemma natDegree_mkPoly_le (cs : List ℤ) (d : ℕ) (h : cs.length ≤ d + 1) :
    (mkPoly cs).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_mkPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

-- Fast computable `List ℤ` polynomial operations (for instant kernel `decide` verification!)
private def pAdd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: pAdd as bs

private def pNeg (a : List ℤ) : List ℤ := a.map (-·)
private def pSub (a b : List ℤ) : List ℤ := pAdd a (pNeg b)

private def pScale (c : ℤ) (a : List ℤ) : List ℤ := a.map (c * ·)

private def pMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => pAdd (pScale a b) (0 :: pMul as b)

private def pEq (a b : List ℤ) : Bool :=
  (List.range (max a.length b.length)).all fun n => decide (a.getD n 0 = b.getD n 0)

private lemma mkPoly_pAdd (a b : List ℤ) : mkPoly (pAdd a b) = mkPoly a + mkPoly b := by
  induction a generalizing b with
  | nil => simp [pAdd, mkPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [pAdd, mkPoly]
    | cons y ys =>
      simp only [pAdd, mkPoly, List.foldr, map_add]
      change Polynomial.C x + Polynomial.C y + Polynomial.X * mkPoly (pAdd xs ys) =
        Polynomial.C x + Polynomial.X * mkPoly xs + (Polynomial.C y + Polynomial.X * mkPoly ys)
      rw [ih ys]; ring

private lemma mkPoly_pScale (c : ℤ) (a : List ℤ) : mkPoly (pScale c a) = Polynomial.C c * mkPoly a := by
  induction a with
  | nil => simp [pScale, mkPoly]
  | cons x xs ih =>
    simp only [pScale, List.map, mkPoly, List.foldr, map_mul]
    change Polynomial.C c * Polynomial.C x + Polynomial.X * mkPoly (pScale c xs) =
      Polynomial.C c * (Polynomial.C x + Polynomial.X * mkPoly xs)
    rw [ih]; ring

private lemma mkPoly_pNeg (a : List ℤ) : mkPoly (pNeg a) = -mkPoly a := by
  induction a with
  | nil => simp [pNeg, mkPoly]
  | cons x xs ih =>
    simp only [pNeg, List.map, mkPoly, List.foldr, map_neg]
    change -Polynomial.C x + Polynomial.X * mkPoly (pNeg xs) = -(Polynomial.C x + Polynomial.X * mkPoly xs)
    rw [ih]; ring

private lemma mkPoly_pSub (a b : List ℤ) : mkPoly (pSub a b) = mkPoly a - mkPoly b := by
  rw [pSub, mkPoly_pAdd, mkPoly_pNeg, sub_eq_add_neg]

private lemma mkPoly_pMul (a b : List ℤ) : mkPoly (pMul a b) = mkPoly a * mkPoly b := by
  induction a with
  | nil => simp [pMul, mkPoly]
  | cons x xs ih =>
    simp only [pMul, mkPoly_pAdd, mkPoly_pScale]
    have h0 : mkPoly (0 :: pMul xs b) = Polynomial.X * mkPoly (pMul xs b) := by
      simp [mkPoly]
    rw [h0, ih]
    change Polynomial.C x * mkPoly b + Polynomial.X * (mkPoly xs * mkPoly b) =
      (Polynomial.C x + Polynomial.X * mkPoly xs) * mkPoly b
    ring

private lemma mkPoly_eq_of_pEq {a b : List ℤ} (h : pEq a b = true) : mkPoly a = mkPoly b := by
  ext n
  rw [coeff_mkPoly, coeff_mkPoly]
  by_cases hn : n < max a.length b.length
  · dsimp [pEq] at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.mpr hn))
  · have ha : a.length ≤ n := by omega
    have hb : b.length ≤ n := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none ha, List.getElem?_eq_none hb]

-- Bilinear polynomial `(c00, c10, c01, c11)` evaluating to `c00 + x c10 + y c01 + x y c11`
private abbrev BilinList := List ℤ × List ℤ × List ℤ × List ℤ

private noncomputable def evalBilin (x y : ℤ) (p : BilinList) : ℤ[X] :=
  mkPoly p.1 + Polynomial.C x * mkPoly p.2.1 + Polynomial.C y * mkPoly p.2.2.1 +
    Polynomial.C (x * y) * mkPoly p.2.2.2

private def bAdd (p q : BilinList) : BilinList :=
  (pAdd p.1 q.1, pAdd p.2.1 q.2.1, pAdd p.2.2.1 q.2.2.1, pAdd p.2.2.2 q.2.2.2)

private def bSub (p q : BilinList) : BilinList :=
  (pSub p.1 q.1, pSub p.2.1 q.2.1, pSub p.2.2.1 q.2.2.1, pSub p.2.2.2 q.2.2.2)

private def bMulC (c : List ℤ) (p : BilinList) : BilinList :=
  (pMul c p.1, pMul c p.2.1, pMul c p.2.2.1, pMul c p.2.2.2)

private def bMulX (c : List ℤ) (p : List ℤ) : BilinList :=
  ([], pMul c p, [], [])

private def bMulY (c : List ℤ) (p : List ℤ) : BilinList :=
  ([], [], pMul c p, [])

private def bEq (p q : BilinList) : Bool :=
  pEq p.1 q.1 && pEq p.2.1 q.2.1 && pEq p.2.2.1 q.2.2.1 && pEq p.2.2.2 q.2.2.2

private lemma evalBilin_bAdd (x y : ℤ) (p q : BilinList) :
    evalBilin x y (bAdd p q) = evalBilin x y p + evalBilin x y q := by
  dsimp [evalBilin, bAdd]; simp only [mkPoly_pAdd]; ring

private lemma evalBilin_bSub (x y : ℤ) (p q : BilinList) :
    evalBilin x y (bSub p q) = evalBilin x y p - evalBilin x y q := by
  dsimp [evalBilin, bSub]; simp only [mkPoly_pSub]; ring

private lemma evalBilin_bMulC (x y : ℤ) (c : List ℤ) (p : BilinList) :
    evalBilin x y (bMulC c p) = mkPoly c * evalBilin x y p := by
  dsimp [evalBilin, bMulC]; simp only [mkPoly_pMul]; ring

private lemma evalBilin_eq_of_bEq {p q : BilinList} (h : bEq p q = true) (x y : ℤ) :
    evalBilin x y p = evalBilin x y q := by
  dsimp [bEq] at h
  simp only [Bool.and_eq_true] at h
  dsimp [evalBilin]
  rw [mkPoly_eq_of_pEq h.1.1.1, mkPoly_eq_of_pEq h.1.1.2, mkPoly_eq_of_pEq h.1.2, mkPoly_eq_of_pEq h.2]

private lemma evalBilin_eval_zero (x y : ℤ) (p : BilinList)
    (h00 : p.1.getD 0 0 = 0) (h10 : p.2.1.getD 0 0 = 0)
    (h01 : p.2.2.1.getD 0 0 = 0) (h11 : p.2.2.2.getD 0 0 = 0) :
    (evalBilin x y p).eval 0 = 0 := by
  simp only [evalBilin, Polynomial.eval_add, Polynomial.eval_mul,
    eval_zero_mkPoly_of_head_zero _ h00, eval_zero_mkPoly_of_head_zero _ h10,
    eval_zero_mkPoly_of_head_zero _ h01, eval_zero_mkPoly_of_head_zero _ h11,
    mul_zero, add_zero]

private lemma evalBilin_coeff_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : BilinList)
    (h00 : p.1.Forall (fun c => 0 ≤ c)) (h10 : p.2.1.Forall (fun c => 0 ≤ c))
    (h01 : p.2.2.1.Forall (fun c => 0 ≤ c)) (h11 : p.2.2.2.Forall (fun c => 0 ≤ c)) (n : ℕ) :
    0 ≤ (evalBilin x y p).coeff n := by
  simp only [evalBilin, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have h1 := coeff_mkPoly_nonneg p.1 h00 n
  have h2 := mul_nonneg hx (coeff_mkPoly_nonneg p.2.1 h10 n)
  have h3 := mul_nonneg hy (coeff_mkPoly_nonneg p.2.2.1 h01 n)
  have h4 := mul_nonneg (mul_nonneg hx hy) (coeff_mkPoly_nonneg p.2.2.2 h11 n)
  linarith

private lemma evalBilin_coeff_ge_base {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : BilinList)
    (h10 : p.2.1.Forall (fun c => 0 ≤ c)) (h01 : p.2.2.1.Forall (fun c => 0 ≤ c))
    (h11 : p.2.2.2.Forall (fun c => 0 ≤ c)) (n : ℕ) :
    p.1.getD n 0 ≤ (evalBilin x y p).coeff n := by
  simp only [evalBilin, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have h0 : (mkPoly p.1).coeff n = p.1.getD n 0 := coeff_mkPoly p.1 n
  have h2 := mul_nonneg hx (coeff_mkPoly_nonneg p.2.1 h10 n)
  have h3 := mul_nonneg hy (coeff_mkPoly_nonneg p.2.2.1 h01 n)
  have h4 := mul_nonneg (mul_nonneg hx hy) (coeff_mkPoly_nonneg p.2.2.2 h11 n)
  linarith

private lemma evalBilin_natDegree_le (x y : ℤ) (p : BilinList) (d : ℕ)
    (h00 : p.1.length ≤ d + 1) (h10 : p.2.1.length ≤ d + 1)
    (h01 : p.2.2.1.length ≤ d + 1) (h11 : p.2.2.2.length ≤ d + 1) :
    (evalBilin x y p).natDegree ≤ d := by
  dsimp [evalBilin]
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
        (natDegree_mkPoly_le p.1 d h00)
        (le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_mkPoly_le p.2.1 d h10)))
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_mkPoly_le p.2.2.1 d h01)
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (natDegree_mkPoly_le p.2.2.2 d h11)

private lemma isPrimitiveInt_reindex {m n : ℕ} (e : Fin m ≃ Fin n)
    {A : Matrix (Fin m) (Fin m) ℤ} (h : IsPrimitiveInt A) :
    IsPrimitiveInt (A.reindex e e) := by
  rcases h with ⟨hm, hnn, k, hk, hpos⟩
  have hn : 0 < n := by
    have : 0 < Fintype.card (Fin n) := by rw [← Fintype.card_congr e]; simpa using hm
    simpa using this
  have hpow : ∀ r : ℕ, (A.reindex e e) ^ r = (A ^ r).reindex e e := by
    intro r; induction r with
    | zero => funext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      funext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm fun t => (A ^ r) (e.symm i) t * A t (e.symm j)
  refine ⟨hn, fun i j => hnn (e.symm i) (e.symm j), k, hk, fun i j => ?_⟩
  rw [hpow k]; exact hpos (e.symm i) (e.symm j)

private lemma strongShiftEquivalent_expandMat_of_elemPoly_pad {m : ℕ}
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X])
    (B : Matrix (Fin m) (Fin m) ℤ)
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hin : ∀ u, ∃ v, W v u ≠ 0)
    {U_w V_w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X]}
    (hU_w : IsElemPoly U_w) (hV_w : IsElemPoly V_w)
    (hUV_w : U_w * (1 - W) * V_w =
      padId (k := 1) ((1 : Matrix (Fin m) (Fin m) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C)) :
    StrongShiftEquivalent (expandMat W) B := by
  have hin_pos : ∀ u : Fin (m + 1), 1 ≤ inDeg W u := fun u => inDeg_pos_of_incoming h0 (hin u)
  rcases expandMat_elemPoly_equiv W h0 hin_pos with ⟨U₁, V₁, hU₁, hV₁, hUV₁⟩
  let N := expandOrder W
  have hm1N : m + 1 ≤ N := expandOrder_ge hin_pos
  have hmN : m ≤ N := by omega
  have hsz1 : (m + 1) + (N - (m + 1)) = N := Nat.add_sub_of_le hm1N
  let U_w_pad : Matrix (Fin N) (Fin N) ℤ[X] :=
    (padId (k := N - (m + 1)) U_w).reindex (finCongr hsz1) (finCongr hsz1)
  let V_w_pad : Matrix (Fin N) (Fin N) ℤ[X] :=
    (padId (k := N - (m + 1)) V_w).reindex (finCongr hsz1) (finCongr hsz1)
  have hU_comb : IsElemPoly (U_w_pad * U₁) :=
    IsElemPoly.mul (isElemPoly_finCongr hsz1 (IsElemPoly.padId hU_w)) hU₁
  have hV_comb : IsElemPoly (V₁ * V_w_pad) :=
    IsElemPoly.mul hV₁ (isElemPoly_finCongr hsz1 (IsElemPoly.padId hV_w))
  have hsz : N + 0 = m + (N - m) := (Nat.add_sub_of_le hmN).symm
  refine strongShiftEquivalent_of_elemPolyEquiv hsz hU_comb hV_comb ?_
  have hLHS_id : ((Matrix.fromBlocks
      ((1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C)
      0 0 (1 : Matrix (Fin 0) (Fin 0) ℤ[X])).reindex finSumFinEquiv finSumFinEquiv) =
      (1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C := by
    funext i j
    have hi : (finSumFinEquiv (m := N) (n := 0)).symm i = Sum.inl i := by
      apply (finSumFinEquiv (m := N) (n := 0)).injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; exact Fin.ext (by simp)
    have hj : (finSumFinEquiv (m := N) (n := 0)).symm j = Sum.inl j := by
      apply (finSumFinEquiv (m := N) (n := 0)).injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; exact Fin.ext (by simp)
    simp [Matrix.reindex_apply, hi, hj]
  rw [hLHS_id]
  have hassoc : (U_w_pad * U₁) *
      ((1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C) *
      (V₁ * V_w_pad) =
      U_w_pad * (U₁ * ((1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C) * V₁) *
      V_w_pad := by simp only [Matrix.mul_assoc]
  rw [hassoc, hUV₁]
  let e1 : Fin (m + 1) ⊕ Fin (N - (m + 1)) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz1)
  have hmul_re : ∀ A₁ A₂ : Matrix (Fin (m + 1) ⊕ Fin (N - (m + 1))) (Fin (m + 1) ⊕ Fin (N - (m + 1))) ℤ[X],
      A₁.reindex e1 e1 * A₂.reindex e1 e1 = (A₁ * A₂).reindex e1 e1 := fun A₁ A₂ => by
    funext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e1.symm fun r => A₁ (e1.symm i) r * A₂ r (e1.symm j)
  have hUw_re : U_w_pad = (Matrix.fromBlocks U_w 0 0 (1 : Matrix (Fin (N - (m + 1))) (Fin (N - (m + 1))) ℤ[X])).reindex e1 e1 := by
    funext i j; simp [U_w_pad, padId, e1, Matrix.reindex_apply]
  have hVw_re : V_w_pad = (Matrix.fromBlocks V_w 0 0 (1 : Matrix (Fin (N - (m + 1))) (Fin (N - (m + 1))) ℤ[X])).reindex e1 e1 := by
    funext i j; simp [V_w_pad, padId, e1, Matrix.reindex_apply]
  rw [hUw_re, hVw_re, hmul_re, hmul_re]
  have hblk : Matrix.fromBlocks U_w 0 0 (1 : Matrix (Fin (N - (m + 1))) (Fin (N - (m + 1))) ℤ[X]) *
      Matrix.fromBlocks ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X]) - W) 0 0 1 *
      Matrix.fromBlocks V_w 0 0 1 = Matrix.fromBlocks (U_w * (1 - W) * V_w) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  rw [hblk, hUV_w]
  funext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  let e2 : Fin m ⊕ Fin (N - m) ≃ Fin (N + 0) := finSumFinEquiv.trans (finCongr hsz.symm)
  by_cases hi : i.val < m
  · have h1i : e1.symm i = Sum.inl ⟨i.val, by omega⟩ := by apply e1.injective; simp [e1]
    have h2i : e2.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e2.injective; simp [e2]
    have h3i : (finSumFinEquiv (m := m) (n := 1)).symm ⟨i.val, by omega⟩ = Sum.inl ⟨i.val, hi⟩ :=
      (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
    by_cases hj : j.val < m
    · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
      have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
      have h3j : (finSumFinEquiv (m := m) (n := 1)).symm ⟨j.val, by omega⟩ = Sum.inl ⟨j.val, hj⟩ :=
        (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
      change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
          Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
      rw [h1i, h1j, h2i, h2j]
      simp [padId, Matrix.reindex_apply, h3i, h3j]
    · have h2j : e2.symm j = Sum.inr ⟨j.val - m, by omega⟩ := by
        apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
      by_cases hj1 : j.val = m
      · have h1j : e1.symm j = Sum.inl ⟨m, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
        have h3j : (finSumFinEquiv (m := m) (n := 1)).symm (⟨m, by omega⟩ : Fin (m + 1)) = Sum.inr (0 : Fin 1) :=
          (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_right]; exact Fin.ext (by simp))
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, padId, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [h3i, h3j]; rfl
      · have h1j : e1.symm j = Sum.inr ⟨j.val - (m + 1), by omega⟩ := by
          apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]; simp
  · have h2i : e2.symm i = Sum.inr ⟨i.val - m, by omega⟩ := by
      apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
    by_cases hi1 : i.val = m
    · have h1i : e1.symm i = Sum.inl ⟨m, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
      have h3i : (finSumFinEquiv (m := m) (n := 1)).symm (⟨m, by omega⟩ : Fin (m + 1)) = Sum.inr (0 : Fin 1) :=
        (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_right]; exact Fin.ext (by simp))
      by_cases hj : j.val < m
      · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
        have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
        have h3j : (finSumFinEquiv (m := m) (n := 1)).symm ⟨j.val, by omega⟩ = Sum.inl ⟨j.val, hj⟩ :=
          (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, padId, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [h3i, h3j]; rfl
      · have h2j : e2.symm j = Sum.inr ⟨j.val - m, by omega⟩ := by
          apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
        by_cases hj1 : j.val = m
        · have h1j : e1.symm j = Sum.inl ⟨m, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hEq : (⟨i.val - m, by omega⟩ : Fin (N - m)) = ⟨j.val - m, by omega⟩ := Fin.ext (by dsimp; omega)
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, padId, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.one_apply, hEq, ↓reduceIte]
          rw [h3i]; simp
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (m + 1), by omega⟩ := by
            apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hne : (⟨i.val - m, by omega⟩ : Fin (N - m)) ≠ ⟨j.val - m, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [hne]
    · have h1i : e1.symm i = Sum.inr ⟨i.val - (m + 1), by omega⟩ := by
        apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
      by_cases hj : j.val < m
      · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
        have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]; simp
      · have h2j : e2.symm j = Sum.inr ⟨j.val - m, by omega⟩ := by
          apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
        by_cases hj1 : j.val = m
        · have h1j : e1.symm j = Sum.inl ⟨m, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hne : (⟨i.val - m, by omega⟩ : Fin (N - m)) ≠ ⟨j.val - m, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [hne]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (m + 1), by omega⟩ := by
            apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hiff : (⟨i.val - (m + 1), by omega⟩ : Fin (N - (m + 1))) = ⟨j.val - (m + 1), by omega⟩ ↔
              (⟨i.val - m, by omega⟩ : Fin (N - m)) = ⟨j.val - m, by omega⟩ := by
            constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by dsimp; omega))
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [Matrix.one_apply, hiff]

private lemma padId_entry_succ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ[X]) (u v : Fin (m + 1)) :
    padId (k := 1) A u v =
      if hu : u.val < m then if hv : v.val < m then A ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
      else if u = v then 1 else 0 := by
  have hL : ∀ i : Fin m, (finSumFinEquiv (m := m) (n := 1)).symm ⟨i.val, by omega⟩ = Sum.inl i := fun i =>
    (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
  have hR : (finSumFinEquiv (m := m) (n := 1)).symm ⟨m, by omega⟩ = Sum.inr (0 : Fin 1) :=
    (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_right]; exact Fin.ext (by simp))
  dsimp [padId]
  by_cases hu : u.val < m
  · rw [dif_pos hu]
    have hsu := hL ⟨u.val, hu⟩
    by_cases hv : v.val < m
    · rw [dif_pos hv]
      have hsv := hL ⟨v.val, hv⟩
      change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := m) (n := 1)).symm ⟨u.val, by omega⟩)
        ((finSumFinEquiv (m := m) (n := 1)).symm ⟨v.val, by omega⟩) = _
      rw [hsu, hsv]; rfl
    · rw [dif_neg hv]
      have hv_eq : v = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := v.isLt; omega)
      rw [hv_eq]
      change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := m) (n := 1)).symm ⟨u.val, by omega⟩)
        ((finSumFinEquiv (m := m) (n := 1)).symm ⟨m, by omega⟩) = _
      rw [hsu, hR]; rfl
  · rw [dif_neg hu]
    have hu_eq : u = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
    by_cases hv : v.val < m
    · have hne : u ≠ v := fun h => hu (h ▸ hv)
      rw [if_neg hne, hu_eq]
      have hsv := hL ⟨v.val, hv⟩
      change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := m) (n := 1)).symm ⟨m, by omega⟩)
        ((finSumFinEquiv (m := m) (n := 1)).symm ⟨v.val, by omega⟩) = _
      rw [hR, hsv]; rfl
    · have hv_eq : v = ⟨m, by omega⟩ := Fin.ext (by dsimp; have := v.isLt; omega)
      rw [if_pos (hu_eq.trans hv_eq.symm), hu_eq, hv_eq]
      change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := m) (n := 1)).symm ⟨m, by omega⟩)
        ((finSumFinEquiv (m := m) (n := 1)).symm ⟨m, by omega⟩) = _
      rw [hR]; simp

private lemma padId_mul_succ {m : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℤ[X]) :
    padId (k := 1) A₁ * padId (k := 1) A₂ = padId (k := 1) (A₁ * A₂) := by
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hre : ∀ X₁ X₂ : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ[X],
      X₁.reindex e e * X₂.reindex e e = (X₁ * X₂).reindex e e := fun X₁ X₂ => by
    funext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm fun r => X₁ (e.symm i) r * X₂ r (e.symm j)
  change (Matrix.fromBlocks A₁ 0 0 1).reindex e e * (Matrix.fromBlocks A₂ 0 0 1).reindex e e =
    (Matrix.fromBlocks (A₁ * A₂) 0 0 1).reindex e e
  rw [hre, Matrix.fromBlocks_multiply]; simp

/-! ### Part 1: Uniform Order-31 Family `B_{u,v} = !![2, u; v, -1]` (`u, v ≥ 3`) -/

private def famH00 : BilinList := ([0, 0, 5, 0, 33, 32, 231, 409, 1789, 4279, 15007], [0, 0, 3, 0, 18, 19, 126, 236, 987, 2415, 8335], [0, 0, 3, 0, 19, 18, 133, 243, 1036, 2500, 8713], [0, 0, 1, 0, 6, 6, 42, 79, 329, 805, 2778])
private def famH01 : BilinList := ([0, 0, 5, 0, 30, 33, 234, 409, 1789, 4276, 15007], [0, 0, 3, 0, 17, 19, 127, 236, 987, 2414, 8335], [0, 0, 3, 0, 19, 18, 133, 243, 1036, 2500, 8713], [0, 0, 1, 0, 6, 6, 42, 79, 329, 805, 2778])
private def famH10 : BilinList := ([0, 0, 0, 6, 3, 32, 42, 218, 446, 1718], [0, 0, 0, 3, 3, 18, 37, 142, 359, 1199], [0, 0, 0, 3, 2, 18, 29, 134, 310, 1108], [0, 0, 0, 1, 1, 6, 12, 47, 120, 400])
private def famH11 : BilinList := ([0, 0, 0, 5, 2, 28, 39, 221, 449, 1721], [0, 0, 0, 3, 3, 17, 36, 143, 360, 1200], [0, 0, 0, 3, 2, 18, 29, 134, 310, 1108], [0, 0, 0, 1, 1, 6, 12, 47, 120, 400])
private def famE0 : BilinList := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40687, 90015], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22827, 50001], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23716, 52275], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7609, 16667])
private def famE1 : BilinList := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 4421, 10329, 27], [0, 0, 0, 0, 0, 0, 0, 0, 0, 3362, 7201, 9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2971, 6648, 3], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1121, 2400, 1])
private def famTP00 : BilinList := ([1, -2, -10, 11, -3, 4, -5, -6, 15, -18, 9, -9, 9], [0, 0, -3, 3, 0, 0, 0, -3, 6, -6, 3, -3, 3], [0, 0, -3, 3, -1, 1, -1, -2, 5, -6, 3, -3, 3], [0, 0, -1, 1, 0, 0, 0, -1, 2, -2, 1, -1, 1])
private def famTP01 : BilinList := ([-1, 0, 0, 0, 3, -1, -3, 0, 0, 3], [0, 0, 0, 0, 1, 0, -1, 0, 0, 1], [], [])
private def famTP10 : BilinList := ([0, 1, -1, -12, 4, 7, 5, 9, -6, 18, -9, 0, -9], [0, 0, 0, -3, 0, 3, 0, 3, -3, 6, -3, 0, -3], [0, 0, 0, -3, 1, 2, 1, 3, -2, 6, -3, 0, -3], [0, 0, 0, -1, 0, 1, 0, 1, -1, 2, -1, 0, -1])
private def famTP11 : BilinList := ([1, 0, 0, 1, 1, 4, 3, -3, -3, -3], [0, 0, 0, 0, 0, 1, 1, -1, -1, -1], [], [])

private noncomputable def W_fam (x y : ℤ) : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![evalBilin x y famH00, evalBilin x y famH01, evalBilin x y famE0;
     evalBilin x y famH10, evalBilin x y famH11, evalBilin x y famE1;
     Polynomial.X, Polynomial.X, Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2]

-- Instant kernel `decide` checks for the 4 bilinear hub-elimination identities `(I - head)*T*diag(D,1) - X*ent*e0ᵀ = T*P`!
private def famD : List ℤ := [1, -1, -6]
private def famOne : BilinList := ([1], [], [], [])
private def famT00 : List ℤ := [1, -1]
private def famT10 : List ℤ := [0, 1]
private def famX : List ℤ := [0, 1]

private lemma hfam_elim00 :
    bEq (bSub (bMulC famD (bAdd (bMulC famT00 (bSub famOne famH00)) (bMulC (pNeg famT10) famH01)))
              (bMulC famX famE0)) famTP00 = true := by decide
private lemma hfam_elim01 :
    bEq (bSub (bMulC [-1] (bSub famOne famH00)) famH01) famTP01 = true := by decide
private lemma hfam_elim10 :
    bEq (bSub (bMulC famD (bAdd (bMulC (pNeg famT00) famH10) (bMulC famT10 (bSub famOne famH11))))
              (bMulC famX famE1)) famTP10 = true := by decide
private lemma hfam_elim11 :
    bEq (bAdd famH10 (bSub famOne famH11)) famTP11 = true := by decide

/-- **Uniform order-31 family (`example_uniform_family_order31`)**:
For every `u, v ∈ ℤ` with `u ≥ 3` and `v ≥ 3`, `B_{u,v} = !![2, u; v, -1]` admits a primitive
integral realization of uniform order `31` that is strongly shift equivalent (and shift equivalent)
over `ℤ` to `B_{u,v}`. -/
theorem example_uniform_family_order31 (u v : ℤ) (hu : 3 ≤ u) (hv : 3 ≤ v) :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, u; v, -1]
    ∃ A : Matrix (Fin 31) (Fin 31) ℤ,
      IsPrimitiveInt A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B := by
  intro B
  let x : ℤ := u - 3
  let y : ℤ := v - 3
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  have hu_eq : u = 3 + x := by omega
  have hv_eq : v = 3 + y := by omega
  let W := W_fam x y
  have hW_nn : ∀ i j n, 0 ≤ (W i j).coeff n := by
    intro i j n
    fin_cases i <;> fin_cases j <;> dsimp only [W, W_fam]
    · exact evalBilin_coeff_nonneg hx hy famH00 (by decide) (by decide) (by decide) (by decide) n
    · exact evalBilin_coeff_nonneg hx hy famH01 (by decide) (by decide) (by decide) (by decide) n
    · exact evalBilin_coeff_nonneg hx hy famE0 (by decide) (by decide) (by decide) (by decide) n
    · exact evalBilin_coeff_nonneg hx hy famH10 (by decide) (by decide) (by decide) (by decide) n
    · exact evalBilin_coeff_nonneg hx hy famH11 (by decide) (by decide) (by decide) (by decide) n
    · exact evalBilin_coeff_nonneg hx hy famE1 (by decide) (by decide) (by decide) (by decide) n
    · change (0 : ℤ) ≤ Polynomial.X.coeff n; rw [Polynomial.coeff_X]; split_ifs <;> omega
    · change (0 : ℤ) ≤ Polynomial.X.coeff n; rw [Polynomial.coeff_X]; split_ifs <;> omega
    · change (0 : ℤ) ≤ ((Polynomial.X : ℤ[X]) + Polynomial.C (6 : ℤ) * Polynomial.X ^ 2).coeff n
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> omega
  have hW_eval0 : ∀ i j, (W i j).eval 0 = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [W, W_fam]
    · exact evalBilin_eval_zero x y famH00 rfl rfl rfl rfl
    · exact evalBilin_eval_zero x y famH01 rfl rfl rfl rfl
    · exact evalBilin_eval_zero x y famE0 rfl rfl rfl rfl
    · exact evalBilin_eval_zero x y famH10 rfl rfl rfl rfl
    · exact evalBilin_eval_zero x y famH11 rfl rfl rfl rfl
    · exact evalBilin_eval_zero x y famE1 rfl rfl rfl rfl
    · simp
    · simp
    · simp
  -- Exact column degrees `(10, 10, 11)` ⇒ `expandOrder W = 31`!
  have h00_pos10 : 0 < (W 0 0).coeff 10 :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < famH00.1.getD 10 0)
      (evalBilin_coeff_ge_base hx hy famH00 (by decide) (by decide) (by decide) 10)
  have h01_pos10 : 0 < (W 0 1).coeff 10 :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < famH01.1.getD 10 0)
      (evalBilin_coeff_ge_base hx hy famH01 (by decide) (by decide) (by decide) 10)
  have h02_pos11 : 0 < (W 0 2).coeff 11 :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < famE0.1.getD 11 0)
      (evalBilin_coeff_ge_base hx hy famE0 (by decide) (by decide) (by decide) 11)
  have h12_pos10 : 0 < (W 1 2).coeff 10 :=
    lt_of_lt_of_le (by decide : (0 : ℤ) < famE1.1.getD 10 0)
      (evalBilin_coeff_ge_base hx hy famE1 (by decide) (by decide) (by decide) 10)
  have hin0 : inDeg W 0 = 10 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W, W_fam]
      · exact evalBilin_natDegree_le x y famH00 10 (by decide) (by decide) (by decide) (by decide)
      · exact evalBilin_natDegree_le x y famH10 10 (by decide) (by decide) (by decide) (by decide)
      · simp
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero (ne_of_gt h00_pos10))
        (Finset.le_sup (f := fun i => (W i 0).natDegree) (Finset.mem_univ (0 : Fin 3)))
  have hin1 : inDeg W 1 = 10 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W, W_fam]
      · exact evalBilin_natDegree_le x y famH01 10 (by decide) (by decide) (by decide) (by decide)
      · exact evalBilin_natDegree_le x y famH11 10 (by decide) (by decide) (by decide) (by decide)
      · simp
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero (ne_of_gt h01_pos10))
        (Finset.le_sup (f := fun i => (W i 1).natDegree) (Finset.mem_univ (0 : Fin 3)))
  have hin2 : inDeg W 2 = 11 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W, W_fam]
      · exact evalBilin_natDegree_le x y famE0 11 (by decide) (by decide) (by decide) (by decide)
      · exact evalBilin_natDegree_le x y famE1 11 (by decide) (by decide) (by decide) (by decide)
      · change ((Polynomial.X : ℤ[X]) + Polynomial.C (6 : ℤ) * Polynomial.X ^ 2).natDegree ≤ 11
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero (ne_of_gt h02_pos11))
        (Finset.le_sup (f := fun i => (W i 2).natDegree) (Finset.mem_univ (0 : Fin 3)))
  have hord : expandOrder W = 31 := by
    dsimp [expandOrder, ExpandVert]; rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_three, hin0, hin1, hin2]
  -- Primitivity of `expandMat W` via hub vertex 2 (`W 2 2 = X + 6 X^2`)!
  have hW_02 : W 0 2 ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at h02_pos11; omega
  have hW_12 : W 1 2 ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at h12_pos10; omega
  have hW_20 : W 2 0 ≠ 0 := Polynomial.X_ne_zero
  have hW_21 : W 2 1 ≠ 0 := Polynomial.X_ne_zero
  have hW_in : ∀ j : Fin 3, ∃ i, W i j ≠ 0 := fun j => by
    fin_cases j
    · exact ⟨2, hW_20⟩
    · exact ⟨2, hW_21⟩
    · exact ⟨0, hW_02⟩
  have hW_reach : ∀ i j : Fin 3, ∃ path : List (Fin 3),
      path.head? = some i ∧ path.getLast? = some j ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨[0], rfl, rfl, fun k hk => by simp at hk⟩
    · refine ⟨[0, 2, 1], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl; exact hW_02; exact hW_21
    · refine ⟨[0, 2], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 := by simp at hk; omega
      subst this; exact hW_02
    · refine ⟨[1, 2, 0], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl; exact hW_12; exact hW_20
    · exact ⟨[1], rfl, rfl, fun k hk => by simp at hk⟩
    · refine ⟨[1, 2], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 := by simp at hk; omega
      subst this; exact hW_12
    · refine ⟨[2, 0], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 := by simp at hk; omega
      subst this; exact hW_20
    · refine ⟨[2, 1], rfl, rfl, fun k hk => ?_⟩
      have : k = 0 := by simp at hk; omega
      subst this; exact hW_21
    · exact ⟨[2], rfl, rfl, fun k hk => by simp at hk⟩
  have hloop1 : 0 < (W 2 2).coeff 1 := by
    change (0 : ℤ) < ((Polynomial.X : ℤ[X]) + Polynomial.C (6 : ℤ) * Polynomial.X ^ 2).coeff 1
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hloop2 : 0 < (W 2 2).coeff 2 := by
    change (0 : ℤ) < ((Polynomial.X : ℤ[X]) + Polynomial.C (6 : ℤ) * Polynomial.X ^ 2).coeff 2
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
  have hprim_W : IsPrimitiveInt (expandMat W) :=
    isPrimitiveInt_expandMat (by omega) hW_nn hW_eval0 hW_in hW_reach 2 le_rfl hloop1 hloop2
  -- Strong shift equivalence via pure elementary polynomial equivalence!
  let D : ℤ[X] := 1 - Polynomial.X - Polynomial.C 6 * Polynomial.X ^ 2
  have hD_eval0 : D.eval 0 = 1 := by simp [D]
  have hD_mk : D = mkPoly famD := by simp [D, famD, mkPoly]; ring
  let xp : ℤ[X] := 1 + Polynomial.X
  let kp : ℤ[X] := 1 - Polynomial.X + Polynomial.X ^ 2
  let Wrot : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    Matrix.transvection 0 1 (-1) * Matrix.transvection 1 0 1 * Matrix.transvection 0 1 (-1)
  have hWrot_elem : IsElemPoly Wrot :=
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.transv 0 1 (by decide) _)
      (IsElemPoly.transv 1 0 (by decide) _)) (IsElemPoly.transv 0 1 (by decide) _)
  let corr : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    Matrix.transvection 0 1 xp * Matrix.transvection 1 0 (-kp) * Matrix.transvection 0 1 xp * Wrot
  have hcorr_eq : corr = !![xp * (2 - xp * kp), xp * kp - 1; 1 - xp * kp, kp] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [corr, Wrot, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  let L_e : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    corr * Matrix.transvection 0 1 (Polynomial.C u * Polynomial.X * kp)
  have hL_elem : IsElemPoly L_e :=
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul
      (IsElemPoly.transv 0 1 (by decide) _) (IsElemPoly.transv 1 0 (by decide) _))
      (IsElemPoly.transv 0 1 (by decide) _)) hWrot_elem) (IsElemPoly.transv 0 1 (by decide) _)
  let R_e : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 1 0 (Polynomial.C v * Polynomial.X * kp)
  have hR_elem : IsElemPoly R_e := IsElemPoly.transv 1 0 (by decide) _
  let T : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    Matrix.transvection 0 1 (-1) * Matrix.transvection 1 0 Polynomial.X
  have hT_elem : IsElemPoly T :=
    IsElemPoly.mul (IsElemPoly.transv 0 1 (by decide) _) (IsElemPoly.transv 1 0 (by decide) _)
  have hT_eq : T = !![1 - Polynomial.X, -1; Polynomial.X, 1] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [T, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  let E_B : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C
  -- Match `T * L_e * E_B * R_e` with the 4 exact bilinear polynomials `famTPij` (fast: deg ≤ 8)!
  have hLe_eq : L_e = !![xp * (2 - xp * kp), xp * (2 - xp * kp) * (Polynomial.C u * Polynomial.X * kp) + (xp * kp - 1);
      1 - xp * kp, (1 - xp * kp) * (Polynomial.C u * Polynomial.X * kp) + kp] := by
    funext i j; dsimp [L_e]; rw [hcorr_eq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (simp [Matrix.transvection, Matrix.single]; try ring)
  have hRe_eq : R_e = !![1, 0; Polynomial.C v * Polynomial.X * kp, 1] := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [R_e, Matrix.transvection, Matrix.single]
  have hEB_eq : E_B = !![1 - Polynomial.C 2 * Polynomial.X, -(Polynomial.C u * Polynomial.X);
      -(Polynomial.C v * Polynomial.X), 1 + Polynomial.X] := by
    funext i j; fin_cases i <;> fin_cases j <;> (simp [E_B, B]; try ring)
  have hTP_eq : T * L_e * E_B * R_e =
      !![evalBilin x y famTP00, evalBilin x y famTP01; evalBilin x y famTP10, evalBilin x y famTP11] := by
    have hC3x : Polynomial.C (3 + x) = (3 : ℤ[X]) + Polynomial.C x := by rw [map_add]; rfl
    have hC3y : Polynomial.C (3 + y) = (3 : ℤ[X]) + Polynomial.C y := by rw [map_add]; rfl
    have hCxy : Polynomial.C (x * y) = Polynomial.C x * Polynomial.C y := map_mul Polynomial.C x y
    funext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hT_eq, hLe_eq, hEB_eq, hRe_eq]
    fin_cases i <;> fin_cases j <;>
      (simp [xp, kp, hu_eq, hv_eq, hC3x, hC3y, hCxy, evalBilin, famTP00, famTP01, famTP10, famTP11, mkPoly]; ring)
  let M₀ : Matrix (Fin 3) (Fin 3) ℤ[X] := 1 - W
  let T_pad : Matrix (Fin 3) (Fin 3) ℤ[X] := padId (k := 1) T
  let M_T : Matrix (Fin 3) (Fin 3) ℤ[X] := M₀ * T_pad
  have hrow2 : ∀ j : Fin 3, M_T 2 j = if j = 0 then -Polynomial.X else if j = 2 then D else 0 := by
    intro j; fin_cases j <;>
      (simp [M_T, M₀, T_pad, W, W_fam, Matrix.mul_apply, Fin.sum_univ_three, padId_entry_succ, hT_eq, D]; try ring)
  rcases exists_one_sub_X_mul_of_eval_zero_eq_one hD_eval0 with ⟨qD, hqD⟩
  rcases elem_elim_pivot_step M_T (by decide : (0 : Fin 3) ≠ 2) hqD hrow2 with ⟨U₂, V₂, hU₂, hV₂, hUV₂⟩
  have hmid : U₂ * M_T * V₂ = padId (k := 1) (T * L_e * E_B * R_e) := by
    rw [hTP_eq]
    have h00 := evalBilin_eq_of_bEq hfam_elim00 x y
    have h01 := evalBilin_eq_of_bEq hfam_elim01 x y
    have h10 := evalBilin_eq_of_bEq hfam_elim10 x y
    have h11 := evalBilin_eq_of_bEq hfam_elim11 x y
    simp only [evalBilin_bSub, evalBilin_bAdd, evalBilin_bMulC, mkPoly_pNeg] at h00 h01 h10 h11
    have hmk1 : evalBilin x y famOne = 1 := by simp [evalBilin, famOne, mkPoly]
    have hmkT0 : mkPoly famT00 = 1 - Polynomial.X := by simp [famT00, mkPoly]; ring
    have hmkT1 : mkPoly famT10 = Polynomial.X := by simp [famT10, mkPoly]
    have hmkM1 : mkPoly [-1] = -1 := by simp [mkPoly]
    have hmkX : mkPoly famX = Polynomial.X := by simp [famX, mkPoly]
    rw [← hD_mk, hmk1, hmkT0, hmkT1, hmkX] at h00 h10
    rw [hmk1, hmkM1] at h01
    rw [hmk1] at h11
    funext i j
    rw [hUV₂ i j, padId_entry_succ]
    fin_cases i <;> fin_cases j
    · simp [M_T, M₀, T_pad, W, W_fam, Matrix.mul_apply, Fin.sum_univ_three, padId_entry_succ, hT_eq]
      linear_combination h00
    · simp [M_T, M₀, T_pad, W, W_fam, Matrix.mul_apply, Fin.sum_univ_three, padId_entry_succ, hT_eq]
      linear_combination h01
    · simp
    · simp [M_T, M₀, T_pad, W, W_fam, Matrix.mul_apply, Fin.sum_univ_three, padId_entry_succ, hT_eq]
      linear_combination h10
    · simp [M_T, M₀, T_pad, W, W_fam, Matrix.mul_apply, Fin.sum_univ_three, padId_entry_succ, hT_eq]
      linear_combination h11
    · simp
    · simp
    · simp
    · simp
  rcases hT_elem.exists_inv with ⟨Ti, hTi, _, hTiT⟩
  rcases hL_elem.exists_inv with ⟨Li, hLi, _, hLiL⟩
  rcases hR_elem.exists_inv with ⟨Ri, hRi, hRRi, _⟩
  let U_w : Matrix (Fin 3) (Fin 3) ℤ[X] := padId (k := 1) Li * padId (k := 1) Ti * U₂
  let V_w : Matrix (Fin 3) (Fin 3) ℤ[X] := T_pad * V₂ * padId (k := 1) Ri
  have hU_w : IsElemPoly U_w := IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hLi) (IsElemPoly.padId hTi)) hU₂
  have hV_w : IsElemPoly V_w := IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hT_elem) hV₂) (IsElemPoly.padId hRi)
  have hUV_w : U_w * (1 - W) * V_w = padId (k := 1) E_B := by
    have h1 : U_w * (1 - W) * V_w = padId (k := 1) Li * padId (k := 1) Ti * (U₂ * M_T * V₂) * padId (k := 1) Ri := by
      dsimp [U_w, V_w, M_T, M₀]; simp only [Matrix.mul_assoc]
    rw [h1, hmid, padId_mul_succ, padId_mul_succ, padId_mul_succ]
    exact congrArg (padId (k := 1)) (by
      calc Li * Ti * (T * L_e * E_B * R_e) * Ri
          = (Li * ((Ti * T) * L_e)) * E_B * (R_e * Ri) := by simp only [Matrix.mul_assoc]
        _ = E_B := by rw [hTiT, Matrix.one_mul, hLiL, Matrix.one_mul, hRRi, Matrix.mul_one])
  have hSSE_W : StrongShiftEquivalent (expandMat W) B :=
    strongShiftEquivalent_expandMat_of_elemPoly_pad W B hW_eval0 hW_in hU_w hV_w hUV_w
  let A : Matrix (Fin 31) (Fin 31) ℤ := (expandMat W).reindex (finCongr hord) (finCongr hord)
  have hprim_A : IsPrimitiveInt A := isPrimitiveInt_reindex (finCongr hord) hprim_W
  have hSSE_A : StrongShiftEquivalent A B :=
    (StrongShiftEquivalent.of_equiv (finCongr hord) (expandMat W)).symm.trans hSSE_W
  exact ⟨A, hprim_A, hSSE_A, hSSE_A.toShiftEquivalent⟩

/-- **Benchmark `M = !![3, 5; 7, -2]` order-31 realization from the uniform family**:
`M = H * B_{3,13} * H⁻¹` with `H = !![-3, -1; -2, -1] ∈ SL_2(ℤ)`. -/
theorem example_M_order31_from_family :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![3, 5; 7, -2]
    ∃ A : Matrix (Fin 31) (Fin 31) ℤ,
      IsPrimitiveInt A ∧ StrongShiftEquivalent A M ∧ ShiftEquivalent A M := by
  intro M
  rcases example_uniform_family_order31 3 13 (by omega) (by omega) with ⟨A, hprim, hSSE, _⟩
  let H : Matrix (Fin 2) (Fin 2) ℤ := !![-3, -1; -2, -1]
  let Hi : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 2, -3]
  have hHHi : H * Hi = 1 := by funext i j; fin_cases i <;> fin_cases j <;> simp [H, Hi]
  have hHiH : Hi * H = 1 := by funext i j; fin_cases i <;> fin_cases j <;> simp [H, Hi]
  let uH : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨H, Hi, hHHi, hHiH⟩
  have hconj : uH.val * !![(2 : ℤ), 3; 13, -1] * uH.inv = M := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [uH, H, Hi, M, Matrix.mul_apply, Fin.sum_univ_two]
  have hSSE_M : StrongShiftEquivalent A M :=
    hSSE.trans (hconj ▸ StrongShiftEquivalent.of_conj !![(2 : ℤ), 3; 13, -1] uH)
  exact ⟨A, hprim, hSSE_M, hSSE_M.toShiftEquivalent⟩

/-! ### Part 2: Forward Order-33 Example `B = diag(8, J_2(-1))` -/

private def fwdH00 : List ℤ := [0, 4, 14, 13, 24, 18, 17, 19, 35]
private def fwdH01 : List ℤ := [0, 4, 14, 12, 22, 18, 17, 19, 35]
private def fwdH02 : List ℤ := [0, 4, 14, 12, 22, 14, 16, 17, 35]
private def fwdE0 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 84, 33]
private def fwdH10 : List ℤ := [0, 0, 3, 24, 77, 218, 549, 1339]
private def fwdH11 : List ℤ := [0, 0, 4, 25, 78, 218, 549, 1339]
private def fwdH12 : List ℤ := [0, 0, 3, 26, 79, 221, 550, 1340]
private def fwdE1 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 3239, 1342, 1]
private def fwdH20 : List ℤ := [0, 0, 3, 25, 73, 202, 505, 1233]
private def fwdH21 : List ℤ := [0, 0, 3, 26, 74, 202, 505, 1233]
private def fwdH22 : List ℤ := [0, 0, 4, 26, 75, 204, 506, 1234]
private def fwdE2 : List ℤ := [0, 0, 0, 0, 0, 0, 0, 2982, 1236, 1]
private def fwdTP00 : List ℤ := [1, -8, -3, 21, 18, 43, 37, 22, 16]
private def fwdTP01 : List ℤ := [-1, 0, 0, 1, 2]
private def fwdTP02 : List ℤ := [-1, 0, 0, 1, 2, 4, 1, 2]
private def fwdTP10 : List ℤ := [0, 1, -5, -20, -27, -36, -30, -15, -8]
private def fwdTP11 : List ℤ := [1, 0, -1, -1, -1]
private def fwdTP12 : List ℤ := [0, 0, 0, -2, -2, -3, -1, -1]
private def fwdTP20 : List ℤ := [0, 1, -5, -21, -20, -29, -22, -15, -8]
private def fwdTP21 : List ℤ := [0, 0, 0, -1, -1]
private def fwdTP22 : List ℤ := [1, 0, -1, -1, -2, -2, -1, -1]

private noncomputable def W_fwd : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  !![mkPoly fwdH00, mkPoly fwdH01, mkPoly fwdH02, mkPoly fwdE0;
     mkPoly fwdH10, mkPoly fwdH11, mkPoly fwdH12, mkPoly fwdE1;
     mkPoly fwdH20, mkPoly fwdH21, mkPoly fwdH22, mkPoly fwdE2;
     Polynomial.X, Polynomial.X, Polynomial.X, Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2]

private def fwdD : List ℤ := [1, -2, -1]
private def fwdT00 : List ℤ := [1, -2]
private def fwdX : List ℤ := [0, 1]

-- Instant kernel `decide` checks for all 9 hub-elimination identities `(I - head)*T*diag(D,1,1) - X*ent*e0ᵀ = T*E*E_B`!
private lemma hfwd_elim00 :
    pEq (pSub (pMul fwdD (pSub (pSub (pMul (pSub [1] fwdH00) fwdT00) (pMul fwdH01 fwdX)) (pMul fwdH02 fwdX)))
              (pMul fwdX fwdE0)) fwdTP00 = true := by decide
private lemma hfwd_elim01 : pEq (pSub (pNeg (pSub [1] fwdH00)) fwdH01) fwdTP01 = true := by decide
private lemma hfwd_elim02 : pEq (pSub (pNeg (pSub [1] fwdH00)) fwdH02) fwdTP02 = true := by decide
private lemma hfwd_elim10 :
    pEq (pSub (pMul fwdD (pSub (pAdd (pMul (pNeg fwdH10) fwdT00) (pMul (pSub [1] fwdH11) fwdX)) (pMul fwdH12 fwdX)))
              (pMul fwdX fwdE1)) fwdTP10 = true := by decide
private lemma hfwd_elim11 : pEq (pAdd fwdH10 (pSub [1] fwdH11)) fwdTP11 = true := by decide
private lemma hfwd_elim12 : pEq (pSub fwdH10 fwdH12) fwdTP12 = true := by decide
private lemma hfwd_elim20 :
    pEq (pSub (pMul fwdD (pAdd (pSub (pMul (pNeg fwdH20) fwdT00) (pMul fwdH21 fwdX)) (pMul (pSub [1] fwdH22) fwdX)))
              (pMul fwdX fwdE2)) fwdTP20 = true := by decide
private lemma hfwd_elim21 : pEq (pSub fwdH20 fwdH21) fwdTP21 = true := by decide
private lemma hfwd_elim22 : pEq (pAdd fwdH20 (pSub [1] fwdH22)) fwdTP22 = true := by decide

private def pmMul3 (X Y : Matrix (Fin 3) (Fin 3) (List ℤ)) : Matrix (Fin 3) (Fin 3) (List ℤ) :=
  fun i j => pAdd (pAdd (pMul (X i 0) (Y 0 j)) (pMul (X i 1) (Y 1 j))) (pMul (X i 2) (Y 2 j))

private lemma mkPoly_pmMul3 (X Y : Matrix (Fin 3) (Fin 3) (List ℤ)) :
    X.map mkPoly * Y.map mkPoly = (pmMul3 X Y).map mkPoly := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply]
  simp only [Matrix.map_apply, pmMul3, mkPoly_pAdd, mkPoly_pMul]

private def fwdTl : Matrix (Fin 3) (Fin 3) (List ℤ) := !![[1, -2], [-1], [-1]; [0, 1], [1], []; [0, 1], [], [1]]
private def fwdR1l : Matrix (Fin 3) (Fin 3) (List ℤ) := !![[1, 1, 1, 1], [0, 0, -1], []; [0, 0, 1], [1, -1], []; [], [], [1]]
private def fwdR2l : Matrix (Fin 3) (Fin 3) (List ℤ) := !![[1, 1, 1, 1], [], [0, 0, -1]; [], [1], []; [0, 0, 1], [], [1, -1]]
private def fwdEll : Matrix (Fin 3) (Fin 3) (List ℤ) := !![[1], [], []; [], [1], [0, 1, -1]; [], [], [1]]
private def fwdEBl : Matrix (Fin 3) (Fin 3) (List ℤ) := !![[1, -8], [], []; [], [1, 1], [0, -1]; [], [], [1, 1]]
private def fwdTPl : Matrix (Fin 3) (Fin 3) (List ℤ) :=
  !![fwdTP00, fwdTP01, fwdTP02; fwdTP10, fwdTP11, fwdTP12; fwdTP20, fwdTP21, fwdTP22]

private lemma hfwd_prod_eq : ∀ i j : Fin 3,
    pEq (pmMul3 (pmMul3 fwdTl (pmMul3 (pmMul3 fwdR1l fwdR2l) fwdEll)) fwdEBl i j) (fwdTPl i j) = true := by decide

set_option maxHeartbeats 400000 in
/-- **Forward order-33 example (`example_forward_diag8_J2_order33`)**:
For the non-diagonalizable `3 × 3` integral matrix `B = diag(8, J_2(-1))`, the shared
destination-suffix expansion of the `4 × 4` delay graph `W_fwd` (column degrees `(8, 8, 8, 9)`)
produces an explicit primitive `33 × 33` integral matrix strongly shift equivalent over `ℤ` to `B`. -/
theorem example_forward_diag8_J2_order33 :
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, 0, 0; 0, -1, 1; 0, 0, -1]
    ∃ A : Matrix (Fin 33) (Fin 33) ℤ,
      IsPrimitiveInt A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B := by
  intro B
  have hW_nn : ∀ i j n, 0 ≤ (W_fwd i j).coeff n := by
    intro i j n
    fin_cases i <;> fin_cases j <;> dsimp only [W_fwd]
    · exact coeff_mkPoly_nonneg fwdH00 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH01 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH02 (by decide) n
    · exact coeff_mkPoly_nonneg fwdE0 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH10 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH11 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH12 (by decide) n
    · exact coeff_mkPoly_nonneg fwdE1 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH20 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH21 (by decide) n
    · exact coeff_mkPoly_nonneg fwdH22 (by decide) n
    · exact coeff_mkPoly_nonneg fwdE2 (by decide) n
    · change (0 : ℤ) ≤ Polynomial.X.coeff n; rw [Polynomial.coeff_X]; split_ifs <;> omega
    · change (0 : ℤ) ≤ Polynomial.X.coeff n; rw [Polynomial.coeff_X]; split_ifs <;> omega
    · change (0 : ℤ) ≤ Polynomial.X.coeff n; rw [Polynomial.coeff_X]; split_ifs <;> omega
    · change (0 : ℤ) ≤ (Polynomial.C (2 : ℤ) * (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2).coeff n
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]; split_ifs <;> omega
  have hW_eval0 : ∀ i j, (W_fwd i j).eval 0 = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [W_fwd]
    · exact eval_zero_mkPoly_of_head_zero fwdH00 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH01 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH02 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdE0 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH10 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH11 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH12 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdE1 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH20 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH21 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdH22 rfl
    · exact eval_zero_mkPoly_of_head_zero fwdE2 rfl
    · simp
    · simp
    · simp
    · simp
  -- Column degrees `(8, 8, 8, 9)` ⇒ `expandOrder W_fwd = 33`!
  have h00_8 : (W_fwd 0 0).coeff 8 ≠ 0 := by change (mkPoly fwdH00).coeff 8 ≠ 0; rw [coeff_mkPoly]; decide
  have h01_8 : (W_fwd 0 1).coeff 8 ≠ 0 := by change (mkPoly fwdH01).coeff 8 ≠ 0; rw [coeff_mkPoly]; decide
  have h02_8 : (W_fwd 0 2).coeff 8 ≠ 0 := by change (mkPoly fwdH02).coeff 8 ≠ 0; rw [coeff_mkPoly]; decide
  have h03_9 : (W_fwd 0 3).coeff 9 ≠ 0 := by change (mkPoly fwdE0).coeff 9 ≠ 0; rw [coeff_mkPoly]; decide
  have h13_9 : (W_fwd 1 3).coeff 9 ≠ 0 := by change (mkPoly fwdE1).coeff 9 ≠ 0; rw [coeff_mkPoly]; decide
  have h23_9 : (W_fwd 2 3).coeff 9 ≠ 0 := by change (mkPoly fwdE2).coeff 9 ≠ 0; rw [coeff_mkPoly]; decide
  have hin0 : inDeg W_fwd 0 = 8 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W_fwd]
      · exact natDegree_mkPoly_le fwdH00 8 (by decide)
      · exact natDegree_mkPoly_le fwdH10 8 (by decide)
      · exact natDegree_mkPoly_le fwdH20 8 (by decide)
      · simp
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero h00_8)
        (Finset.le_sup (f := fun i => (W_fwd i 0).natDegree) (Finset.mem_univ (0 : Fin 4)))
  have hin1 : inDeg W_fwd 1 = 8 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W_fwd]
      · exact natDegree_mkPoly_le fwdH01 8 (by decide)
      · exact natDegree_mkPoly_le fwdH11 8 (by decide)
      · exact natDegree_mkPoly_le fwdH21 8 (by decide)
      · simp
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero h01_8)
        (Finset.le_sup (f := fun i => (W_fwd i 1).natDegree) (Finset.mem_univ (0 : Fin 4)))
  have hin2 : inDeg W_fwd 2 = 8 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W_fwd]
      · exact natDegree_mkPoly_le fwdH02 8 (by decide)
      · exact natDegree_mkPoly_le fwdH12 8 (by decide)
      · exact natDegree_mkPoly_le fwdH22 8 (by decide)
      · simp
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero h02_8)
        (Finset.le_sup (f := fun i => (W_fwd i 2).natDegree) (Finset.mem_univ (0 : Fin 4)))
  have hin3 : inDeg W_fwd 3 = 9 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> dsimp only [W_fwd]
      · exact natDegree_mkPoly_le fwdE0 9 (by decide)
      · exact natDegree_mkPoly_le fwdE1 9 (by decide)
      · exact natDegree_mkPoly_le fwdE2 9 (by decide)
      · change (Polynomial.C (2 : ℤ) * (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2).natDegree ≤ 9
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le
          (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by rw [Polynomial.natDegree_X_pow]; omega))
    · exact le_trans (Polynomial.le_natDegree_of_ne_zero h03_9)
        (Finset.le_sup (f := fun i => (W_fwd i 3).natDegree) (Finset.mem_univ (0 : Fin 4)))
  have hord : expandOrder W_fwd = 33 := by
    dsimp [expandOrder, ExpandVert]; rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_four, hin0, hin1, hin2, hin3]
  -- Primitivity via hub vertex 3 (`W_fwd 3 3 = 2 X + X^2`)!
  have h03 : W_fwd 0 3 ≠ 0 := fun h => h03_9 (by rw [h, Polynomial.coeff_zero])
  have h13 : W_fwd 1 3 ≠ 0 := fun h => h13_9 (by rw [h, Polynomial.coeff_zero])
  have h23 : W_fwd 2 3 ≠ 0 := fun h => h23_9 (by rw [h, Polynomial.coeff_zero])
  have h30 : W_fwd 3 0 ≠ 0 := Polynomial.X_ne_zero
  have h31 : W_fwd 3 1 ≠ 0 := Polynomial.X_ne_zero
  have h32 : W_fwd 3 2 ≠ 0 := Polynomial.X_ne_zero
  have hW_in : ∀ j : Fin 4, ∃ i, W_fwd i j ≠ 0 := fun j => by
    fin_cases j
    · exact ⟨3, h30⟩
    · exact ⟨3, h31⟩
    · exact ⟨3, h32⟩
    · exact ⟨0, h03⟩
  have hW_to3 : ∀ i : Fin 4, i.val < 3 → W_fwd i 3 ≠ 0 := fun i hi => by
    fin_cases i
    · exact h03
    · exact h13
    · exact h23
    · exfalso; simp at hi
  have hW_from3 : ∀ j : Fin 4, j.val < 3 → W_fwd 3 j ≠ 0 := fun j hj => by
    fin_cases j
    · exact h30
    · exact h31
    · exact h32
    · exfalso; simp at hj
  have hW_reach : ∀ i j : Fin 4, ∃ path : List (Fin 4),
      path.head? = some i ∧ path.getLast? = some j ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W_fwd (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0 := by
    intro i j
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · refine ⟨[i, 3, j], rfl, rfl, fun k hk => ?_⟩
        have : k = 0 ∨ k = 1 := by simp at hk; omega
        rcases this with rfl | rfl
        · exact hW_to3 i hi
        · exact hW_from3 j hj
      · have hj3 : j = 3 := Fin.ext (by dsimp; have := j.isLt; omega)
        subst hj3
        refine ⟨[i, 3], rfl, rfl, fun k hk => ?_⟩
        have : k = 0 := by simp at hk; omega
        subst this; exact hW_to3 i hi
    · have hi3 : i = 3 := Fin.ext (by dsimp; have := i.isLt; omega)
      subst hi3
      by_cases hj : j.val < 3
      · refine ⟨[3, j], rfl, rfl, fun k hk => ?_⟩
        have : k = 0 := by simp at hk; omega
        subst this; exact hW_from3 j hj
      · have hj3 : j = 3 := Fin.ext (by dsimp; have := j.isLt; omega)
        subst hj3
        exact ⟨[3], rfl, rfl, fun k hk => by simp at hk⟩
  have hloop1 : 0 < (W_fwd 3 3).coeff 1 := by
    change (0 : ℤ) < (Polynomial.C (2 : ℤ) * (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2).coeff 1
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]; simp
  have hloop2 : 0 < (W_fwd 3 3).coeff 2 := by
    change (0 : ℤ) < (Polynomial.C (2 : ℤ) * (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2).coeff 2
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow]; simp
  have hprim_W : IsPrimitiveInt (expandMat W_fwd) :=
    isPrimitiveInt_expandMat (by omega) hW_nn hW_eval0 hW_in hW_reach 3 le_rfl hloop1 hloop2
  -- Elementary polynomial equivalence between `1 - W_fwd` and `padId (I - X B)`!
  let D : ℤ[X] := 1 - Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 2
  have hD_eval0 : D.eval 0 = 1 := by simp [D]
  have hD_mk : D = mkPoly fwdD := by simp [D, fwdD, mkPoly]; ring
  let xp : ℤ[X] := 1 + Polynomial.X
  let kp : ℤ[X] := 1 - Polynomial.X
  let resc : Fin 3 → Matrix (Fin 3) (Fin 3) ℤ[X] := fun j =>
    Matrix.transvection 0 j xp * Matrix.transvection j 0 (-kp) * Matrix.transvection 0 j xp *
      (Matrix.transvection 0 j (-1) * Matrix.transvection j 0 1 * Matrix.transvection 0 j (-1))
  have hresc_elem : ∀ j : Fin 3, (0 : Fin 3) ≠ j → IsElemPoly (resc j) := fun j hj =>
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul
      (IsElemPoly.transv 0 j hj _) (IsElemPoly.transv j 0 hj.symm _))
      (IsElemPoly.transv 0 j hj _))
      (IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.transv 0 j hj _)
        (IsElemPoly.transv j 0 hj.symm _)) (IsElemPoly.transv 0 j hj _))
  let E_el : Matrix (Fin 3) (Fin 3) ℤ[X] :=
    resc 1 * resc 2 * Matrix.transvection 1 2 (Polynomial.X * (1 - Polynomial.X))
  have hE_elem : IsElemPoly E_el :=
    IsElemPoly.mul (IsElemPoly.mul (hresc_elem 1 (by decide)) (hresc_elem 2 (by decide)))
      (IsElemPoly.transv 1 2 (by decide) _)
  let T : Matrix (Fin 3) (Fin 3) ℤ[X] :=
    Matrix.transvection 0 1 (-1) * Matrix.transvection 0 2 (-1) *
      Matrix.transvection 1 0 Polynomial.X * Matrix.transvection 2 0 Polynomial.X
  have hT_elem : IsElemPoly T :=
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul
      (IsElemPoly.transv 0 1 (by decide) _) (IsElemPoly.transv 0 2 (by decide) _))
      (IsElemPoly.transv 1 0 (by decide) _)) (IsElemPoly.transv 2 0 (by decide) _)
  have hT_eq : T = !![1 - Polynomial.C 2 * Polynomial.X, -1, -1; Polynomial.X, 1, 0; Polynomial.X, 0, 1] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [T, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
  let M₀ : Matrix (Fin 4) (Fin 4) ℤ[X] := 1 - W_fwd
  let T_pad : Matrix (Fin 4) (Fin 4) ℤ[X] := padId (k := 1) T
  let M_T : Matrix (Fin 4) (Fin 4) ℤ[X] := M₀ * T_pad
  have hrow3 : ∀ j : Fin 4, M_T 3 j = if j = 0 then -Polynomial.X else if j = 3 then D else 0 := by
    intro j; fin_cases j <;>
      (simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq, D]; try ring)
  rcases exists_one_sub_X_mul_of_eval_zero_eq_one hD_eval0 with ⟨qD, hqD⟩
  rcases elem_elim_pivot_step M_T (by decide : (0 : Fin 4) ≠ 3) hqD hrow3 with ⟨U₂, V₂, hU₂, hV₂, hUV₂⟩
  let E_B : Matrix (Fin 3) (Fin 3) ℤ[X] :=
    (1 : Matrix (Fin 3) (Fin 3) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C
  have hresc1_eq : resc 1 = !![1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3, -Polynomial.X ^ 2, 0;
      Polynomial.X ^ 2, 1 - Polynomial.X, 0; 0, 0, 1] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [resc, xp, kp, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
  have hresc2_eq : resc 2 = !![1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3, 0, -Polynomial.X ^ 2;
      0, 1, 0; Polynomial.X ^ 2, 0, 1 - Polynomial.X] := by
    funext i j; fin_cases i <;> fin_cases j <;>
      (simp [resc, xp, kp, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three]; try ring)
  have hTP_eq : T * E_el * E_B =
      !![mkPoly fwdTP00, mkPoly fwdTP01, mkPoly fwdTP02;
         mkPoly fwdTP10, mkPoly fwdTP11, mkPoly fwdTP12;
         mkPoly fwdTP20, mkPoly fwdTP21, mkPoly fwdTP22] := by
    have hTl : T = fwdTl.map mkPoly := by
      rw [hT_eq]; funext i j; fin_cases i <;> fin_cases j <;> (simp [fwdTl, mkPoly]; try ring)
    have hR1l : resc 1 = fwdR1l.map mkPoly := by
      rw [hresc1_eq]; funext i j; fin_cases i <;> fin_cases j <;> (simp [fwdR1l, mkPoly]; try ring)
    have hR2l : resc 2 = fwdR2l.map mkPoly := by
      rw [hresc2_eq]; funext i j; fin_cases i <;> fin_cases j <;> (simp [fwdR2l, mkPoly]; try ring)
    have hEll : Matrix.transvection (1 : Fin 3) 2 (Polynomial.X * (1 - Polynomial.X)) = fwdEll.map mkPoly := by
      funext i j; fin_cases i <;> fin_cases j <;> (simp [fwdEll, Matrix.transvection, Matrix.single, mkPoly]; try ring)
    have hEBl : E_B = fwdEBl.map mkPoly := by
      funext i j; fin_cases i <;> fin_cases j <;> (simp [E_B, B, fwdEBl, mkPoly]; try ring)
    have hLHS : T * E_el * E_B = (pmMul3 (pmMul3 fwdTl (pmMul3 (pmMul3 fwdR1l fwdR2l) fwdEll)) fwdEBl).map mkPoly := by
      dsimp [E_el]; rw [hTl, hR1l, hR2l, hEll, hEBl, mkPoly_pmMul3, mkPoly_pmMul3, mkPoly_pmMul3, mkPoly_pmMul3]
    rw [hLHS]; funext i j
    have hij := mkPoly_eq_of_pEq (hfwd_prod_eq i j)
    fin_cases i <;> fin_cases j <;> exact hij
  have hmid : U₂ * M_T * V₂ = padId (k := 1) (T * E_el * E_B) := by
    rw [hTP_eq]
    have e00 := mkPoly_eq_of_pEq hfwd_elim00
    have e01 := mkPoly_eq_of_pEq hfwd_elim01
    have e02 := mkPoly_eq_of_pEq hfwd_elim02
    have e10 := mkPoly_eq_of_pEq hfwd_elim10
    have e11 := mkPoly_eq_of_pEq hfwd_elim11
    have e12 := mkPoly_eq_of_pEq hfwd_elim12
    have e20 := mkPoly_eq_of_pEq hfwd_elim20
    have e21 := mkPoly_eq_of_pEq hfwd_elim21
    have e22 := mkPoly_eq_of_pEq hfwd_elim22
    simp only [mkPoly_pSub, mkPoly_pAdd, mkPoly_pMul, mkPoly_pNeg] at e00 e01 e02 e10 e11 e12 e20 e21 e22
    have hmk1 : mkPoly [1] = 1 := by simp [mkPoly]
    have hmkT0 : mkPoly fwdT00 = 1 - 2 * Polynomial.X := by simp [fwdT00, mkPoly]; ring
    have hmkX : mkPoly fwdX = Polynomial.X := by simp [fwdX, mkPoly]
    have hD2 : D = 1 - 2 * Polynomial.X - Polynomial.X ^ 2 := by dsimp [D]; rfl
    rw [← hD_mk, hD2, hmk1, hmkT0, hmkX] at e00 e10 e20
    rw [hmk1] at e01 e02 e11 e22
    funext i j
    rw [hUV₂ i j, padId_entry_succ]
    fin_cases i <;> fin_cases j
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq, hD2]; linear_combination e00
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e01
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e02
    · simp
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq, hD2]; linear_combination e10
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e11
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e12
    · simp
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq, hD2]; linear_combination e20
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e21
    · simp [M_T, M₀, T_pad, W_fwd, Matrix.mul_apply, Fin.sum_univ_four, padId_entry_succ, hT_eq]; linear_combination e22
    · simp
    · simp
    · simp
    · simp
    · simp
  rcases hT_elem.exists_inv with ⟨Ti, hTi, _, hTiT⟩
  rcases hE_elem.exists_inv with ⟨Ei, hEi, _, hEiE⟩
  let U_w : Matrix (Fin 4) (Fin 4) ℤ[X] := padId (k := 1) Ei * padId (k := 1) Ti * U₂
  let V_w : Matrix (Fin 4) (Fin 4) ℤ[X] := T_pad * V₂
  have hU_w : IsElemPoly U_w := IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hEi) (IsElemPoly.padId hTi)) hU₂
  have hV_w : IsElemPoly V_w := IsElemPoly.mul (IsElemPoly.padId hT_elem) hV₂
  have hUV_w : U_w * (1 - W_fwd) * V_w = padId (k := 1) E_B := by
    have h1 : U_w * (1 - W_fwd) * V_w = padId (k := 1) Ei * padId (k := 1) Ti * (U₂ * M_T * V₂) := by
      dsimp [U_w, V_w, M_T, M₀]; simp only [Matrix.mul_assoc]
    rw [h1, hmid, padId_mul_succ, padId_mul_succ]
    exact congrArg (padId (k := 1)) (by
      calc Ei * Ti * (T * E_el * E_B)
          = (Ei * ((Ti * T) * E_el)) * E_B := by simp only [Matrix.mul_assoc]
        _ = E_B := by rw [hTiT, Matrix.one_mul, hEiE, Matrix.one_mul])
  have hSSE_W : StrongShiftEquivalent (expandMat W_fwd) B :=
    strongShiftEquivalent_expandMat_of_elemPoly_pad W_fwd B hW_eval0 hW_in hU_w hV_w hUV_w
  let A : Matrix (Fin 33) (Fin 33) ℤ := (expandMat W_fwd).reindex (finCongr hord) (finCongr hord)
  have hprim_A : IsPrimitiveInt A := isPrimitiveInt_reindex (finCongr hord) hprim_W
  have hSSE_A : StrongShiftEquivalent A B :=
    (StrongShiftEquivalent.of_equiv (finCongr hord) (expandMat W_fwd)).symm.trans hSSE_W
  exact ⟨A, hprim_A, hSSE_A, hSSE_A.toShiftEquivalent⟩

/-! ### Part 3: Nonfield Order-20 Example Over `ℤ[√2, 1/2]` -/

/-- The dense nonfield real subring `ℤ[√2, 1/2] ⊂ ℝ`. -/
def subringZSqrt2Half : Subring ℝ := Subring.closure {Real.sqrt 2, (2 : ℝ)⁻¹}

/-- Exact integer coordinates `(a, b)` representing `a + b √2 ∈ ℤ[√2]`. -/
@[ext]
private structure ZSqrt2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private instance : Zero ZSqrt2 := ⟨⟨0, 0⟩⟩
private instance : One ZSqrt2 := ⟨⟨1, 0⟩⟩
private instance : Add ZSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg ZSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Sub ZSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul ZSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
private instance : NatCast ZSqrt2 := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast ZSqrt2 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma ZSqrt2.zero_a : (0 : ZSqrt2).a = 0 := rfl
@[simp] private lemma ZSqrt2.zero_b : (0 : ZSqrt2).b = 0 := rfl
@[simp] private lemma ZSqrt2.one_a : (1 : ZSqrt2).a = 1 := rfl
@[simp] private lemma ZSqrt2.one_b : (1 : ZSqrt2).b = 0 := rfl
@[simp] private lemma ZSqrt2.add_a (x y : ZSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma ZSqrt2.add_b (x y : ZSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma ZSqrt2.neg_a (x : ZSqrt2) : (-x).a = -x.a := rfl
@[simp] private lemma ZSqrt2.neg_b (x : ZSqrt2) : (-x).b = -x.b := rfl
@[simp] private lemma ZSqrt2.sub_a (x y : ZSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma ZSqrt2.sub_b (x y : ZSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma ZSqrt2.mul_a (x y : ZSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] private lemma ZSqrt2.mul_b (x y : ZSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl

private instance : CommRing ZSqrt2 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · rfl
  intCast_ofNat n := rfl
  intCast_negSucc n := by ext <;> [change Int.negSucc n = -((n + 1 : ℕ) : ℤ); change (0 : ℤ) = -(0 : ℤ)] <;> omega

private noncomputable def zSqrt2ToSubring : ZSqrt2 →+* subringZSqrt2Half where
  toFun x := ⟨(x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2, by
    have hs : Real.sqrt 2 ∈ subringZSqrt2Half := Subring.subset_closure (by simp)
    exact add_mem (intCast_mem subringZSqrt2Half x.a) (mul_mem (intCast_mem subringZSqrt2Half x.b) hs)⟩
  map_one' := Subtype.ext (by change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 1; norm_num)
  map_mul' x y := Subtype.ext (by
    change ((x.a * y.a + 2 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 2 =
      ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
    push_cast
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(x.b : ℝ) * (y.b : ℝ) * hsq)
  map_zero' := Subtype.ext (by change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 0; norm_num)
  map_add' x y := Subtype.ext (by
    change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 2 =
      ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
    push_cast; ring)

private def matOfZ {m n : ℕ} (rows : List (List ZSqrt2)) : Matrix (Fin m) (Fin n) ZSqrt2 :=
  fun i j => (rows.getD i.val []).getD j.val 0

private def matMulZ {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ZSqrt2)
    (B : Matrix (Fin k) (Fin n) ZSqrt2) : Matrix (Fin m) (Fin n) ZSqrt2 :=
  fun i j => (List.finRange k).foldl (fun acc r =>
    let a := A i r
    if a = 0 then acc else acc + a * B r j) 0

private lemma foldl_sparse_eq {α : Type*} (l : List α) (f g : α → ZSqrt2) (init : ZSqrt2) :
    l.foldl (fun acc r => let a := f r; if a = 0 then acc else acc + a * g r) init =
      init + (l.map (fun r => f r * g r)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    dsimp only [List.foldl, List.map, List.sum_cons]
    split_ifs with h
    · rw [ih, h, zero_mul, zero_add]
    · rw [ih, add_assoc]

private lemma matMulZ_eq {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ZSqrt2)
    (B : Matrix (Fin k) (Fin n) ZSqrt2) : matMulZ A B = A * B := by
  funext i j
  dsimp [matMulZ]
  rw [Matrix.mul_apply, Fin.sum_univ_def, foldl_sparse_eq, zero_add]

private def matTraceZ {n : ℕ} (A : Matrix (Fin n) (Fin n) ZSqrt2) : ZSqrt2 :=
  (List.finRange n).foldl (fun acc i => acc + A i i) 0

private lemma matTraceZ_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ZSqrt2) :
    matTraceZ A = A.trace := by
  have hfold : ∀ (l : List (Fin n)) (init : ZSqrt2),
      l.foldl (fun acc i => acc + A i i) init = init + (l.map (fun i => A i i)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x t ih => intro init; dsimp only [List.foldl, List.map, List.sum_cons]; rw [ih, add_assoc]
  dsimp [matTraceZ, Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_def, hfold, zero_add]

private def matEqZ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ZSqrt2) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private lemma matEqZ_true {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ZSqrt2}
    (h : matEqZ A B = true) : A = B := by
  funext i j
  dsimp [matEqZ] at h
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi j (List.mem_finRange j))

private def matScaleZ {m n : ℕ} (c : ZSqrt2) (A : Matrix (Fin m) (Fin n) ZSqrt2) : Matrix (Fin m) (Fin n) ZSqrt2 :=
  fun i j => c * A i j

private def matIdZ (n : ℕ) : Matrix (Fin n) (Fin n) ZSqrt2 :=
  fun i j => if i = j then 1 else 0

private def rows_A : List (List ZSqrt2) := [
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0]
]
private def rows_B : List (List ZSqrt2) := [
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0]
]
private def rows_S : List (List ZSqrt2) := [
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def rows_P : List (List ZSqrt2) := [
  [⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, ⟨10, -2⟩, ⟨9, -6⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1, 0⟩],
  [⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0],
  [⟨0, -2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, ⟨26, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, ⟨26, 0⟩, ⟨38, 16⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -2⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1, 0⟩, 0, 0],
  [⟨1, 0⟩, ⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, ⟨10, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-1, 0⟩, 0],
  [0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨4, 4⟩, ⟨8, 0⟩, ⟨13, 4⟩, ⟨6, 12⟩, ⟨-4, 0⟩, ⟨-6, 0⟩, ⟨0, -4⟩, ⟨0, -8⟩, ⟨-1, 0⟩, 0, ⟨-1, 0⟩, 0, 0, 0, 0],
  [0, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 1⟩, ⟨8, 4⟩, ⟨0, 8⟩, ⟨8, 13⟩, ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, -6⟩, ⟨-8, 0⟩, 0, ⟨0, -1⟩, 0, ⟨0, -1⟩, 0, 0, 0],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨-2, 0⟩, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, -2⟩, 0, ⟨-4, 0⟩, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩],
  [0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨4, 4⟩, ⟨8, 0⟩, ⟨13, 4⟩, ⟨6, 12⟩, 0, ⟨6, 0⟩, 0, ⟨0, 8⟩, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 1⟩, ⟨8, 4⟩, ⟨0, 8⟩, ⟨8, 13⟩, ⟨4, 0⟩, 0, ⟨0, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨1, 0⟩],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, 0, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩]
]
private def rows_P128 : List (List ZSqrt2) := [
  [⟨192, 112⟩, ⟨304, 160⟩, ⟨288, 280⟩, ⟨504, 336⟩, ⟨656, 444⟩, ⟨860, 632⟩, ⟨304, 160⟩, ⟨288, 280⟩, ⟨-724, -540⟩, ⟨-1004, -714⟩, ⟨628, 464⟩, ⟨848, 602⟩, ⟨-724, -540⟩, ⟨-1004, -714⟩, ⟨628, 464⟩, ⟨848, 602⟩, ⟨-724, -540⟩, ⟨-1004, -714⟩, ⟨-724, -540⟩, ⟨-1004, -714⟩],
  [⟨192, 64⟩, ⟨128, 128⟩, ⟨224, 192⟩, ⟨320, 192⟩, ⟨416, 304⟩, ⟨560, 384⟩, ⟨128, 128⟩, ⟨224, 192⟩, ⟨-464, -352⟩, ⟨-640, -456⟩, ⟨384, 288⟩, ⟨576, 392⟩, ⟨-464, -352⟩, ⟨-640, -456⟩, ⟨384, 288⟩, ⟨576, 392⟩, ⟨-464, -352⟩, ⟨-640, -456⟩, ⟨-464, -352⟩, ⟨-640, -456⟩],
  [⟨-96, -64⟩, ⟨-96, -112⟩, ⟨-240, -96⟩, ⟨-256, -200⟩, ⟨-328, -272⟩, ⟨-528, -324⟩, ⟨-96, -112⟩, ⟨-240, -96⟩, ⟨440, 268⟩, ⟨540, 404⟩, ⟨-352, -236⟩, ⟨-460, -336⟩, ⟨440, 268⟩, ⟨540, 404⟩, ⟨-352, -236⟩, ⟨-460, -336⟩, ⟨440, 268⟩, ⟨540, 404⟩, ⟨440, 268⟩, ⟨540, 404⟩],
  [⟨-96, -112⟩, ⟨-240, -96⟩, ⟨-256, -200⟩, ⟨-328, -272⟩, ⟨-528, -324⟩, ⟨-612, -488⟩, ⟨-240, -96⟩, ⟨-256, -200⟩, ⟨540, 404⟩, ⟨756, 526⟩, ⟨-460, -336⟩, ⟨-640, -446⟩, ⟨540, 404⟩, ⟨756, 526⟩, ⟨-460, -336⟩, ⟨-640, -446⟩, ⟨540, 404⟩, ⟨756, 526⟩, ⟨540, 404⟩, ⟨756, 526⟩],
  [⟨-48, 16⟩, ⟨48, -40⟩, ⟨-40, 8⟩, ⟨-24, 12⟩, ⟨44, -44⟩, ⟨-44, 30⟩, ⟨48, -40⟩, ⟨-40, 8⟩, ⟨32, -14⟩, ⟨2, 8⟩, ⟨-12, 18⟩, ⟨-14, -6⟩, ⟨32, -14⟩, ⟨2, 8⟩, ⟨-12, 18⟩, ⟨-14, -6⟩, ⟨32, -14⟩, ⟨2, 8⟩, ⟨32, -14⟩, ⟨2, 8⟩],
  [⟨160, 56⟩, ⟨120, 160⟩, ⟨256, 156⟩, ⟨380, 208⟩, ⟨400, 358⟩, ⟨646, 424⟩, ⟨120, 160⟩, ⟨256, 156⟩, ⟨-538, -354⟩, ⟨-722, -493⟩, ⟨450, 308⟩, ⟨612, 417⟩, ⟨-538, -354⟩, ⟨-722, -493⟩, ⟨450, 308⟩, ⟨612, 417⟩, ⟨-538, -354⟩, ⟨-722, -493⟩, ⟨-538, -354⟩, ⟨-722, -493⟩],
  [⟨64, 112⟩, ⟨176, 80⟩, ⟨240, 136⟩, ⟨232, 232⟩, ⟨424, 260⟩, ⟨516, 372⟩, ⟨176, 80⟩, ⟨240, 136⟩, ⟨-452, -312⟩, ⟨-584, -434⟩, ⟨380, 260⟩, ⟨500, 374⟩, ⟨-452, -312⟩, ⟨-584, -434⟩, ⟨380, 260⟩, ⟨500, 374⟩, ⟨-452, -312⟩, ⟨-584, -434⟩, ⟨-452, -312⟩, ⟨-584, -434⟩],
  [⟨-16, -32⟩, ⟨-64, -24⟩, ⟨-56, -48⟩, ⟨-80, -76⟩, ⟨-140, -72⟩, ⟨-168, -126⟩, ⟨-64, -24⟩, ⟨-56, -48⟩, ⟨140, 106⟩, ⟨186, 142⟩, ⟨-128, -90⟩, ⟨-154, -120⟩, ⟨140, 106⟩, ⟨186, 142⟩, ⟨-128, -90⟩, ⟨-154, -120⟩, ⟨140, 106⟩, ⟨186, 142⟩, ⟨140, 106⟩, ⟨186, 142⟩],
  [⟨-64, -24⟩, ⟨-56, -48⟩, ⟨-80, -76⟩, ⟨-140, -72⟩, ⟨-168, -126⟩, ⟨-222, -164⟩, ⟨-56, -48⟩, ⟨-80, -76⟩, ⟨186, 142⟩, ⟨270, 181⟩, ⟨-154, -120⟩, ⟨-232, -157⟩, ⟨186, 142⟩, ⟨270, 181⟩, ⟨-154, -120⟩, ⟨-232, -157⟩, ⟨186, 142⟩, ⟨270, 181⟩, ⟨186, 142⟩, ⟨270, 181⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨32, 0⟩, ⟨-96, 0⟩, ⟨-32, 0⟩, 0, ⟨-32, 0⟩, ⟨96, 0⟩, ⟨-32, 0⟩, 0, ⟨32, 0⟩, 0, ⟨32, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨32, 0⟩, 0, ⟨-32, 0⟩, ⟨0, -64⟩, ⟨-32, 0⟩, 0, ⟨-32, 0⟩, ⟨0, 64⟩, ⟨32, 0⟩, 0, ⟨32, 0⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -16⟩, ⟨0, 32⟩, ⟨0, 16⟩, 0, ⟨0, 16⟩, ⟨0, -32⟩, ⟨0, 16⟩, 0, ⟨0, -16⟩, 0, ⟨0, -16⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -16⟩, 0, ⟨0, 16⟩, ⟨48, 0⟩, ⟨0, 16⟩, 0, ⟨0, 16⟩, ⟨-48, 0⟩, ⟨0, -16⟩, 0, ⟨0, -16⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-128, 0⟩, 0, ⟨128, 0⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -64⟩, 0, ⟨0, 64⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-128, 0⟩, 0, 0, 0, ⟨128, 0⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -64⟩, 0, 0, 0, ⟨0, 64⟩],
  [0, 0, 0, ⟨0, -64⟩, ⟨-64, 0⟩, ⟨0, -32⟩, ⟨-128, 0⟩, 0, ⟨0, 32⟩, ⟨32, 32⟩, ⟨0, -32⟩, ⟨-32, 0⟩, ⟨0, 32⟩, ⟨32, 32⟩, ⟨0, -32⟩, ⟨-32, 0⟩, ⟨0, 32⟩, ⟨32, 32⟩, ⟨0, 32⟩, ⟨32, 32⟩],
  [0, 0, 0, 0, ⟨0, -64⟩, ⟨-64, 0⟩, 0, ⟨-128, 0⟩, ⟨64, 0⟩, ⟨0, 32⟩, 0, ⟨0, -32⟩, ⟨64, 0⟩, ⟨0, 32⟩, 0, ⟨0, -32⟩, ⟨64, 0⟩, ⟨0, 32⟩, ⟨64, 0⟩, ⟨0, 32⟩],
  [0, 0, 0, 0, 0, ⟨0, -64⟩, 0, 0, 0, ⟨64, 0⟩, 0, 0, 0, ⟨64, 0⟩, 0, 0, 0, ⟨64, 0⟩, 0, ⟨64, 0⟩]
]
private def rows_L : List (List ZSqrt2) := [
  [⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, ⟨10, -2⟩, ⟨9, -6⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, ⟨26, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -2⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨8, -2⟩, ⟨6, 0⟩, ⟨10, 8⟩, ⟨16, 6⟩, ⟨26, 0⟩, ⟨38, 16⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -2⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨4, 0⟩, ⟨2, -2⟩, ⟨1, -2⟩, ⟨6, 0⟩, ⟨4, -2⟩, ⟨1, -4⟩, ⟨8, 0⟩, ⟨10, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨4, 4⟩, ⟨8, 0⟩, ⟨13, 4⟩, ⟨6, 12⟩, ⟨-4, 0⟩, ⟨-6, 0⟩, ⟨0, -4⟩, ⟨0, -8⟩, ⟨-1, 0⟩, 0, ⟨-1, 0⟩, 0],
  [0, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 1⟩, ⟨8, 4⟩, ⟨0, 8⟩, ⟨8, 13⟩, ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, -6⟩, ⟨-8, 0⟩, 0, ⟨0, -1⟩, 0, ⟨0, -1⟩],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨-2, 0⟩, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, -2⟩, 0, ⟨-4, 0⟩, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 2⟩, ⟨4, 4⟩, ⟨8, 0⟩, ⟨13, 4⟩, ⟨6, 12⟩, 0, ⟨6, 0⟩, 0, ⟨0, 8⟩, 0, 0, 0, 0],
  [0, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 1⟩, ⟨8, 4⟩, ⟨0, 8⟩, ⟨8, 13⟩, ⟨4, 0⟩, 0, ⟨0, 6⟩, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0],
  [⟨1, 0⟩, ⟨2, 0⟩, ⟨2, -1⟩, ⟨1, 0⟩, ⟨4, 2⟩, ⟨4, -1⟩, ⟨5, 0⟩, ⟨6, 4⟩, ⟨10, 3⟩, ⟨2, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, ⟨1, 0⟩, 0],
  [⟨-2, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨-2, 2⟩, ⟨0, 1⟩, ⟨4, 4⟩, ⟨-2, 4⟩, ⟨0, 5⟩, ⟨8, 6⟩, 0, ⟨0, 2⟩, 0, ⟨4, 0⟩, 0, 0, 0, ⟨0, 1⟩]
]
private def rows_R32 : List (List ZSqrt2) := [
  [⟨16, 16⟩, ⟨32, 8⟩, ⟨24, 32⟩, ⟨48, 28⟩, ⟨76, 40⟩, ⟨72, 70⟩, ⟨32, 8⟩, ⟨24, 32⟩, ⟨-60, -58⟩, ⟨-106, -70⟩, ⟨48, 50⟩, ⟨90, 64⟩, ⟨-60, -58⟩, ⟨-106, -70⟩, ⟨48, 50⟩, ⟨90, 64⟩, ⟨-60, -58⟩, ⟨-106, -70⟩, ⟨-60, -58⟩, ⟨-106, -70⟩],
  [⟨16, 0⟩, ⟨16, 16⟩, ⟨16, 16⟩, ⟨48, 16⟩, ⟨32, 32⟩, ⟨56, 48⟩, ⟨16, 16⟩, ⟨16, 16⟩, ⟨-48, -40⟩, ⟨-72, -40⟩, ⟨40, 40⟩, ⟨56, 32⟩, ⟨-48, -40⟩, ⟨-72, -40⟩, ⟨40, 40⟩, ⟨56, 32⟩, ⟨-48, -40⟩, ⟨-72, -40⟩, ⟨-48, -40⟩, ⟨-72, -40⟩],
  [⟨-16, 0⟩, ⟨0, -16⟩, ⟨-16, -8⟩, ⟨-24, -16⟩, ⟨-24, -28⟩, ⟨-60, -24⟩, ⟨0, -16⟩, ⟨-16, -8⟩, ⟨44, 20⟩, ⟨52, 42⟩, ⟨-44, -16⟩, ⟨-48, -34⟩, ⟨44, 20⟩, ⟨52, 42⟩, ⟨-44, -16⟩, ⟨-48, -34⟩, ⟨44, 20⟩, ⟨52, 42⟩, ⟨44, 20⟩, ⟨52, 42⟩],
  [⟨0, -16⟩, ⟨-16, -8⟩, ⟨-24, -16⟩, ⟨-24, -28⟩, ⟨-60, -24⟩, ⟨-64, -50⟩, ⟨-16, -8⟩, ⟨-24, -16⟩, ⟨52, 42⟩, ⟨70, 54⟩, ⟨-48, -34⟩, ⟨-58, -48⟩, ⟨52, 42⟩, ⟨70, 54⟩, ⟨-48, -34⟩, ⟨-58, -48⟩, ⟨52, 42⟩, ⟨70, 54⟩, ⟨52, 42⟩, ⟨70, 54⟩],
  [⟨0, 8⟩, ⟨8, -8⟩, ⟨0, 4⟩, ⟨-12, 4⟩, ⟨12, -10⟩, ⟨-10, 2⟩, ⟨8, -8⟩, ⟨0, 4⟩, ⟨10, -4⟩, ⟨4, -3⟩, ⟨-10, 2⟩, ⟨2, 5⟩, ⟨10, -4⟩, ⟨4, -3⟩, ⟨-10, 2⟩, ⟨2, 5⟩, ⟨10, -4⟩, ⟨4, -3⟩, ⟨10, -4⟩, ⟨4, -3⟩],
  [⟨24, 0⟩, ⟨8, 20⟩, ⟨20, 16⟩, ⟨40, 14⟩, ⟨30, 40⟩, ⟨64, 39⟩, ⟨8, 20⟩, ⟨20, 16⟩, ⟨-54, -33⟩, ⟨-77, -45⟩, ⟨52, 29⟩, ⟨69, 38⟩, ⟨-54, -33⟩, ⟨-77, -45⟩, ⟨52, 29⟩, ⟨69, 38⟩, ⟨-54, -33⟩, ⟨-77, -45⟩, ⟨-54, -33⟩, ⟨-77, -45⟩],
  [⟨0, 16⟩, ⟨16, 8⟩, ⟨24, 8⟩, ⟨16, 28⟩, ⟨44, 20⟩, ⟨60, 34⟩, ⟨16, 8⟩, ⟨24, 8⟩, ⟨-48, -30⟩, ⟨-50, -48⟩, ⟨44, 26⟩, ⟨42, 42⟩, ⟨-48, -30⟩, ⟨-50, -48⟩, ⟨44, 26⟩, ⟨42, 42⟩, ⟨-48, -30⟩, ⟨-50, -48⟩, ⟨-48, -30⟩, ⟨-50, -48⟩],
  [⟨0, -8⟩, ⟨-8, 0⟩, ⟨-8, -4⟩, ⟨-4, -8⟩, ⟨-16, -6⟩, ⟨-14, -12⟩, ⟨-8, 0⟩, ⟨-8, -4⟩, ⟨10, 10⟩, ⟨18, 17⟩, ⟨-6, -8⟩, ⟨-16, -17⟩, ⟨10, 10⟩, ⟨18, 17⟩, ⟨-6, -8⟩, ⟨-16, -17⟩, ⟨10, 10⟩, ⟨18, 17⟩, ⟨10, 10⟩, ⟨18, 17⟩],
  [⟨-8, 0⟩, ⟨-8, -4⟩, ⟨-4, -8⟩, ⟨-16, -6⟩, ⟨-14, -12⟩, ⟨-20, -19⟩, ⟨-8, -4⟩, ⟨-4, -8⟩, ⟨18, 17⟩, ⟨29, 15⟩, ⟨-16, -17⟩, ⟨-25, -12⟩, ⟨18, 17⟩, ⟨29, 15⟩, ⟨-16, -17⟩, ⟨-25, -12⟩, ⟨18, 17⟩, ⟨29, 15⟩, ⟨18, 17⟩, ⟨29, 15⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨16, 0⟩, 0, ⟨-16, 0⟩, ⟨0, -16⟩, ⟨-16, 0⟩, 0, ⟨-16, 0⟩, ⟨0, 16⟩, ⟨16, 0⟩, 0, ⟨16, 0⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 8⟩, ⟨0, -16⟩, ⟨0, -8⟩, 0, ⟨0, -8⟩, ⟨0, 16⟩, ⟨0, -8⟩, 0, ⟨0, 8⟩, 0, ⟨0, 8⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -8⟩, 0, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 8⟩, 0, ⟨0, 8⟩, ⟨-8, 0⟩, ⟨0, -8⟩, 0, ⟨0, -8⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, 0, ⟨8, 0⟩, ⟨-8, 0⟩, ⟨8, 0⟩, 0, ⟨-8, 0⟩, 0, ⟨-8, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -32⟩, 0, ⟨0, 32⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -32⟩, 0, ⟨0, 32⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -32⟩, 0, 0, 0, ⟨0, 32⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -32⟩, 0, 0, 0, ⟨0, 32⟩, 0]
]
private def rows_A2 : List (List ZSqrt2) := [
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩]
]
private def rows_A3 : List (List ZSqrt2) := [
  [⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0],
  [⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0]
]
private def rows_A4 : List (List ZSqrt2) := [
  [0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, 0],
  [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, ⟨2, 0⟩, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0],
  [0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, ⟨4, 0⟩, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0],
  [⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0],
  [⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0],
  [⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩]
]
private def rows_A5 : List (List ZSqrt2) := [
  [0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, 0],
  [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩],
  [⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, ⟨2, 0⟩, 0],
  [⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 2⟩, 0, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨2, 0⟩, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0],
  [⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0],
  [⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩],
  [⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0]
]
private def rows_A6 : List (List ZSqrt2) := [
  [⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, 0],
  [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩],
  [⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, ⟨2, 0⟩, 0],
  [⟨6, 0⟩, ⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨2, 4⟩, ⟨0, 2⟩, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, ⟨2, 0⟩, 0, ⟨2, 0⟩],
  [0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, 0, 0, ⟨6, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨4, 0⟩, 0, 0, ⟨0, 2⟩, ⟨0, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 2⟩, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, ⟨6, 0⟩, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, ⟨0, 6⟩, 0, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0, 0],
  [⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, 0],
  [⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0],
  [⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩]
]
private def rows_A7 : List (List ZSqrt2) := [
  [⟨2, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩],
  [⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, ⟨2, 0⟩, 0, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, 0, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, 0],
  [⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, 0, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, ⟨0, 2⟩, 0, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩],
  [⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, 0, ⟨0, 2⟩, ⟨2, 0⟩, 0, ⟨2, 0⟩, 0],
  [⟨6, 0⟩, ⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, 0, ⟨2, 4⟩, ⟨0, 2⟩, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, ⟨2, 0⟩, ⟨6, 0⟩, 0, 0, ⟨2, 0⟩, 0, ⟨2, 0⟩],
  [⟨12, 2⟩, ⟨6, 0⟩, ⟨2, 4⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 4⟩, ⟨0, 2⟩, 0, 0, ⟨6, 0⟩, ⟨0, 2⟩, 0, 0, ⟨6, 0⟩, ⟨0, 2⟩, 0, ⟨0, 2⟩, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨0, 2⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, 0, ⟨0, 2⟩, ⟨0, 8⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 6⟩, ⟨0, 1⟩, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨4, 0⟩, ⟨4, 0⟩, 0, 0, ⟨0, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, ⟨0, 2⟩, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, 2⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, 0, ⟨1, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, ⟨0, 2⟩, ⟨0, 8⟩, 0, 0, 0, 0, 0],
  [⟨0, 6⟩, ⟨0, 1⟩, ⟨4, 0⟩, 0, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨4, 0⟩, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, ⟨0, 6⟩, 0, 0, 0, 0],
  [⟨1, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨0, 2⟩, ⟨1, 0⟩, 0, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0],
  [⟨1, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, 0],
  [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, 0],
  [⟨1, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, 0, ⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨1, 0⟩, 0, ⟨1, 0⟩, ⟨0, 2⟩],
  [⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨2, 0⟩, 0, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0]
]
private def rows_B2 : List (List ZSqrt2) := [
  [0, 0, 0, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨-2, 0⟩, ⟨0, -2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨-2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩]
]
private def rows_B3 : List (List ZSqrt2) := [
  [0, 0, 0, 0, 0, 0, ⟨0, -2⟩, 0, ⟨-8, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, ⟨2, 0⟩, ⟨0, -2⟩, ⟨0, 4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, ⟨4, 0⟩, ⟨2, 0⟩, ⟨0, 6⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1, 0⟩, 0, 0, 0, 0, 0, 0, ⟨4, 0⟩, ⟨2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨1, 0⟩, 0, 0, 0, 0, ⟨0, -2⟩, 0, ⟨-4, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨1, 0⟩, 0, 0, 0, ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, -4⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, ⟨1, 0⟩, 0, 0, ⟨1, 0⟩, ⟨-2, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, ⟨1, 0⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, ⟨0, -4⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-2, 0⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 2⟩, 0, ⟨6, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨1, 0⟩, 0, ⟨0, 2⟩, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨2, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0]
]

private def Az : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A
private def Bz : Matrix (Fin 17) (Fin 17) ZSqrt2 := matOfZ rows_B
private def Sz : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_S
private def Pz : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_P
private def P128z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_P128
private def Lz : Matrix (Fin 20) (Fin 17) ZSqrt2 := matOfZ rows_L
private def R32z : Matrix (Fin 17) (Fin 20) ZSqrt2 := matOfZ rows_R32
private def A2z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A2
private def A3z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A3
private def A4z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A4
private def A5z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A5
private def A6z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A6
private def A7z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_A7
private def B2z : Matrix (Fin 17) (Fin 17) ZSqrt2 := matOfZ rows_B2
private def B3z : Matrix (Fin 17) (Fin 17) ZSqrt2 := matOfZ rows_B3

-- Kernel-decidable exact matrix identities in `ℤ[√2]`!
private lemma hAz_A2 : Az * Az = A2z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_A3 : A2z * Az = A3z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_A4 : A3z * Az = A4z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_A5 : A4z * Az = A5z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_A6 : A5z * Az = A6z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_A7 : A6z * Az = A7z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hBz_B2 : Bz * Bz = B2z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hBz_B3 : B2z * Bz = B3z := by rw [← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hAz_conj : Az * Pz = Pz * Sz := by rw [← matMulZ_eq, ← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hPz_P128 : Pz * P128z = (128 : ZSqrt2) • (1 : Matrix (Fin 20) (Fin 20) ZSqrt2) := by
  rw [← matMulZ_eq]
  have h := matEqZ_true (A := matMulZ Pz P128z) (B := matScaleZ 128 (matIdZ 20)) (by decide)
  rw [h]; funext i j; simp [matScaleZ, matIdZ, Matrix.one_apply]
private lemma hP128_Pz : P128z * Pz = (128 : ZSqrt2) • (1 : Matrix (Fin 20) (Fin 20) ZSqrt2) := by
  rw [← matMulZ_eq]
  have h := matEqZ_true (A := matMulZ P128z Pz) (B := matScaleZ 128 (matIdZ 20)) (by decide)
  rw [h]; funext i j; simp [matScaleZ, matIdZ, Matrix.one_apply]
private lemma hAz_Lz : Az * Lz = Lz * Bz := by rw [← matMulZ_eq, ← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hR32_Az : R32z * Az = Bz * R32z := by rw [← matMulZ_eq, ← matMulZ_eq]; exact matEqZ_true (by decide)
private lemma hLz_R32 : Lz * R32z = (32 : ZSqrt2) • A3z := by
  rw [← matMulZ_eq]
  have h := matEqZ_true (A := matMulZ Lz R32z) (B := matScaleZ 32 A3z) (by decide)
  rw [h]; funext i j; rfl
private lemma hR32_Lz : R32z * Lz = (32 : ZSqrt2) • B3z := by
  rw [← matMulZ_eq]
  have h := matEqZ_true (A := matMulZ R32z Lz) (B := matScaleZ 32 B3z) (by decide)
  rw [h]; funext i j; rfl

private lemma htr1z : Az.trace = ⟨0, 0⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr2z : A2z.trace = ⟨0, 12⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr3z : A3z.trace = ⟨3, 0⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr4z : A4z.trace = ⟨24, 0⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr5z : A5z.trace = ⟨0, 0⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr6z : A6z.trace = ⟨3, 24⟩ := by rw [← matTraceZ_eq]; decide
private lemma htr7z : A7z.trace = ⟨14, 0⟩ := by rw [← matTraceZ_eq]; decide

private def validWalkZ : List (Fin 20) → Bool
  | [] => false
  | [_] => true
  | u :: v :: rest => decide (Az u v ≠ 0) && validWalkZ (v :: rest)

private def walksFrom0 : List (List (Fin 20)) := [
  [0, 6, 7, 0],
  [0, 1],
  [0, 1, 2],
  [0, 1, 2, 3],
  [0, 1, 2, 3, 4],
  [0, 1, 2, 3, 4, 5],
  [0, 6],
  [0, 6, 7],
  [0, 1, 2, 3, 4, 5, 8],
  [0, 1, 2, 3, 4, 5, 8, 9],
  [0, 1, 2, 3, 4, 5, 8, 10],
  [0, 1, 2, 3, 4, 5, 8, 10, 11],
  [0, 1, 2, 3, 4, 5, 12],
  [0, 1, 2, 3, 4, 5, 12, 13],
  [0, 1, 2, 3, 4, 5, 12, 14],
  [0, 1, 2, 3, 4, 5, 12, 14, 15],
  [0, 1, 2, 3, 4, 5, 16],
  [0, 1, 2, 3, 4, 5, 16, 17],
  [0, 1, 2, 3, 4, 5, 18],
  [0, 1, 2, 3, 4, 5, 18, 19]
]
private def walksTo0 : List (List (Fin 20)) := [
  [0, 6, 7, 0],
  [1, 2, 3, 4, 5, 16, 0],
  [2, 3, 4, 5, 16, 0],
  [3, 4, 5, 16, 0],
  [4, 5, 16, 0],
  [5, 16, 0],
  [6, 7, 0],
  [7, 0],
  [8, 10, 0],
  [9, 8, 10, 0],
  [10, 0],
  [11, 10, 0],
  [12, 14, 0],
  [13, 12, 14, 0],
  [14, 0],
  [15, 14, 0],
  [16, 0],
  [17, 16, 0],
  [18, 0],
  [19, 18, 0]
]

private lemma hAz_entry_type :
    ((List.finRange 20).all fun i => (List.finRange 20).all fun j =>
      decide (Az i j = 0 ∨ Az i j = ⟨1, 0⟩ ∨ Az i j = ⟨0, 1⟩)) = true := by decide

private lemma hwalksFrom0_ok :
    ((List.finRange 20).all fun v =>
      let w := walksFrom0.getD v.val []
      decide (w.head? = some 0 ∧ w.getLast? = some v ∧ 2 ≤ w.length) && validWalkZ w) = true := by decide

private lemma hwalksTo0_ok :
    ((List.finRange 20).all fun v =>
      let w := walksTo0.getD v.val []
      decide (w.head? = some v ∧ w.getLast? = some 0 ∧ 2 ≤ w.length) && validWalkZ w) = true := by decide

private lemma hcyc7_ok : validWalkZ [0, 1, 2, 3, 4, 5, 16, 0] = true := by decide
private lemma hcyc8_ok : validWalkZ [0, 1, 2, 3, 4, 5, 8, 10, 0] = true := by decide

private lemma hSz_block :
    Sz = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks Bz 0 0 !![(0 : ZSqrt2), 1, 0; 0, 0, 1; 0, 0, 0]) := by
  have hL : ∀ i : Fin 17, (finSumFinEquiv (m := 17) (n := 3)).symm ⟨i.val, by omega⟩ = Sum.inl i := fun i =>
    (finSumFinEquiv (m := 17) (n := 3)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
  have hR : ∀ k : Fin 3, (finSumFinEquiv (m := 17) (n := 3)).symm ⟨17 + k.val, by omega⟩ = Sum.inr k := fun k =>
    (finSumFinEquiv (m := 17) (n := 3)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_right]; rfl)
  let M : Matrix (Fin 20) (Fin 20) ZSqrt2 := fun i j =>
    if hi : i.val < 17 then if hj : j.val < 17 then Bz ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if hj : j.val < 17 then 0
    else (!![(0 : ZSqrt2), 1, 0; 0, 0, 1; 0, 0, 0]) ⟨i.val - 17, by omega⟩ ⟨j.val - 17, by omega⟩
  have h1 : Sz = M := matEqZ_true (by decide)
  rw [h1]; funext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  dsimp [M]
  by_cases hi : i.val < 17
  · rw [dif_pos hi]
    have hsi : (finSumFinEquiv (m := 17) (n := 3)).symm i = Sum.inl ⟨i.val, hi⟩ := hL ⟨i.val, hi⟩
    by_cases hj : j.val < 17
    · rw [dif_pos hj]
      have hsj : (finSumFinEquiv (m := 17) (n := 3)).symm j = Sum.inl ⟨j.val, hj⟩ := hL ⟨j.val, hj⟩
      rw [hsi, hsj]; rfl
    · rw [dif_neg hj]
      have hsj : (finSumFinEquiv (m := 17) (n := 3)).symm j = Sum.inr ⟨j.val - 17, by omega⟩ := by
        have := hR ⟨j.val - 17, by omega⟩
        convert this using 2; exact Fin.ext (by dsimp; omega)
      rw [hsi, hsj]; rfl
  · rw [dif_neg hi]
    have hsi : (finSumFinEquiv (m := 17) (n := 3)).symm i = Sum.inr ⟨i.val - 17, by omega⟩ := by
      have := hR ⟨i.val - 17, by omega⟩
      convert this using 2; exact Fin.ext (by dsimp; omega)
    by_cases hj : j.val < 17
    · rw [dif_pos hj]
      have hsj : (finSumFinEquiv (m := 17) (n := 3)).symm j = Sum.inl ⟨j.val, hj⟩ := hL ⟨j.val, hj⟩
      rw [hsi, hsj]; rfl
    · rw [dif_neg hj]
      have hsj : (finSumFinEquiv (m := 17) (n := 3)).symm j = Sum.inr ⟨j.val - 17, by omega⟩ := by
        have := hR ⟨j.val - 17, by omega⟩
        convert this using 2; exact Fin.ext (by dsimp; omega)
      rw [hsi, hsj]; rfl

/-- **Nonfield order-20 example over `ℤ[√2, 1/2]` (`example_nonfield_Z_sqrt2_half_order20`)**:
1. `subringZSqrt2Half = ℤ[√2, 1/2] ≠ ⊥` (hence dense in `ℝ`).
2. `A ∈ M_{20}(ℤ[√2, 1/2])` with entries in `{0, 1, √2}` is primitive, similar over `ℤ[√2, 1/2]`
   to `B ⊕ J_3(0)` (`B ∈ M_{17}(ℤ[√2, 1/2])`), and shift equivalent over `ℤ[√2, 1/2]` to `B`
   with lag `3`.
3. The first seven power traces of `A` are `0, 12√2, 3, 24, 0, 3 + 24√2, 14`. -/
theorem example_nonfield_Z_sqrt2_half_order20 :
    subringZSqrt2Half ≠ ⊥ ∧
    ∃ (A : Matrix (Fin 20) (Fin 20) subringZSqrt2Half)
      (B : Matrix (Fin 17) (Fin 17) subringZSqrt2Half),
      IsPrimitive A ∧
      ShiftEquivalent A B ∧
      (∃ P P_inv : Matrix (Fin 20) (Fin 20) subringZSqrt2Half,
        P * P_inv = 1 ∧ P_inv * P = 1 ∧
        A * P = P * Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0])) ∧
      ((A ^ 1).trace : ℝ) = 0 ∧
      ((A ^ 2).trace : ℝ) = 12 * Real.sqrt 2 ∧
      ((A ^ 3).trace : ℝ) = 3 ∧
      ((A ^ 4).trace : ℝ) = 24 ∧
      ((A ^ 5).trace : ℝ) = 0 ∧
      ((A ^ 6).trace : ℝ) = 3 + 24 * Real.sqrt 2 ∧
      ((A ^ 7).trace : ℝ) = 14 := by
  have hne_bot : subringZSqrt2Half ≠ ⊥ := by
    intro hbot
    have hs : Real.sqrt 2 ∈ (⊥ : Subring ℝ) := hbot ▸ Subring.subset_closure (by simp)
    rw [Subring.mem_bot] at hs
    rcases hs with ⟨n, hn⟩
    exact irrational_sqrt_two ⟨(n : ℚ), by simpa using hn⟩
  let A : Matrix (Fin 20) (Fin 20) subringZSqrt2Half := Az.map zSqrt2ToSubring
  let B : Matrix (Fin 17) (Fin 17) subringZSqrt2Half := Bz.map zSqrt2ToSubring
  let inv2 : subringZSqrt2Half := ⟨(2 : ℝ)⁻¹, Subring.subset_closure (by simp)⟩
  have h2_inv2 : (2 : subringZSqrt2Half) * inv2 = 1 := Subtype.ext (by
    change (2 : ℝ) * (2 : ℝ)⁻¹ = 1; norm_num)
  have h32_inv : (32 : subringZSqrt2Half) * inv2 ^ 5 = 1 := by
    have : (32 : subringZSqrt2Half) * inv2 ^ 5 = ((2 : subringZSqrt2Half) * inv2) ^ 5 := by ring
    rw [this, h2_inv2, one_pow]
  have h128_inv : (128 : subringZSqrt2Half) * inv2 ^ 7 = 1 := by
    have : (128 : subringZSqrt2Half) * inv2 ^ 7 = ((2 : subringZSqrt2Half) * inv2) ^ 7 := by ring
    rw [this, h2_inv2, one_pow]
  have hmap_mul : ∀ {m k n : ℕ} (X : Matrix (Fin m) (Fin k) ZSqrt2) (Y : Matrix (Fin k) (Fin n) ZSqrt2),
      X.map zSqrt2ToSubring * Y.map zSqrt2ToSubring = (X * Y).map zSqrt2ToSubring := fun X Y => by
    funext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hA2 : A ^ 2 = A2z.map zSqrt2ToSubring := by rw [sq, hmap_mul, hAz_A2]
  have hA3 : A ^ 3 = A3z.map zSqrt2ToSubring := by rw [pow_succ, hA2, hmap_mul, hAz_A3]
  have hA4 : A ^ 4 = A4z.map zSqrt2ToSubring := by rw [pow_succ, hA3, hmap_mul, hAz_A4]
  have hA5 : A ^ 5 = A5z.map zSqrt2ToSubring := by rw [pow_succ, hA4, hmap_mul, hAz_A5]
  have hA6 : A ^ 6 = A6z.map zSqrt2ToSubring := by rw [pow_succ, hA5, hmap_mul, hAz_A6]
  have hA7 : A ^ 7 = A7z.map zSqrt2ToSubring := by rw [pow_succ, hA6, hmap_mul, hAz_A7]
  have hB2 : B ^ 2 = B2z.map zSqrt2ToSubring := by rw [sq, hmap_mul, hBz_B2]
  have hB3 : B ^ 3 = B3z.map zSqrt2ToSubring := by rw [pow_succ, hB2, hmap_mul, hBz_B3]
  have hAz_cases : ∀ i j : Fin 20, Az i j = 0 ∨ Az i j = ⟨1, 0⟩ ∨ Az i j = ⟨0, 1⟩ := fun i j => by
    have h := hAz_entry_type
    rw [List.all_eq_true] at h
    have hi := h i (List.mem_finRange i)
    rw [List.all_eq_true] at hi
    exact of_decide_eq_true (hi j (List.mem_finRange j))
  have hA_nn : ∀ i j : Fin 20, (0 : ℝ) ≤ (A i j : ℝ) := fun i j => by
    dsimp [A]
    rcases hAz_cases i j with h | h | h <;> rw [h]
    · simp [zSqrt2ToSubring]
    · simp [zSqrt2ToSubring]
    · simp [zSqrt2ToSubring]
  have hA_pos_of_ne0 : ∀ i j : Fin 20, Az i j ≠ 0 → (0 : ℝ) < (A i j : ℝ) := fun i j hne => by
    dsimp [A]
    rcases hAz_cases i j with h | h | h
    · exact absurd h hne
    · rw [h]; simp [zSqrt2ToSubring]
    · rw [h]; simp [zSqrt2ToSubring]
  have hpow_nn : ∀ (k : ℕ) (i j : Fin 20), (0 : ℝ) ≤ ((A ^ k) i j : ℝ) := by
    intro k; induction k with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_nonneg fun r _ => by rw [Subring.coe_mul]; exact mul_nonneg (ih i r) (hA_nn r j)
  have hwalk_pos : ∀ (w : List (Fin 20)) (u v : Fin 20),
      w.head? = some u → w.getLast? = some v → 2 ≤ w.length → validWalkZ w = true →
      (0 : ℝ) < ((A ^ (w.length - 1)) u v : ℝ) := by
    intro w
    induction w with
    | nil => intro u v hu; simp at hu
    | cons a t ih =>
      intro u v hu hv hlen hval
      simp only [List.head?_cons, Option.some.injEq] at hu; subst hu
      cases t with
      | nil => simp at hlen
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hv
          subst hv
          change (decide (Az a b ≠ 0) && true) = true at hval
          rw [Bool.and_true, decide_eq_true_eq] at hval
          simpa using hA_pos_of_ne0 a b hval
        | cons c rest' =>
          change (decide (Az a b ≠ 0) && validWalkZ (b :: c :: rest')) = true at hval
          rw [Bool.and_eq_true, decide_eq_true_eq] at hval
          have hsub := ih b v rfl (by simpa using hv) (by simp) hval.2
          have hstep := hA_pos_of_ne0 a b hval.1
          have hlen_eq : (a :: b :: c :: rest').length - 1 = 1 + ((b :: c :: rest').length - 1) := by simp; omega
          rw [hlen_eq, pow_add, pow_one, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
          have hterm_nn : ∀ r : Fin 20, (0 : ℝ) ≤ ((A a r * (A ^ ((b :: c :: rest').length - 1)) r v : subringZSqrt2Half) : ℝ) :=
            fun r => by rw [Subring.coe_mul]; exact mul_nonneg (hA_nn a r) (hpow_nn _ r v)
          have hge := Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_univ b)
          have hpos : (0 : ℝ) < ((A a b * (A ^ ((b :: c :: rest').length - 1)) b v : subringZSqrt2Half) : ℝ) := by
            rw [Subring.coe_mul]; exact mul_pos hstep hsub
          linarith
  have hfrom0 : ∀ v : Fin 20, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A ^ k) 0 v : ℝ) := fun v => by
    have h := hwalksFrom0_ok; rw [List.all_eq_true] at h
    have hv := h v (List.mem_finRange v)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨(walksFrom0.getD v.val []).length - 1, by omega,
      hwalk_pos _ 0 v hv.1.1 hv.1.2.1 hv.1.2.2 hv.2⟩
  have hto0 : ∀ u : Fin 20, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A ^ k) u 0 : ℝ) := fun u => by
    have h := hwalksTo0_ok; rw [List.all_eq_true] at h
    have hu := h u (List.mem_finRange u)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    exact ⟨(walksTo0.getD u.val []).length - 1, by omega,
      hwalk_pos _ u 0 hu.1.1 hu.1.2.1 hu.1.2.2 hu.2⟩
  have hconn : ∀ u v : Fin 20, ∃ k : ℕ, 1 ≤ k ∧ (0 : ℝ) < ((A ^ k) u v : ℝ) := fun u v => by
    rcases hto0 u with ⟨k1, hk1, h1⟩
    rcases hfrom0 v with ⟨k2, hk2, h2⟩
    refine ⟨k1 + k2, by omega, ?_⟩
    rw [pow_add, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    have hterm_nn : ∀ r : Fin 20, (0 : ℝ) ≤ (((A ^ k1) u r * (A ^ k2) r v : subringZSqrt2Half) : ℝ) :=
      fun r => by rw [Subring.coe_mul]; exact mul_nonneg (hpow_nn k1 u r) (hpow_nn k2 r v)
    have hge := Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_univ (0 : Fin 20))
    have hpos : (0 : ℝ) < (((A ^ k1) u 0 * (A ^ k2) 0 v : subringZSqrt2Half) : ℝ) := by
      rw [Subring.coe_mul]; exact mul_pos h1 h2
    linarith
  have hcyc7 : (0 : ℝ) < ((A ^ 7) 0 0 : ℝ) := hwalk_pos [0, 1, 2, 3, 4, 5, 16, 0] 0 0 rfl rfl (by decide) hcyc7_ok
  have hcyc8 : (0 : ℝ) < ((A ^ 8) 0 0 : ℝ) := hwalk_pos [0, 1, 2, 3, 4, 5, 8, 10, 0] 0 0 rfl rfl (by decide) hcyc8_ok
  have hprim : IsPrimitive A :=
    isPrimitive_of_stronglyConnected_consec_cycles (by omega) hA_nn hconn (d := 7) (by omega) hcyc7 hcyc8
  -- Shift equivalence of lag 3 over `ℤ[√2, 1/2]`!
  let Ls : Matrix (Fin 20) (Fin 17) subringZSqrt2Half := Lz.map zSqrt2ToSubring
  let Rs : Matrix (Fin 17) (Fin 20) subringZSqrt2Half := inv2 ^ 5 • (R32z.map zSqrt2ToSubring)
  have hSE : ShiftEquivalent A B := by
    refine ⟨3, by omega, Ls, Rs, ?_, ?_, ?_, ?_⟩
    · dsimp [A, B, Ls]; rw [hmap_mul, hmap_mul, hAz_Lz]
    · dsimp [A, B, Rs]; rw [Matrix.smul_mul, Matrix.mul_smul, hmap_mul, hmap_mul, hR32_Az]
    · dsimp [Ls, Rs]; rw [Matrix.mul_smul, hmap_mul, hLz_R32, hA3]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
      calc inv2 ^ 5 * (32 * zSqrt2ToSubring (A3z i j))
          = (32 * inv2 ^ 5) * zSqrt2ToSubring (A3z i j) := by ring
        _ = zSqrt2ToSubring (A3z i j) := by rw [h32_inv, one_mul]
    · dsimp [Ls, Rs]; rw [Matrix.smul_mul, hmap_mul, hR32_Lz, hB3]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
      calc inv2 ^ 5 * (32 * zSqrt2ToSubring (B3z i j))
          = (32 * inv2 ^ 5) * zSqrt2ToSubring (B3z i j) := by ring
        _ = zSqrt2ToSubring (B3z i j) := by rw [h32_inv, one_mul]
  -- Exact conjugacy `A * P = P * (B ⊕ J_3(0))` over `ℤ[√2, 1/2]`!
  let Ps : Matrix (Fin 20) (Fin 20) subringZSqrt2Half := Pz.map zSqrt2ToSubring
  let Pinvs : Matrix (Fin 20) (Fin 20) subringZSqrt2Half := inv2 ^ 7 • (P128z.map zSqrt2ToSubring)
  have hconj : Ps * Pinvs = 1 ∧ Pinvs * Ps = 1 ∧
      A * Ps = Ps * Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0]) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Ps, Pinvs]; rw [Matrix.mul_smul, hmap_mul, hPz_P128]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simp only [mul_one, map_ofNat]; rw [mul_comm, h128_inv]
      · simp
    · dsimp [Ps, Pinvs]; rw [Matrix.smul_mul, hmap_mul, hP128_Pz]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simp only [mul_one, map_ofNat]; rw [mul_comm, h128_inv]
      · simp
    · have hSmap : Sz.map zSqrt2ToSubring = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0]) := by
        rw [hSz_block]
        funext i j
        simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases h1 : (finSumFinEquiv (m := 17) (n := 3)).symm i with
        | inl a => cases h2 : (finSumFinEquiv (m := 17) (n := 3)).symm j with
          | inl b => simp [B]
          | inr b => simp
        | inr a => cases h2 : (finSumFinEquiv (m := 17) (n := 3)).symm j with
          | inl b => simp
          | inr b => fin_cases a <;> fin_cases b <;> simp
      dsimp [A, Ps]; rw [hmap_mul, hAz_conj, ← hmap_mul, hSmap]; rfl
  -- Exact first seven power traces!
  have htr_map : ∀ M : Matrix (Fin 20) (Fin 20) ZSqrt2,
      ((M.map zSqrt2ToSubring).trace : ℝ) = ((M.trace.a : ℝ) + (M.trace.b : ℝ) * Real.sqrt 2) := fun M => by
    have h : (M.map zSqrt2ToSubring).trace = zSqrt2ToSubring M.trace := by
      simp [Matrix.trace, Matrix.diag, map_sum]
    rw [h]; rfl
  have ht1 : ((A ^ 1).trace : ℝ) = 0 := by rw [pow_one, htr_map, htr1z]; simp
  have ht2 : ((A ^ 2).trace : ℝ) = 12 * Real.sqrt 2 := by rw [hA2, htr_map, htr2z]; simp
  have ht3 : ((A ^ 3).trace : ℝ) = 3 := by rw [hA3, htr_map, htr3z]; simp
  have ht4 : ((A ^ 4).trace : ℝ) = 24 := by rw [hA4, htr_map, htr4z]; simp
  have ht5 : ((A ^ 5).trace : ℝ) = 0 := by rw [hA5, htr_map, htr5z]; simp
  have ht6 : ((A ^ 6).trace : ℝ) = 3 + 24 * Real.sqrt 2 := by rw [hA6, htr_map, htr6z]; simp
  have ht7 : ((A ^ 7).trace : ℝ) = 14 := by rw [hA7, htr_map, htr7z]; simp
  exact ⟨hne_bot, A, B, hprim, hSE, ⟨Ps, Pinvs, hconj⟩, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩

end GeneralizedSpectralConjecture
