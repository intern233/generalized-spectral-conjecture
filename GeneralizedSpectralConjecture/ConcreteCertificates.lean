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

/-- Three-vertex weighted delay graph matrix for the uniform quadratic family
`B_{u,v} = !![2, u; v, -1]` parameterized by `x = u - 3`, `y = v - 3`. -/
noncomputable def W_fam (x y : ℤ) : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![evalBilin x y famH00, evalBilin x y famH01, evalBilin x y famE0;
     evalBilin x y famH10, evalBilin x y famH11, evalBilin x y famE1;
     Polynomial.X, Polynomial.X, Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2]

/-- Constant (`1`) component of `W_fam x y` (39 positive polynomial terms). -/
noncomputable def W_fam_c00 : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![mkPoly famH00.1, mkPoly famH01.1, mkPoly famE0.1;
     mkPoly famH10.1, mkPoly famH11.1, mkPoly famE1.1;
     Polynomial.X, Polynomial.X, Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2]

/-- Linear (`X = u - 3`) component of `W_fam x y` (35 positive polynomial terms). -/
noncomputable def W_fam_c10 : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![mkPoly famH00.2.1, mkPoly famH01.2.1, mkPoly famE0.2.1;
     mkPoly famH10.2.1, mkPoly famH11.2.1, mkPoly famE1.2.1;
     0, 0, 0]

/-- Linear (`Y = v - 3`) component of `W_fam x y` (35 positive polynomial terms). -/
noncomputable def W_fam_c01 : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![mkPoly famH00.2.2.1, mkPoly famH01.2.2.1, mkPoly famE0.2.2.1;
     mkPoly famH10.2.2.1, mkPoly famH11.2.2.1, mkPoly famE1.2.2.1;
     0, 0, 0]

/-- Bilinear (`X * Y`) component of `W_fam x y` (35 positive polynomial terms). -/
noncomputable def W_fam_c11 : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  !![mkPoly famH00.2.2.2, mkPoly famH01.2.2.2, mkPoly famE0.2.2.2;
     mkPoly famH10.2.2.2, mkPoly famH11.2.2.2, mkPoly famE1.2.2.2;
     0, 0, 0]

private lemma support_mkPoly_card (l : List ℤ) :
    (mkPoly l).support.card = ((Finset.range l.length).filter fun k => l.getD k 0 ≠ 0).card := by
  congr 1
  ext k
  simp only [Polynomial.mem_support_iff, Finset.mem_filter, Finset.mem_range, coeff_mkPoly]
  constructor
  · intro hne
    refine ⟨?_, hne⟩
    by_contra hge
    have hlen : l.length ≤ k := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at hne
    exact hne rfl
  · exact fun h => h.2

private lemma mkPoly_pos_on_support (l : List ℤ) (h : l.Forall (fun c => 0 ≤ c)) :
    ∀ k ∈ (mkPoly l).support, 0 < (mkPoly l).coeff k := fun k hk => by
  have hnn := coeff_mkPoly_nonneg l h k
  have hne := Polynomial.mem_support_iff.mp hk
  omega

private lemma W_fam_c00_support_card :
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c00 i j).support.card) = 39 := by
  have hX : (Polynomial.X : ℤ[X]).support.card = 1 := by
    have : (Polynomial.X : ℤ[X]).support = {1} := by
      ext k; simp
    rw [this]; simp
  have hX2 : (Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 : ℤ[X]).support.card = 2 := by
    have : (Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 : ℤ[X]).support = {1, 2} := by
      ext k
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : k = 1
      · subst h1; simp
      · by_cases h2 : k = 2
        · subst h2; simp
        · simp [h1, h2, Ne.symm h1]
    rw [this]; decide
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, W_fam_c00, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, support_mkPoly_card, hX, hX2]
  decide

private lemma W_fam_c10_support_card :
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c10 i j).support.card) = 35 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, W_fam_c10, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, support_mkPoly_card, Polynomial.support_zero, Finset.card_empty]
  decide

private lemma W_fam_c01_support_card :
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c01 i j).support.card) = 35 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, W_fam_c01, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, support_mkPoly_card, Polynomial.support_zero, Finset.card_empty]
  decide

private lemma W_fam_c11_support_card :
    (∑ i : Fin 3, ∑ j : Fin 3, (W_fam_c11 i j).support.card) = 35 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, W_fam_c11, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, support_mkPoly_card, Polynomial.support_zero, Finset.card_empty]
  decide

private lemma W_fam_c00_pos : ∀ i j k, k ∈ (W_fam_c00 i j).support → 0 < (W_fam_c00 i j).coeff k := by
  intro i j k hk
  fin_cases i <;> fin_cases j
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · change k ∈ (Polynomial.X : ℤ[X]).support at hk
    change 0 < (Polynomial.X : ℤ[X]).coeff k
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X] at hk; rw [Polynomial.coeff_X]; split_ifs at hk ⊢ <;> omega
  · change k ∈ (Polynomial.X : ℤ[X]).support at hk
    change 0 < (Polynomial.X : ℤ[X]).coeff k
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X] at hk; rw [Polynomial.coeff_X]; split_ifs at hk ⊢ <;> omega
  · change k ∈ (Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 : ℤ[X]).support at hk
    change 0 < (Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 : ℤ[X]).coeff k
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hk
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs at hk ⊢ <;> omega

private lemma W_fam_c10_pos : ∀ i j k, k ∈ (W_fam_c10 i j).support → 0 < (W_fam_c10 i j).coeff k := by
  intro i j k hk
  fin_cases i <;> fin_cases j
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · simp [W_fam_c10] at hk
  · simp [W_fam_c10] at hk
  · simp [W_fam_c10] at hk

private lemma W_fam_c01_pos : ∀ i j k, k ∈ (W_fam_c01 i j).support → 0 < (W_fam_c01 i j).coeff k := by
  intro i j k hk
  fin_cases i <;> fin_cases j
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · simp [W_fam_c01] at hk
  · simp [W_fam_c01] at hk
  · simp [W_fam_c01] at hk

private lemma W_fam_c11_pos : ∀ i j k, k ∈ (W_fam_c11 i j).support → 0 < (W_fam_c11 i j).coeff k := by
  intro i j k hk
  fin_cases i <;> fin_cases j
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · exact mkPoly_pos_on_support _ (by decide) k hk
  · simp [W_fam_c11] at hk
  · simp [W_fam_c11] at hk
  · simp [W_fam_c11] at hk

private lemma W_fam_bilinear (x y : ℤ) :
    W_fam x y =
      W_fam_c00 + Polynomial.C x • W_fam_c10 + Polynomial.C y • W_fam_c01 +
      Polynomial.C (x * y) • W_fam_c11 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W_fam, W_fam_c00, W_fam_c10, W_fam_c01, W_fam_c11, evalBilin]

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
  exact ⟨W_fam_c00_support_card, W_fam_c10_support_card, W_fam_c01_support_card, W_fam_c11_support_card,
    W_fam_c00_pos, W_fam_c10_pos, W_fam_c01_pos, W_fam_c11_pos, W_fam_bilinear (u - 3) (v - 3),
    A, hprim_A, hSSE_A, hSSE_A.toShiftEquivalent⟩

/-- **Benchmark `M = !![3, 5; 7, -2]` order-31 realization from the uniform family**:
`M = H * B_{3,13} * H⁻¹` with `H = !![-3, -1; -2, -1] ∈ SL_2(ℤ)`. -/
theorem example_M_order31_from_family :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![3, 5; 7, -2]
    ∃ A : Matrix (Fin 31) (Fin 31) ℤ,
      IsPrimitiveInt A ∧ StrongShiftEquivalent A M ∧ ShiftEquivalent A M := by
  intro M
  rcases (example_uniform_family_order31 3 13 (by omega) (by omega)).2.2.2.2.2.2.2.2.2 with ⟨A, hprim, hSSE, _⟩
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

/-- **Forward order-33 example (`example_forward_diag8_J2_order33`)**:
For the non-diagonalizable `3 × 3` integral matrix `B = diag(8, J_2(-1))`, the shared
destination-suffix expansion of the `4 × 4` delay graph `W_fwd` (column degrees `(8, 8, 8, 9)`)
produces an explicit primitive `33 × 33` integral matrix strongly shift equivalent over `ℤ` to `B`. -/
private lemma charpoly_eq_of_revCharPoly_diag8_J2 {N : ℕ} (hN : 3 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℤ)
    (hrev : revCharPoly A = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2) :
    A.charpoly = Polynomial.X ^ (N - 3) * (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 := by
  let fC : ℤ →+* ℂ := Int.castRingHom ℂ
  have hfC_inj : Function.Injective fC := Int.cast_injective
  apply Polynomial.map_injective fC hfC_inj
  let AC : Matrix (Fin N) (Fin N) ℂ := A.map fC
  let lhs : ℂ[X] := A.charpoly.map fC
  let rhs : ℂ[X] := ((Polynomial.X ^ (N - 3) * (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 : ℤ[X])).map fC
  change lhs = rhs
  have hdiff_zero : lhs - rhs = 0 := by
    by_contra hne
    have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton 0)
    have hsub : (Set.univ \ {(0 : ℂ)}) ⊆ ((lhs - rhs).roots.toFinset : Set ℂ) := by
      intro z hz
      have hz0 : z ≠ 0 := by simpa using hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_sub]
      apply sub_eq_zero.mpr
      have hlhs : lhs.eval z = AC.charpoly.eval z := by
        dsimp [lhs, AC]
        rw [← Matrix.charpoly_map]
      have hchar_eval : AC.charpoly.eval z =
          (z • (1 : Matrix (Fin N) (Fin N) ℂ) - AC).det := by
        rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij, Matrix.diagonal]
      have hrev_eval : (revCharPoly AC).eval z⁻¹ =
          ((1 : Matrix (Fin N) (Fin N) ℂ) - z⁻¹ • AC).det := by
        rw [revCharPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        by_cases hij : i = j <;> (simp [hij]; ring)
      have hmat_scale : z • (1 : Matrix (Fin N) (Fin N) ℂ) - AC =
          z • ((1 : Matrix (Fin N) (Fin N) ℂ) - z⁻¹ • AC) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]
      have hrevC : revCharPoly AC = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2 := by
        have h1 : revCharPoly AC = (revCharPoly A).map fC := (revCharPoly_map fC A).symm
        rw [h1, hrev]
        simp
      have hlhs_val : lhs.eval z = z ^ N * ((1 - 8 * z⁻¹) * (1 + z⁻¹) ^ 2) := by
        rw [hlhs, hchar_eval, hmat_scale, Matrix.det_smul, Fintype.card_fin, ← hrev_eval, hrevC]
        simp
      have hrhs_val : rhs.eval z = z ^ (N - 3) * (z - 8) * (z + 1) ^ 2 := by
        dsimp [rhs]
        simp
      rw [hlhs_val, hrhs_val]
      have hpow : z ^ N = z ^ (N - 3) * z ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hN]
      rw [hpow]
      field_simp [hz0]
    exact hinf (((lhs - rhs).roots.toFinset.finite_toSet).subset hsub)
  exact sub_eq_zero.mp hdiff_zero

private def fwdListMat : Fin 4 → Fin 4 → List ℤ
  | 0, 0 => fwdH00 | 0, 1 => fwdH01 | 0, 2 => fwdH02 | 0, 3 => fwdE0
  | 1, 0 => fwdH10 | 1, 1 => fwdH11 | 1, 2 => fwdH12 | 1, 3 => fwdE1
  | 2, 0 => fwdH20 | 2, 1 => fwdH21 | 2, 2 => fwdH22 | 2, 3 => fwdE2
  | 3, 0 => [0, 1] | 3, 1 => [0, 1] | 3, 2 => [0, 1] | 3, 3 => [0, 2, 1]

private def fwdDeg (v : Fin 4) : ℕ :=
  match v with | 0 => 8 | 1 => 8 | 2 => 8 | 3 => 9

private lemma fwd_nnz_poly_count :
    (∑ u : Fin 4, ∑ v : Fin 4,
      ((Finset.range (fwdDeg v)).filter fun k => (fwdListMat u v).getD (k + 1) 0 ≠ 0).card) = 73 := by
  decide

private lemma W_fwd_eq_mkPoly (u v : Fin 4) : W_fwd u v = mkPoly (fwdListMat u v) := by
  fin_cases u <;> fin_cases v <;>
    first | (simp [W_fwd, fwdListMat, mkPoly]; done) | (simp [W_fwd, fwdListMat, mkPoly]; ring)

set_option maxHeartbeats 600000 in
theorem example_forward_diag8_J2_order33 :
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, 0, 0; 0, -1, 1; 0, 0, -1]
    ∃ A : Matrix (Fin 33) (Fin 33) ℤ,
      IsPrimitiveInt A ∧
      (Finset.univ.filter fun p : Fin 33 × Fin 33 => A p.1 p.2 ≠ 0).card = 102 ∧
      revCharPoly A = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2 ∧
      A.charpoly = Polynomial.X ^ 30 * (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 ∧
      StrongShiftEquivalent A B ∧ ShiftEquivalent A B := by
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
  have hSE_A : ShiftEquivalent A B := hSSE_A.toShiftEquivalent
  have hrev_B : revCharPoly B = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2 := by
    have hup : ((1 : Matrix (Fin 3) (Fin 3) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C).IsUpperTriangular := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [B]
    unfold revCharPoly
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_three]
    simp [B]
    ring
  have hrev_A : revCharPoly A = (1 - 8 * Polynomial.X) * (1 + Polynomial.X) ^ 2 := by
    rw [shiftEquivalent_revCharPoly_eq_int hSE_A, hrev_B]
  have hchar_A : A.charpoly = Polynomial.X ^ 30 * (Polynomial.X - 8) * (Polynomial.X + 1) ^ 2 := by
    simpa using charpoly_eq_of_revCharPoly_diag8_J2 (by omega) A hrev_A
  -- Exact count of nonzero entries: 29 deterministic suffix edges + 73 polynomial term edges = 102!
  have hnnz_A : (Finset.univ.filter fun p : Fin 33 × Fin 33 => A p.1 p.2 ≠ 0).card = 102 := by
    let e : ExpandVert W_fwd ≃ Fin 33 := (expandEquiv W_fwd).trans (finCongr hord)
    have hA_eq : ∀ p : Fin 33 × Fin 33, A p.1 p.2 = expandMatSigma W_fwd (e.symm p.1) (e.symm p.2) := by
      intro p; rfl
    have hbij : (Finset.univ.filter fun p : Fin 33 × Fin 33 => A p.1 p.2 ≠ 0).card =
        (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          expandMatSigma W_fwd q.1 q.2 ≠ 0).card := by
      refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; rwa [← hA_eq]
      · intro p1 _ p2 _ h
        exact Prod.ext (e.symm.injective (congrArg Prod.fst h)) (e.symm.injective (congrArg Prod.snd h))
      · intro q hq; refine ⟨(e q.1, e q.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [hA_eq (e q.1, e q.2)]; simpa using hq
    rw [hbij]
    have hsplit : (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          expandMatSigma W_fwd q.1 q.2 ≠ 0).card =
        (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          q.1.2.val = 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card +
        (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          q.1.2.val ≠ 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by by_cases h0 : q.1.2.val = 0; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨h0, h⟩,
          fun h => h.elim (fun h1 => h1.2) (fun h2 => h2.2)⟩
      · rw [Finset.disjoint_left]; intro q h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h2.1 h1.1
    rw [hsplit]
    have hdeg_eq : ∀ v : Fin 4, inDeg W_fwd v = fwdDeg v := fun v => by
      fin_cases v <;> simp [fwdDeg, hin0, hin1, hin2, hin3]
    -- Part 1: hub/stage source edges (`q.1.2.val = 0`), count = 73.
    have hpart1 : (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          q.1.2.val = 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card = 73 := by
      rw [← fwd_nnz_poly_count]
      have hbi : (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
            q.1.2.val = 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card =
          ∑ u : Fin 4, ∑ v : Fin 4,
            ((Finset.range (fwdDeg v)).filter fun k => (fwdListMat u v).getD (k + 1) 0 ≠ 0).card := by
        simp_rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun q _ => (⟨q.1.1, ⟨q.2.1, q.2.2.val⟩⟩ : Σ _ : Fin 4, Σ _ : Fin 4, ℕ)) ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range, true_and]
          refine ⟨by rw [← hdeg_eq q.2.1]; exact q.2.2.isLt, ?_⟩
          have hval : expandMatSigma W_fwd q.1 q.2 = (W_fwd q.1.1 q.2.1).coeff (q.2.2.val + 1) := by
            simp [expandMatSigma, hq.1]
          rw [hval, W_fwd_eq_mkPoly, coeff_mkPoly] at hq
          exact hq.2
        · rintro ⟨⟨u1, k1⟩, ⟨v1, m1⟩⟩ hq1 ⟨⟨u2, k2⟩, ⟨v2, m2⟩⟩ hq2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          have h1 : u1 = u2 := congrArg Sigma.fst heq
          subst h1
          have hsnd : (⟨v1, m1.val⟩ : Σ _ : Fin 4, ℕ) = ⟨v2, m2.val⟩ :=
            eq_of_heq (Sigma.ext_iff.mp heq).2
          have h2 : v1 = v2 := congrArg Sigma.fst hsnd
          subst h2
          have h2v : m1.val = m2.val := eq_of_heq (Sigma.ext_iff.mp hsnd).2
          have hk : k1 = k2 := Fin.ext (hq1.1.trans hq2.1.symm)
          have hm : m1 = m2 := Fin.ext h2v
          subst hk; subst hm; rfl
        · rintro ⟨u, v, k⟩ ht
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_range, true_and] at ht
          have hlt_u : 0 < inDeg W_fwd u := by
            rw [hdeg_eq u]; fin_cases u <;> simp [fwdDeg]
          have hlt_v : k < inDeg W_fwd v := by rw [hdeg_eq v]; exact ht.1
          refine ⟨(⟨u, ⟨0, hlt_u⟩⟩, ⟨v, ⟨k, hlt_v⟩⟩), ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, rfl, ?_⟩
          simp only [expandMatSigma, Matrix.of_apply, ↓reduceIte]
          rw [W_fwd_eq_mkPoly, coeff_mkPoly]
          exact ht.2
      exact hbi
    -- Part 2: deterministic suffix edges (`q.1.2.val ≠ 0`), count = (8-1)+(8-1)+(8-1)+(9-1) = 29.
    have hpart2 : (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
          q.1.2.val ≠ 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card = 29 := by
      have hbi : (Finset.univ.filter fun q : ExpandVert W_fwd × ExpandVert W_fwd =>
            q.1.2.val ≠ 0 ∧ expandMatSigma W_fwd q.1 q.2 ≠ 0).card =
          (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val ≠ 0).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.1
        · rintro ⟨⟨u1, k1⟩, ⟨v1, m1⟩⟩ hq1 ⟨⟨u2, k2⟩, ⟨v2, m2⟩⟩ hq2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
          have hc1 : u1 = v1 ∧ m1.val + 1 = k1.val := by
            by_contra hc
            have : expandMatSigma W_fwd ⟨u1, k1⟩ ⟨v1, m1⟩ = 0 := by simp [expandMatSigma, hq1.1, hc]
            exact hq1.2 this
          have hc2 : u2 = v2 ∧ m2.val + 1 = k2.val := by
            by_contra hc
            have : expandMatSigma W_fwd ⟨u2, k2⟩ ⟨v2, m2⟩ = 0 := by simp [expandMatSigma, hq2.1, hc]
            exact hq2.2 this
          have hu : u1 = u2 := congrArg Sigma.fst heq
          subst hu
          have hk : k1 = k2 := eq_of_heq (Sigma.ext_iff.mp heq).2
          subst hk
          have hv : v1 = v2 := hc1.1.symm.trans hc2.1
          subst hv
          have hm : m1 = m2 := Fin.ext (by omega)
          subst hm; rfl
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let y : ExpandVert W_fwd := ⟨x.1, ⟨x.2.val - 1, by omega⟩⟩
          refine ⟨(x, y), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hx, ?_⟩
          have hy : x.1 = y.1 ∧ y.2.val + 1 = x.2.val := ⟨rfl, by dsimp [y]; omega⟩
          simp only [expandMatSigma, Matrix.of_apply, if_neg hx, if_pos hy]
          exact one_ne_zero
      rw [hbi]
      have htot : (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val ≠ 0).card +
          (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val = 0).card = 33 := by
        rw [← Finset.card_union_of_disjoint]
        · have huniv : (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val ≠ 0) ∪
              (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val = 0) = Finset.univ := by
            ext x; by_cases hx : x.2.val = 0 <;> simp [hx]
          rw [huniv, Finset.card_univ]; exact hord
        · rw [Finset.disjoint_left]; intro x h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h1 h2
      have h0card : (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val = 0).card = 4 := by
        have hbi0 : (Finset.univ.filter fun x : ExpandVert W_fwd => x.2.val = 0).card =
            (Finset.univ : Finset (Fin 4)).card := by
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · rintro ⟨u1, k1⟩ hx1 ⟨u2, k2⟩ hx2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
            dsimp only at h; subst h
            have hk : k1 = k2 := Fin.ext (hx1.trans hx2.symm)
            subst hk; rfl
          · intro u _
            have hpos : 0 < inDeg W_fwd u := by rw [hdeg_eq u]; fin_cases u <;> simp [fwdDeg]
            exact ⟨⟨u, ⟨0, hpos⟩⟩, by simp, rfl⟩
        rw [hbi0, Finset.card_univ, Fintype.card_fin]
      omega
    omega
  exact ⟨A, hprim_A, hnnz_A, hrev_A, hchar_A, hSSE_A, hSE_A⟩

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

private def rows_L276 : List (List ZSqrt2) := [
  [⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨552, 0⟩, ⟨-1656, 0⟩, ⟨552, 1104⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -552⟩, ⟨276, 2208⟩, ⟨-3312, -828⟩, ⟨-276, -552⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨552, 0⟩, ⟨-2208, -552⟩, ⟨2208, 1932⟩, ⟨552, 552⟩, ⟨1104, -1104⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨552, 0⟩, ⟨-2208, -552⟩, ⟨2208, 1932⟩, ⟨828, 552⟩, ⟨552, -552⟩, ⟨-1794, -1311⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -552⟩, ⟨552, 2208⟩, ⟨-3312, -1380⟩, ⟨-552, -552⟩, ⟨828, -552⟩, ⟨2070, 1380⟩, ⟨-360, -348⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨1104, 0⟩, ⟨-3864, -552⟩, ⟨2760, 2898⟩, ⟨828, 552⟩, ⟨1656, -1104⟩, ⟨-3174, -2415⟩, ⟨756, 372⟩, ⟨-138, -276⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨276, 0⟩, ⟨-552, 0⟩, ⟨276, 552⟩, ⟨276, 0⟩, ⟨-552, 276⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-966, -552⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨0, -552⟩, ⟨552, 2208⟩, ⟨-3312, -828⟩, ⟨-552, -552⟩, ⟨1104, -552⟩, ⟨552, 276⟩, 0, 0, 0, ⟨-1104, -828⟩, ⟨504, -120⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0],
  [⟨-552, 0⟩, ⟨2208, 276⟩, ⟨-1104, -1656⟩, ⟨-552, -276⟩, ⟨-552, 552⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-1104, -552⟩, ⟨1176, -648⟩, ⟨644, 0⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, 0],
  [⟨276, 0⟩, ⟨-552, 0⟩, ⟨276, 552⟩, ⟨276, 0⟩, ⟨-552, 276⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-690, -552⟩, ⟨-516, 504⟩, ⟨0, 276⟩, 0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0],
  [0, 0, ⟨276, 0⟩, 0, 0, 0, 0, 0, 0, ⟨552, 0⟩, ⟨-1920, 1272⟩, ⟨-920, 276⟩, ⟨552, 0⟩, ⟨0, -552⟩, ⟨276, 0⟩, 0, 0, 0, 0, 0],
  [⟨276, 0⟩, ⟨-552, 0⟩, ⟨276, 552⟩, ⟨276, 0⟩, ⟨-552, 276⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-690, -552⟩, ⟨-516, 504⟩, ⟨0, 276⟩, 0, 0, 0, ⟨276, 0⟩, 0, 0, 0, 0],
  [⟨-552, 0⟩, ⟨2208, 276⟩, ⟨-1104, -1656⟩, ⟨-552, -276⟩, ⟨-552, 552⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-1104, -552⟩, ⟨840, -384⟩, ⟨460, 0⟩, ⟨-276, 0⟩, ⟨0, 276⟩, ⟨-276, 0⟩, ⟨0, -276⟩, ⟨276, 0⟩, 0, 0, 0],
  [⟨276, 0⟩, ⟨-552, 0⟩, ⟨276, 552⟩, ⟨276, 0⟩, ⟨-552, 276⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-690, -552⟩, ⟨-516, 504⟩, ⟨0, 276⟩, 0, 0, 0, 0, 0, ⟨276, 0⟩, 0, 0],
  [⟨-552, 0⟩, ⟨2208, 276⟩, ⟨-1104, -1656⟩, ⟨-552, -276⟩, ⟨-552, 552⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-1104, -552⟩, ⟨840, -384⟩, ⟨460, 0⟩, ⟨-276, 0⟩, ⟨0, 276⟩, 0, ⟨0, 276⟩, 0, 0, ⟨276, 0⟩, 0],
  [⟨-552, 0⟩, ⟨2208, 276⟩, ⟨-1104, -1656⟩, ⟨-552, -276⟩, ⟨-552, 552⟩, ⟨276, 276⟩, 0, 0, 0, ⟨-1104, -552⟩, ⟨840, -384⟩, ⟨460, 0⟩, ⟨-276, 0⟩, ⟨0, 276⟩, 0, ⟨0, 276⟩, ⟨-276, 0⟩, 0, 0, ⟨276, 0⟩]
]
private def rows_U138 : List (List ZSqrt2) := [
  [⟨138, 0⟩, ⟨552, 0⟩, ⟨276, -276⟩, ⟨138, -276⟩, ⟨828, 0⟩, ⟨552, -276⟩, ⟨138, -552⟩, ⟨1104, 0⟩, ⟨1380, -276⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨-138, 0⟩, 0],
  [0, ⟨138, 0⟩, ⟨276, 0⟩, ⟨276, 0⟩, ⟨138, 276⟩, ⟨552, 552⟩, ⟨1104, 0⟩, ⟨1794, 552⟩, ⟨828, 1656⟩, ⟨-552, 0⟩, ⟨-828, 0⟩, ⟨0, -552⟩, ⟨0, -1104⟩, ⟨-138, 0⟩, 0, ⟨-138, 0⟩, 0, 0, 0, 0],
  [0, 0, ⟨0, 138⟩, ⟨0, 276⟩, ⟨0, 276⟩, ⟨552, 138⟩, ⟨1104, 552⟩, ⟨0, 1104⟩, ⟨1104, 1794⟩, ⟨-552, 0⟩, ⟨0, -552⟩, ⟨0, -828⟩, ⟨-1104, 0⟩, 0, ⟨0, -138⟩, 0, ⟨0, -138⟩, 0, 0, 0],
  [0, 0, 0, ⟨-552, 0⟩, ⟨-2208, 1104⟩, ⟨1104, 1104⟩, ⟨552, -4416⟩, ⟨1104, 2208⟩, ⟨-12144, 3312⟩, ⟨-2208, 2208⟩, ⟨-552, 1104⟩, ⟨6624, -1656⟩, ⟨2208, -2208⟩, ⟨-828, 0⟩, ⟨1104, 276⟩, ⟨-828, 0⟩, ⟨1104, 276⟩, 0, ⟨276, 0⟩, ⟨138, 0⟩],
  [0, 0, 0, 0, ⟨-552, 0⟩, ⟨3312, 2760⟩, ⟨-3312, -2208⟩, ⟨6072, 4416⟩, ⟨-2208, -1656⟩, ⟨552, 552⟩, ⟨1380, 0⟩, ⟨3864, 2208⟩, ⟨-2208, 0⟩, ⟨-690, -552⟩, ⟨1380, 828⟩, ⟨-690, -552⟩, ⟨1380, 828⟩, ⟨-138, 0⟩, ⟨276, 276⟩, ⟨138, 276⟩],
  [0, 0, 0, 0, 0, ⟨2208, -1104⟩, ⟨5520, -4416⟩, ⟨1104, 0⟩, ⟨-13248, 8832⟩, ⟨-2208, 2760⟩, ⟨-7728, 7176⟩, ⟨4968, -1104⟩, ⟨17664, -9936⟩, ⟨-1104, 828⟩, ⟨-276, 552⟩, ⟨-1104, 828⟩, ⟨-276, 552⟩, ⟨552, -552⟩, ⟨828, -552⟩, ⟨1380, -828⟩],
  [0, 0, 0, 0, 0, 0, ⟨552, -1380⟩, ⟨552, -1380⟩, ⟨-3864, 1104⟩, ⟨10764, 8004⟩, ⟨13524, 13248⟩, ⟨19044, 13662⟩, ⟨31464, 16008⟩, ⟨1242, 1242⟩, ⟨1518, 1449⟩, ⟨1242, 1242⟩, ⟨1518, 1449⟩, ⟨-1242, -1242⟩, ⟨138, -207⟩, ⟨1518, 621⟩],
  [0, 0, 0, 0, 0, 0, 0, ⟨-1104, -1104⟩, ⟨1056, 432⟩, ⟨22632, 15456⟩, ⟨32556, 23016⟩, ⟨37488, 27480⟩, ⟨54912, 39024⟩, ⟨3234, 2220⟩, ⟨3288, 2424⟩, ⟨3234, 2220⟩, ⟨3288, 2424⟩, ⟨-2958, -2082⟩, ⟨-66, -96⟩, ⟨2442, 1758⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, ⟨-384, 144⟩, ⟨10764, 7728⟩, ⟨15222, 11628⟩, ⟨18936, 13392⟩, ⟨27504, 17976⟩, ⟨1377, 1062⟩, ⟨1740, 1314⟩, ⟨1377, 1062⟩, ⟨1740, 1314⟩, ⟨-1377, -993⟩, ⟨93, 60⟩, ⟨1113, 747⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨552, 0⟩, ⟨1656, 0⟩, ⟨0, 552⟩, ⟨0, 2208⟩, ⟨138, 0⟩, 0, ⟨138, 0⟩, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨3036, 1932⟩, ⟨-552, -276⟩, ⟨5520, 4416⟩, ⟨207, 138⟩, ⟨-276, -138⟩, ⟨207, 138⟩, ⟨-276, -138⟩, ⟨276, 138⟩, ⟨138, 0⟩, ⟨-138, -138⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨216, -288⟩, ⟨384, -144⟩, ⟨18, -24⟩, ⟨108, -144⟩, ⟨18, -24⟩, ⟨108, -144⟩, ⟨168, 144⟩, ⟨-252, 60⟩, ⟨-144, -84⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨184, 0⟩, ⟨0, 92⟩, 0, ⟨0, 92⟩, 0, ⟨-644, 0⟩, ⟨0, 184⟩, ⟨138, 322⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨138, 0⟩, 0, 0, 0, ⟨0, -276⟩, ⟨276, 0⟩, ⟨276, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -138⟩, ⟨0, -276⟩, ⟨0, -138⟩, ⟨1104, 0⟩, 0, ⟨-276, -552⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨138, 0⟩, 0, ⟨0, -276⟩, ⟨276, 0⟩, ⟨276, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -138⟩, 0, ⟨0, 276⟩, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -276⟩, ⟨276, 0⟩, ⟨276, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -276⟩, ⟨276, 0⟩],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨276, 0⟩]
]
-- perm = [7, 8, 9, 3, 6, 4, 1, 2, 0, 12, 10, 5, 11, 16, 13, 18, 17, 14, 15, 19]
-- transps = [(0, 7), (1, 8), (2, 9), (4, 6), (5, 6), (6, 8), (7, 9), (8, 9), (9, 12), (11, 12), (13, 16), (14, 16), (15, 18), (16, 17)]

private def L276z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_L276
private def U138z : Matrix (Fin 20) (Fin 20) ZSqrt2 := matOfZ rows_U138

private def permNonfield : Equiv.Perm (Fin 20) :=
  Equiv.swap (0 : Fin 20) 7 * Equiv.swap 1 8 * Equiv.swap 2 9 *
  Equiv.swap 4 6 * Equiv.swap 5 6 * Equiv.swap 6 8 * Equiv.swap 7 9 *
  Equiv.swap 8 9 * Equiv.swap 9 12 * Equiv.swap 11 12 * Equiv.swap 13 16 *
  Equiv.swap 14 16 * Equiv.swap 15 18 * Equiv.swap 16 17

private lemma permNonfield_sign : Equiv.Perm.sign permNonfield = 1 := by
  dsimp [permNonfield]
  simp only [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 20) ≠ 7),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 20) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 20) ≠ 9),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 20) ≠ 6),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 20) ≠ 6),
    Equiv.Perm.sign_swap (by decide : (6 : Fin 20) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (7 : Fin 20) ≠ 9),
    Equiv.Perm.sign_swap (by decide : (8 : Fin 20) ≠ 9),
    Equiv.Perm.sign_swap (by decide : (9 : Fin 20) ≠ 12),
    Equiv.Perm.sign_swap (by decide : (11 : Fin 20) ≠ 12),
    Equiv.Perm.sign_swap (by decide : (13 : Fin 20) ≠ 16),
    Equiv.Perm.sign_swap (by decide : (14 : Fin 20) ≠ 16),
    Equiv.Perm.sign_swap (by decide : (15 : Fin 20) ≠ 18),
    Equiv.Perm.sign_swap (by decide : (16 : Fin 20) ≠ 17)]
  decide

private def PzPerm : Matrix (Fin 20) (Fin 20) ZSqrt2 :=
  fun i j => Pz (permNonfield i) j

private lemma hPLU_eq : L276z * U138z = matScaleZ ⟨38088, 0⟩ PzPerm := by
  rw [← matMulZ_eq]; exact matEqZ_true (by decide)

private lemma hL276_lower : L276z.IsLowerTriangular := by
  intro i j hij
  have hlt : i.val < j.val := hij
  have hbool : ((List.finRange 20).all fun a => (List.finRange 20).all fun b =>
      if a.val < b.val then decide (L276z a b = 0) else true) = true := by decide
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  have hb := ha j (List.mem_finRange j)
  rw [if_pos hlt] at hb
  exact of_decide_eq_true hb

private lemma hU138_upper : U138z.IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := hij
  have hbool : ((List.finRange 20).all fun a => (List.finRange 20).all fun b =>
      if b.val < a.val then decide (U138z a b = 0) else true) = true := by decide
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  have hb := ha j (List.mem_finRange j)
  rw [if_pos hlt] at hb
  exact of_decide_eq_true hb

private lemma hL276_diag : ∀ i : Fin 20, L276z i i = ⟨276, 0⟩ := fun i => by
  have hbool : ((List.finRange 20).all fun a => decide (L276z a a = ⟨276, 0⟩)) = true := by decide
  rw [List.all_eq_true] at hbool
  exact of_decide_eq_true (hbool i (List.mem_finRange i))

private lemma hU138_diag_prod : (∏ i : Fin 20, U138z i i) = ⟨(138 : ℤ) ^ 20 * (2 : ℤ) ^ 28, 0⟩ := by
  decide

/-- The dense real subring `ℤ[√2, 1/2]` is NOT a field (`3` has no inverse in `ℤ[√2, 1/2]`). -/
theorem subringZSqrt2Half_not_isField : ¬ IsField subringZSqrt2Half := by
  -- Every element of `ℤ[√2, 1/2]` has the dyadic form `(a + b √2) / 2^k`.
  let S₀ : Subring ℝ :=
    { carrier := {x : ℝ | ∃ (a b : ℤ) (k : ℕ), x = ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (2 : ℝ) ^ k}
      mul_mem' := by
        rintro x y ⟨a1, b1, k1, rfl⟩ ⟨a2, b2, k2, rfl⟩
        refine ⟨a1 * a2 + 2 * b1 * b2, a1 * b2 + b1 * a2, k1 + k2, ?_⟩
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        push_cast
        rw [div_mul_div_comm, ← pow_add]
        congr 1
        linear_combination (b1 : ℝ) * (b2 : ℝ) * hsq
      one_mem' := ⟨1, 0, 0, by norm_num⟩
      add_mem' := by
        rintro x y ⟨a1, b1, k1, rfl⟩ ⟨a2, b2, k2, rfl⟩
        refine ⟨a1 * 2 ^ k2 + a2 * 2 ^ k1, b1 * 2 ^ k2 + b2 * 2 ^ k1, k1 + k2, ?_⟩
        push_cast
        have h1 : (2 : ℝ) ^ k1 ≠ 0 := pow_ne_zero k1 (by norm_num)
        have h2 : (2 : ℝ) ^ k2 ≠ 0 := pow_ne_zero k2 (by norm_num)
        rw [pow_add]
        field_simp [h1, h2]
        ring
      zero_mem' := ⟨0, 0, 0, by norm_num⟩
      neg_mem' := by
        rintro x ⟨a, b, k, rfl⟩
        refine ⟨-a, -b, k, ?_⟩
        push_cast; ring }
  have hle : subringZSqrt2Half ≤ S₀ := by
    rw [subringZSqrt2Half, Subring.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, 1, 0, by norm_num⟩
    · exact ⟨1, 0, 1, by norm_num⟩
  intro hf
  have h3_ne : (3 : subringZSqrt2Half) ≠ 0 := by
    intro h
    have hval := congrArg (fun x : subringZSqrt2Half => (x : ℝ)) h
    norm_num at hval
  rcases hf.mul_inv_cancel h3_ne with ⟨y, hy⟩
  rcases hle y.2 with ⟨a, b, k, hy_eq⟩
  have hval : (3 : ℝ) * (y : ℝ) = 1 := by
    have := congrArg (fun x : subringZSqrt2Half => (x : ℝ)) hy
    have h3R : ((3 : subringZSqrt2Half) : ℝ) = 3 := rfl
    simp only [Subring.coe_mul, Subring.coe_one, h3R] at this
    exact this
  rw [hy_eq] at hval
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hlin : (3 * a : ℝ) + (3 * b : ℝ) * Real.sqrt 2 = (2 : ℝ) ^ k := by
    have h1 : (3 : ℝ) * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) = (2 : ℝ) ^ k := by
      field_simp [h2k] at hval; linarith
    linarith
  have hb0 : b = 0 := by
    by_contra hbne
    have h3bne : (3 * (b : ℝ)) ≠ 0 := by
      have : (3 * b : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hrat : Real.sqrt 2 = ((((2 : ℤ) ^ k - 3 * a : ℤ) : ℚ) / ((3 * b : ℤ) : ℚ) : ℚ) := by
      push_cast
      field_simp [h3bne]
      linarith
    exact irrational_sqrt_two ⟨(((2 : ℤ) ^ k - 3 * a : ℤ) : ℚ) / ((3 * b : ℤ) : ℚ), hrat.symm⟩
  subst hb0
  have ha_eq : (3 * a : ℤ) = (2 : ℤ) ^ k := by
    have h1 : ((3 * a : ℤ) : ℝ) = (((2 : ℤ) ^ k : ℤ) : ℝ) := by
      push_cast
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hlin
      exact hlin
    exact_mod_cast h1
  have h3_dvd : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨a, ha_eq.symm⟩
  have h3_dvd_nat : (3 : ℕ) ∣ 2 ^ k := by
    have : ((3 : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := by simpa using h3_dvd
    exact Int.ofNat_dvd.mp this
  have h3_dvd_2 : (3 : ℕ) ∣ 2 := (Nat.prime_three).dvd_of_dvd_pow h3_dvd_nat
  omega

/-- Companion matrix of a monic degree-`n` polynomial `p` over a commutative ring `R`:
subdiagonal ones and last column `-(p.coeff i)`. -/
def nonfieldComp {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if j.val + 1 = n then -(p.coeff i.val)
    else if i.val = j.val + 1 then 1
    else 0

/-- The element `u = √2 ∈ ℤ[√2, 1/2]`. -/
noncomputable def nonfield_u : subringZSqrt2Half :=
  ⟨Real.sqrt 2, Subring.subset_closure (by simp)⟩

/-- `f(z) = z^2 - √2 ∈ ℤ[√2, 1/2][z]`. -/
noncomputable def nonfield_f : Polynomial subringZSqrt2Half :=
  Polynomial.X ^ 2 - Polynomial.C nonfield_u

/-- `Q(z) = z^2 f(z)^2 (z^3 - 1) - 2 f(z) - 2 z ∈ ℤ[√2, 1/2][z]`. -/
noncomputable def nonfield_Q : Polynomial subringZSqrt2Half :=
  Polynomial.X ^ 2 * nonfield_f ^ 2 * (Polynomial.X ^ 3 - 1) - 2 * nonfield_f - 2 * Polynomial.X

/-- The explicit `17 × 17` block companion matrix
`B = Comp(Q) ⊕ Comp(f^2) ⊕ Comp(f) ⊕ Comp(f)` over `ℤ[√2, 1/2]` from Section 8 of the paper. -/
noncomputable def nonfield_B : Matrix (Fin 17) (Fin 17) subringZSqrt2Half :=
  let B94 : Matrix (Fin 13) (Fin 13) subringZSqrt2Half :=
    (Matrix.fromBlocks (nonfieldComp 9 nonfield_Q) 0 0 (nonfieldComp 4 (nonfield_f ^ 2))).reindex
      finSumFinEquiv finSumFinEquiv
  let B22 : Matrix (Fin 4) (Fin 4) subringZSqrt2Half :=
    (Matrix.fromBlocks (nonfieldComp 2 nonfield_f) 0 0 (nonfieldComp 2 nonfield_f)).reindex
      finSumFinEquiv finSumFinEquiv
  (Matrix.fromBlocks B94 0 0 B22).reindex finSumFinEquiv finSumFinEquiv

private lemma nonfield_u_sq : nonfield_u * nonfield_u = 2 := Subtype.ext (by
  change Real.sqrt 2 * Real.sqrt 2 = 2; exact Real.mul_self_sqrt (by norm_num))

private lemma nonfield_f2_eq :
    nonfield_f ^ 2 = Polynomial.X ^ 4 - Polynomial.C (2 * nonfield_u) * Polynomial.X ^ 2 + Polynomial.C 2 := by
  have h1 : nonfield_f ^ 2 =
      Polynomial.X ^ 4 - 2 * Polynomial.C nonfield_u * Polynomial.X ^ 2 +
        Polynomial.C (nonfield_u * nonfield_u) := by
    dsimp [nonfield_f]; rw [map_mul]; ring
  rw [h1, nonfield_u_sq, map_mul, map_ofNat]

private lemma nonfield_Q_eq :
    nonfield_Q = Polynomial.X ^ 9 - Polynomial.C (2 * nonfield_u) * Polynomial.X ^ 7 -
      Polynomial.X ^ 6 + Polynomial.C 2 * Polynomial.X ^ 5 +
      Polynomial.C (2 * nonfield_u) * Polynomial.X ^ 4 -
      Polynomial.C 4 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
      Polynomial.C (2 * nonfield_u) := by
  dsimp [nonfield_Q]
  rw [nonfield_f2_eq]
  dsimp [nonfield_f]
  simp only [map_mul, map_ofNat]
  ring

private lemma nonfield_B_eq_Bz : nonfield_B = Bz.map zSqrt2ToSubring := by
  have hCX : ∀ (c : subringZSqrt2Half) (k n : ℕ),
      (Polynomial.C c * Polynomial.X ^ k).coeff n = if n = k then c else 0 := fun c k n => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hCX1 : ∀ (c : subringZSqrt2Half) (n : ℕ),
      (Polynomial.C c * Polynomial.X).coeff n = if n = 1 then c else 0 := fun c n => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  have h2R : ((2 : subringZSqrt2Half) : ℝ) = 2 := rfl
  have h4R : ((4 : subringZSqrt2Half) : ℝ) = 4 := rfl
  have hQ_coeff : ∀ i : Fin 9, -(nonfield_Q.coeff i.val) = zSqrt2ToSubring (Bz ⟨i.val, by omega⟩ ⟨8, by omega⟩) := by
    intro i
    rw [nonfield_Q_eq]
    fin_cases i <;>
      (simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          hCX, hCX1]
       apply Subtype.ext
       simp [nonfield_u, Bz, matOfZ, rows_B, zSqrt2ToSubring, h2R, h4R]
       try ring)
  have hf2_coeff : ∀ i : Fin 4, -((nonfield_f ^ 2).coeff i.val) =
      zSqrt2ToSubring (Bz ⟨9 + i.val, by omega⟩ ⟨12, by omega⟩) := by
    intro i
    rw [nonfield_f2_eq]
    fin_cases i <;>
      (simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
          hCX]
       apply Subtype.ext
       simp [nonfield_u, Bz, matOfZ, rows_B, zSqrt2ToSubring, h2R]
       try ring)
  have hf_coeff : ∀ i : Fin 2, -(nonfield_f.coeff i.val) =
      zSqrt2ToSubring (Bz ⟨13 + i.val, by omega⟩ ⟨14, by omega⟩) := by
    intro i
    fin_cases i <;>
      (apply Subtype.ext
       simp [nonfield_f, nonfield_u, Bz, matOfZ, rows_B, zSqrt2ToSubring,
         Polynomial.coeff_X_pow, Polynomial.coeff_C])
  have hf_coeff2 : ∀ i : Fin 2, -(nonfield_f.coeff i.val) =
      zSqrt2ToSubring (Bz ⟨15 + i.val, by omega⟩ ⟨16, by omega⟩) := by
    intro i
    fin_cases i <;>
      (apply Subtype.ext
       simp [nonfield_f, nonfield_u, Bz, matOfZ, rows_B, zSqrt2ToSubring,
         Polynomial.coeff_X_pow, Polynomial.coeff_C])
  have hBz_entry : ∀ i j : Fin 17,
      nonfield_B i j =
        if hi : i.val < 9 then
          if hj : j.val < 9 then nonfieldComp 9 nonfield_Q ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hi2 : i.val < 13 then
          if hj2 : 9 ≤ j.val ∧ j.val < 13 then
            nonfieldComp 4 (nonfield_f ^ 2) ⟨i.val - 9, by omega⟩ ⟨j.val - 9, by omega⟩
          else 0
        else if hi3 : i.val < 15 then
          if hj3 : 13 ≤ j.val ∧ j.val < 15 then
            nonfieldComp 2 nonfield_f ⟨i.val - 13, by omega⟩ ⟨j.val - 13, by omega⟩
          else 0
        else
          if hj4 : 15 ≤ j.val then
            nonfieldComp 2 nonfield_f ⟨i.val - 15, by omega⟩ ⟨j.val - 15, by omega⟩
          else 0 := by
    intro i j
    dsimp only [nonfield_B, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hL : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : x.val < a),
        (finSumFinEquiv (m := a) (n := b)).symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx => by
      apply finSumFinEquiv.injective; simp
    have hR : ∀ {a b : ℕ} (x : Fin (a + b)) (hx : ¬ x.val < a),
        (finSumFinEquiv (m := a) (n := b)).symm x = Sum.inr ⟨x.val - a, by omega⟩ := fun x hx => by
      apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
    by_cases hi13 : i.val < 13
    · rw [hL (a := 13) (b := 4) i hi13]
      by_cases hj13 : j.val < 13
      · rw [hL (a := 13) (b := 4) j hj13, Matrix.fromBlocks_apply₁₁]
        simp only [Matrix.submatrix_apply]
        by_cases hi9 : i.val < 9
        · rw [dif_pos hi9, hL (a := 9) (b := 4) ⟨i.val, hi13⟩ hi9]
          by_cases hj9 : j.val < 9
          · rw [dif_pos hj9, hL (a := 9) (b := 4) ⟨j.val, hj13⟩ hj9, Matrix.fromBlocks_apply₁₁]
          · rw [dif_neg hj9, hR (a := 9) (b := 4) ⟨j.val, hj13⟩ hj9, Matrix.fromBlocks_apply₁₂]; rfl
        · rw [dif_neg hi9, dif_pos hi13, hR (a := 9) (b := 4) ⟨i.val, hi13⟩ hi9]
          by_cases hj9 : j.val < 9
          · rw [dif_neg (by omega), hL (a := 9) (b := 4) ⟨j.val, hj13⟩ hj9, Matrix.fromBlocks_apply₂₁]; rfl
          · rw [dif_pos ⟨by omega, hj13⟩, hR (a := 9) (b := 4) ⟨j.val, hj13⟩ hj9, Matrix.fromBlocks_apply₂₂]
      · rw [hR (a := 13) (b := 4) j hj13, Matrix.fromBlocks_apply₁₂]
        by_cases hi9 : i.val < 9
        · rw [dif_pos hi9, dif_neg (by omega)]; rfl
        · rw [dif_neg hi9, dif_pos hi13, dif_neg (by omega)]; rfl
    · rw [hR (a := 13) (b := 4) i hi13, dif_neg (by omega), dif_neg hi13]
      by_cases hj13 : j.val < 13
      · rw [hL (a := 13) (b := 4) j hj13, Matrix.fromBlocks_apply₂₁]
        by_cases hi15 : i.val < 15
        · rw [dif_pos hi15, dif_neg (by omega)]; rfl
        · rw [dif_neg hi15, dif_neg (by omega)]; rfl
      · rw [hR (a := 13) (b := 4) j hj13, Matrix.fromBlocks_apply₂₂]
        simp only [Matrix.submatrix_apply]
        by_cases hi15 : i.val < 15
        · rw [dif_pos hi15, hL (a := 2) (b := 2) ⟨i.val - 13, by omega⟩ (by show i.val - 13 < 2; omega)]
          by_cases hj15 : j.val < 15
          · rw [dif_pos ⟨by omega, hj15⟩, hL (a := 2) (b := 2) ⟨j.val - 13, by omega⟩ (by show j.val - 13 < 2; omega),
              Matrix.fromBlocks_apply₁₁]
          · rw [dif_neg (by omega), hR (a := 2) (b := 2) ⟨j.val - 13, by omega⟩ (by show ¬ j.val - 13 < 2; omega),
              Matrix.fromBlocks_apply₁₂]; rfl
        · rw [dif_neg hi15, hR (a := 2) (b := 2) ⟨i.val - 13, by omega⟩ (by show ¬ i.val - 13 < 2; omega)]
          by_cases hj15 : j.val < 15
          · rw [dif_neg (by omega), hL (a := 2) (b := 2) ⟨j.val - 13, by omega⟩ (by show j.val - 13 < 2; omega),
              Matrix.fromBlocks_apply₂₁]; rfl
          · rw [dif_pos (by omega), hR (a := 2) (b := 2) ⟨j.val - 13, by omega⟩ (by show ¬ j.val - 13 < 2; omega),
              Matrix.fromBlocks_apply₂₂]
            congr 2
  have hBz_std : ∀ i j : Fin 17,
      j.val ≠ 8 → j.val ≠ 12 → j.val ≠ 14 → j.val ≠ 16 →
      Bz i j =
        if (i.val < 9 ∧ j.val < 9 ∧ i.val = j.val + 1) ∨
           (9 ≤ i.val ∧ i.val < 13 ∧ 9 ≤ j.val ∧ j.val < 13 ∧ i.val = j.val + 1) ∨
           (13 ≤ i.val ∧ i.val < 15 ∧ 13 ≤ j.val ∧ j.val < 15 ∧ i.val = j.val + 1) ∨
           (15 ≤ i.val ∧ 15 ≤ j.val ∧ i.val = j.val + 1)
        then 1 else 0 := by
    intro i j h8 h12 h14 h16
    have hbool : ((List.finRange 17).all fun a => (List.finRange 17).all fun b =>
      if b.val = 8 || b.val = 12 || b.val = 14 || b.val = 16 then true
      else decide (Bz a b =
        if (a.val < 9 ∧ b.val < 9 ∧ a.val = b.val + 1) ∨
           (9 ≤ a.val ∧ a.val < 13 ∧ 9 ≤ b.val ∧ b.val < 13 ∧ a.val = b.val + 1) ∨
           (13 ≤ a.val ∧ a.val < 15 ∧ 13 ≤ b.val ∧ b.val < 15 ∧ a.val = b.val + 1) ∨
           (15 ≤ a.val ∧ 15 ≤ b.val ∧ a.val = b.val + 1)
        then 1 else 0)) = true := by decide
    rw [List.all_eq_true] at hbool
    have ha := hbool i (List.mem_finRange i)
    rw [List.all_eq_true] at ha
    have hb := ha j (List.mem_finRange j)
    have hcond : (j.val = 8 || j.val = 12 || j.val = 14 || j.val = 16) = false := by
      simp [h8, h12, h14, h16]
    rw [hcond] at hb
    exact of_decide_eq_true hb
  have hBz_col0 : ∀ i j : Fin 17,
      ((j.val = 8 ∧ ¬ i.val < 9) ∨ (j.val = 12 ∧ ¬ (9 ≤ i.val ∧ i.val < 13)) ∨
       (j.val = 14 ∧ ¬ (13 ≤ i.val ∧ i.val < 15)) ∨ (j.val = 16 ∧ ¬ 15 ≤ i.val)) →
      Bz i j = 0 := by
    intro i j hcond
    have hbool : ((List.finRange 17).all fun a => (List.finRange 17).all fun b =>
      if (b.val = 8 ∧ ¬ a.val < 9) ∨ (b.val = 12 ∧ ¬ (9 ≤ a.val ∧ a.val < 13)) ∨
         (b.val = 14 ∧ ¬ (13 ≤ a.val ∧ a.val < 15)) ∨ (b.val = 16 ∧ ¬ 15 ≤ a.val)
      then decide (Bz a b = 0) else true) = true := by decide
    rw [List.all_eq_true] at hbool
    have ha := hbool i (List.mem_finRange i)
    rw [List.all_eq_true] at ha
    have hb := ha j (List.mem_finRange j)
    rw [if_pos hcond] at hb
    exact of_decide_eq_true hb
  funext i j
  rw [hBz_entry i j, Matrix.map_apply]
  by_cases hj8 : j.val = 8
  · by_cases hi9 : i.val < 9
    · rw [dif_pos hi9, dif_pos (by omega)]
      simp only [nonfieldComp, Matrix.of_apply, show j.val + 1 = 9 by omega, ↓reduceIte]
      have hres := hQ_coeff ⟨i.val, hi9⟩
      have hi_eq : (⟨i.val, by omega⟩ : Fin 17) = i := Fin.ext rfl
      have hj_eq : (⟨8, by omega⟩ : Fin 17) = j := Fin.ext hj8.symm
      rw [hi_eq, hj_eq] at hres
      exact hres
    · rw [dif_neg hi9]
      have h0 : Bz i j = 0 := hBz_col0 i j (Or.inl ⟨hj8, hi9⟩)
      rw [h0, map_zero]
      by_cases hi13 : i.val < 13
      · rw [dif_pos hi13, dif_neg (by omega)]
      · rw [dif_neg hi13]
        by_cases hi15 : i.val < 15
        · rw [dif_pos hi15, dif_neg (by omega)]
        · rw [dif_neg hi15, dif_neg (by omega)]
  · by_cases hj12 : j.val = 12
    · by_cases hi : 9 ≤ i.val ∧ i.val < 13
      · rw [dif_neg (by omega), dif_pos hi.2, dif_pos ⟨by omega, by omega⟩]
        simp only [nonfieldComp, Matrix.of_apply, show j.val - 9 + 1 = 4 by omega, ↓reduceIte]
        have hres := hf2_coeff ⟨i.val - 9, by omega⟩
        have hi_eq : (⟨9 + (i.val - 9), by omega⟩ : Fin 17) = i := Fin.ext (by dsimp; omega)
        have hj_eq : (⟨12, by omega⟩ : Fin 17) = j := Fin.ext hj12.symm
        rw [hi_eq, hj_eq] at hres
        exact hres
      · have h0 : Bz i j = 0 := hBz_col0 i j (Or.inr (Or.inl ⟨hj12, hi⟩))
        rw [h0, map_zero]
        by_cases hi9 : i.val < 9
        · rw [dif_pos hi9, dif_neg (by omega)]
        · rw [dif_neg hi9, dif_neg (by omega)]
          by_cases hi15 : i.val < 15
          · rw [dif_pos hi15, dif_neg (by omega)]
          · rw [dif_neg hi15, dif_neg (by omega)]
    · by_cases hj14 : j.val = 14
      · by_cases hi : 13 ≤ i.val ∧ i.val < 15
        · rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi.2, dif_pos ⟨by omega, by omega⟩]
          simp only [nonfieldComp, Matrix.of_apply, show j.val - 13 + 1 = 2 by omega, ↓reduceIte]
          have hres := hf_coeff ⟨i.val - 13, by omega⟩
          have hi_eq : (⟨13 + (i.val - 13), by omega⟩ : Fin 17) = i := Fin.ext (by dsimp; omega)
          have hj_eq : (⟨14, by omega⟩ : Fin 17) = j := Fin.ext hj14.symm
          rw [hi_eq, hj_eq] at hres
          exact hres
        · have h0 : Bz i j = 0 := hBz_col0 i j (Or.inr (Or.inr (Or.inl ⟨hj14, hi⟩)))
          rw [h0, map_zero]
          by_cases hi9 : i.val < 9
          · rw [dif_pos hi9, dif_neg (by omega)]
          · rw [dif_neg hi9]
            by_cases hi13 : i.val < 13
            · rw [dif_pos hi13, dif_neg (by omega)]
            · rw [dif_neg hi13, dif_neg (by omega), dif_neg (by omega)]
      · by_cases hj16 : j.val = 16
        · by_cases hi : 15 ≤ i.val
          · rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            simp only [nonfieldComp, Matrix.of_apply, show j.val - 15 + 1 = 2 by omega, ↓reduceIte]
            have hres := hf_coeff2 ⟨i.val - 15, by omega⟩
            have hi_eq : (⟨15 + (i.val - 15), by omega⟩ : Fin 17) = i := Fin.ext (by dsimp; omega)
            have hj_eq : (⟨16, by omega⟩ : Fin 17) = j := Fin.ext hj16.symm
            rw [hi_eq, hj_eq] at hres
            exact hres
          · have h0 : Bz i j = 0 := hBz_col0 i j (Or.inr (Or.inr (Or.inr ⟨hj16, hi⟩)))
            rw [h0, map_zero]
            by_cases hi9 : i.val < 9
            · rw [dif_pos hi9, dif_neg (by omega)]
            · rw [dif_neg hi9]
              by_cases hi13 : i.val < 13
              · rw [dif_pos hi13, dif_neg (by omega)]
              · rw [dif_neg hi13, dif_pos (by omega), dif_neg (by omega)]
        · rw [hBz_std i j hj8 hj12 hj14 hj16]
          by_cases hi9 : i.val < 9
          · rw [dif_pos hi9]
            by_cases hj9 : j.val < 9
            · rw [dif_pos hj9]
              simp only [nonfieldComp, Matrix.of_apply, show j.val + 1 ≠ 9 by omega, ↓reduceIte]
              by_cases heq : i.val = j.val + 1
              · rw [if_pos heq, if_pos (Or.inl ⟨hi9, hj9, heq⟩), map_one]
              · rw [if_neg heq, if_neg (by omega), map_zero]
            · rw [dif_neg hj9, if_neg (by omega), map_zero]
          · rw [dif_neg hi9]
            by_cases hi13 : i.val < 13
            · rw [dif_pos hi13]
              by_cases hj13 : 9 ≤ j.val ∧ j.val < 13
              · rw [dif_pos hj13]
                simp only [nonfieldComp, Matrix.of_apply, show j.val - 9 + 1 ≠ 4 by omega, ↓reduceIte]
                by_cases heq : i.val - 9 = j.val - 9 + 1
                · rw [if_pos heq, if_pos (Or.inr (Or.inl ⟨by omega, hi13, hj13.1, hj13.2, by omega⟩)), map_one]
                · rw [if_neg heq, if_neg (by omega), map_zero]
              · rw [dif_neg hj13, if_neg (by omega), map_zero]
            · rw [dif_neg hi13]
              by_cases hi15 : i.val < 15
              · rw [dif_pos hi15]
                by_cases hj15 : 13 ≤ j.val ∧ j.val < 15
                · rw [dif_pos hj15]
                  simp only [nonfieldComp, Matrix.of_apply, show j.val - 13 + 1 ≠ 2 by omega, ↓reduceIte]
                  by_cases heq : i.val - 13 = j.val - 13 + 1
                  · rw [if_pos heq, if_pos (Or.inr (Or.inr (Or.inl ⟨by omega, hi15, hj15.1, hj15.2, by omega⟩))), map_one]
                  · rw [if_neg heq, if_neg (by omega), map_zero]
                · rw [dif_neg hj15, if_neg (by omega), map_zero]
              · rw [dif_neg hi15]
                by_cases hj16' : 15 ≤ j.val
                · rw [dif_pos hj16']
                  simp only [nonfieldComp, Matrix.of_apply, show j.val - 15 + 1 ≠ 2 by omega, ↓reduceIte]
                  by_cases heq : i.val - 15 = j.val - 15 + 1
                  · rw [if_pos heq, if_pos (Or.inr (Or.inr (Or.inr ⟨by omega, hj16', by omega⟩))), map_one]
                  · rw [if_neg heq, if_neg (by omega), map_zero]
                · rw [dif_neg hj16', if_neg (by omega), map_zero]

private lemma strongShiftEquivalent_block_J3 {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) :
    StrongShiftEquivalent
      ((Matrix.fromBlocks B 0 0 !![(0 : R), 1, 0; 0, 0, 1; 0, 0, 0]).reindex
        finSumFinEquiv finSumFinEquiv) B := by
  -- Step 1: `B ⊕ J_3(0) ~_ESSE B ⊕ J_2(0)` via `M₁ = I_m ⊕ [[1,0],[0,1],[0,0]]`, `N₁ = B ⊕ [[0,1,0],[0,0,1]]`
  let B3 := (Matrix.fromBlocks B 0 0 !![(0 : R), 1, 0; 0, 0, 1; 0, 0, 0]).reindex finSumFinEquiv finSumFinEquiv
  let B2 := (Matrix.fromBlocks B 0 0 !![(0 : R), 1; 0, 0]).reindex finSumFinEquiv finSumFinEquiv
  let B1 := (Matrix.fromBlocks B 0 0 (0 : Matrix (Fin 1) (Fin 1) R)).reindex finSumFinEquiv finSumFinEquiv
  have h32 : ElemStrongShiftEquivalent B3 B2 := by
    let R3 : Matrix (Fin 3) (Fin 2) R := !![1, 0; 0, 1; 0, 0]
    let S3 : Matrix (Fin 2) (Fin 3) R := !![0, 1, 0; 0, 0, 1]
    let M1 : Matrix (Fin (m + 3)) (Fin (m + 2)) R :=
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R3).reindex finSumFinEquiv finSumFinEquiv
    let N1 : Matrix (Fin (m + 2)) (Fin (m + 3)) R :=
      (Matrix.fromBlocks B 0 0 S3).reindex finSumFinEquiv finSumFinEquiv
    refine ⟨M1, N1, ?_, ?_⟩
    · have hmul : M1 * N1 =
          ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R3) *
            (Matrix.fromBlocks B 0 0 S3)).reindex finSumFinEquiv finSumFinEquiv := by
        dsimp [M1, N1, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
      rw [hmul, Matrix.fromBlocks_multiply]
      dsimp [B3]; congr 1
      have hRS : R3 * S3 = !![(0 : R), 1, 0; 0, 0, 1; 0, 0, 0] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [R3, S3, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hRS]
    · have hmul : N1 * M1 =
          ((Matrix.fromBlocks B 0 0 S3) *
            (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R3)).reindex finSumFinEquiv finSumFinEquiv := by
        dsimp [M1, N1, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
      rw [hmul, Matrix.fromBlocks_multiply]
      dsimp [B2]; congr 1
      have hSR : S3 * R3 = !![(0 : R), 1; 0, 0] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [R3, S3, Matrix.mul_apply, Fin.sum_univ_three]
      simp [hSR]
  have h21 : ElemStrongShiftEquivalent B2 B1 := by
    let R2 : Matrix (Fin 2) (Fin 1) R := !![1; 0]
    let S2 : Matrix (Fin 1) (Fin 2) R := !![0, 1]
    let M2 : Matrix (Fin (m + 2)) (Fin (m + 1)) R :=
      (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R2).reindex finSumFinEquiv finSumFinEquiv
    let N2 : Matrix (Fin (m + 1)) (Fin (m + 2)) R :=
      (Matrix.fromBlocks B 0 0 S2).reindex finSumFinEquiv finSumFinEquiv
    refine ⟨M2, N2, ?_, ?_⟩
    · have hmul : M2 * N2 =
          ((Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R2) *
            (Matrix.fromBlocks B 0 0 S2)).reindex finSumFinEquiv finSumFinEquiv := by
        dsimp [M2, N2, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
      rw [hmul, Matrix.fromBlocks_multiply]
      dsimp [B2]; congr 1
      have hRS : R2 * S2 = !![(0 : R), 1; 0, 0] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [R2, S2, Matrix.mul_apply]
      simp [hRS]
    · have hmul : N2 * M2 =
          ((Matrix.fromBlocks B 0 0 S2) *
            (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 R2)).reindex finSumFinEquiv finSumFinEquiv := by
        dsimp [M2, N2, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
      rw [hmul, Matrix.fromBlocks_multiply]
      dsimp [B1]; congr 1
      have hSR : S2 * R2 = (0 : Matrix (Fin 1) (Fin 1) R) := by
        funext i j; fin_cases i; fin_cases j; simp [R2, S2, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hSR]
  exact (StrongShiftEquivalent.single h32).trans
    ((StrongShiftEquivalent.single h21).trans
      (StrongShiftEquivalent.single (ElemStrongShiftEquivalent.zeroPad (k := 1) B).symm))

section NonfieldJordanNullities
open scoped Matrix

private lemma ker_finrank_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A = B) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℂ (LinearMap.ker B.mulVecLin) := by
  subst h; rfl

private lemma ker_finrank_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A = B) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (A ^ k).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (B ^ k).mulVecLin) := by
  subst h; rfl

private lemma ker_finrank_pow_of_similar {n : ℕ} (M₁ M₂ U U_inv : Matrix (Fin n) (Fin n) ℂ)
    (h1 : U * U_inv = 1) (h2 : U_inv * U = 1) (hsim : M₁ * U = U * M₂) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (M₁ ^ k).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (M₂ ^ k).mulVecLin) := by
  have hpow : M₁ ^ k * U = U * M₂ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc M₁ ^ (k + 1) * U = M₁ * (M₁ ^ k * U) := by rw [pow_succ', Matrix.mul_assoc]
        _ = M₁ * (U * M₂ ^ k) := by rw [ih]
        _ = (M₁ * U) * M₂ ^ k := by rw [Matrix.mul_assoc]
        _ = (U * M₂) * M₂ ^ k := by rw [hsim]
        _ = U * M₂ ^ (k + 1) := by rw [pow_succ', Matrix.mul_assoc]
  have hpow_inv : M₂ ^ k * U_inv = U_inv * M₁ ^ k := by
    calc M₂ ^ k * U_inv = (U_inv * U) * (M₂ ^ k * U_inv) := by rw [h2, Matrix.one_mul]
      _ = U_inv * ((U * M₂ ^ k) * U_inv) := by simp only [Matrix.mul_assoc]
      _ = U_inv * ((M₁ ^ k * U) * U_inv) := by rw [← hpow]
      _ = U_inv * (M₁ ^ k * (U * U_inv)) := by simp only [Matrix.mul_assoc]
      _ = U_inv * M₁ ^ k := by rw [h1, Matrix.mul_one]
  let e : LinearMap.ker (M₂ ^ k).mulVecLin ≃ₗ[ℂ] LinearMap.ker (M₁ ^ k).mulVecLin :=
    { toFun := fun v => ⟨U.mulVec v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hpow,
          ← Matrix.mulVec_mulVec]
        have hv : (M₂ ^ k).mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
        rw [hv, Matrix.mulVec_zero]⟩
      invFun := fun w => ⟨U_inv.mulVec w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hpow_inv,
          ← Matrix.mulVec_mulVec]
        have hw : (M₁ ^ k).mulVec w.1 = 0 := LinearMap.mem_ker.mp w.2
        rw [hw, Matrix.mulVec_zero]⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add U x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul U c x.1)
      left_inv := fun v => Subtype.ext (by
        change U_inv.mulVec (U.mulVec v.1) = v.1
        rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec])
      right_inv := fun w => Subtype.ext (by
        change U.mulVec (U_inv.mulVec w.1) = w.1
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]) }
  exact e.finrank_eq.symm

private lemma ker_finrank_pow_fromBlocks {m n : ℕ}
    (M₁ : Matrix (Fin m) (Fin m) ℂ) (M₂ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker
        (((Matrix.fromBlocks M₁ 0 0 M₂).reindex finSumFinEquiv finSumFinEquiv) ^ k).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (M₁ ^ k).mulVecLin) +
      Module.finrank ℂ (LinearMap.ker (M₂ ^ k).mulVecLin) := by
  have hmul_re : ∀ A B : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ,
      A.reindex finSumFinEquiv finSumFinEquiv * B.reindex finSumFinEquiv finSumFinEquiv =
        (A * B).reindex finSumFinEquiv finSumFinEquiv := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp finSumFinEquiv.symm fun t => A (finSumFinEquiv.symm i) t * B t (finSumFinEquiv.symm j)
  have hpow : ((Matrix.fromBlocks M₁ 0 0 M₂).reindex finSumFinEquiv finSumFinEquiv) ^ k =
      (Matrix.fromBlocks (M₁ ^ k) 0 0 (M₂ ^ k)).reindex finSumFinEquiv finSumFinEquiv := by
    induction k with
    | zero =>
      funext i j; simp only [pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
        simp [hi, hj, Matrix.one_apply, ← finSumFinEquiv.symm.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, hmul_re, Matrix.fromBlocks_multiply]
      simp
  let P := (Matrix.fromBlocks (M₁ ^ k) 0 0 (M₂ ^ k)).reindex finSumFinEquiv finSumFinEquiv
  rw [ker_finrank_eq hpow]
  have hP_mulVec : ∀ (v : Fin (m + n) → ℂ),
      P.mulVec v = 0 ↔
        (M₁ ^ k).mulVec (fun i => v (finSumFinEquiv (Sum.inl i))) = 0 ∧
        (M₂ ^ k).mulVec (fun j => v (finSumFinEquiv (Sum.inr j))) = 0 := by
    intro v
    have hval : ∀ idx : Fin (m + n),
        P.mulVec v idx =
          match finSumFinEquiv.symm idx with
          | Sum.inl i => (M₁ ^ k).mulVec (fun a => v (finSumFinEquiv (Sum.inl a))) i
          | Sum.inr j => (M₂ ^ k).mulVec (fun b => v (finSumFinEquiv (Sum.inr b))) j := by
      intro idx
      dsimp only [P]
      rw [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      cases hidx : finSumFinEquiv.symm idx with
      | inl i => simp [Matrix.reindex_apply, hidx, Matrix.mulVec, dotProduct]
      | inr j => simp [Matrix.reindex_apply, hidx, Matrix.mulVec, dotProduct]
    constructor
    · intro h0
      constructor
      · funext i
        have h := congrFun h0 (finSumFinEquiv (Sum.inl i))
        rw [hval, Equiv.symm_apply_apply] at h; exact h
      · funext j
        have h := congrFun h0 (finSumFinEquiv (Sum.inr j))
        rw [hval, Equiv.symm_apply_apply] at h; exact h
    · rintro ⟨h1, h2⟩
      funext idx
      rw [hval]
      cases finSumFinEquiv.symm idx with
      | inl i => exact congrFun h1 i
      | inr j => exact congrFun h2 j
  let e : LinearMap.ker P.mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (M₁ ^ k).mulVecLin × LinearMap.ker (M₂ ^ k).mulVecLin :=
    { toFun := fun v =>
        (⟨fun i => v.1 (finSumFinEquiv (Sum.inl i)),
            LinearMap.mem_ker.mpr (by
              rw [Matrix.mulVecLin_apply]
              exact ((hP_mulVec v.1).mp (LinearMap.mem_ker.mp v.2)).1)⟩,
         ⟨fun j => v.1 (finSumFinEquiv (Sum.inr j)),
            LinearMap.mem_ker.mpr (by
              rw [Matrix.mulVecLin_apply]
              exact ((hP_mulVec v.1).mp (LinearMap.mem_ker.mp v.2)).2)⟩)
      invFun := fun p =>
        ⟨fun idx => match finSumFinEquiv.symm idx with | Sum.inl i => p.1.1 i | Sum.inr j => p.2.1 j,
          LinearMap.mem_ker.mpr (by
            rw [Matrix.mulVecLin_apply]
            refine (hP_mulVec _).mpr ⟨?_, ?_⟩
            · have h1 : (M₁ ^ k).mulVec p.1.1 = 0 := LinearMap.mem_ker.mp p.1.2
              simpa [Equiv.symm_apply_apply] using h1
            · have h2 : (M₂ ^ k).mulVec p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2
              simpa [Equiv.symm_apply_apply] using h2)⟩
      map_add' := fun x y => by ext <;> rfl
      map_smul' := fun c x => by ext <;> rfl
      left_inv := fun v => Subtype.ext (funext fun idx => by
        change (match finSumFinEquiv.symm idx with
          | Sum.inl i => v.1 (finSumFinEquiv (Sum.inl i))
          | Sum.inr j => v.1 (finSumFinEquiv (Sum.inr j))) = v.1 idx
        cases h : finSumFinEquiv.symm idx with
        | inl i => dsimp only; rw [← h, Equiv.apply_symm_apply]
        | inr j => dsimp only; rw [← h, Equiv.apply_symm_apply])
      right_inv := fun p => by
        ext i <;> simp }
  rw [e.finrank_eq, Module.finrank_prod]

private lemma ker_finrank_pow_eq_zero_of_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hdet : M.det ≠ 0) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (M ^ k).mulVecLin) = 0 := by
  have hdetk : (M ^ k).det ≠ 0 := by rw [Matrix.det_pow]; exact pow_ne_zero k hdet
  have hker : LinearMap.ker (M ^ k).mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : (M ^ k).mulVec v = 0 := LinearMap.mem_ker.mp hv
    have : Invertible (M ^ k) := Matrix.invertibleOfIsUnitDet (M ^ k) (isUnit_iff_ne_zero.mpr hdetk)
    calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (⅟(M ^ k) * M ^ k) *ᵥ v := by rw [invOf_mul_self]
      _ = ⅟(M ^ k) *ᵥ ((M ^ k) *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
      _ = 0 := by rw [hv', Matrix.mulVec_zero]
  rw [hker, finrank_bot]

private lemma nonfieldComp_sub_det_ne_zero {n : ℕ} (p : ℂ[X]) (hmon : p.Monic) (hdeg : p.natDegree = n)
    (r : ℂ) (hr : p.eval r ≠ 0) :
    (Matrix.of (fun (i j : Fin n) =>
      if j.val + 1 = n then -(p.coeff i.val)
      else if i.val = j.val + 1 then 1 else 0) - r • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if j.val + 1 = n then -(p.coeff i.val) else if i.val = j.val + 1 then 1 else 0
  let M : Matrix (Fin n) (Fin n) ℂ := C - r • 1
  have hinj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw' : Mᵀ.mulVec w = 0 := LinearMap.mem_ker.mp hw
    by_cases hn0 : n = 0
    · subst hn0; funext i; exact Fin.elim0 i
    · have hw_step : ∀ j : ℕ, (hj : j + 1 < n) → w ⟨j + 1, hj⟩ = r * w ⟨j, by omega⟩ := by
        intro j hj
        have hrow := congrFun hw' ⟨j, by omega⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, C, Matrix.sub_apply,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply] at hrow
        have hsum1 : ∑ x : Fin n,
            (if j + 1 = n then -(p.coeff x.val) else if x.val = j + 1 then (1 : ℂ) else 0) * w x =
            w ⟨j + 1, hj⟩ := by
          rw [Finset.sum_eq_single (⟨j + 1, hj⟩ : Fin n)]
          · rw [if_neg (by omega), if_pos rfl, one_mul]
          · intro x _ hx
            have hxne : x.val ≠ j + 1 := fun h => hx (Fin.ext h)
            rw [if_neg (by omega), if_neg hxne, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsum2 : ∑ x : Fin n, (r * if x = ⟨j, by omega⟩ then (1 : ℂ) else 0) * w x =
            r * w ⟨j, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin n)]
          · rw [if_pos rfl, mul_one]
          · intro x _ hx; rw [if_neg hx, mul_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [sub_mul, Finset.sum_sub_distrib] at hrow
        rw [hsum1, hsum2] at hrow
        exact sub_eq_zero.mp hrow
      have hw_pow : ∀ j : ℕ, (hj : j < n) → w ⟨j, hj⟩ = r ^ j * w ⟨0, by omega⟩ := by
        intro j
        induction j with
        | zero => intro _; rw [pow_zero, one_mul]
        | succ j ih =>
          intro hj
          rw [hw_step j hj, ih (by omega), pow_succ']
          ring
      have hlast := congrFun hw' ⟨n - 1, by omega⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, C, Matrix.sub_apply,
        Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply] at hlast
      simp_rw [sub_mul, Finset.sum_sub_distrib] at hlast
      have hsum1 : ∑ x : Fin n,
          (if n - 1 + 1 = n then -(p.coeff x.val) else if x.val = n - 1 + 1 then (1 : ℂ) else 0) * w x =
          -(∑ x : Fin n, p.coeff x.val * r ^ x.val) * w ⟨0, by omega⟩ := by
        have hif : n - 1 + 1 = n := by omega
        simp_rw [if_pos hif, neg_mul, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hw_pow x.val x.isLt]; ring
      have hsum2 : ∑ x : Fin n, (r * if x = ⟨n - 1, by omega⟩ then (1 : ℂ) else 0) * w x =
          r ^ n * w ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
        · rw [if_pos rfl, mul_one, hw_pow (n - 1) (by omega)]
          have : r * (r ^ (n - 1) * w ⟨0, by omega⟩) = (r * r ^ (n - 1)) * w ⟨0, by omega⟩ := by ring
          rw [this, ← pow_succ', Nat.sub_add_cancel (by omega)]
        · intro x _ hx; rw [if_neg hx, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum1, hsum2] at hlast
      have hp_eval : p.eval r = r ^ n + ∑ x : Fin n, p.coeff x.val * r ^ x.val := by
        rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg,
          hmon.coeff_natDegree, one_mul, hdeg, add_comm]
        congr 1
        exact (Fin.sum_univ_eq_sum_range (fun x => p.coeff x * r ^ x) n).symm
      have hzero : -(p.eval r * w ⟨0, by omega⟩) = 0 := by
        rw [hp_eval]; linear_combination hlast
      have hw0 : w ⟨0, by omega⟩ = 0 := by
        have := neg_eq_zero.mp hzero
        exact (mul_eq_zero.mp this).resolve_left hr
      funext i
      rw [hw_pow i.val i.isLt, hw0, mul_zero]; rfl
  have hunit : IsUnit Mᵀ.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hbij : Function.Bijective Mᵀ.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective Mᵀ.mulVecLin hbij
    let Minv : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => e.symm (Pi.single j 1) i
    have hMinv_mulVec : ∀ v : Fin n → ℂ, Minv.mulVec v = e.symm v := by
      intro v
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℂ) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      funext i
      simp only [Matrix.mulVec, dotProduct, Minv, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    refine ⟨⟨Mᵀ, Minv, ?_, ?_⟩, rfl⟩
    · funext i j
      have h1 : (Mᵀ * Minv).mulVec (Pi.single j 1) i = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec (Pi.single j 1) i := by
        rw [← Matrix.mulVec_mulVec, hMinv_mulVec, Matrix.one_mulVec]
        exact congrFun (e.apply_symm_apply (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using h1
    · funext i j
      have h2 : (Minv * Mᵀ).mulVec (Pi.single j 1) i = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec (Pi.single j 1) i := by
        rw [← Matrix.mulVec_mulVec, hMinv_mulVec, Matrix.one_mulVec]
        exact congrFun (e.symm_apply_apply (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using h2
  rw [Matrix.det_transpose] at hunit
  exact hunit.ne_zero

private lemma nonfield_jordan_nullities (r : ℂ)
    (hr : (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r) :
    Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ 1).mulVecLin) = 3 ∧
    (∀ k : ℕ, 2 ≤ k →
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) = 4) := by
  let ιC : subringZSqrt2Half →+* ℂ := Complex.ofRealHom.comp subringZSqrt2Half.subtype
  have hfr : (nonfield_f.map ιC).eval r = 0 := hr
  have huC : ιC nonfield_u = (Real.sqrt 2 : ℂ) := rfl
  have hr2 : r ^ 2 = (Real.sqrt 2 : ℂ) := by
    have h1 : r ^ 2 - (Real.sqrt 2 : ℂ) = 0 := by simpa [nonfield_f, huC] using hfr
    exact sub_eq_zero.mp h1
  have hr4 : r ^ 4 = (2 : ℂ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = ((Real.sqrt 2 : ℂ)) ^ 2 := by rw [hr2]
      _ = ((Real.sqrt 2 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = (2 : ℂ) := by rw [Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have hr_ne0 : r ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num : 4 ≠ 0)] at hr4; norm_num at hr4
  have h2r_ne0 : -2 * r ≠ 0 := mul_ne_zero (by norm_num) hr_ne0
  have hQr : (nonfield_Q.map ιC).eval r ≠ 0 := by
    have hq : (nonfield_Q.map ιC).eval r = -(2 * r) := by
      dsimp only [nonfield_Q]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hfr]
      ring
    rw [hq]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hr_ne0)
  have hsub_fromBlocks : ∀ {m n : ℕ} (X : Matrix (Fin m) (Fin m) subringZSqrt2Half)
      (Y : Matrix (Fin n) (Fin n) subringZSqrt2Half),
      toComplexMatrix ((Matrix.fromBlocks X 0 0 Y).reindex finSumFinEquiv finSumFinEquiv) - r • 1 =
      (Matrix.fromBlocks (toComplexMatrix X - r • 1) 0 0 (toComplexMatrix Y - r • 1)).reindex
        finSumFinEquiv finSumFinEquiv := by
    intro m n X Y; funext i j
    simp only [toComplexMatrix, Matrix.sub_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [hi, hj, ← finSumFinEquiv.symm.injective.eq_iff, Matrix.one_apply]
  have hB_split : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 9 nonfield_Q) - r • 1) ^ k).mulVecLin) +
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ k).mulVecLin) +
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) ^ k).mulVecLin) +
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) ^ k).mulVecLin) := by
    intro k
    let B94 := (Matrix.fromBlocks (nonfieldComp 9 nonfield_Q) 0 0 (nonfieldComp 4 (nonfield_f ^ 2))).reindex
      finSumFinEquiv finSumFinEquiv
    let B22 := (Matrix.fromBlocks (nonfieldComp 2 nonfield_f) 0 0 (nonfieldComp 2 nonfield_f)).reindex
      finSumFinEquiv finSumFinEquiv
    have h1 : Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix B94 - r • 1) ^ k).mulVecLin) +
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix B22 - r • 1) ^ k).mulVecLin) := by
      have hB_def : nonfield_B = (Matrix.fromBlocks B94 0 0 B22).reindex finSumFinEquiv finSumFinEquiv := rfl
      calc Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin)
          = Module.finrank ℂ (LinearMap.ker (((Matrix.fromBlocks (toComplexMatrix B94 - r • 1) 0 0
              (toComplexMatrix B22 - r • 1)).reindex finSumFinEquiv finSumFinEquiv) ^ k).mulVecLin) :=
            ker_finrank_congr (by rw [hB_def]; exact hsub_fromBlocks B94 B22) k
        _ = _ := ker_finrank_pow_fromBlocks (toComplexMatrix B94 - r • 1) (toComplexMatrix B22 - r • 1) k
    have h2 : Module.finrank ℂ (LinearMap.ker ((toComplexMatrix B94 - r • 1) ^ k).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 9 nonfield_Q) - r • 1) ^ k).mulVecLin) +
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ k).mulVecLin) := by
      dsimp only [B94]
      rw [ker_finrank_congr (hsub_fromBlocks _ _) k, ker_finrank_pow_fromBlocks]
    have h3 : Module.finrank ℂ (LinearMap.ker ((toComplexMatrix B22 - r • 1) ^ k).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) ^ k).mulVecLin) +
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) ^ k).mulVecLin) := by
      dsimp only [B22]
      rw [ker_finrank_congr (hsub_fromBlocks _ _) k, ker_finrank_pow_fromBlocks]
    omega
  -- Block 1: `Comp(Q) - r I` is invertible (finrank = 0 for all k)
  have hQ_zero : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 9 nonfield_Q) - r • 1) ^ k).mulVecLin) = 0 := by
    intro k
    have hQC_eq : nonfield_Q.map ιC =
        Polynomial.X ^ 9 - Polynomial.C (2 * (Real.sqrt 2 : ℂ)) * Polynomial.X ^ 7 -
        Polynomial.X ^ 6 + Polynomial.C (2 : ℂ) * Polynomial.X ^ 5 +
        Polynomial.C (2 * (Real.sqrt 2 : ℂ)) * Polynomial.X ^ 4 -
        Polynomial.C (4 : ℂ) * Polynomial.X ^ 2 - Polynomial.C (2 : ℂ) * Polynomial.X +
        Polynomial.C (2 * (Real.sqrt 2 : ℂ)) := by
      have hf2 : nonfield_f.map ιC = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 2 : ℂ) := by
        simp [nonfield_f, huC]
      have hsq2 : (Polynomial.C (Real.sqrt 2 : ℂ)) ^ 2 = Polynomial.C (2 : ℂ) := by
        rw [← map_pow]; congr 1
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [nonfield_Q]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat, hf2]
      have h2u : Polynomial.C (2 * (Real.sqrt 2 : ℂ)) = 2 * Polynomial.C (Real.sqrt 2 : ℂ) := by
        rw [map_mul, map_ofNat]
      have h2c : Polynomial.C (2 : ℂ) = 2 := map_ofNat _ 2
      have h4c : Polynomial.C (4 : ℂ) = 4 := map_ofNat _ 4
      rw [h2u, h2c, h4c]
      rw [h2c] at hsq2
      linear_combination (Polynomial.X ^ 5 - Polynomial.X ^ 2) * hsq2
    have hQ_deg : (nonfield_Q.map ιC).natDegree = 9 := by
      rw [hQC_eq]; compute_degree!
    have hQ_mon : (nonfield_Q.map ιC).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg, hQC_eq]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X]
      norm_num
    have hmat_eq : toComplexMatrix (nonfieldComp 9 nonfield_Q) - r • 1 =
        Matrix.of (fun (i j : Fin 9) =>
          if j.val + 1 = 9 then -((nonfield_Q.map ιC).coeff i.val)
          else if i.val = j.val + 1 then 1 else 0) - r • 1 := by
      congr 1; funext i j
      simp only [toComplexMatrix, nonfieldComp, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
      split_ifs <;> simp [ιC]
    rw [ker_finrank_congr hmat_eq k]
    exact ker_finrank_pow_eq_zero_of_det_ne_zero _ (nonfieldComp_sub_det_ne_zero _ hQ_mon hQ_deg r hQr) k
  -- Block 3 & 4: `Comp(f) - r I` is similar to `diag(0, -2r)` (finrank = 1 for all k ≥ 1)
  have hf_one : ∀ k : ℕ, 1 ≤ k →
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) ^ k).mulVecLin) = 1 := by
    intro k hk
    let U₁ : Matrix (Fin 2) (Fin 2) ℂ := !![r, -r; 1, 1]
    let U₁_inv : Matrix (Fin 2) (Fin 2) ℂ := (2 * r)⁻¹ • !![1, r; -1, r]
    let J₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, -2 * r]
    have hU1 : U₁ * U₁_inv = 1 := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, U₁_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    have hU1' : U₁_inv * U₁ = 1 := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, U₁_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    have hCf : toComplexMatrix (nonfieldComp 2 nonfield_f) = !![(0 : ℂ), r ^ 2; 1, 0] := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [toComplexMatrix, nonfieldComp, nonfield_f, hr2, nonfield_u]
    have hsim1 : (toComplexMatrix (nonfieldComp 2 nonfield_f) - r • 1) * U₁ = U₁ * J₁ := by
      rw [hCf]
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₁, J₁, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [ker_finrank_pow_of_similar _ J₁ U₁ U₁_inv hU1 hU1' hsim1 k]
    have hJ1_pow : J₁ ^ k = !![0, 0; 0, (-2 * r) ^ k] := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      induction k' with
      | zero => simp [J₁]
      | succ k' ih =>
        rw [pow_succ, ih (by omega)]
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [J₁, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    rw [ker_finrank_eq hJ1_pow]
    let e1 : LinearMap.ker (!![(0 : ℂ), 0; 0, (-2 * r) ^ k]).mulVecLin ≃ₗ[ℂ] ℂ :=
      { toFun := fun v => v.1 0
        invFun := fun c => ⟨![c, 0], LinearMap.mem_ker.mpr (by
          rw [Matrix.mulVecLin_apply]
          funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => Subtype.ext (by
          have hv : (!![(0 : ℂ), 0; 0, (-2 * r) ^ k]).mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
          have hv1 : (-2 * r) ^ k * v.1 1 = 0 := by
            have := congrFun hv 1
            simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
          have hv1z : v.1 1 = 0 := (mul_eq_zero.mp hv1).resolve_left (pow_ne_zero k h2r_ne0)
          funext i; fin_cases i
          · rfl
          · exact hv1z.symm)
        right_inv := fun _ => rfl }
    rw [e1.finrank_eq, Module.finrank_self]
  -- Block 2: `Comp(f²) - r I` is similar to `J_2(0) ⊕ J_2(-2r)` (finrank = 1 for k=1, = 2 for k≥2)
  have hf2_dim :
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ 1).mulVecLin) = 1 ∧
      (∀ k : ℕ, 2 ≤ k →
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ k).mulVecLin) = 2) := by
    let U₂ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![-r ^ 3, r ^ 2, r ^ 3, r ^ 2;
         -r ^ 2, 2 * r, -r ^ 2, -2 * r;
          r,     1,     -r,     1;
          1,     0,      1,     0]
    let U₂_inv : Matrix (Fin 4) (Fin 4) ℂ :=
      (4 * r ^ 3)⁻¹ •
      !![-1,  0,      r ^ 2, 2 * r ^ 3;
          r,  r ^ 2,  r ^ 3, r ^ 4;
          1,  0,     -r ^ 2, 2 * r ^ 3;
          r, -r ^ 2,  r ^ 3, -r ^ 4]
    let J₂a : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let J₂b : Matrix (Fin 2) (Fin 2) ℂ := !![-2 * r, 1; 0, -2 * r]
    let J₂ : Matrix (Fin 4) (Fin 4) ℂ :=
      (Matrix.fromBlocks J₂a 0 0 J₂b).reindex finSumFinEquiv finSumFinEquiv
    have hU2 : U₂ * U₂_inv = 1 := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₂, U₂_inv, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
    have hU2' : U₂_inv * U₂ = 1 := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₂, U₂_inv, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring
    have hCf2 : toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) =
        !![(0 : ℂ), 0, 0, -r ^ 4;
           1, 0, 0, 0;
           0, 1, 0, 2 * r ^ 2;
           0, 0, 1, 0] := by
      have hf2c : (nonfield_f ^ 2).map ιC =
          Polynomial.X ^ 4 - Polynomial.C (2 * r ^ 2) * Polynomial.X ^ 2 + Polynomial.C (r ^ 4) := by
        have h1 : nonfield_f.map ιC = Polynomial.X ^ 2 - Polynomial.C (r ^ 2) := by
          simp [nonfield_f, huC, hr2]
        rw [Polynomial.map_pow, h1]
        have h2C : Polynomial.C (2 * r ^ 2) = 2 * Polynomial.C (r ^ 2) := by rw [map_mul, map_ofNat]
        have h4C : Polynomial.C (r ^ 4) = Polynomial.C (r ^ 2) ^ 2 := by rw [← map_pow]; congr 1; ring
        rw [h2C, h4C]; ring
      have hc0 : (((nonfield_f ^ 2).coeff 0 : subringZSqrt2Half) : ℂ) = r ^ 4 := by
        change ιC ((nonfield_f ^ 2).coeff 0) = r ^ 4
        rw [← Polynomial.coeff_map, hf2c]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
      have hc1 : (((nonfield_f ^ 2).coeff 1 : subringZSqrt2Half) : ℂ) = 0 := by
        change ιC ((nonfield_f ^ 2).coeff 1) = 0
        rw [← Polynomial.coeff_map, hf2c]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
      have hc2 : (((nonfield_f ^ 2).coeff 2 : subringZSqrt2Half) : ℂ) = -(2 * r ^ 2) := by
        change ιC ((nonfield_f ^ 2).coeff 2) = -(2 * r ^ 2)
        rw [← Polynomial.coeff_map, hf2c]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
      have hc3 : (((nonfield_f ^ 2).coeff 3 : subringZSqrt2Half) : ℂ) = 0 := by
        change ιC ((nonfield_f ^ 2).coeff 3) = 0
        rw [← Polynomial.coeff_map, hf2c]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C]; norm_num
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [toComplexMatrix, nonfieldComp, hc0, hc1, hc2, hc3]
    have hs0 : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl 0 := by decide
    have hs1 : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl 1 := by decide
    have hs2 : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr 0 := by decide
    have hs3 : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr 1 := by decide
    have hJ2_eq : J₂ = !![(0 : ℂ), 1, 0, 0; 0, 0, 0, 0; 0, 0, -2 * r, 1; 0, 0, 0, -2 * r] := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [J₂, J₂a, J₂b, Matrix.reindex_apply, hs0, hs1, hs2, hs3]
    have hsim2 : (toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) * U₂ = U₂ * J₂ := by
      rw [hCf2, hJ2_eq]
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [U₂, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
    have hJ2b_det : J₂b.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      have : J₂b 0 0 * J₂b 1 1 - J₂b 0 1 * J₂b 1 0 = (-2 * r) * (-2 * r) := by simp [J₂b]
      rw [this]
      exact mul_ne_zero h2r_ne0 h2r_ne0
    have hJ2_dim : ∀ k : ℕ,
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ k).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (J₂a ^ k).mulVecLin) := by
      intro k
      calc Module.finrank ℂ (LinearMap.ker ((toComplexMatrix (nonfieldComp 4 (nonfield_f ^ 2)) - r • 1) ^ k).mulVecLin)
          = Module.finrank ℂ (LinearMap.ker (J₂ ^ k).mulVecLin) :=
            ker_finrank_pow_of_similar _ J₂ U₂ U₂_inv hU2 hU2' hsim2 k
        _ = Module.finrank ℂ (LinearMap.ker (J₂a ^ k).mulVecLin) +
            Module.finrank ℂ (LinearMap.ker (J₂b ^ k).mulVecLin) :=
            ker_finrank_pow_fromBlocks J₂a J₂b k
        _ = Module.finrank ℂ (LinearMap.ker (J₂a ^ k).mulVecLin) := by
            rw [ker_finrank_pow_eq_zero_of_det_ne_zero J₂b hJ2b_det k, add_zero]
    constructor
    · rw [hJ2_dim 1, ker_finrank_eq (pow_one J₂a)]
      let e2a : LinearMap.ker J₂a.mulVecLin ≃ₗ[ℂ] ℂ :=
        { toFun := fun v => v.1 0
          invFun := fun c => ⟨![c, 0], LinearMap.mem_ker.mpr (by
            rw [Matrix.mulVecLin_apply]
            funext i; fin_cases i <;> simp [J₂a, Matrix.mulVec, dotProduct, Fin.sum_univ_two])⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => Subtype.ext (by
            have hv : J₂a.mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
            have hv0 : v.1 1 = 0 := by
              have := congrFun hv 0
              simpa [J₂a, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
            funext i; fin_cases i
            · rfl
            · exact hv0.symm)
          right_inv := fun _ => rfl }
      rw [e2a.finrank_eq, Module.finrank_self]
    · intro k hk
      rw [hJ2_dim k]
      have hJ2a_sq : J₂a ^ 2 = 0 := by
        rw [sq]; funext i j; fin_cases i <;> fin_cases j <;>
          simp [J₂a, Matrix.mul_apply, Fin.sum_univ_two]
      have hJ2a_k : J₂a ^ k = 0 := by
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
        rw [pow_add, hJ2a_sq, Matrix.mul_zero]
      rw [ker_finrank_eq hJ2a_k, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
  constructor
  · rw [hB_split 1, hQ_zero 1, hf2_dim.1, hf_one 1 le_rfl]
  · intro k hk
    rw [hB_split k, hQ_zero k, hf2_dim.2 k hk, hf_one k (by omega)]

private lemma nonfield_A_jordan_nullities (A P P_inv : Matrix (Fin 20) (Fin 20) subringZSqrt2Half)
    (h1 : P * P_inv = 1) (h2 : P_inv * P = 1)
    (hconj : A * P = P * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks nonfield_B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0]))
    (r : ℂ) (hr : (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r) :
    Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ 1).mulVecLin) = 3 ∧
    (∀ k : ℕ, 2 ≤ k →
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ k).mulVecLin) = 4) := by
  let ιC : subringZSqrt2Half →+* ℂ := Complex.ofRealHom.comp subringZSqrt2Half.subtype
  have hr_ne0 : r ≠ 0 := by
    have hfr : (nonfield_f.map ιC).eval r = 0 := hr
    have hr2 : r ^ 2 = (Real.sqrt 2 : ℂ) := by
      have h1 : r ^ 2 - (Real.sqrt 2 : ℂ) = 0 := by simpa [nonfield_f, ιC, nonfield_u] using hfr
      exact sub_eq_zero.mp h1
    intro h0; rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hr2
    have hsq : Real.sqrt 2 = 0 := by exact_mod_cast hr2.symm
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  let J3 : Matrix (Fin 3) (Fin 3) subringZSqrt2Half := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
  have hmap_mul : ∀ X Y : Matrix (Fin 20) (Fin 20) subringZSqrt2Half,
      toComplexMatrix (X * Y) = toComplexMatrix X * toComplexMatrix Y := fun X Y => by
    funext i j; simp [toComplexMatrix, Matrix.mul_apply, map_sum, map_mul]
  have hP1 : toComplexMatrix P * toComplexMatrix P_inv = 1 := by
    rw [← hmap_mul, h1]; funext i j; simp [toComplexMatrix, Matrix.one_apply]; split_ifs <;> simp
  have hP2 : toComplexMatrix P_inv * toComplexMatrix P = 1 := by
    rw [← hmap_mul, h2]; funext i j; simp [toComplexMatrix, Matrix.one_apply]; split_ifs <;> simp
  have hsimA : (toComplexMatrix A - r • 1) * toComplexMatrix P =
      toComplexMatrix P * (toComplexMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks nonfield_B 0 0 J3)) - r • 1) := by
    have hA : toComplexMatrix A * toComplexMatrix P =
        toComplexMatrix P * toComplexMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks nonfield_B 0 0 J3)) := by
      rw [← hmap_mul, ← hmap_mul, hconj]
    rw [Matrix.sub_mul, Matrix.mul_sub, hA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hsub : toComplexMatrix (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks nonfield_B 0 0 J3)) - r • 1 =
      (Matrix.fromBlocks (toComplexMatrix nonfield_B - r • 1) 0 0 (toComplexMatrix J3 - r • 1)).reindex
        finSumFinEquiv finSumFinEquiv := by
    funext i j
    simp only [toComplexMatrix, Matrix.sub_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [hi, hj, ← finSumFinEquiv.symm.injective.eq_iff, Matrix.one_apply]
  have hJ3_det : (toComplexMatrix J3 - r • 1).det ≠ 0 := by
    have hM3 : toComplexMatrix J3 - r • 1 = !![(-r : ℂ), 1, 0; 0, -r, 1; 0, 0, -r] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [toComplexMatrix, J3]
    rw [hM3, Matrix.det_fin_three]
    have : (-r) * (-r) * (-r) - (-r) * 1 * 0 - 1 * 0 * (-r) + 1 * 1 * 0 + 0 * 0 * 0 - 0 * (-r) * 0 = (-r) ^ 3 := by
      ring
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hval : (-r) * (-r) * (-r) - (-r) * 1 * 0 - 1 * 0 * (-r) + 1 * 1 * 0 + 0 * 0 * 0 - 0 * (-r) * 0 = (-r) ^ 3 :=
      this
    rw [hval]
    exact pow_ne_zero 3 (neg_ne_zero.mpr hr_ne0)
  have hdim_eq : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ k).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) := by
    intro k
    rw [ker_finrank_pow_of_similar _ _ (toComplexMatrix P) (toComplexMatrix P_inv) hP1 hP2 hsimA k,
      ker_finrank_congr hsub k, ker_finrank_pow_fromBlocks,
      ker_finrank_pow_eq_zero_of_det_ne_zero _ hJ3_det k, add_zero]
  have hB := nonfield_jordan_nullities r hr
  exact ⟨by rw [hdim_eq 1]; exact hB.1, fun k hk => by rw [hdim_eq k]; exact hB.2 k hk⟩

end NonfieldJordanNullities

private lemma hPzPerm_det : PzPerm.det = Pz.det := by
  have h : PzPerm = Pz.submatrix permNonfield id := by
    funext i j
    dsimp only [PzPerm, Matrix.submatrix_apply, id_eq]
  rw [h, Matrix.det_permute, permNonfield_sign]
  simp

set_option maxHeartbeats 600000 in
/-- **Nonfield order-20 example over `ℤ[√2, 1/2]` (`example_nonfield_Z_sqrt2_half_order20`)**:
1. `subringZSqrt2Half = ℤ[√2, 1/2] ≠ ⊥` (hence dense in `ℝ`) and `¬ IsField subringZSqrt2Half`.
2. `A ∈ M_{20}(ℤ[√2, 1/2])` with entries in `{0, 1, √2}` is primitive, similar over `ℤ[√2, 1/2]`
   via `P ∈ GL_{20}(ℤ[√2, 1/2])` (`det P = 2^28`) to `nonfield_B ⊕ J_3(0)` where
   `nonfield_B = Comp(Q) ⊕ Comp(f^2) ⊕ Comp(f) ⊕ Comp(f)`, strongly shift equivalent over `ℤ[√2, 1/2]`
   to `nonfield_B`, and shift equivalent over `ℤ[√2, 1/2]` to `nonfield_B` with lag `3`.
3. The first seven power traces of `A` are `0, 12√2, 3, 24, 0, 3 + 24√2, 14`. -/
theorem example_nonfield_Z_sqrt2_half_order20 :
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
  have hB_eq : B = nonfield_B := nonfield_B_eq_Bz.symm
  -- Exact determinant `(Ps.det : ℝ) = 2 ^ 28` via the `decide`-verified PLU identity!
  have hPs_det : (Ps.det : ℝ) = (2 : ℝ) ^ 28 := by
    have hdet_mul := congrArg Matrix.det hPLU_eq
    rw [Matrix.det_mul, Matrix.det_of_isLowerTriangular L276z hL276_lower,
      Matrix.det_of_isUpperTriangular hU138_upper] at hdet_mul
    have hLdet : (∏ i : Fin 20, L276z i i) = ⟨(276 : ℤ) ^ 20, 0⟩ := by
      simp_rw [hL276_diag]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      decide
    rw [hLdet, hU138_diag_prod] at hdet_mul
    have hscale : matScaleZ ⟨38088, 0⟩ PzPerm = ((⟨38088, 0⟩ : ZSqrt2) • PzPerm) := rfl
    rw [hscale, Matrix.det_smul, Fintype.card_fin] at hdet_mul
    rw [hPzPerm_det] at hdet_mul
    have hZ_to_R : ∀ z : ZSqrt2, ((zSqrt2ToSubring z : subringZSqrt2Half) : ℝ) =
        (z.a : ℝ) + (z.b : ℝ) * Real.sqrt 2 := fun _ => rfl
    have hmap_det : Ps.det = zSqrt2ToSubring Pz.det := by
      dsimp [Ps]; exact (RingHom.map_det zSqrt2ToSubring Pz).symm
    have hR := congrArg (fun z : ZSqrt2 => ((zSqrt2ToSubring z : subringZSqrt2Half) : ℝ)) hdet_mul
    simp only [map_mul, map_pow, Subring.coe_mul, Subring.coe_pow] at hR
    rw [hZ_to_R, hZ_to_R, hZ_to_R, ← hmap_det] at hR
    push_cast at hR
    have hnz : ((38088 : ℝ) ^ 20) ≠ 0 := by positivity
    have h38 : (276 : ℝ) ^ 20 * ((138 : ℝ) ^ 20 * (2 : ℝ) ^ 28) = (38088 : ℝ) ^ 20 * (2 : ℝ) ^ 28 := by
      have : (276 : ℝ) * 138 = 38088 := by norm_num
      rw [← mul_assoc, ← mul_pow, this]
    have hR' : (38088 : ℝ) ^ 20 * (2 : ℝ) ^ 28 = (38088 : ℝ) ^ 20 * (Ps.det : ℝ) := by
      linarith [hR, h38]
    exact (mul_left_cancel₀ hnz hR').symm
  -- Strong shift equivalence `A ~_SSE nonfield_B` via conjugacy + nilpotent `J_3(0)` reduction!
  let uP : (Matrix (Fin 20) (Fin 20) subringZSqrt2Half)ˣ := ⟨Ps, Pinvs, hconj.1, hconj.2.1⟩
  have hA_conj_eq : A = uP.val * Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks nonfield_B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0]) * uP.inv := by
    have h1 := hconj.2.2
    rw [hB_eq] at h1
    calc A = A * (uP.val * uP.inv) := by rw [uP.val_inv, Matrix.mul_one]
      _ = (A * uP.val) * uP.inv := (Matrix.mul_assoc _ _ _).symm
      _ = uP.val * Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks nonfield_B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0]) * uP.inv := by
        rw [h1]
  have hSSE : StrongShiftEquivalent A nonfield_B := by
    have h1 := (StrongShiftEquivalent.of_conj
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks nonfield_B 0 0 !![(0 : subringZSqrt2Half), 1, 0; 0, 0, 1; 0, 0, 0])) uP).symm
    rw [← hA_conj_eq] at h1
    exact h1.trans (strongShiftEquivalent_block_J3 nonfield_B)
  have hSE_B : ShiftEquivalent A nonfield_B := hB_eq ▸ hSE
  have hlag3 : ∃ (X : Matrix (Fin 20) (Fin 17) subringZSqrt2Half)
      (Y : Matrix (Fin 17) (Fin 20) subringZSqrt2Half),
      A * X = X * nonfield_B ∧ Y * A = nonfield_B * Y ∧
      X * Y = A ^ 3 ∧ Y * X = nonfield_B ^ 3 := by
    refine ⟨Ls, Rs, ?_, ?_, ?_, ?_⟩
    · rw [← hB_eq]; dsimp [A, B, Ls]; rw [hmap_mul, hmap_mul, hAz_Lz]
    · rw [← hB_eq]; dsimp [A, B, Rs]; rw [Matrix.smul_mul, Matrix.mul_smul, hmap_mul, hmap_mul, hR32_Az]
    · dsimp [Ls, Rs]; rw [Matrix.mul_smul, hmap_mul, hLz_R32, hA3]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
      calc inv2 ^ 5 * (32 * zSqrt2ToSubring (A3z i j))
          = (32 * inv2 ^ 5) * zSqrt2ToSubring (A3z i j) := by ring
        _ = zSqrt2ToSubring (A3z i j) := by rw [h32_inv, one_mul]
    · rw [← hB_eq]; dsimp [Ls, Rs]; rw [Matrix.smul_mul, hmap_mul, hR32_Lz, hB3]
      funext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_ofNat]
      calc inv2 ^ 5 * (32 * zSqrt2ToSubring (B3z i j))
          = (32 * inv2 ^ 5) * zSqrt2ToSubring (B3z i j) := by ring
        _ = zSqrt2ToSubring (B3z i j) := by rw [h32_inv, one_mul]
  have hJordan_blocks : ∀ r : ℂ,
      (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r →
      (nonfield_Q.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).eval r ≠ 0 ∧
      (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).derivative.eval r ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ 1).mulVecLin) = 3 ∧
      (∀ k : ℕ, 2 ≤ k →
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix nonfield_B - r • 1) ^ k).mulVecLin) = 4) := by
    let ιC : subringZSqrt2Half →+* ℂ := Complex.ofRealHom.comp subringZSqrt2Half.subtype
    intro r hr
    have hfr : (nonfield_f.map ιC).eval r = 0 := hr
    have huC : ιC nonfield_u = (Real.sqrt 2 : ℂ) := rfl
    have hr2 : r ^ 2 = (Real.sqrt 2 : ℂ) := by
      have h1 : r ^ 2 - (Real.sqrt 2 : ℂ) = 0 := by
        simpa [nonfield_f, huC] using hfr
      exact sub_eq_zero.mp h1
    have hr_ne0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hr2
      have hsq : Real.sqrt 2 = 0 := by exact_mod_cast hr2.symm
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have hQr : (nonfield_Q.map ιC).eval r = -(2 * r) := by
      dsimp only [nonfield_Q]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hfr]
      ring
    have hderiv : (nonfield_f.map ιC).derivative.eval r = 2 * r := by
      have hfmap : nonfield_f.map ιC = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 2 : ℂ) := by
        simp [nonfield_f, huC]
      rw [hfmap]
      simp [Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C]
    have hnullB := nonfield_jordan_nullities r hr
    refine ⟨?_, ?_, hnullB.1, hnullB.2⟩
    · change (nonfield_Q.map ιC).eval r ≠ 0; rw [hQr]; exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hr_ne0)
    · change (nonfield_f.map ιC).derivative.eval r ≠ 0; rw [hderiv]; exact mul_ne_zero two_ne_zero hr_ne0
  have hJordan_A : ∀ r : ℂ,
      (nonfield_f.map (Complex.ofRealHom.comp subringZSqrt2Half.subtype)).IsRoot r →
      Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ 1).mulVecLin) = 3 ∧
      (∀ k : ℕ, 2 ≤ k →
        Module.finrank ℂ (LinearMap.ker ((toComplexMatrix A - r • 1) ^ k).mulVecLin) = 4) := fun r hr =>
    nonfield_A_jordan_nullities A Ps Pinvs hconj.1 hconj.2.1 (hB_eq ▸ hconj.2.2) r hr
  exact ⟨hne_bot, subringZSqrt2Half_not_isField, hJordan_blocks, A, hprim, hSSE, hSE_B, hlag3,
    ⟨Ps, Pinvs, hconj.1, hconj.2.1, hPs_det, hB_eq ▸ hconj.2.2⟩, hJordan_A,
    ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩


/-! ### Part 4: Two-Hub, Two-Stage 23-Vertex Laurent Chain Example (`verify_laurent_chain.py`) -/

section LaurentChain23

open scoped LaurentPolynomial

/-- Exact `4 × 4` weighted delay matrix for the two-hub, two-stage 23-vertex Laurent chain example. -/
noncomputable def W23_poly : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  !![Polynomial.X ^ 2, 2 * Polynomial.X, 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3, Polynomial.X ^ 2 + Polynomial.X ^ 3;
     0, Polynomial.X ^ 3, Polynomial.X ^ 3, 3 * Polynomial.X + Polynomial.X ^ 4;
     Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 2, 0;
     0, 0, Polynomial.X, Polynomial.X ^ 2 + Polynomial.X ^ 3]

/-- Unimodular `2 × 2` change-of-basis matrix `change23 ∈ SL_2(ℤ[X])` for the 23-vertex example. -/
noncomputable def change23 : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![1 - Polynomial.X ^ 2, -Polynomial.X; Polynomial.X, 1]

/-- Target `2 × 2` polynomial pencil `pencil23 ∈ M_2(ℤ[X])` for the 23-vertex example. -/
noncomputable def pencil23 : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![1 - 5 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5
      - 2 * Polynomial.X ^ 6 - Polynomial.X ^ 7 + 3 * Polynomial.X ^ 8 - Polynomial.X ^ 10,
     -2 * Polynomial.X + Polynomial.X ^ 3 - Polynomial.X ^ 4;
     -2 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 7 - 4 * Polynomial.X ^ 9 + Polynomial.X ^ 11,
     1 + 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 - Polynomial.X ^ 4 + Polynomial.X ^ 5]

-- Exact 23-vertex private-path subdivision of `W23_poly` (4 hub/stage vertices + 19 internal vertices).
private def edges23 : List (Nat × Nat × ℤ) :=
  [ (0, 4, 1), (4, 0, 1)
  , (0, 1, 2)
  , (0, 5, 2), (5, 2, 1)
  , (0, 6, 1), (6, 7, 1), (7, 2, 1)
  , (0, 8, 1), (8, 3, 1)
  , (0, 9, 1), (9, 10, 1), (10, 3, 1)
  , (1, 11, 1), (11, 12, 1), (12, 1, 1)
  , (1, 13, 1), (13, 14, 1), (14, 2, 1)
  , (1, 3, 3)
  , (1, 15, 1), (15, 16, 1), (16, 17, 1), (17, 3, 1)
  , (2, 0, 1)
  , (2, 18, 1), (18, 1, 1)
  , (2, 19, 1), (19, 2, 1)
  , (3, 2, 1)
  , (3, 20, 1), (20, 3, 1)
  , (3, 21, 1), (21, 22, 1), (22, 3, 1) ]

/-- Explicit `23 × 23` nonnegative integral adjacency matrix obtained by subdividing each
monomial edge `c t^k` of `W23_poly` into a private path of weights `(c, 1, ..., 1)`. -/
def adj23 : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j =>
    edges23.foldl (fun acc e => if e.1 = i.val ∧ e.2.1 = j.val then acc + e.2.2 else acc) 0

private def intMatMul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (List.finRange k).foldl (fun acc r =>
    let a := A i r; if a = 0 then acc else acc + a * B r j) 0

private lemma foldl_int_sparse {α : Type*} (l : List α) (f g : α → ℤ) (init : ℤ) :
    l.foldl (fun acc r => let a := f r; if a = 0 then acc else acc + a * g r) init =
      init + (l.map (fun r => f r * g r)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    dsimp only [List.foldl, List.map, List.sum_cons]
    split_ifs with h
    · rw [ih, h, zero_mul, zero_add]
    · rw [ih, add_assoc]

private lemma intMatMul_eq {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) :
    intMatMul A B = A * B := by
  funext i j; dsimp [intMatMul]
  rw [Matrix.mul_apply, Fin.sum_univ_def, foldl_int_sparse, zero_add]

private lemma adj23_nonneg : ∀ i j : Fin 23, 0 ≤ adj23 i j := fun i j => by
  have hbool : ((List.finRange 23).all fun a => (List.finRange 23).all fun b => decide (0 ≤ adj23 a b)) = true := by
    decide
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  exact of_decide_eq_true (ha j (List.mem_finRange j))

private lemma mat_pow_nonneg_int {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) : ∀ k i j, 0 ≤ (A ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (ih i r) (hnn r j)

private def maskStep23 (ma mb mc : List ℕ) : Bool :=
  (List.finRange 23).all fun i => (List.finRange 23).all fun j =>
    if (mc.getD i.val 0).testBit j.val then
      (List.finRange 23).any fun k =>
        (ma.getD i.val 0).testBit k.val && (mb.getD k.val 0).testBit j.val
    else true

private lemma mat_pow_pos_of_maskStep23 (A : Matrix (Fin 23) (Fin 23) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) {a b : ℕ} {ma mb mc : List ℕ}
    (ha : ∀ i j : Fin 23, (ma.getD i.val 0).testBit j.val = true → 0 < (A ^ a) i j)
    (hb : ∀ i j : Fin 23, (mb.getD i.val 0).testBit j.val = true → 0 < (A ^ b) i j)
    (hstep : maskStep23 ma mb mc = true) :
    ∀ i j : Fin 23, (mc.getD i.val 0).testBit j.val = true → 0 < (A ^ (a + b)) i j := by
  intro i j hij
  dsimp [maskStep23] at hstep
  rw [List.all_eq_true] at hstep
  have hi := hstep i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hj := hi j (List.mem_finRange j)
  rw [if_pos hij, List.any_eq_true] at hj
  rcases hj with ⟨k, _, hk⟩
  rw [Bool.and_eq_true] at hk
  rw [pow_add, Matrix.mul_apply]
  have hterm : 0 < (A ^ a) i k * (A ^ b) k j := mul_pos (ha i k hk.1) (hb k j hk.2)
  have hle : (A ^ a) i k * (A ^ b) k j ≤ ∑ r : Fin 23, (A ^ a) i r * (A ^ b) r j :=
    Finset.single_le_sum (fun r _ => mul_nonneg (mat_pow_nonneg_int A hnn a i r) (mat_pow_nonneg_int A hnn b r j))
      (Finset.mem_univ k)
  omega

-- Exact 23-bit reachability masks for `adj23 ^ 1, ^2, ^4, ^8, ^10, ^11` (all 23 bits set at step 11).
private def mask23_1 : List ℕ := [882, 43016, 786433, 3145732, 1, 4, 128, 4, 8, 1024, 8, 4096, 2, 16384, 4, 65536, 131072, 8, 2, 4, 8, 4194304, 8]
private def mask23_2 : List ℕ := [44173, 3231748, 886, 4980745, 882, 786433, 4, 786433, 3145732, 8, 3145732, 2, 43016, 4, 786433, 131072, 8, 3145732, 43016, 786433, 3145732, 8, 3145732]
private def mask23_4 : List ℕ := [8302591, 3976063, 4019071, 8170637, 4019071, 830605, 886, 830605, 3146622, 4980745, 3146622, 3231748, 5111823, 886, 830605, 3145732, 4980745, 3146622, 5111823, 830605, 3146622, 4980745, 3146622]
private def mask23_8 : List ℕ := [8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8257535, 8388607, 8257535, 8302591, 8257535, 8388607, 8388607, 8257535, 8388607, 8213375, 8302591, 8257535, 8388607, 8388607, 8257535, 8302591, 8257535]
private def mask23_10 : List ℕ := [8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8257535, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607]
private def mask23_11 : List ℕ := [8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607, 8388607]

private lemma adj23_mask1 : ∀ i j : Fin 23, (mask23_1.getD i.val 0).testBit j.val = true → 0 < (adj23 ^ 1) i j := by
  intro i j hij
  rw [pow_one]
  have hbool : ((List.finRange 23).all fun a => (List.finRange 23).all fun b =>
      if (mask23_1.getD a.val 0).testBit b.val then decide (0 < adj23 a b) else true) = true := by decide
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  have hb := ha j (List.mem_finRange j)
  rw [if_pos hij] at hb
  exact of_decide_eq_true hb

private lemma adj23_pow11_pos : ∀ i j : Fin 23, 0 < (adj23 ^ 11) i j := by
  have hm2 := mat_pow_pos_of_maskStep23 adj23 adj23_nonneg adj23_mask1 adj23_mask1 (by decide : maskStep23 mask23_1 mask23_1 mask23_2 = true)
  have hm4 := mat_pow_pos_of_maskStep23 adj23 adj23_nonneg hm2 hm2 (by decide : maskStep23 mask23_2 mask23_2 mask23_4 = true)
  have hm8 := mat_pow_pos_of_maskStep23 adj23 adj23_nonneg hm4 hm4 (by decide : maskStep23 mask23_4 mask23_4 mask23_8 = true)
  have hm10 := mat_pow_pos_of_maskStep23 adj23 adj23_nonneg hm8 hm2 (by decide : maskStep23 mask23_8 mask23_2 mask23_10 = true)
  have hm11 := mat_pow_pos_of_maskStep23 adj23 adj23_nonneg hm10 adj23_mask1 (by decide : maskStep23 mask23_10 mask23_1 mask23_11 = true)
  have hall : ∀ i j : Fin 23, (mask23_11.getD i.val 0).testBit j.val = true := fun i j => by
    have hbool : ((List.finRange 23).all fun a => (List.finRange 23).all fun b =>
        (mask23_11.getD a.val 0).testBit b.val) = true := by decide
    rw [List.all_eq_true] at hbool
    have ha := hbool i (List.mem_finRange i)
    rw [List.all_eq_true] at ha
    exact ha j (List.mem_finRange j)
  exact fun i j => hm11 i j (hall i j)

-- Block decomposition of `adj23` into hubs/stages (`Fin 4`) and private internal vertices (`Fin 19`).
private def A23_00 : Matrix (Fin 4) (Fin 4) ℤ := fun i j => adj23 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
private def A23_01 : Matrix (Fin 4) (Fin 19) ℤ := fun i j => adj23 ⟨i.val, by omega⟩ ⟨4 + j.val, by omega⟩
private def A23_10 : Matrix (Fin 19) (Fin 4) ℤ := fun i j => adj23 ⟨4 + i.val, by omega⟩ ⟨j.val, by omega⟩
private def N19 : Matrix (Fin 19) (Fin 19) ℤ := fun i j => adj23 ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩
private def N19_2 : Matrix (Fin 19) (Fin 19) ℤ := intMatMul N19 N19

private lemma N19_strict_upper : ∀ i j : Fin 19, j.val ≤ i.val → N19 i j = 0 := fun i j hij => by
  have hbool : ((List.finRange 19).all fun a => (List.finRange 19).all fun b =>
      if b.val ≤ a.val then decide (N19 a b = 0) else true) = true := by decide
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  have hb := ha j (List.mem_finRange j)
  rw [if_pos hij] at hb
  exact of_decide_eq_true hb

private lemma N19_cube_zero : N19 * N19 * N19 = 0 := by
  have hbool : ((List.finRange 19).all fun a => (List.finRange 19).all fun b =>
      decide (intMatMul N19_2 N19 a b = 0)) = true := by decide
  funext i j
  rw [← intMatMul_eq N19 N19, ← intMatMul_eq (intMatMul N19 N19) N19]
  change intMatMul N19_2 N19 i j = 0
  rw [List.all_eq_true] at hbool
  have ha := hbool i (List.mem_finRange i)
  rw [List.all_eq_true] at ha
  exact of_decide_eq_true (ha j (List.mem_finRange j))

private lemma A23_schur_deg1 : A23_00 = !![0, 2, 0, 0; 0, 0, 0, 3; 1, 0, 0, 0; 0, 0, 1, 0] := by decide
private lemma A23_schur_deg2 : A23_01 * A23_10 = !![1, 0, 2, 1; 0, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1] := by
  rw [← intMatMul_eq]; decide
private lemma A23_schur_deg3 : A23_01 * N19 * A23_10 = !![0, 0, 1, 1; 0, 1, 1, 0; 0, 0, 0, 0; 0, 0, 0, 1] := by
  rw [← intMatMul_eq A23_01 N19, ← intMatMul_eq _ A23_10]; decide
private lemma A23_schur_deg4 : A23_01 * (N19 * N19) * A23_10 = !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [← intMatMul_eq N19 N19, ← intMatMul_eq A23_01 _, ← intMatMul_eq _ A23_10]; decide

private lemma W23_eq_schur :
    W23_poly = (Polynomial.X : ℤ[X]) • A23_00.map Polynomial.C +
      (Polynomial.X ^ 2 : ℤ[X]) • (A23_01 * A23_10).map Polynomial.C +
      (Polynomial.X ^ 3 : ℤ[X]) • (A23_01 * N19 * A23_10).map Polynomial.C +
      (Polynomial.X ^ 4 : ℤ[X]) • (A23_01 * (N19 * N19) * A23_10).map Polynomial.C := by
  rw [A23_schur_deg1, A23_schur_deg2, A23_schur_deg3, A23_schur_deg4]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [W23_poly] <;> ring

-- Pure polynomial versions `L23_poly = X^2 * L23_laur` and `R23_poly = R23_laur` over `ℤ[X]`.
private noncomputable def L23_poly : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  let X : ℤ[X] := Polynomial.X
  !![X ^ 2, 0, X - 4 * X ^ 3 + X ^ 5, 1 - 5 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - X ^ 6;
     0, X ^ 2, X ^ 2 - X ^ 5, X - X ^ 3 - 2 * X ^ 4 + X ^ 6;
     0, 0, -X, -1 + X ^ 2;
     0, 0, 0, -X]

private noncomputable def R23_poly : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  let X : ℤ[X] := Polynomial.X
  !![1 - 3 * X ^ 2 - X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 - X ^ 6 - X ^ 7, -X, 1 - X ^ 2, 0;
     X - 2 * X ^ 3 - X ^ 4 + X ^ 5 + X ^ 6, 1, X, 0;
     X - X ^ 3 - X ^ 4, 0, 0, 1;
     X ^ 2, 0, 0, 0]

private noncomputable def L23_laur : Matrix (Fin 4) (Fin 4) ℤ[T;T⁻¹] :=
  (LaurentPolynomial.T (-2 : ℤ) : ℤ[T;T⁻¹]) • L23_poly.map (Polynomial.toLaurent (R := ℤ))

private noncomputable def R23_laur : Matrix (Fin 4) (Fin 4) ℤ[T;T⁻¹] :=
  R23_poly.map (Polynomial.toLaurent (R := ℤ))

private lemma hR23_poly_det : R23_poly.det = Polynomial.X ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, R23_poly, Matrix.det_fin_three, Fin.succAbove]
  ring

private noncomputable def CP23_poly : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  let X : ℤ[X] := Polynomial.X
  !![1 - 6 * X ^ 2 - 3 * X ^ 3 + 8 * X ^ 4 + 6 * X ^ 5 - 3 * X ^ 6 - 4 * X ^ 7 + X ^ 8 + X ^ 9,
     -3 * X + X ^ 3;
     X - 5 * X ^ 3 - 3 * X ^ 4 + X ^ 5 + 3 * X ^ 6 + 2 * X ^ 7 - X ^ 8 - X ^ 9,
     1 - X ^ 3]

private lemma hCP23_eq : change23 * pencil23 = CP23_poly := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, change23, pencil23, CP23_poly] <;> ring

private lemma hLR23_poly_eq :
    L23_poly * ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly) * R23_poly =
    (Polynomial.X ^ 2 : ℤ[X]) •
      (Matrix.fromBlocks (change23 * pencil23) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).reindex
        finSumFinEquiv finSumFinEquiv := by
  rw [hCP23_eq]
  have hrhs : (Matrix.fromBlocks CP23_poly 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).reindex
        finSumFinEquiv finSumFinEquiv =
      !![CP23_poly 0 0, CP23_poly 0 1, 0, 0;
         CP23_poly 1 0, CP23_poly 1 1, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1] := by
    have hL : ∀ (x : Fin (2 + 2)) (hx : x.val < 2),
        (finSumFinEquiv (m := 2) (n := 2)).symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      exact Fin.ext rfl
    have hR : ∀ (x : Fin (2 + 2)) (hx : ¬ x.val < 2),
        (finSumFinEquiv (m := 2) (n := 2)).symm x = Sum.inr ⟨x.val - 2, by omega⟩ := fun x hx => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      exact Fin.ext (by dsimp [Fin.natAdd]; omega)
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, hL, hR]
  rw [hrhs]
  funext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp [L23_poly, R23_poly, W23_poly, CP23_poly]; try ring)

private lemma det_eq_one_of_mul_eq_one_left {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (hAB : A * B = 1) (hA : A.det = 1) : B.det = 1 := by
  have h1 := congrArg Matrix.det hAB
  rw [Matrix.det_mul, hA, one_mul, Matrix.det_one] at h1
  exact h1

private lemma det_eq_of_unit_mul {n : ℕ} {R : Type*} [CommRing R]
    {U M V N : Matrix (Fin n) (Fin n) R}
    (hU : U.det = 1) (hV : V.det = 1) (h : U * M * V = N) : M.det = N.det := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, hU, hV, one_mul, mul_one] at h1
  exact h1

private lemma det_reindex_fromBlocks_zero₁₂_of_det_one {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin n) (Fin m) R) (D : Matrix (Fin n) (Fin n) R)
    (hD : D.det = 1) :
    ((Matrix.fromBlocks A 0 C D).reindex finSumFinEquiv finSumFinEquiv).det = A.det := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hD, mul_one]

private lemma det_reindex_fromBlocks_zero₂₁_of_det_one {m n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin n) (Fin n) R)
    (hD : D.det = 1) :
    ((Matrix.fromBlocks A B 0 D).reindex finSumFinEquiv finSumFinEquiv).det = A.det := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, hD, mul_one]

private lemma hsub_eq_23 :
    ∃ U_sub V_sub : Matrix (Fin 23) (Fin 23) ℤ[X],
      U_sub.det = 1 ∧ V_sub.det = 1 ∧
      U_sub * ((1 : Matrix (Fin 23) (Fin 23) ℤ[X]) - (Polynomial.X : ℤ[X]) • adj23.map Polynomial.C) * V_sub =
        (Matrix.fromBlocks
          ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly) 0 0 (1 : Matrix (Fin 19) (Fin 19) ℤ[X])).reindex
          finSumFinEquiv finSumFinEquiv := by
  have hC_mul : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ) (N : Matrix (Fin b) (Fin c) ℤ),
      (M * N).map Polynomial.C = M.map Polynomial.C * N.map Polynomial.C := fun M N => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  let Np : Matrix (Fin 19) (Fin 19) ℤ[X] := N19.map Polynomial.C
  let Bp : Matrix (Fin 4) (Fin 19) ℤ[X] := -(Polynomial.X : ℤ[X]) • A23_01.map Polynomial.C
  let Cp : Matrix (Fin 19) (Fin 4) ℤ[X] := -(Polynomial.X : ℤ[X]) • A23_10.map Polynomial.C
  let H : Matrix (Fin 19) (Fin 19) ℤ[X] := 1 - (Polynomial.X : ℤ[X]) • Np
  let H_inv : Matrix (Fin 19) (Fin 19) ℤ[X] := 1 + (Polynomial.X : ℤ[X]) • Np + (Polynomial.X ^ 2 : ℤ[X]) • (Np * Np)
  have hNp_cube : Np * Np * Np = 0 := by
    have h1 : Np * Np = (N19 * N19).map Polynomial.C := (hC_mul N19 N19).symm
    have h2 : Np * Np * Np = (N19 * N19 * N19).map Polynomial.C := by
      rw [h1]; exact (hC_mul (N19 * N19) N19).symm
    rw [h2, N19_cube_zero]; ext i j; simp
  have hinv_gen : ∀ (N0 : Matrix (Fin 19) (Fin 19) ℤ[X]), N0 * N0 * N0 = 0 →
      (1 - (Polynomial.X : ℤ[X]) • N0) * (1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0)) = 1 ∧
      (1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0)) * (1 - (Polynomial.X : ℤ[X]) • N0) = 1 := by
    intro N0 hN3
    have hX2 : (Polynomial.X : ℤ[X]) * Polynomial.X = Polynomial.X ^ 2 := by ring
    constructor
    · simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, ← Matrix.mul_assoc]
      rw [hX2, hN3, smul_zero]; abel
    · simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      rw [hX2, hN3, smul_zero]; abel
  have hHHinv : H * H_inv = 1 := (hinv_gen Np hNp_cube).1
  have hHinvH : H_inv * H = 1 := (hinv_gen Np hNp_cube).2
  have hH_upper : H.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [H, Np, Matrix.sub_apply, Matrix.one_apply, if_neg hne, Matrix.smul_apply,
      Matrix.map_apply, N19_strict_upper i j (le_of_lt hlt), map_zero, smul_zero, sub_zero]
  have hH_det : H.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hH_upper]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [H, Np, N19_strict_upper i i le_rfl]
  have hHinv_det : H_inv.det = 1 := det_eq_one_of_mul_eq_one_left hHHinv hH_det
  let U_blk : Matrix (Fin 4 ⊕ Fin 19) (Fin 4 ⊕ Fin 19) ℤ[X] :=
    Matrix.fromBlocks 1 (-(Bp * H_inv)) 0 1
  let V_blk : Matrix (Fin 4 ⊕ Fin 19) (Fin 4 ⊕ Fin 19) ℤ[X] :=
    Matrix.fromBlocks 1 0 (-(H_inv * Cp)) H_inv
  let F_blk : Matrix (Fin 4 ⊕ Fin 19) (Fin 4 ⊕ Fin 19) ℤ[X] :=
    Matrix.fromBlocks ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - (Polynomial.X : ℤ[X]) • A23_00.map Polynomial.C) Bp Cp H
  have hF_eq : F_blk.reindex finSumFinEquiv finSumFinEquiv =
      (1 : Matrix (Fin 23) (Fin 23) ℤ[X]) - (Polynomial.X : ℤ[X]) • adj23.map Polynomial.C := by
    funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have hL : ∀ (x : Fin (4 + 19)) (hx : x.val < 4),
        (finSumFinEquiv (m := 4) (n := 19)).symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      exact Fin.ext rfl
    have hR : ∀ (x : Fin (4 + 19)) (hx : ¬ x.val < 4),
        (finSumFinEquiv (m := 4) (n := 19)).symm x = Sum.inr ⟨x.val - 4, by omega⟩ := fun x hx => by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      exact Fin.ext (by dsimp [Fin.natAdd]; omega)
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · rw [hL i hi, hL j hj]
      have hiff : (⟨i.val, hi⟩ : Fin 4) = ⟨j.val, hj⟩ ↔ i = j := by simp only [Fin.ext_iff]
      simp [F_blk, A23_00, Matrix.one_apply, hiff]
    · rw [hL i hi, hR j hj]
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hj4 : 4 + (j.val - 4) = j.val := by omega
      simp [F_blk, Bp, A23_01, hne, hj4]
    · rw [hR i hi, hL j hj]
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      have hi4 : 4 + (i.val - 4) = i.val := by omega
      simp [F_blk, Cp, A23_10, hne, hi4]
    · rw [hR i hi, hR j hj]
      have hi4 : 4 + (i.val - 4) = i.val := by omega
      have hj4 : 4 + (j.val - 4) = j.val := by omega
      have hiff : (⟨i.val - 4, by omega⟩ : Fin 19) = ⟨j.val - 4, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp [F_blk, H, Np, N19, Matrix.one_apply, hi4, hj4, hiff]
  have hschur_blk : U_blk * F_blk * V_blk =
      Matrix.fromBlocks ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly) 0 0 1 := by
    dsimp [U_blk, F_blk, V_blk]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    have htop12 : Bp + -(Bp * H_inv) * H = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc, hHinvH, Matrix.mul_one, add_neg_cancel]
    have hbot : Cp + H * -(H_inv * Cp) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, hHHinv, Matrix.one_mul, add_neg_cancel]
    have h11 : ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - (Polynomial.X : ℤ[X]) • A23_00.map Polynomial.C) +
        -(Bp * H_inv) * Cp = (1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly := by
      rw [W23_eq_schur]
      have hBpCp_gen : ∀ (B0 : Matrix (Fin 4) (Fin 19) ℤ[X]) (C0 : Matrix (Fin 19) (Fin 4) ℤ[X])
          (N0 : Matrix (Fin 19) (Fin 19) ℤ[X]),
          -(-(Polynomial.X : ℤ[X]) • B0 * (1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0))) *
            (-(Polynomial.X : ℤ[X]) • C0) =
          -((Polynomial.X ^ 2 : ℤ[X]) • (B0 * C0) +
            (Polynomial.X ^ 3 : ℤ[X]) • (B0 * N0 * C0) +
            (Polynomial.X ^ 4 : ℤ[X]) • (B0 * (N0 * N0) * C0)) := by
        intro B0 C0 N0
        have hstep1 : -(-(Polynomial.X : ℤ[X]) • B0 *
              (1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0))) *
              (-(Polynomial.X : ℤ[X]) • C0) =
            -((Polynomial.X : ℤ[X]) • B0 *
              (1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0)) *
              ((Polynomial.X : ℤ[X]) • C0)) := by
          let H0 : Matrix (Fin 19) (Fin 19) ℤ[X] :=
            1 + (Polynomial.X : ℤ[X]) • N0 + (Polynomial.X ^ 2 : ℤ[X]) • (N0 * N0)
          change -(-(Polynomial.X : ℤ[X]) • B0 * H0) * (-(Polynomial.X : ℤ[X]) • C0) =
            -((Polynomial.X : ℤ[X]) • B0 * H0 * ((Polynomial.X : ℤ[X]) • C0))
          rw [neg_smul, neg_smul, Matrix.neg_mul ((Polynomial.X : ℤ[X]) • B0) H0, neg_neg, Matrix.mul_neg]
        rw [hstep1]
        apply congrArg Neg.neg
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul, Matrix.mul_assoc]
        have h2' : (Polynomial.X : ℤ[X]) * Polynomial.X = Polynomial.X ^ 2 := by ring
        have h3' : (Polynomial.X : ℤ[X]) * Polynomial.X ^ 2 = Polynomial.X ^ 3 := by ring
        have h4' : (Polynomial.X : ℤ[X]) * (Polynomial.X ^ 2 * Polynomial.X) = Polynomial.X ^ 4 := by ring
        rw [h2', h3', h4']
      have hBpCp : -(Bp * H_inv) * Cp =
          -((Polynomial.X ^ 2 : ℤ[X]) • (A23_01 * A23_10).map Polynomial.C +
            (Polynomial.X ^ 3 : ℤ[X]) • (A23_01 * N19 * A23_10).map Polynomial.C +
            (Polynomial.X ^ 4 : ℤ[X]) • (A23_01 * (N19 * N19) * A23_10).map Polynomial.C) := by
        rw [hC_mul A23_01 A23_10, hC_mul (A23_01 * N19) A23_10, hC_mul A23_01 N19,
          hC_mul (A23_01 * (N19 * N19)) A23_10, hC_mul A23_01 (N19 * N19), hC_mul N19 N19]
        exact hBpCp_gen (A23_01.map Polynomial.C) (A23_10.map Polynomial.C) Np
      rw [hBpCp]
      have hsub_add : ∀ (I a b c d : Matrix (Fin 4) (Fin 4) ℤ[X]),
          (I - a) + -(b + c + d) = I - (a + b + c + d) := fun _ _ _ _ _ => by abel
      exact hsub_add _ _ _ _ _
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add]
    rw [htop12, Matrix.zero_mul, Matrix.zero_mul, add_zero, h11, hbot, hHHinv]
  let U_sub : Matrix (Fin 23) (Fin 23) ℤ[X] := U_blk.reindex finSumFinEquiv finSumFinEquiv
  let V_sub : Matrix (Fin 23) (Fin 23) ℤ[X] := V_blk.reindex finSumFinEquiv finSumFinEquiv
  have hU_sub_det : U_sub.det = 1 := by
    change ((Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ[X]) (-(Bp * H_inv)) 0
      (1 : Matrix (Fin 19) (Fin 19) ℤ[X])).reindex finSumFinEquiv finSumFinEquiv).det = 1
    rw [det_reindex_fromBlocks_zero₂₁_of_det_one _ _ _ Matrix.det_one, Matrix.det_one]
  have hV_sub_det : V_sub.det = 1 := by
    change ((Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℤ[X]) 0 (-(H_inv * Cp)) H_inv).reindex
      finSumFinEquiv finSumFinEquiv).det = 1
    rw [det_reindex_fromBlocks_zero₁₂_of_det_one _ _ _ hHinv_det, Matrix.det_one]
  have hsub_eq : U_sub * ((1 : Matrix (Fin 23) (Fin 23) ℤ[X]) - (Polynomial.X : ℤ[X]) • adj23.map Polynomial.C) * V_sub =
      (Matrix.fromBlocks ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly) 0 0 (1 : Matrix (Fin 19) (Fin 19) ℤ[X])).reindex
        finSumFinEquiv finSumFinEquiv := by
    rw [← hF_eq]
    have hmul1 : U_sub * F_blk.reindex finSumFinEquiv finSumFinEquiv =
        (U_blk * F_blk).reindex finSumFinEquiv finSumFinEquiv := by
      dsimp [U_sub, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
    have hmul2 : (U_blk * F_blk).reindex finSumFinEquiv finSumFinEquiv * V_sub =
        (U_blk * F_blk * V_blk).reindex finSumFinEquiv finSumFinEquiv := by
      dsimp [V_sub, Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _
    rw [hmul1, hmul2, hschur_blk]
  exact ⟨U_sub, V_sub, hU_sub_det, hV_sub_det, hsub_eq⟩

/-- **Two-hub, two-stage 23-vertex Laurent chain certificate (`example_laurent_two_hub_two_stage_order23`)**:
Formalizes the exact 23-vertex two-hub, two-stage example from Section 8 (`verify_laurent_chain.py`):
1. `adj23 : Matrix (Fin 23) (Fin 23) ℤ` is primitive (`adj23 ^ 11 > 0` entrywise).
2. Private-path elimination over `ℤ[X]` produces `U_sub, V_sub ∈ SL_{23}(ℤ[X])` (`det = 1`) with
   `U_sub * (I - X • adj23) * V_sub = (I - W23_poly) ⊕ I_{19}`.
3. Exact left and right Laurent multipliers `L, R ∈ M_4(ℤ[T;T⁻¹])` satisfy
   `L.det = T (-2)`, `R.det = T 2`, and `L * (I - W23_poly)_laur * R = (change23 * pencil23)_laur ⊕ I_2`.
4. `revCharPoly adj23 = pencil23.det`. -/
theorem example_laurent_two_hub_two_stage_order23 :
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
    revCharPoly adj23 = pencil23.det := by
  -- 1. Primitivity of `adj23` (`adj23 ^ 11 > 0`).
  have hprim : IsPrimitiveInt adj23 :=
    ⟨by omega, adj23_nonneg, 11, by omega, adj23_pow11_pos⟩
  -- 2. Private-path elimination over `ℤ[X]`.
  rcases hsub_eq_23 with ⟨U_sub, V_sub, hU_sub_det, hV_sub_det, hsub_eq⟩
  -- 3. Exact 4×4 Laurent multipliers via their pure polynomial forms `L23_poly` and `R23_poly`.
  have htoL_mul : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℤ[X]) (N : Matrix (Fin b) (Fin c) ℤ[X]),
      (M * N).map (Polynomial.toLaurent (R := ℤ)) =
        M.map (Polynomial.toLaurent (R := ℤ)) * N.map (Polynomial.toLaurent (R := ℤ)) := fun M N => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have htoL_det : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]),
      (M.map (Polynomial.toLaurent (R := ℤ))).det = (Polynomial.toLaurent (R := ℤ)) M.det := fun M =>
    (RingHom.map_det (Polynomial.toLaurent (R := ℤ)) M).symm
  have htoL_Xpow : ∀ n : ℕ, (Polynomial.toLaurent (R := ℤ)) (Polynomial.X ^ n) = LaurentPolynomial.T (n : ℤ) := fun n => by
    rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
  have hL23_poly_det : L23_poly.det = Polynomial.X ^ 6 := by
    have hup : L23_poly.IsUpperTriangular := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [L23_poly]
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp [L23_poly]; ring
  have hL23_det : L23_laur.det = LaurentPolynomial.T (-2) := by
    dsimp [L23_laur]
    rw [Matrix.det_smul, Fintype.card_fin, htoL_det,
      hL23_poly_det, htoL_Xpow 6, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    norm_num
  have hR23_det : R23_laur.det = LaurentPolynomial.T 2 := by
    dsimp [R23_laur]
    rw [htoL_det, hR23_poly_det, htoL_Xpow 2]
    norm_num
  have hmap_blk :
      ((Matrix.fromBlocks (change23 * pencil23) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[X])).reindex
        finSumFinEquiv finSumFinEquiv).map (Polynomial.toLaurent (R := ℤ)) =
      (Matrix.fromBlocks
        ((change23 * pencil23).map (Polynomial.toLaurent (R := ℤ))) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])).reindex
        finSumFinEquiv finSumFinEquiv := by
    funext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases (finSumFinEquiv (m := 2) (n := 2)).symm i with i1 | i2 <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).symm j with j1 | j2
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs <;> simp
  have hLR23_eq :
      L23_laur * (((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly).map (Polynomial.toLaurent (R := ℤ))) * R23_laur =
      (Matrix.fromBlocks
        ((change23 * pencil23).map (Polynomial.toLaurent (R := ℤ))) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹])).reindex
        finSumFinEquiv finSumFinEquiv := by
    dsimp only [L23_laur, R23_laur]
    rw [Matrix.smul_mul, Matrix.smul_mul, ← htoL_mul, ← htoL_mul, hLR23_poly_eq, ← hmap_blk]
    have hT0 : LaurentPolynomial.T (-2 : ℤ) * (Polynomial.toLaurent (R := ℤ)) (Polynomial.X ^ 2) =
        (1 : ℤ[T;T⁻¹]) := by
      rw [htoL_Xpow 2, ← LaurentPolynomial.T_add]; norm_num
    funext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [← mul_assoc, hT0, one_mul]
  -- 4. Exact reversed characteristic polynomial `revCharPoly adj23 = pencil23.det`.
  have hrev23 : revCharPoly adj23 = pencil23.det := by
    have hdet1 : revCharPoly adj23 = ((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly).det := by
      have h0 := det_eq_of_unit_mul hU_sub_det hV_sub_det hsub_eq
      exact h0.trans (det_reindex_fromBlocks_zero₁₂_of_det_one _ 0 _ Matrix.det_one)
    have hdet2 := congrArg Matrix.det hLR23_eq
    rw [Matrix.det_mul, Matrix.det_mul, hL23_det, hR23_det, Matrix.det_reindex_self,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hdet2
    have hT_cancel : LaurentPolynomial.T (-2 : ℤ) *
        ((((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly).map (Polynomial.toLaurent (R := ℤ))).det) *
        LaurentPolynomial.T (2 : ℤ) =
        (((1 : Matrix (Fin 4) (Fin 4) ℤ[X]) - W23_poly).map (Polynomial.toLaurent (R := ℤ))).det := by
      rw [mul_comm (LaurentPolynomial.T (-2 : ℤ)), mul_assoc, ← LaurentPolynomial.T_add]
      norm_num
    rw [hT_cancel] at hdet2
    have hch_det_inner : change23.det = 1 := by
      rw [Matrix.det_fin_two]; simp [change23]; ring
    have hmap2 : ((change23 * pencil23).map (Polynomial.toLaurent (R := ℤ))).det =
        (Polynomial.toLaurent (R := ℤ)) pencil23.det := by
      rw [htoL_det, Matrix.det_mul, hch_det_inner, one_mul]
    rw [htoL_det, hmap2] at hdet2
    have hinj : Function.Injective (Polynomial.toLaurent (R := ℤ)) :=
      Polynomial.toLaurent_injective
    exact hdet1.trans (hinj hdet2)
  have hch_det : change23.det = 1 := by
    rw [Matrix.det_fin_two]; simp [change23]; ring
  exact ⟨hprim, adj23_pow11_pos, hch_det, ⟨U_sub, V_sub, hU_sub_det, hV_sub_det, hsub_eq⟩,
    ⟨L23_laur, R23_laur, hL23_det, hR23_det, hLR23_eq⟩, hrev23⟩

end LaurentChain23

end GeneralizedSpectralConjecture
