/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GeneralizedSpectralConjecture.QuadraticDirect

/-!
# Section 8 (Part 2): Concrete Realization Certificates

This file formalizes the explicit realization certificates from Section 8 of the paper:

1. **`example_uniform_family_order31`**: For every `u, v ∈ ℤ` with `u ≥ 3` and `v ≥ 3`, the
   `2 × 2` matrix `B_{u,v} = !![2, u; v, -1]` is realized directly by the explicit canonical
   `31 × 31` primitive integral matrix `fam31Mat u v` (vertex map `fam31VertMap`, shared
   destination-suffix expansion of the `3 × 3` nonnegative bilinear polynomial delay graph `W_fam`
   with column degrees `(10, 10, 11)` and `39, 35, 35, 35` positive terms), strongly shift
   equivalent and shift equivalent over `ℤ` to `B_{u,v}`.
2. **`example_B33_order31_lag29` and `example_B313_order31_lag29`**: On `fam31Mat 3 3` and
   `fam31Mat 3 13`, verify the exact characteristic polynomials, all four explicit lag-29 integer
   shift-equivalence equations (`R_B33, V_B33` and `R_B313, V_B313`), and—for `fam31Mat 3 3`—the
   exact `67` nonzero entries and integral Smith normal form `diag(1^[29], 3, 3)` of `I + A`.
3. **`example_M_order31_from_family`**: By the `SL_2(ℤ)` conjugacy
   `M = H * B_{3,13} * H⁻¹` (`H = !![-3, -1; -2, -1]`), transfers strong shift equivalence and all
   four lag-29 integer shift-equivalence equations directly to `fam31Mat 3 13` for `M = !![3, 5; 7, -2]`.
4. **`example_forward_diag8_J2_order33`**: For `B = diag(8, J_2(-1))`, proves directly on the
   explicit canonical `33 × 33` primitive matrix `fwd33Mat` (vertex map `fwd33VertMap`, column
   degrees `(8, 8, 8, 9)`): exact `102` nonzero entries, exact reversed and ordinary characteristic
   polynomials, integral Smith normal form `diag(1^[31], 9, 0)` of `I + A`, exact rational nullities
   `1` and `2` of `(I + A)^1` and `(I + A)^k` (`k ≥ 2`), all four explicit lag-21 integer
   shift-equivalence equations (`R_fwd33, V_fwd33`), and strong shift equivalence over `ℤ`.
5. **`example_nonfield_Z_sqrt2_half_order20`**: Over the dense nonfield real subring
   `S = ℤ[√2, 1/2] ⊂ ℝ` (`¬ IsField`), constructs a primitive `20 × 20` matrix `A` similar over `S`
   to `nonfield_B ⊕ J_3(0)` (`det P = 2^28` via a denominator-cleared PLU identity over `ℤ[√2]`),
   certifies exact complex generalized-eigenspace nullities `3, 4, 4, ...` (Jordan block lengths
   `2, 1, 1`) for both `nonfield_B` and `A`, strong shift equivalence, lag-3 shift equivalence, and
   exact first seven power traces `0, 12√2, 3, 24, 0, 3 + 24√2, 14`.
6. **`example_laurent_two_hub_two_stage_order23`**: On the explicit `23 × 23` primitive integral
   matrix `adj23` (`adj23 ^ 11 > 0`, `change23.det = 1`), certifies private-path `SL_{23}(ℤ[X])`
   elimination to `I - W23_poly`, exact Laurent multipliers `L, R` (`det = T(-2), T(2)`), and
   `revCharPoly adj23 = pencil23.det`.
-/

open scoped Polynomial Matrix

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

private lemma elemPoly_expandMat_of_elemPoly_pad {m : ℕ}
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X])
    (B : Matrix (Fin m) (Fin m) ℤ)
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hin : ∀ u, ∃ v, W v u ≠ 0)
    {U_w V_w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ[X]}
    (hU_w : IsElemPoly U_w) (hV_w : IsElemPoly V_w)
    (hUV_w : U_w * (1 - W) * V_w =
      padId (k := 1) ((1 : Matrix (Fin m) (Fin m) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C)) :
    ∃ (hmN : m ≤ expandOrder W) (U V : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) ℤ[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) ℤ[X]) -
            (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C) * V =
        (Matrix.fromBlocks
          ((1 : Matrix (Fin m) (Fin m) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C)
          0 0 (1 : Matrix (Fin (expandOrder W - m)) (Fin (expandOrder W - m)) ℤ[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN))) := by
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
  refine ⟨hmN, U_w_pad * U₁, V₁ * V_w_pad, hU_comb, hV_comb, ?_⟩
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
  let e2 : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN))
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
  rcases elemPoly_expandMat_of_elemPoly_pad W B h0 hin hU_w hV_w hUV_w with
    ⟨hmN, U, V, hU, hV, hUV⟩
  have hsz : expandOrder W + 0 = m + (expandOrder W - m) := (Nat.add_sub_of_le hmN).symm
  refine strongShiftEquivalent_of_elemPolyEquiv hsz hU hV ?_
  have hLHS_id : ((Matrix.fromBlocks
      ((1 : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) ℤ[X]) -
        (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C)
      0 0 (1 : Matrix (Fin 0) (Fin 0) ℤ[X])).reindex finSumFinEquiv finSumFinEquiv) =
      (1 : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) ℤ[X]) -
        (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C := by
    funext i j
    have hi : (finSumFinEquiv (m := expandOrder W) (n := 0)).symm i = Sum.inl i := by
      apply (finSumFinEquiv (m := expandOrder W) (n := 0)).injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; exact Fin.ext (by simp)
    have hj : (finSumFinEquiv (m := expandOrder W) (n := 0)).symm j = Sum.inl j := by
      apply (finSumFinEquiv (m := expandOrder W) (n := 0)).injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; exact Fin.ext (by simp)
    simp [Matrix.reindex_apply, hi, hj]
  rw [hLHS_id]
  exact hUV

-- General verified list-based helpers for fast pure-kernel matrix checks (zero `._unsafe_rec`)
private def matOfList (m n : ℕ) (rows : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (rows.getD i.val []).getD j.val 0

private def natMatOfList (m n : ℕ) (rows : List (List ℕ)) : Matrix (Fin m) (Fin n) ℕ :=
  Matrix.of fun i j => (rows.getD i.val []).getD j.val 0

private lemma matMul_eq_of_bool {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) (C : Matrix (Fin m) (Fin n) ℤ)
    (h : ((List.finRange m).all fun i => (List.finRange n).all fun j =>
      decide (((List.finRange k).map fun r => A i r * B r j).sum = C i j)) = true) :
    A * B = C := by
  funext i j
  rw [Matrix.mul_apply, Fin.sum_univ_def]
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact of_decide_eq_true hj

private lemma matMul_eq_matMul_of_bool {m k₁ k₂ n : ℕ}
    (A₁ : Matrix (Fin m) (Fin k₁) ℤ) (B₁ : Matrix (Fin k₁) (Fin n) ℤ)
    (A₂ : Matrix (Fin m) (Fin k₂) ℤ) (B₂ : Matrix (Fin k₂) (Fin n) ℤ)
    (h : ((List.finRange m).all fun i => (List.finRange n).all fun j =>
      decide (((List.finRange k₁).map fun r => A₁ i r * B₁ r j).sum =
              ((List.finRange k₂).map fun r => A₂ i r * B₂ r j).sum)) = true) :
    A₁ * B₁ = A₂ * B₂ := by
  funext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_def, Fin.sum_univ_def]
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact of_decide_eq_true hj

/-- General Cayley–Hamilton lag-`d` identity: if `A ∈ M_n(ℤ)`, `B ∈ M_m(ℤ)` with `d = n - m`,
`A R = R B`, `V A = B V`, `V R = B^d`, `det B ≠ 0`, and `charpoly A = X^d * charpoly B`,
then `R * V = A ^ d` over `ℤ`. -/
private lemma map_mul_rect {m k n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin k) (Fin n) R) :
    A.map f * B.map f = (A * B).map f := by
  funext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

private lemma map_pow_sq {m : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) (d : ℕ) :
    (A.map f) ^ d = (A ^ d).map f := by
  induction d with
  | zero =>
    funext i j
    by_cases h : i = j <;> simp [h]
  | succ d ih =>
    rw [pow_succ, pow_succ, ih, map_mul_rect]

private lemma mul_eq_pow_of_charpoly_lag {n m d : ℕ} (hnm : m + d = n)
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (R : Matrix (Fin n) (Fin m) ℤ) (V : Matrix (Fin m) (Fin n) ℤ)
    (hAR : A * R = R * B) (hVA : V * A = B * V) (hVR : V * R = B ^ d)
    (hBdet : B.det ≠ 0) (hchar : A.charpoly = Polynomial.X ^ d * B.charpoly) :
    R * V = A ^ d := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map f
  let BQ : Matrix (Fin m) (Fin m) ℚ := B.map f
  let RQ : Matrix (Fin n) (Fin m) ℚ := R.map f
  let VQ : Matrix (Fin m) (Fin n) ℚ := V.map f
  have hARQ : AQ * RQ = RQ * BQ := by
    dsimp only [AQ, RQ, BQ]; rw [map_mul_rect, map_mul_rect, hAR]
  have hVAQ : VQ * AQ = BQ * VQ := by
    dsimp only [VQ, AQ, BQ]; rw [map_mul_rect, map_mul_rect, hVA]
  have hVRQ : VQ * RQ = BQ ^ d := by
    dsimp only [VQ, RQ, BQ]; rw [map_mul_rect, map_pow_sq, hVR]
  have hBdetQ : BQ.det ≠ 0 := by
    rw [show BQ = f.mapMatrix B from rfl, ← RingHom.map_det]
    dsimp [f]; exact Int.cast_ne_zero.mpr hBdet
  have hBddetQ : (BQ ^ d).det ≠ 0 := by
    rw [Matrix.det_pow]; exact pow_ne_zero d hBdetQ
  have hBd_unit : IsUnit (BQ ^ d) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hBddetQ)
  rcases hBd_unit with ⟨uBd, huBd⟩
  let BdInv : Matrix (Fin m) (Fin m) ℚ := uBd.inv
  have hBd_mul : BQ ^ d * BdInv = 1 := by rw [← huBd]; exact uBd.val_inv
  have hBd_inv_mul : BdInv * BQ ^ d = 1 := by rw [← huBd]; exact uBd.inv_val
  let T : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin AQ
  let W₁ : Submodule ℚ (Fin n → ℚ) := LinearMap.range (Matrix.mulVecLin RQ)
  let W₂ : Submodule ℚ (Fin n → ℚ) := LinearMap.ker (Matrix.mulVecLin VQ)
  have hR_inj : Function.Injective (Matrix.mulVecLin RQ) := by
    intro u₁ u₂ h
    have h1 : (VQ * RQ) *ᵥ u₁ = (VQ * RQ) *ᵥ u₂ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec VQ) h
    rw [hVRQ] at h1
    have h2 := congrArg (Matrix.mulVec BdInv) h1
    simpa only [Matrix.mulVec_mulVec, hBd_inv_mul, Matrix.one_mulVec] using h2
  have hcompl : IsCompl W₁ W₂ := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨u, rfl⟩ hx2
      have h1 : (BQ ^ d) *ᵥ u = 0 := by
        rw [← hVRQ, ← Matrix.mulVec_mulVec]
        exact hx2
      have hu : u = 0 := by
        have h2 := congrArg (Matrix.mulVec BdInv) h1
        simpa only [Matrix.mulVec_mulVec, hBd_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using h2
      simp [hu]
    · rw [codisjoint_iff_le_sup]
      intro x _
      let u := BdInv *ᵥ (VQ *ᵥ x)
      let y := x - RQ *ᵥ u
      have hx : x = RQ *ᵥ u + y := by dsimp [y]; abel
      rw [hx]
      refine Submodule.add_mem_sup ⟨u, rfl⟩ ?_
      change VQ *ᵥ (x - RQ *ᵥ u) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hVRQ]
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hBd_mul, Matrix.one_mulVec, sub_self]
  have hW₂_inv : ∀ y ∈ W₂, T y ∈ W₂ := by
    intro y hy
    change VQ *ᵥ (AQ *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, hVAQ, ← Matrix.mulVec_mulVec]
    have hy0 : VQ *ᵥ y = 0 := hy
    rw [hy0, Matrix.mulVec_zero]
  have hfin_W₁ : Module.finrank ℚ W₁ = m := by
    rw [LinearMap.finrank_range_of_inj hR_inj, Module.finrank_pi, Fintype.card_fin]
  have hfin_W₂ : Module.finrank ℚ W₂ = d := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [Module.finrank_pi, Fintype.card_fin, hfin_W₁] at hsum
    omega
  let eW₁ : (Fin m → ℚ) ≃ₗ[ℚ] W₁ := LinearEquiv.ofInjective (Matrix.mulVecLin RQ) hR_inj
  let b₁ : Module.Basis (Fin m) ℚ W₁ := (Pi.basisFun ℚ (Fin m)).map eW₁
  let b₂ : Module.Basis (Fin d) ℚ W₂ :=
    (Module.finBasis ℚ W₂).reindex (finCongr hfin_W₂)
  let eProd : (W₁ × W₂) ≃ₗ[ℚ] (Fin n → ℚ) := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  let b : Module.Basis (Fin m ⊕ Fin d) ℚ (Fin n → ℚ) := (b₁.prod b₂).map eProd
  let T_W₂ : W₂ →ₗ[ℚ] W₂ := T.restrict hW₂_inv
  let CQ : Matrix (Fin d) (Fin d) ℚ := LinearMap.toMatrix b₂ b₂ T_W₂
  have hmat_T : LinearMap.toMatrix b b T = Matrix.fromBlocks BQ 0 0 CQ := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    cases j with
    | inl k₁ =>
      have hbk_all : ∀ r : Fin m, b (Sum.inl r) = RQ *ᵥ Pi.single r 1 := fun r => by
        simp [b, b₁, eW₁, eProd, Pi.basisFun_apply]
        exact Matrix.mulVec_single_one RQ r
      have hTbk : T (b (Sum.inl k₁)) = ∑ r : Fin m, BQ r k₁ • b (Sum.inl r) := by
        rw [hbk_all k₁]
        have h1 : AQ *ᵥ (RQ *ᵥ Pi.single k₁ 1) = RQ *ᵥ (BQ *ᵥ Pi.single k₁ 1) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hARQ]
        change AQ *ᵥ (RQ *ᵥ Pi.single k₁ 1) = _
        rw [h1]
        have h2 : BQ *ᵥ Pi.single k₁ 1 = ∑ r : Fin m, BQ r k₁ • Pi.single r (1 : ℚ) := by
          funext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [h2, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.mulVec_smul, hbk_all r]
      rw [hTbk, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self]
      cases i with
      | inl i₁ => simp [Finsupp.single_apply, Matrix.fromBlocks_apply₁₁]
      | inr i₂ => simp [Matrix.fromBlocks_apply₂₁]
    | inr k₂ =>
      have hbk : b (Sum.inr k₂) = (b₂ k₂ : Fin n → ℚ) := by simp [b, eProd]
      have hTbk : T (b (Sum.inr k₂)) = ∑ r : Fin d, CQ r k₂ • b (Sum.inr r) := by
        rw [hbk]
        have h1 : (T_W₂ (b₂ k₂) : Fin n → ℚ) = T (b₂ k₂ : Fin n → ℚ) := rfl
        rw [← h1]
        have h2 : T_W₂ (b₂ k₂) = ∑ r : Fin d, CQ r k₂ • b₂ r := by
          have := (b₂.sum_repr (T_W₂ (b₂ k₂))).symm
          convert this using 2 with r
          rw [← LinearMap.toMatrix_apply b₂ b₂ T_W₂ r k₂]
        rw [h2, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [b, eProd]
      rw [hTbk, map_sum]
      simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self]
      cases i with
      | inl i₁ => simp [Matrix.fromBlocks_apply₁₂]
      | inr i₂ => simp [Finsupp.single_apply, Matrix.fromBlocks_apply₂₂]
  have hchar_AQ : AQ.charpoly = BQ.charpoly * CQ.charpoly := by
    have h1 : AQ.charpoly = T.charpoly := by
      have htoM : LinearMap.toMatrix (Pi.basisFun ℚ (Fin n)) (Pi.basisFun ℚ (Fin n)) T = AQ := by
        apply Matrix.ext
        intro i j
        rw [LinearMap.toMatrix_apply]
        simp [T]
      rw [← htoM, LinearMap.charpoly_toMatrix]
    have h2 : T.charpoly = (LinearMap.toMatrix b b T).charpoly :=
      (LinearMap.charpoly_toMatrix T b).symm
    rw [h1, h2, hmat_T, Matrix.charpoly_fromBlocks_zero₁₂]
  have hchar_AQ2 : AQ.charpoly = Polynomial.X ^ d * BQ.charpoly := by
    have hm1 : AQ.charpoly = A.charpoly.map f := Matrix.charpoly_map A f
    have hm2 : BQ.charpoly = B.charpoly.map f := Matrix.charpoly_map B f
    rw [hm1, hchar, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← hm2]
  have hchar_CQ : CQ.charpoly = Polynomial.X ^ d := by
    have hEq : BQ.charpoly * CQ.charpoly = BQ.charpoly * Polynomial.X ^ d := by
      rw [← hchar_AQ, hchar_AQ2, mul_comm]
    exact mul_left_cancel₀ BQ.charpoly_monic.ne_zero hEq
  have hCQ_nil : CQ ^ d = 0 := by
    have hch := Matrix.aeval_self_charpoly CQ
    rw [hchar_CQ, map_pow, Polynomial.aeval_X] at hch
    exact hch
  have hTW₂_nil : T_W₂ ^ d = 0 := by
    have h1 : ∀ r : ℕ, LinearMap.toMatrix b₂ b₂ (T_W₂ ^ r) = CQ ^ r := by
      intro r
      induction r with
      | zero => simp [LinearMap.toMatrix_one]
      | succ r ih =>
        rw [pow_succ, pow_succ, LinearMap.toMatrix_mul b₂, ih]
    have hd := h1 d
    rw [hCQ_nil] at hd
    exact (LinearMap.toMatrix b₂ b₂).injective (by rw [hd, map_zero])
  have hAQ_on_W₂ : ∀ y ∈ W₂, (AQ ^ d) *ᵥ y = 0 := by
    intro y hy
    have hpow : ∀ k : ℕ, ((T_W₂ ^ k) ⟨y, hy⟩ : Fin n → ℚ) = (AQ ^ k) *ᵥ y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply]
        change AQ *ᵥ ((T_W₂ ^ k) ⟨y, hy⟩ : Fin n → ℚ) = (AQ * AQ ^ k) *ᵥ y
        rw [ih, Matrix.mulVec_mulVec]
    have h0 := hpow d
    rw [hTW₂_nil, LinearMap.zero_apply, Submodule.coe_zero] at h0
    exact h0.symm
  have hAQ_on_W₁ : ∀ u : Fin m → ℚ, (AQ ^ d) *ᵥ (RQ *ᵥ u) = (RQ * VQ) *ᵥ (RQ *ᵥ u) := by
    intro u
    have hpowR : AQ ^ d * RQ = RQ * BQ ^ d := by
      have hstep : ∀ k : ℕ, AQ ^ k * RQ = RQ * BQ ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hARQ, Matrix.mul_assoc]
      exact hstep d
    rw [Matrix.mulVec_mulVec, hpowR, ← hVRQ, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hQ_eq : RQ * VQ = AQ ^ d := by
    funext i j
    let x : Fin n → ℚ := Pi.single j 1
    let u := BdInv *ᵥ (VQ *ᵥ x)
    let y := x - RQ *ᵥ u
    have hy : y ∈ W₂ := by
      change VQ *ᵥ (x - RQ *ᵥ u) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hVRQ]
      dsimp [u]
      rw [Matrix.mulVec_mulVec, hBd_mul, Matrix.one_mulVec, sub_self]
    have hx : x = RQ *ᵥ u + y := by dsimp [y]; abel
    have hRV_y : (RQ * VQ) *ᵥ y = 0 := by
      rw [← Matrix.mulVec_mulVec]; have : VQ *ᵥ y = 0 := hy; rw [this, Matrix.mulVec_zero]
    have hvec : (RQ * VQ) *ᵥ x = (AQ ^ d) *ᵥ x := by
      rw [hx, Matrix.mulVec_add, Matrix.mulVec_add, hRV_y, hAQ_on_W₂ y hy, hAQ_on_W₁ u]
    have hi := congrFun hvec i
    simpa [x, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  funext i j
  have hij := congrFun (congrFun hQ_eq i) j
  have h1 : (RQ * VQ) i j = ((R * V) i j : ℚ) := by
    dsimp only [RQ, VQ]; rw [map_mul_rect]; rfl
  have h2 : (AQ ^ d) i j = ((A ^ d) i j : ℚ) := by
    dsimp only [AQ]; rw [map_pow_sq]; rfl
  rw [h1, h2] at hij
  exact Int.cast_injective hij

/-- General shift-equivalence preservation of rational generalized-eigenspace nullities at `-1`:
if `A * R = R * B`, `V * A = B * V`, `R * V = A ^ d`, `V * R = B ^ d`, then for every `k`,
`finrank ℚ (ker ((1 + A)^k)) = finrank ℚ (ker ((1 + B)^k))`. -/
private lemma finrank_ker_one_add_pow_of_shiftEquiv {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ)
    (R : Matrix (Fin n) (Fin m) ℤ) (V : Matrix (Fin m) (Fin n) ℤ)
    (hAR : A * R = R * B) (hVA : V * A = B * V) (hRV : R * V = A ^ d) (hVR : V * R = B ^ d)
    (k : ℕ) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + A).map (Int.castRingHom ℚ)) ^ k))) =
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + B).map (Int.castRingHom ℚ)) ^ k))) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  let AQ := A.map f
  let BQ := B.map f
  let RQ := R.map f
  let VQ := V.map f
  have h1A : (1 + A).map f = 1 + AQ := by
    change f.mapMatrix (1 + A) = 1 + f.mapMatrix A; rw [map_add, map_one]
  have h1B : (1 + B).map f = 1 + BQ := by
    change f.mapMatrix (1 + B) = 1 + f.mapMatrix B; rw [map_add, map_one]
  rw [h1A, h1B]
  have hARQ : AQ * RQ = RQ * BQ := by
    dsimp only [AQ, RQ, BQ]; rw [map_mul_rect, map_mul_rect, hAR]
  have hVAQ : VQ * AQ = BQ * VQ := by
    dsimp only [VQ, AQ, BQ]; rw [map_mul_rect, map_mul_rect, hVA]
  have hRVQ : RQ * VQ = AQ ^ d := by
    dsimp only [RQ, VQ, AQ]; rw [map_mul_rect, map_pow_sq, hRV]
  have hVRQ : VQ * RQ = BQ ^ d := by
    dsimp only [VQ, RQ, BQ]; rw [map_mul_rect, map_pow_sq, hVR]
  have h1AR_all : ∀ r : ℕ, (1 + AQ) ^ r * RQ = RQ * (1 + BQ) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc,
        show (1 + AQ) * RQ = RQ * (1 + BQ) by rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hARQ],
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1VA_all : ∀ r : ℕ, (1 + BQ) ^ r * VQ = VQ * (1 + AQ) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc,
        show (1 + BQ) * VQ = VQ * (1 + AQ) by rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, ← hVAQ],
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have h1AR := h1AR_all k
  have h1VA := h1VA_all k
  have hker_inj : ∀ {p : ℕ} (X : Matrix (Fin p) (Fin p) ℚ) (v : Fin p → ℚ),
      (1 + X) ^ k *ᵥ v = 0 → X *ᵥ v = 0 → v = 0 := by
    intro p X v hk hX
    have hpow : ∀ r : ℕ, (1 + X) ^ r *ᵥ v = v := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.add_mulVec, Matrix.one_mulVec, hX, add_zero]
    rw [hpow k] at hk; exact hk
  have hpow_inj : ∀ {p : ℕ} (X : Matrix (Fin p) (Fin p) ℚ) (r : ℕ) (v : Fin p → ℚ),
      (1 + X) ^ k *ᵥ v = 0 → (X ^ r) *ᵥ v = 0 → v = 0 := by
    intro p X r
    induction r with
    | zero => intro v _ h0; simpa using h0
    | succ r ih =>
      intro v hk hsr
      have hcomm : (1 + X) ^ k * X = X * (1 + X) ^ k := by
        have h1 : (1 + X) * X = X * (1 + X) := by rw [add_mul, mul_add, one_mul, mul_one]
        exact Commute.pow_left h1 k
      have hkX : (1 + X) ^ k *ᵥ (X *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hk, Matrix.mulVec_zero]
      have hXr : (X ^ r) *ᵥ (X *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hsr
      exact hker_inj X v hk (ih (X *ᵥ v) hkX hXr)
  let KA := LinearMap.ker (Matrix.mulVecLin ((1 + AQ) ^ k))
  let KB := LinearMap.ker (Matrix.mulVecLin ((1 + BQ) ^ k))
  let mapV : KA →ₗ[ℚ] KB :=
    LinearMap.codRestrict KB ((Matrix.mulVecLin VQ).comp KA.subtype) fun ⟨v, hv⟩ => by
      change (1 + BQ) ^ k *ᵥ (VQ *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, h1VA, ← Matrix.mulVec_mulVec]
      have hv0 : (1 + AQ) ^ k *ᵥ v = 0 := hv
      rw [hv0, Matrix.mulVec_zero]
  let mapR : KB →ₗ[ℚ] KA :=
    LinearMap.codRestrict KA ((Matrix.mulVecLin RQ).comp KB.subtype) fun ⟨v, hv⟩ => by
      change (1 + AQ) ^ k *ᵥ (RQ *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, h1AR, ← Matrix.mulVec_mulVec]
      have hv0 : (1 + BQ) ^ k *ᵥ v = 0 := hv
      rw [hv0, Matrix.mulVec_zero]
  have hV_inj : Function.Injective mapV := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext
    have hsub : VQ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have hAd : (AQ ^ d) *ᵥ (v₁ - v₂) = 0 := by
      rw [← hRVQ, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    have hksub : (1 + AQ) ^ k *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, show (1 + AQ) ^ k *ᵥ v₁ = 0 from hv₁,
        show (1 + AQ) ^ k *ᵥ v₂ = 0 from hv₂, sub_self]
    exact sub_eq_zero.mp (hpow_inj AQ d (v₁ - v₂) hksub hAd)
  have hR_inj : Function.Injective mapR := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext
    have hsub : RQ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact congrArg Subtype.val h
    have hBd : (BQ ^ d) *ᵥ (v₁ - v₂) = 0 := by
      rw [← hVRQ, ← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    have hksub : (1 + BQ) ^ k *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, show (1 + BQ) ^ k *ᵥ v₁ = 0 from hv₁,
        show (1 + BQ) ^ k *ᵥ v₂ = 0 from hv₂, sub_self]
    exact sub_eq_zero.mp (hpow_inj BQ d (v₁ - v₂) hksub hBd)
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hV_inj)
    (LinearMap.finrank_le_finrank_of_injective hR_inj)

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

private def famBilinCoeff (x y : ℤ) (bl : BilinList) (n : ℕ) : ℤ :=
  bl.1.getD n 0 + x * bl.2.1.getD n 0 + y * bl.2.2.1.getD n 0 + x * y * bl.2.2.2.getD n 0

private def famEntryCoeff (x y : ℤ) (u v : Fin 3) (n : ℕ) : ℤ :=
  match u, v with
  | 0, 0 => famBilinCoeff x y famH00 n
  | 0, 1 => famBilinCoeff x y famH01 n
  | 0, 2 => famBilinCoeff x y famE0 n
  | 1, 0 => famBilinCoeff x y famH10 n
  | 1, 1 => famBilinCoeff x y famH11 n
  | 1, 2 => famBilinCoeff x y famE1 n
  | 2, 0 => if n = 1 then 1 else 0
  | 2, 1 => if n = 1 then 1 else 0
  | 2, 2 => if n = 1 then 1 else if n = 2 then 6 else 0

/-- Canonical vertex coordinates `(dest, stepsBeforeDest)` for the `31`-vertex destination-suffix
expansion of `W_fam (u - 3) (v - 3)`: vertices `0, 1, 2` are the two hubs and one stage;
`3..11`, `12..20`, `21..30` are the suffix chains entering destinations `0, 1, 2` (degrees `10, 10, 11`). -/
def fam31VertMap (i : Fin 31) : Fin 3 × ℕ :=
  if h : i.val < 3 then (⟨i.val, h⟩, 0)
  else if i.val < 12 then (0, i.val - 2)
  else if i.val < 21 then (1, i.val - 11)
  else (2, i.val - 20)

private def fam31VertInv (v : Fin 3) (k : ℕ) : Fin 31 :=
  if k = 0 then ⟨v.val, by omega⟩
  else match v with
    | 0 => if h : k < 10 then ⟨k + 2, by omega⟩ else 0
    | 1 => if h : k < 10 then ⟨k + 11, by omega⟩ else 0
    | 2 => if h : k < 11 then ⟨k + 20, by omega⟩ else 0

/-- Explicit `31 × 31` primitive integer representative `fam31Mat u v` of `B_{u,v} = !![2, u; v, -1]`
(`u, v ≥ 3`), using the canonical destination-suffix vertex numbering `fam31VertMap`. -/
def fam31Mat (u v : ℤ) : Matrix (Fin 31) (Fin 31) ℤ :=
  Matrix.of fun i j =>
    let p := fam31VertMap i
    let q := fam31VertMap j
    if p.2 = 0 then famEntryCoeff (u - 3) (v - 3) p.1 q.1 (q.2 + 1)
    else if p.1 = q.1 ∧ q.2 + 1 = p.2 then 1
    else 0

/-- Explicit `31 × 2` integer right intertwiner for the lag-29 shift equivalence `fam31Mat 3 3 ~ B_{3,3}`. -/
def R_B33 : Matrix (Fin 31) (Fin 2) ℤ :=
  matOfList 31 2 [[2094007, 1131932],
   [571963, 404893],
   [1988483, 1292217],
   [499073, 365287],
   [144994, 69695],
   [32189, 26872],
   [10255, 3893],
   [1994, 2089],
   [751, 164],
   [113, 175],
   [58, -1],
   [5, 16],
   [162422, 82373],
   [37231, 29320],
   [11381, 4823],
   [2350, 2227],
   [821, 236],
   [139, 181],
   [62, 5],
   [7, 16],
   [5, -1],
   [533194, 307365],
   [132299, 89532],
   [36445, 19803],
   [8714, 6339],
   [2521, 1224],
   [563, 465],
   [178, 69],
   [35, 36],
   [13, 3],
   [2, 3]]

/-- Explicit `2 × 31` integer left intertwiner for the lag-29 shift equivalence `fam31Mat 3 3 ~ B_{3,3}`. -/
def V_B33 : Matrix (Fin 2) (Fin 31) ℤ :=
  matOfList 2 31 [[5368954031, 5165256106, 1994872428, 18848914273, 45321953104, 144294310121, 360806345248, 1055600455247, 2595529415650, 6685012663078, 13751185506235, 21111892170790, 18063416624, 42295778280, 137792917264, 357182180472, 1057070570393, 2600619923599, 6689033270143, 13751026833583, 21111892170790, 5740685355, 9974362140, 38677788915, 148395772455, 573851450520, 2206204947525, 8518570903245, 32786825326020, 103655508017089, 126669924970872],
   [3368626213, 3242592280, 1248604309, 11489631571, 28213980183, 88296325449, 223694163045, 647165880923, 1605293953855, 4096641054938, 8485728482359, 12782702933879, 11004571729, 26342547078, 84331826362, 221502954480, 648086338067, 1608405740350, 4099073015450, 8485630566202, 12782702933879, 3487408666, 6243021545, 23680064875, 92353301870, 352834015495, 1368720336065, 5249894506510, 20305818203225, 63719157304955, 76695336357861]]

/-- Explicit `31 × 2` integer right intertwiner for the lag-29 shift equivalence `fam31Mat 3 13 ~ B_{3,13}`. -/
def R_B313 : Matrix (Fin 31) (Fin 2) ℤ :=
  matOfList 31 2 [[5546689687, 1268711912],
   [621890353, 363287863],
   [958661633, 482106867],
   [537559623, 343966957],
   [122173904, 22554755],
   [10131359, 7839322],
   [2732745, 358913],
   [180454, 182449],
   [62251, 4304],
   [2883, 4345],
   [1448, -1],
   [35, 106],
   [130356892, 27782813],
   [11988621, 8183050],
   [2887031, 478043],
   [221990, 187927],
   [65001, 7076],
   [3829, 4411],
   [1492, 65],
   [57, 106],
   [35, -1],
   [176245144, 46628565],
   [19083329, 10621422],
   [3833215, 878223],
   [371954, 237639],
   [84421, 15624],
   [7013, 5415],
   [1888, 249],
   [125, 126],
   [43, 3],
   [2, 3]]

/-- Explicit `2 × 31` integer left intertwiner for the lag-29 shift equivalence `fam31Mat 3 13 ~ B_{3,13}`. -/
def V_B313 : Matrix (Fin 2) (Fin 31) ℤ :=
  matOfList 2 31 [[97937656469321, 97412652632776, 376807278038, 757646532668603, 1342967085478044, 5796620508404631, 13120850413828748, 47054831077021837, 120537394459000000, 371409233605536998, 880374169647744525, 1644370035446903240, 754170073020384, 1317965468531480, 5726496698513864, 13074020158835242, 47062028848666273, 120591427991586319, 371457283450211843, 880373953687563183, 1644370035446903240, 2305386006485, 13188254731330, 93876764958305, 634595208942835, 4483542572233340, 30501946138889575, 214327191600456515, 1464906983294929090, 6927530591904368549, 9866216109437973942],
   [187382675669333, 186573858344290, 642859576149, 1085163998855691, 2205847277409493, 8536065933410639, 20742465259669635, 70549804909216013, 186716121401934775, 557608519039425018, 1332608489436976999, 2238106115971077499, 1079147766305649, 2166669534532688, 8436796514326402, 20678847035526190, 70563542576151707, 186793528314401620, 557673826475547450, 1332608108406594682, 2238106115971077499, 3612775462196, 22500085165215, 148947226342075, 1071450718115890, 7178286998140965, 51107766440892455, 345417533364672020, 2440835957441262675, 10235002466243853505, 13428629456249200971]]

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
private lemma coeff_evalBilin (x y : ℤ) (p : BilinList) (n : ℕ) :
    (evalBilin x y p).coeff n = famBilinCoeff x y p n := by
  simp only [evalBilin, famBilinCoeff, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_mkPoly]

private lemma W_fam_coeff (x y : ℤ) (a b : Fin 3) (n : ℕ) :
    (W_fam x y a b).coeff n = famEntryCoeff x y a b n := by
  fin_cases a <;> fin_cases b
  · exact coeff_evalBilin x y famH00 n
  · exact coeff_evalBilin x y famH01 n
  · exact coeff_evalBilin x y famE0 n
  · exact coeff_evalBilin x y famH10 n
  · exact coeff_evalBilin x y famH11 n
  · exact coeff_evalBilin x y famE1 n
  · simp [W_fam, famEntryCoeff, Polynomial.coeff_X, eq_comm]
  · simp [W_fam, famEntryCoeff, Polynomial.coeff_X, eq_comm]
  · by_cases h1 : n = 1 <;> by_cases h2 : n = 2 <;>
      simp [W_fam, famEntryCoeff, Polynomial.coeff_X, Polynomial.coeff_X_pow, h1, h2, eq_comm]

set_option maxHeartbeats 400000 in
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
    IsPrimitiveInt (fam31Mat u v) ∧
    StrongShiftEquivalent (fam31Mat u v) B ∧
    ShiftEquivalent (fam31Mat u v) B := by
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
  -- Match `T * L_e * E_B * R_e` with the 4 exact bilinear polynomials `famTPij` (deg ≤ 12)!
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
  have hdeg_lt : ∀ i : Fin 31, (fam31VertMap i).2 < inDeg W (fam31VertMap i).1 := by
    intro i; fin_cases i <;> simp [fam31VertMap, hin0, hin1, hin2]
  let e31 : ExpandVert W ≃ Fin 31 :=
    { toFun := fun v => fam31VertInv v.1 v.2.val
      invFun := fun i => ⟨(fam31VertMap i).1, ⟨(fam31VertMap i).2, hdeg_lt i⟩⟩
      left_inv := by
        rintro ⟨v, ⟨k, hk⟩⟩
        fin_cases v
        · change k < inDeg W 0 at hk; rw [hin0] at hk; interval_cases k <;> simp [fam31VertInv, fam31VertMap]
        · change k < inDeg W 1 at hk; rw [hin1] at hk; interval_cases k <;> simp [fam31VertInv, fam31VertMap]
        · change k < inDeg W 2 at hk; rw [hin2] at hk; interval_cases k <;> simp [fam31VertInv, fam31VertMap]
      right_inv := fun i => by
        change fam31VertInv (fam31VertMap i).1 (fam31VertMap i).2 = i
        revert i; decide }
  have hW_coeff : ∀ (a b : Fin 3) (n : ℕ), (W a b).coeff n = famEntryCoeff x y a b n :=
    W_fam_coeff x y
  let e_tot : Fin (expandOrder W) ≃ Fin 31 := (expandEquiv W).symm.trans e31
  have hfam_eq : fam31Mat u v = (expandMat W).reindex e_tot e_tot := by
    funext i j
    simp only [fam31Mat, expandMat, e_tot, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, expandMatSigma]
    rw [Equiv.symm_apply_apply (expandEquiv W), Equiv.symm_apply_apply (expandEquiv W)]
    dsimp only [e31]
    change (if (fam31VertMap i).2 = 0 then famEntryCoeff x y (fam31VertMap i).1 (fam31VertMap j).1 ((fam31VertMap j).2 + 1)
      else if (fam31VertMap i).1 = (fam31VertMap j).1 ∧ (fam31VertMap j).2 + 1 = (fam31VertMap i).2 then 1 else 0) =
      (if (fam31VertMap i).2 = 0 then (W (fam31VertMap i).1 (fam31VertMap j).1).coeff ((fam31VertMap j).2 + 1)
      else if (fam31VertMap i).1 = (fam31VertMap j).1 ∧ (fam31VertMap j).2 + 1 = (fam31VertMap i).2 then 1 else 0)
    rw [hW_coeff]
  have hprim_A : IsPrimitiveInt (fam31Mat u v) := by
    rw [hfam_eq]; exact isPrimitiveInt_reindex e_tot hprim_W
  have hSSE_A : StrongShiftEquivalent (fam31Mat u v) B := by
    rw [hfam_eq]; exact (StrongShiftEquivalent.of_equiv e_tot (expandMat W)).symm.trans hSSE_W
  exact ⟨W_fam_c00_support_card, W_fam_c10_support_card, W_fam_c01_support_card, W_fam_c11_support_card,
    W_fam_c00_pos, W_fam_c10_pos, W_fam_c01_pos, W_fam_c11_pos, W_fam_bilinear (u - 3) (v - 3),
    hprim_A, hSSE_A, hSSE_A.toShiftEquivalent⟩

private lemma charpoly_eq_of_revCharPoly_quad {N : ℕ} (hN : 2 ≤ N)
    (A : Matrix (Fin N) (Fin N) ℤ) (k : ℤ)
    (hrev : revCharPoly A = 1 - Polynomial.X - Polynomial.C k * Polynomial.X ^ 2) :
    A.charpoly = Polynomial.X ^ (N - 2) * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C k) := by
  let fC : ℤ →+* ℂ := Int.castRingHom ℂ
  have hfC_inj : Function.Injective fC := Int.cast_injective
  apply Polynomial.map_injective fC hfC_inj
  let AC : Matrix (Fin N) (Fin N) ℂ := A.map fC
  let lhs : ℂ[X] := A.charpoly.map fC
  let rhs : ℂ[X] := (Polynomial.X ^ (N - 2) * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C k)).map fC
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
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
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
      have hrevC : revCharPoly AC = 1 - Polynomial.X - Polynomial.C (k : ℂ) * Polynomial.X ^ 2 := by
        have h1 : revCharPoly AC = (revCharPoly A).map fC := (revCharPoly_map fC A).symm
        rw [h1, hrev]; simp [fC]
      have hlhs_val : lhs.eval z = z ^ N * (1 - z⁻¹ - (k : ℂ) * z⁻¹ ^ 2) := by
        rw [hlhs, hchar_eval, hmat_scale, Matrix.det_smul, Fintype.card_fin, ← hrev_eval, hrevC]
        simp
      have hrhs_val : rhs.eval z = z ^ (N - 2) * (z ^ 2 - z - (k : ℂ)) := by
        dsimp [rhs]; simp [fC]
      rw [hlhs_val, hrhs_val]
      have hpow : z ^ N = z ^ (N - 2) * z ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hN]
      rw [hpow]; field_simp [hz0]
    exact hinf (((lhs - rhs).roots.toFinset.finite_toSet).subset hsub)
  exact sub_eq_zero.mp hdiff_zero

private def B33_snf_L : Matrix (Fin 31) (Fin 31) ℤ := matOfList 31 31 [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,1,-1,0,-5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
  [1,1,-1,0,-5,-1,-35,-29,-244,-383,-1852,-4145,0,-5,0,-32,-29,-244,-386,-1852,-4145,2,4,-4,4,-4,4,-4,4,-4425,-46591],
  [-229608,-229607,229607,1,1148039,229603,8036282,6658598,56024344,87939654,425233780,951723678,0,1148040,-5,7347459,6658601,56024344,88628475,425233780,951723675,-459214,-918428,918428,-918428,918428,-918428,918428,-918428,1016010975,10697660424],
  [1,1,-2,1,-6,0,-36,-28,-245,-382,-1853,-4144,1,-6,1,-33,-28,-245,-385,-1853,-4144,4,8,-8,8,-8,8,-8,8,-4429,-46587]]
private def B33_snf_Li : Matrix (Fin 31) (Fin 31) ℤ := matOfList 31 31 [
  [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,1,-5,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [1,0,-4,4,-177,-111,-1212,-1705,-9024,-19243,-25,5,-163,-114,-1212,-1717,-9024,-19240,8,16,-16,16,-16,16,-16,16,-17700,-227051,229603,1,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,1,-35,-29,-244,-383,-1852,-4145,-5,0,-32,-29,-244,-386,-1852,-4145,2,4,-4,4,-4,4,-4,4,-4425,-46591,-1,0,0],
  [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,1,0,-6,213,139,1457,2087,10877,23387,31,-6,196,142,1457,2102,10877,23384,-12,-24,24,-24,24,-24,24,-24,22129,273638,-229603,-1,1],
  [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]]
private def B33_snf_W : Matrix (Fin 31) (Fin 31) ℤ := matOfList 31 31 [
  [1,0,-5,5,-213,-139,-1457,-2087,-10877,-23387,-30,5,-195,-143,-1456,-2103,-10876,-23385,10,20,-20,20,-20,20,-20,20,-22125,-273642,229602,2,-229587],
  [0,1,0,-6,213,139,1457,2087,10877,23387,30,-5,195,143,1456,2103,10876,23385,-12,-24,24,-24,24,-24,24,-24,22129,273638,-215118,-2,186139],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,-1,1,-1,3621,0,-10862],
  [0,0,1,-1,36,28,245,382,1853,4144,5,0,32,29,244,386,1852,4145,-2,-4,4,-4,4,-4,4,-4,4425,46591,1,1,229587],
  [0,0,0,1,-36,-28,-245,-382,-1853,-4144,-5,0,-32,-29,-244,-386,-1852,-4145,2,4,-4,4,-4,4,-4,4,-4425,-46591,-1,-1,-229587],
  [0,0,0,0,1,-1,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,229587],
  [0,0,0,0,0,1,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-229587],
  [0,0,0,0,0,0,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,229587],
  [0,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-229587],
  [0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,229587],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-229587],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,229587],
  [0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,-14485,-1,-186136],
  [0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,14485,1,186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,-14485,-1,-186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,0,0,0,0,0,0,0,0,0,0,14485,1,186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,0,0,0,0,0,0,0,0,0,0,-14485,-1,-186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0,0,0,0,14485,1,186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,0,0,0,0,0,0,0,0,0,0,-14485,-1,-186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,14485,1,186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-14485,-1,-186136],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,-1,1,-3621,0,10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,-1,3621,0,-10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,1,-3621,0,10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-1,3621,0,-10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1,-3621,0,10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,3621,0,-10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,-3621,0,10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,3621,0,-10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-3621,0,10862],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3621,0,-10862]]
private def B33_snf_Wi : Matrix (Fin 31) (Fin 31) ℤ := matOfList 31 31 [
  [1,0,0,5,0,33,32,231,409,1789,4279,15007,5,0,30,33,234,409,1789,4276,15007,0,0,0,0,0,0,0,0,40687,90015],
  [0,1,0,0,6,3,32,42,218,446,1718,0,0,5,2,28,39,221,449,1721,0,0,0,0,0,0,0,0,4421,10329,27],
  [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,-2,0,1,36,64,273,627,2235,5997,15007,5,5,32,61,273,630,2238,5997,15007,-6,0,0,0,0,0,0,4421,51016,90042],
  [0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  [0,0,0,0,0,0,0,0,0,0,0,10862,0,0,0,0,0,0,0,0,10862,0,0,0,0,0,0,0,0,0,43451],
  [0,0,0,0,0,0,0,0,0,0,0,-831334526,0,0,0,0,0,0,0,0,-831334527,0,0,0,0,0,0,0,0,0,-3325567695],
  [0,0,0,0,0,0,0,0,0,0,0,3621,0,0,0,0,0,0,0,0,3621,0,0,0,0,0,0,0,0,0,14485]]
private def B33_snf_T : Matrix (Fin 31) (Fin 31) ℤ := matOfList 31 31 [
  [1,0,0,5,0,33,32,231,409,1789,4279,15007,5,0,30,33,234,409,1789,4276,15007,0,0,0,0,0,0,0,0,40687,90015],
  [0,1,0,0,6,3,32,42,218,446,1718,0,0,5,2,28,39,221,449,1721,0,0,0,0,0,0,0,0,4421,10329,27],
  [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,-2,0,1,36,64,273,627,2235,5997,15007,5,5,32,61,273,630,2238,5997,15007,-6,0,0,0,0,0,0,4421,51016,90042],
  [0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0],
  [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
  [0,0,0,0,0,0,0,0,0,0,0,10862,0,0,0,0,0,0,0,0,10862,0,0,0,0,0,0,0,0,0,43451],
  [0,0,0,0,0,0,0,0,0,0,0,-2494003578,0,0,0,0,0,0,0,0,-2494003581,0,0,0,0,0,0,0,0,0,-9976703085],
  [0,0,0,0,0,0,0,0,0,0,0,10863,0,0,0,0,0,0,0,0,10863,0,0,0,0,0,0,0,0,0,43455]]

private lemma matNnz_eq_of_bool {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : ℕ)
    (h : ((List.finRange n).map fun i =>
      ((List.finRange n).map fun j => if A i j ≠ 0 then (1 : ℕ) else 0).sum).sum = c) :
    (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card = c := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simpa only [Fin.sum_univ_def] using h

private lemma B33_nnz_eq_67 :
    (Finset.univ.filter fun p : Fin 31 × Fin 31 => fam31Mat 3 3 p.1 p.2 ≠ 0).card = 67 :=
  matNnz_eq_of_bool (fam31Mat 3 3) 67 (by decide)

set_option maxHeartbeats 6000000 in
private lemma B33_one_add_snf :
    let D_snf : Matrix (Fin 31) (Fin 31) ℤ :=
      Matrix.diagonal fun i : Fin 31 => if i.val < 29 then (1 : ℤ) else 3
    ∃ U Ui V Vi : Matrix (Fin 31) (Fin 31) ℤ,
      U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧
      U * (1 + fam31Mat 3 3) * V = D_snf := by
  intro D_snf
  have hL : B33_snf_L * B33_snf_Li = 1 := matMul_eq_of_bool _ _ _ (by decide +kernel)
  have hLi : B33_snf_Li * B33_snf_L = 1 := matMul_eq_of_bool _ _ _ (by decide +kernel)
  have hW : B33_snf_W * B33_snf_Wi = 1 := matMul_eq_of_bool _ _ _ (by decide +kernel)
  have hWi : B33_snf_Wi * B33_snf_W = 1 := matMul_eq_of_bool _ _ _ (by decide +kernel)
  have hLT : B33_snf_L * (1 + fam31Mat 3 3) = B33_snf_T := matMul_eq_of_bool _ _ _ (by decide +kernel)
  refine ⟨B33_snf_L, B33_snf_Li, B33_snf_W, B33_snf_Wi, hL, hLi, hW, hWi, ?_⟩
  rw [hLT]
  exact matMul_eq_of_bool _ _ _ (by decide +kernel)

/-- **Order-31 lag-29, 67-nnz, and Smith-normal-form certificate for Boyle–Handelman's 1993 matrix `B_{3,3} = !![2, 3; 3, -1]`**:
On the explicit canonical matrix `A = fam31Mat 3 3`, proves primitivity, exact `67` nonzero entries,
exact characteristic polynomial `X^29 * (X^2 - X - 11)`, integral Smith normal form
`diag(1^[29], 3, 3)` of `I + A` over `ℤ`, all four explicit lag-29 integer shift-equivalence
identities with `R_B33, V_B33`, strong shift equivalence, and shift equivalence over `ℤ`. -/
theorem example_B33_order31_lag29 :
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
    ShiftEquivalent A B := by
  intro B A D_snf
  have hfam := example_uniform_family_order31 3 3 (by omega) (by omega)
  have hprim : IsPrimitiveInt A := hfam.2.2.2.2.2.2.2.2.2.1
  have hSSE : StrongShiftEquivalent A B := hfam.2.2.2.2.2.2.2.2.2.2.1
  have hSE : ShiftEquivalent A B := hfam.2.2.2.2.2.2.2.2.2.2.2
  have hrev_B : revCharPoly B = 1 - Polynomial.X - Polynomial.C 11 * Polynomial.X ^ 2 := by
    unfold revCharPoly; rw [Matrix.det_fin_two]; simp [B]; ring
  have hrev_A : revCharPoly A = 1 - Polynomial.X - Polynomial.C 11 * Polynomial.X ^ 2 := by
    rw [shiftEquivalent_revCharPoly_eq_int hSE, hrev_B]
  have hchar_A : A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 11) :=
    charpoly_eq_of_revCharPoly_quad (by omega) A 11 hrev_A
  have hchar_B : B.charpoly = Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 11 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [B]; ring
  have hAR : A * R_B33 = R_B33 * B := matMul_eq_matMul_of_bool A R_B33 R_B33 B (by decide)
  have hVA : V_B33 * A = B * V_B33 := matMul_eq_matMul_of_bool V_B33 A B V_B33 (by decide)
  have hB29 : B ^ 29 = !![70998327508718579, 43889370969436017; 43889370969436017, 27108956539282562] := by
    have h2 : B ^ 2 = B * B := sq B
    have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
    have h8 : B ^ 8 = B ^ 4 * B ^ 4 := by rw [← pow_add]
    have h16 : B ^ 16 = B ^ 8 * B ^ 8 := by rw [← pow_add]
    have h29 : B ^ 29 = B ^ 16 * B ^ 8 * B ^ 4 * B := by simp only [← pow_add, ← pow_succ]
    have v2 : B ^ 2 = !![13, 3; 3, 10] := by rw [h2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v4 : B ^ 4 = !![178, 69; 69, 109] := by rw [h4, v2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v8 : B ^ 8 = !![36445, 19803; 19803, 16642] := by rw [h8, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v16 : B ^ 16 = !![1720396834, 1051281861; 1051281861, 669114973] := by rw [h16, v8]; funext i j; fin_cases i <;> fin_cases j <;> decide
    rw [h29, v16, v8, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
  have hVR : V_B33 * R_B33 = B ^ 29 := by
    rw [hB29]; exact matMul_eq_of_bool V_B33 R_B33 _ (by decide)
  have hBdet : B.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [B]
  have hRV : R_B33 * V_B33 = A ^ 29 :=
    mul_eq_pow_of_charpoly_lag (by omega : 2 + 29 = 31) A B R_B33 V_B33 hAR hVA hVR hBdet
      (by rw [hchar_A, hchar_B])
  exact ⟨hprim, B33_nnz_eq_67, hchar_A, B33_one_add_snf, hAR, hVA, hRV, hVR, hSSE, hSE⟩

/-- **Order-31 lag-29 certificate for `B_{3,13} = !![2, 3; 13, -1]`**:
On the explicit canonical matrix `A = fam31Mat 3 13`, proves primitivity, exact characteristic
polynomial `X^29 * (X^2 - X - 41)`, strong shift equivalence, and all four explicit lag-29
integer shift-equivalence identities with `R_B313, V_B313`. -/
theorem example_B313_order31_lag29 :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 13, -1]
    let A : Matrix (Fin 31) (Fin 31) ℤ := fam31Mat 3 13
    IsPrimitiveInt A ∧
    A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 41) ∧
    A * R_B313 = R_B313 * B ∧
    V_B313 * A = B * V_B313 ∧
    R_B313 * V_B313 = A ^ 29 ∧
    V_B313 * R_B313 = B ^ 29 ∧
    StrongShiftEquivalent A B ∧
    ShiftEquivalent A B := by
  intro B A
  have hfam := example_uniform_family_order31 3 13 (by omega) (by omega)
  have hprim : IsPrimitiveInt A := hfam.2.2.2.2.2.2.2.2.2.1
  have hSSE : StrongShiftEquivalent A B := hfam.2.2.2.2.2.2.2.2.2.2.1
  have hSE : ShiftEquivalent A B := hfam.2.2.2.2.2.2.2.2.2.2.2
  have hrev_B : revCharPoly B = 1 - Polynomial.X - Polynomial.C 41 * Polynomial.X ^ 2 := by
    unfold revCharPoly; rw [Matrix.det_fin_two]; simp [B]; ring
  have hrev_A : revCharPoly A = 1 - Polynomial.X - Polynomial.C 41 * Polynomial.X ^ 2 := by
    rw [shiftEquivalent_revCharPoly_eq_int hSE, hrev_B]
  have hchar_A : A.charpoly = Polynomial.X ^ 29 * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 41) :=
    charpoly_eq_of_revCharPoly_quad (by omega) A 41 hrev_A
  have hchar_B : B.charpoly = Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 41 := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp [B]; ring
  have hAR : A * R_B313 = R_B313 * B := matMul_eq_matMul_of_bool A R_B313 R_B313 B (by decide)
  have hVA : V_B313 * A = B * V_B313 := matMul_eq_matMul_of_bool V_B313 A B V_B313 (by decide)
  have hB29 : B ^ 29 = !![1428989396207689812781109, 550680293583042213734007; 2386281272193182926180697, 878309102624647599047102] := by
    have h2 : B ^ 2 = B * B := sq B
    have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
    have h8 : B ^ 8 = B ^ 4 * B ^ 4 := by rw [← pow_add]
    have h16 : B ^ 16 = B ^ 8 * B ^ 8 := by rw [← pow_add]
    have h29 : B ^ 29 = B ^ 16 * B ^ 8 * B ^ 4 * B := by simp only [← pow_add, ← pow_succ]
    have v2 : B ^ 2 = !![43, 3; 13, 40] := by rw [h2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v4 : B ^ 4 = !![1888, 249; 1079, 1639] := by rw [h4, v2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v8 : B ^ 8 = !![3833215, 878223; 3805633, 2954992] := by rw [h8, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v16 : B ^ 16 = !![18035731666384, 5961559516161; 25833424570031, 12074172150223] := by rw [h16, v8]; funext i j; fin_cases i <;> fin_cases j <;> decide
    rw [h29, v16, v8, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
  have hVR : V_B313 * R_B313 = B ^ 29 := by
    rw [hB29]; exact matMul_eq_of_bool V_B313 R_B313 _ (by decide)
  have hBdet : B.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [B]
  have hRV : R_B313 * V_B313 = A ^ 29 :=
    mul_eq_pow_of_charpoly_lag (by omega : 2 + 29 = 31) A B R_B313 V_B313 hAR hVA hVR hBdet
      (by rw [hchar_A, hchar_B])
  exact ⟨hprim, hchar_A, hAR, hVA, hRV, hVR, hSSE, hSE⟩

/-- **Benchmark `M = !![3, 5; 7, -2]` order-31 realization and lag-29 certificate from the uniform family**:
Conjugating `B_{3,13}` by `H = !![-3, -1; -2, -1] ∈ SL_2(ℤ)` (`H⁻¹ = !![-1, 1; 2, -3]`) transfers
all four lag-29 shift-equivalence identities and strong shift equivalence directly to the explicit
order-31 matrix `fam31Mat 3 13` with `R_M = R_B313 * H⁻¹` and `V_M = H * V_B313`. -/
theorem example_M_order31_from_family :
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
    ShiftEquivalent A M := by
  intro M H Hi A R_M V_M
  rcases example_B313_order31_lag29 with ⟨hprim, hchar, hAR, hVA, hRV, hVR, hSSE, _⟩
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 13, -1]
  have hHHi : H * Hi = 1 := by funext i j; fin_cases i <;> fin_cases j <;> simp [H, Hi]
  have hHiH : Hi * H = 1 := by funext i j; fin_cases i <;> fin_cases j <;> simp [H, Hi]
  let uH : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨H, Hi, hHHi, hHiH⟩
  have hconj : H * B * Hi = M := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [H, Hi, B, M, Matrix.mul_apply, Fin.sum_univ_two]
  have hAR_M : A * R_M = R_M * M := by
    calc A * (R_B313 * Hi) = (A * R_B313) * Hi := by rw [Matrix.mul_assoc]
      _ = (R_B313 * B) * Hi := by rw [hAR]
      _ = R_B313 * (Hi * H) * B * Hi := by rw [hHiH, Matrix.mul_one]
      _ = (R_B313 * Hi) * (H * B * Hi) := by simp only [Matrix.mul_assoc]
      _ = R_M * M := by rw [hconj]
  have hVA_M : V_M * A = M * V_M := by
    calc (H * V_B313) * A = H * (V_B313 * A) := by rw [Matrix.mul_assoc]
      _ = H * (B * V_B313) := by rw [hVA]
      _ = H * B * (Hi * H) * V_B313 := by rw [hHiH, Matrix.mul_one, Matrix.mul_assoc]
      _ = (H * B * Hi) * (H * V_B313) := by simp only [Matrix.mul_assoc]
      _ = M * V_M := by rw [hconj]
  have hRV_M : R_M * V_M = A ^ 29 := by
    calc (R_B313 * Hi) * (H * V_B313) = R_B313 * (Hi * H) * V_B313 := by simp only [Matrix.mul_assoc]
      _ = R_B313 * V_B313 := by rw [hHiH, Matrix.mul_one]
      _ = A ^ 29 := hRV
  have hpowM : ∀ k : ℕ, M ^ k = H * B ^ k * Hi := by
    intro k
    induction k with
    | zero => simp [hHHi]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← hconj]
      calc (H * B ^ k * Hi) * (H * B * Hi) = H * B ^ k * (Hi * H) * B * Hi := by simp only [Matrix.mul_assoc]
        _ = H * (B ^ k * B) * Hi := by rw [hHiH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hVR_M : V_M * R_M = M ^ 29 := by
    calc (H * V_B313) * (R_B313 * Hi) = H * (V_B313 * R_B313) * Hi := by simp only [Matrix.mul_assoc]
      _ = H * B ^ 29 * Hi := by rw [hVR]
      _ = M ^ 29 := (hpowM 29).symm
  have hSSE_M : StrongShiftEquivalent A M :=
    hSSE.trans (hconj ▸ StrongShiftEquivalent.of_conj B uH)
  exact ⟨hHHi, hHiH, hconj, hprim, hchar, hAR_M, hVA_M, hRV_M, hVR_M, hSSE_M, hSSE_M.toShiftEquivalent⟩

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

/-- Canonical vertex coordinates `(dest, stepsBeforeDest)` for the `33`-vertex destination-suffix
expansion of `W_fwd`: vertices `0, 1, 2, 3` are the three hubs and one stage; `4..10`, `11..17`,
`18..24`, `25..32` are the suffix chains entering destinations `0, 1, 2, 3` (degrees `8, 8, 8, 9`). -/
def fwd33VertMap (i : Fin 33) : Fin 4 × ℕ :=
  if h : i.val < 4 then (⟨i.val, h⟩, 0)
  else if i.val < 11 then (0, i.val - 3)
  else if i.val < 18 then (1, i.val - 10)
  else if i.val < 25 then (2, i.val - 17)
  else (3, i.val - 24)

private def fwd33VertInv (v : Fin 4) (k : ℕ) : Fin 33 :=
  if k = 0 then ⟨v.val, by omega⟩
  else match v with
    | 0 => if h : k < 8 then ⟨k + 3, by omega⟩ else 0
    | 1 => if h : k < 8 then ⟨k + 10, by omega⟩ else 0
    | 2 => if h : k < 8 then ⟨k + 17, by omega⟩ else 0
    | 3 => if h : k < 9 then ⟨k + 24, by omega⟩ else 0

/-- Explicit `33 × 33` primitive integer matrix `fwd33Mat` realizing `diag(8, J_2(-1))` with
canonical destination-suffix vertex numbering `fwd33VertMap` and exactly `102` nonzero entries. -/
def fwd33Mat : Matrix (Fin 33) (Fin 33) ℤ :=
  Matrix.of fun i j =>
    let p := fwd33VertMap i
    let q := fwd33VertMap j
    if p.2 = 0 then (fwdListMat p.1 q.1).getD (q.2 + 1) 0
    else if p.1 = q.1 ∧ q.2 + 1 = p.2 then 1
    else 0

/-- Explicit `33 × 3` integer right intertwiner for the lag-21 shift equivalence `fwd33Mat ~ diag(8, J_2(-1))`. -/
def R_fwd33 : Matrix (Fin 33) (Fin 3) ℤ :=
  matOfList 33 3 [[591396864, -1, 9],
   [98566144, 1, -10],
   [98566144, 0, 1],
   [134217728, 0, 0],
   [73924608, 1, -8],
   [9240576, -1, 7],
   [1155072, 1, -6],
   [144384, -1, 5],
   [18048, 1, -4],
   [2256, -1, 3],
   [282, 1, -2],
   [12320768, -1, 9],
   [1540096, 1, -8],
   [192512, -1, 7],
   [24064, 1, -6],
   [3008, -1, 5],
   [376, 1, -4],
   [47, -1, 3],
   [12320768, 0, -1],
   [1540096, 0, 1],
   [192512, 0, -1],
   [24064, 0, 1],
   [3008, 0, -1],
   [376, 0, 1],
   [47, 0, -1],
   [16777216, 0, 0],
   [2097152, 0, 0],
   [262144, 0, 0],
   [32768, 0, 0],
   [4096, 0, 0],
   [512, 0, 0],
   [64, 0, 0],
   [8, 0, 0]]

/-- Explicit `3 × 33` integer left intertwiner for the lag-21 shift equivalence `fwd33Mat ~ diag(8, J_2(-1))`. -/
def V_fwd33 : Matrix (Fin 3) (Fin 33) ℤ :=
  matOfList 3 33 [[6545211392, 6662651904, 6679429120, 28388053, 26152457515, 77560457560, 208506538688, 510344713728, 1163241107456, 2163752665088, 28635299840, 27091981611, 78413998424, 208537995968, 510344713728, 1163241107456, 2163752665088, 28635299840, 27226199339, 79470963032, 210331060928, 511347152384, 1164094648320, 2163784122368, 28635299840, 170328318, 1334238491, 10673907928, 85391263424, 683130107392, 5465040859136, 2221939720192, 28666757120],
   [-14, -19, -12, -11666, 11739, -5125, -325, 9178, -9137, 31111, 385, 11745, -5113, -323, 9178, -9137, 31111, 385, 11737, -5111, -306, 9188, -9125, 31113, 385, 28658, 2028, -14708, 27388, -40068, 52748, 31897, 387],
   [3, 4, 3, -6340, 6325, -6388, 6178, -6777, 5245, -9007, -105, 6324, -6391, 6177, -6777, 5245, -9007, -105, 6325, -6391, 6173, -6780, 5242, -9008, -105, 19020, -12680, 12680, -12680, 12680, -12680, -9222, -106]]

private def N_fwd33_r0 : List (List ℤ) :=
  [[-1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [-10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0],
   [3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 0],
   [-2297167872, 3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0],
   [1387872256, -2297167872, 3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, -1, 0, 1, -1, 0, -1, 0, 0, 0],
   [562327552, 1387872256, -2297167872, 3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, -1, 0, 1, -1, 0, -1, 0, 0],
   [-446048384, 562327552, 1387872256, -2297167872, 3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 0, 0, 0, -1, 0, 1, -1, 0, -1, 0],
   [14067536, -446048384, 562327552, 1387872256, -2297167872, 3528982528, 0, -1108525, 18536556888, -13225393766028, 536412576087, 94976005811932, -78603548003900, 48584694390232, 91575649683996, -96368214058208, 173617663245056, -103173707466752, 94497300512768, -38440524185600, -536005836800, 1, 0, 0, -1, 0, 1, -1, 0, -1]]

private def N_fwd33_r1 : List (List ℤ) :=
  [[0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
   [4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
   [-2488598528, 4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
   [1387872256, -2488598528, 4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
   [562327552, 1387872256, -2488598528, 4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
   [-446048384, 562327552, 1387872256, -2488598528, 4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
   [14067536, -446048384, 562327552, 1387872256, -2488598528, 4594335744, 0, 3984798, -1759844646928, 12983027434960, -3708034086736, -50311284094889, 41043672962481, -34800008426436, -58559634467238, 76963625886512, -142434574842752, 93054459958272, -91404952584192, 34510710833152, 482405253120, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
   [-2297167872, 3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
   [1387872256, -2297167872, 3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0]]

private def N_fwd33_r2 : List (List ℤ) :=
  [[559336448, 1387872256, -2297167872, 3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0],
   [-438196736, 559336448, 1387872256, -2297167872, 3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
   [14067536, -438196736, 559336448, 1387872256, -2297167872, 3062890496, 0, -10314763, -1602341108240, 11968432739367, -4174248283615, -52021396422050, 52848746821425, -33059278038106, -25819834567238, 29186824074800, -51557681122176, 10581508846592, 891066007552, 3983413936128, 53600583680, 0, 0, 0, 1, 0, -1, 0, 0, 0],
   [6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, -3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2943246336, 0, -3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-308083712, 2943246336, 0, -3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-405294592, -308083712, 2943246336, 0, -3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [22012656, -405294592, -308083712, 2943246336, 0, -3062890496, 0, 6125780992, 0, 6118342502, -3331412513276, 5069359724249, -538562859042, -3364440698842, 8021427523280, -6596177726592, 2025252719616, 7236563615744, -3876212768768, -53600583680, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]]

private def N_fwd33 : Matrix (Fin 33) (Fin 30) ℤ :=
  Matrix.of fun i j =>
    let row := if i.val < 11 then N_fwd33_r0.getD i.val []
               else if i.val < 22 then N_fwd33_r1.getD (i.val - 11) []
               else N_fwd33_r2.getD (i.val - 22) []
    row.getD j.val 0

private def J_fwd33 : Matrix (Fin 30) (Fin 30) ℤ :=
  Matrix.of fun i j =>
    if (j.val < 20 ∧ i.val = j.val + 1) ∨ (21 ≤ j.val ∧ j.val < 29 ∧ i.val = j.val + 1) then 1 else 0

private def M_fwd33 : Matrix (Fin 33) (Fin 33) ℤ :=
  Matrix.of fun i j =>
    if h : j.val < 3 then R_fwd33 i ⟨j.val, h⟩ else N_fwd33 i ⟨j.val - 3, by omega⟩

private def M_fwd33_inv_mod3 : Matrix (Fin 33) (Fin 33) ℕ :=
  natMatOfList 33 33 [[1, 0, 2, 2, 2, 2, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 2, 1, 2, 1, 2, 1],
   [2, 1, 0, 2, 0, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 2, 2, 0, 1, 2, 0, 2, 1, 0, 2, 2, 0, 1, 2, 0],
   [0, 2, 0, 1, 2, 1, 2, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 2, 1, 2, 1, 2, 0, 1],
   [0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0],
   [0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0],
   [0, 0, 0, 2, 1, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 2, 0, 0],
   [0, 0, 0, 1, 2, 1, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 2, 0],
   [0, 0, 0, 1, 2, 2, 1, 1, 0, 0, 2, 2, 2, 1, 1, 0, 0, 2, 2, 2, 1, 1, 0, 0, 2, 2, 2, 0, 0, 1, 1, 1, 2],
   [1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 1, 2, 0, 2, 1, 2, 1, 2, 0, 0, 1, 2, 0],
   [2, 1, 2, 1, 1, 0, 2, 2, 0, 1, 0, 1, 2, 0, 2, 0, 1, 0, 1, 1, 2, 1, 2, 2, 0, 2, 1, 1, 2, 0, 0, 2, 1],
   [0, 0, 1, 1, 1, 1, 2, 1, 1, 2, 1, 0, 1, 0, 1, 1, 2, 1, 1, 0, 2, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0, 0, 2],
   [2, 2, 0, 1, 0, 0, 2, 1, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0, 0, 1, 2, 1, 1, 1, 1, 2, 2, 1],
   [2, 1, 0, 1, 2, 2, 1, 0, 2, 2, 0, 2, 1, 2, 0, 2, 2, 0, 0, 0, 1, 2, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 1],
   [0, 2, 2, 2, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 1, 1, 1, 2, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1],
   [0, 1, 0, 1, 2, 0, 2, 1, 2, 0, 2, 1, 1, 2, 1, 2, 0, 2, 1, 1, 2, 0, 0, 0, 2, 0, 2, 0, 1, 1, 1, 2, 2],
   [1, 2, 0, 2, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0],
   [0, 2, 1, 2, 2, 0, 2, 0, 2, 2, 1, 0, 2, 2, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 0, 1, 0, 1],
   [2, 0, 1, 2, 2, 1, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 0, 1, 0],
   [0, 2, 1, 2, 0, 2, 0, 1, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2],
   [2, 1, 1, 0, 1, 2, 2, 0, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 2, 0, 1, 2, 1, 0, 1, 2, 1, 2, 2, 1, 1, 0, 1],
   [2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1, 0, 1, 0, 0, 2, 1, 1, 1, 2, 1, 0, 0, 2, 1, 2, 2, 1, 2, 2],
   [0, 0, 2, 2, 0, 0, 1, 1, 1, 2, 0, 2, 2, 0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2],
   [0, 2, 1, 0, 0, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1, 1, 2, 1, 0, 2, 0, 1, 2, 2, 1, 0, 0, 0, 0, 0, 0, 2, 1],
   [2, 1, 0, 1, 0, 2, 1, 0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1, 2, 0, 0, 1, 2, 2, 1, 2, 0, 0, 0, 0, 1, 1],
   [1, 2, 2, 2, 2, 1, 2, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2],
   [0, 1, 1, 1, 0, 2, 0, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 0, 1, 2, 2, 2, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 1],
   [0, 2, 2, 1, 2, 0, 0, 0, 2, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 1, 1, 0, 2, 2, 2, 2, 2, 0, 2, 2],
   [0, 2, 0, 2, 1, 2, 0, 2, 2, 2, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 0],
   [0, 1, 2, 0, 0, 1, 0, 2, 1, 0, 1, 2, 2, 2, 2, 2, 0, 1, 0, 1, 0, 0, 2, 0, 1, 2, 0, 0, 2, 2, 2, 0, 1],
   [2, 2, 2, 1, 0, 2, 0, 0, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 1, 0, 2, 1, 1, 0, 0, 2, 2, 1, 1],
   [1, 0, 1, 1, 0, 1, 0, 2, 2, 2, 0, 0, 2, 0, 2, 1, 2, 1, 0, 2, 1, 1, 0, 1, 0, 2, 0, 1, 0, 0, 2, 2, 1]]

private lemma J_fwd33_pow21 : J_fwd33 ^ 21 = 0 := by
  have hcol : ∀ (k : ℕ) (i j : Fin 30), (J_fwd33 ^ k) i j =
      if (j.val + k < 21 ∧ i.val = j.val + k) ∨ (21 ≤ j.val ∧ j.val + k < 30 ∧ i.val = j.val + k)
      then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply, add_zero]
      by_cases hij : i = j
      · subst hij
        by_cases h1 : i.val < 21
        · simp [h1]
        · simp [h1, show 21 ≤ i.val by omega]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      have hterm : ∀ r : Fin 30, (J_fwd33 ^ k) i r * J_fwd33 r j =
          if ((j.val < 20 ∧ r.val = j.val + 1) ∨ (21 ≤ j.val ∧ j.val < 29 ∧ r.val = j.val + 1)) ∧
             ((r.val + k < 21 ∧ i.val = r.val + k) ∨ (21 ≤ r.val ∧ r.val + k < 30 ∧ i.val = r.val + k))
          then 1 else 0 := fun r => by
        rw [ih i r]; dsimp [J_fwd33]
        by_cases h1 : (j.val < 20 ∧ r.val = j.val + 1) ∨ (21 ≤ j.val ∧ j.val < 29 ∧ r.val = j.val + 1) <;>
          by_cases h2 : (r.val + k < 21 ∧ i.val = r.val + k) ∨ (21 ≤ r.val ∧ r.val + k < 30 ∧ i.val = r.val + k) <;>
          simp [h1, h2]
      simp only [hterm]
      by_cases hj : j.val < 20 ∨ (21 ≤ j.val ∧ j.val < 29)
      · let r₀ : Fin 30 := ⟨j.val + 1, by omega⟩
        rw [Finset.sum_eq_single r₀]
        · rcases hj with hj1 | ⟨hj2a, hj2b⟩
          · dsimp [r₀]; split_ifs <;> omega
          · dsimp [r₀]; split_ifs <;> omega
        · intro r _ hne
          have hne' : r.val ≠ j.val + 1 := fun h => hne (Fin.ext h)
          split_ifs with h
          · rcases h.1 with ⟨_, h1⟩ | ⟨_, _, h2⟩
            · exact absurd h1 hne'
            · exact absurd h2 hne'
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      · rw [Finset.sum_eq_zero]
        · split_ifs <;> omega
        · intro r _
          split_ifs with h
          · omega
          · rfl
  funext i j
  rw [hcol 21 i j]
  simp only [Matrix.zero_apply]
  split_ifs <;> omega

private def M_fwd33_mod3_rows : List (List ℕ) :=
  [[0, 2, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
   [1, 1, 2, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0],
   [0, 2, 1, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 0, 0],
   [0, 2, 2, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 2, 0, 0, 0],
   [0, 1, 2, 1, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 2, 0, 0],
   [0, 2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 2, 0],
   [0, 1, 1, 2, 1, 1, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 2, 1, 2, 1, 1, 1, 0, 0, 2, 0, 1, 2, 0, 2],
   [2, 2, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
   [1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
   [2, 2, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
   [1, 1, 0, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
   [2, 2, 2, 1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
   [1, 1, 2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
   [2, 2, 0, 2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
   [2, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 2, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 1, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0],
   [2, 0, 2, 2, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0],
   [1, 0, 1, 1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0],
   [2, 0, 2, 2, 1, 2, 1, 0, 2, 0, 2, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0],
   [1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]]

private def M_fwd33_inv_cols : List (List ℕ) :=
  [[1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 2, 0, 0, 1, 0, 2, 0, 2, 2, 0, 0, 2, 1, 0, 0, 0, 0, 2, 1],
   [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 2, 1, 2, 2, 0, 2, 1, 1, 0, 2, 1, 2, 1, 2, 2, 1, 2, 0],
   [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 2, 1, 0, 2, 1, 2, 0, 2, 2, 1],
   [2, 2, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 0, 0, 2, 0, 1, 2, 1, 1, 2, 0, 1, 1],
   [2, 0, 2, 2, 0, 0, 1, 1, 2, 2, 1, 1, 1, 0, 2, 0, 2, 0, 2, 2, 0, 1, 0, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0],
   [2, 1, 1, 0, 2, 0, 0, 1, 1, 2, 0, 0, 1, 0, 2, 2, 0, 0, 0, 1, 2, 2, 0, 0, 0, 2, 1, 2, 0, 2, 1, 2, 1],
   [1, 1, 2, 0, 0, 2, 0, 0, 1, 1, 0, 2, 2, 2, 1, 0, 2, 2, 2, 0, 0, 2, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0],
   [0, 2, 0, 0, 0, 0, 2, 0, 0, 1, 1, 2, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 2, 0, 2, 2, 0, 2],
   [1, 2, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2, 2, 1, 2, 2],
   [1, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 1, 2],
   [1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0],
   [0, 0, 0, 2, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 2, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 2, 1, 1, 0, 0, 2, 1, 0],
   [1, 1, 1, 0, 2, 0, 0, 1, 1, 2, 2, 2, 1, 0, 1, 0, 1, 0, 2, 2, 2, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2, 2, 2],
   [1, 2, 0, 0, 0, 2, 0, 0, 1, 1, 2, 0, 0, 2, 2, 1, 2, 2, 2, 0, 1, 2, 1, 0, 2, 0, 1, 1, 0, 0, 2, 2, 0],
   [0, 2, 0, 0, 0, 0, 2, 0, 0, 1, 1, 2, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 0, 2, 2, 2],
   [1, 2, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2, 2, 2, 2, 1],
   [1, 2, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 0, 2, 2, 0, 1, 2, 2, 2, 0, 2, 2],
   [1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1, 2, 1],
   [1, 2, 2, 2, 0, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 2, 1, 0, 1, 0, 1, 0, 0, 0, 2, 0],
   [1, 2, 1, 0, 2, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 2, 2, 0, 1, 0, 2, 2, 0, 2, 2, 0, 1, 0, 2],
   [1, 0, 1, 0, 0, 2, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 2, 0, 2, 0, 2, 1, 1, 0, 0, 0, 0, 2, 0, 1, 0, 2, 1],
   [1, 1, 0, 0, 0, 0, 2, 0, 0, 1, 2, 1, 2, 1, 2, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 0, 0, 2, 0, 1, 0, 2, 1],
   [0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 2, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 2, 1, 2, 1, 0, 1, 1, 2, 2, 1, 0],
   [1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1, 1, 2, 2, 0, 0, 1, 2, 0, 0, 1],
   [1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 0, 2, 0, 1, 0, 1, 1, 0, 2, 1, 2, 0, 0, 0, 0, 1, 2, 0],
   [0, 1, 0, 1, 1, 0, 2, 1, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 1, 2, 0, 2, 0, 1, 0, 0, 2, 0, 2, 1, 2],
   [1, 0, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 2, 1, 0, 2, 2, 2, 2, 0, 0, 1, 0],
   [2, 2, 1, 0, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 2, 0, 0, 2, 2, 2, 2, 0, 0, 1],
   [1, 2, 2, 0, 0, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 0, 0, 0, 2, 2, 2, 2, 0, 0],
   [2, 0, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0],
   [1, 1, 2, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 1, 0, 2, 1, 1, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2],
   [2, 2, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 2, 0, 0, 2, 0, 0, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2, 2, 0, 1, 2],
   [1, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 1, 1, 2, 0, 1, 0, 2, 1, 2, 2, 1, 1, 2, 1, 2, 0, 1, 1, 1]]

private def dotNatMod3 (a b : List ℕ) : ℕ :=
  (List.zipWith (· * ·) a b).sum % 3

private lemma dotNatMod3_eq_finRange (a b : List ℕ) (ha : a.length = 33) (hb : b.length = 33) :
    dotNatMod3 a b = ((List.finRange 33).map fun r => a.getD r.val 0 * b.getD r.val 0).sum % 3 := by
  dsimp [dotNatMod3]
  apply congrArg (· % 3)
  apply congrArg List.sum
  have hlen : (List.zipWith (· * ·) a b).length = 33 := by simp [ha, hb]
  apply List.ext_getElem
  · simp [hlen]
  · intro idx h1 h2
    have hidx : idx < 33 := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx < a.length),
      List.getElem?_eq_getElem (by omega : idx < b.length)]

private lemma M_fwd33_det_ne_zero : M_fwd33.det ≠ 0 := by
  let f3 : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  let M3 : Matrix (Fin 33) (Fin 33) (ZMod 3) := M_fwd33.map f3
  let Mi3 : Matrix (Fin 33) (Fin 33) (ZMod 3) := M_fwd33_inv_mod3.map (Nat.castRingHom (ZMod 3))
  have hmod_match : ((List.finRange 33).all fun i => (List.finRange 33).all fun r =>
      decide ((M_fwd33 i r).emod 3 = ((M_fwd33_mod3_rows.getD i.val []).getD r.val 0 : ℤ))) = true := by
    decide
  have hcol_match : ((List.finRange 33).all fun j => (List.finRange 33).all fun r =>
      decide (M_fwd33_inv_mod3 r j = (M_fwd33_inv_cols.getD j.val []).getD r.val 0)) = true := by
    decide
  have hlenA : ((List.finRange 33).all fun i => decide ((M_fwd33_mod3_rows.getD i.val []).length = 33)) = true := by
    decide
  have hlenB : ((List.finRange 33).all fun j => decide ((M_fwd33_inv_cols.getD j.val []).length = 33)) = true := by
    decide
  have hmul_fast : ((List.finRange 33).all fun i => (List.finRange 33).all fun j =>
      decide (dotNatMod3 (M_fwd33_mod3_rows.getD i.val []) (M_fwd33_inv_cols.getD j.val []) =
        if i = j then 1 else 0)) = true := by
    decide
  have hmul3 : M3 * Mi3 = 1 := by
    funext i j
    rw [Matrix.mul_apply, Fin.sum_univ_def]
    have hli : (M_fwd33_mod3_rows.getD i.val []).length = 33 :=
      of_decide_eq_true (List.all_eq_true.mp hlenA i (List.mem_finRange i))
    have hlj : (M_fwd33_inv_cols.getD j.val []).length = 33 :=
      of_decide_eq_true (List.all_eq_true.mp hlenB j (List.mem_finRange j))
    have hdot := of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp hmul_fast i (List.mem_finRange i)) j (List.mem_finRange j))
    rw [dotNatMod3_eq_finRange _ _ hli hlj] at hdot
    have hcastZ : ∀ z : ℤ, f3 (z.emod 3) = f3 z := fun z => by
      have hdiv : 3 * (z / 3) + z.emod 3 = z := Int.mul_ediv_add_emod z 3
      have h1 : f3 (3 * (z / 3) + z.emod 3) = f3 z := by rw [hdiv]
      rw [map_add, map_mul] at h1
      have h3 : f3 3 = 0 := by decide
      rw [h3, zero_mul, zero_add] at h1
      exact h1
    have hcastN : ∀ n : ℕ, ((n % 3 : ℕ) : ZMod 3) = (n : ZMod 3) := fun n => by
      have h1 : ((3 * (n / 3) + n % 3 : ℕ) : ZMod 3) = (n : ZMod 3) := by rw [Nat.div_add_mod]
      push_cast at h1
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul, zero_add] at h1
      exact h1
    have hterm : ∀ r : Fin 33, M3 i r * Mi3 r j =
        ((((M_fwd33_mod3_rows.getD i.val []).getD r.val 0) * ((M_fwd33_inv_cols.getD j.val []).getD r.val 0) : ℕ) : ZMod 3) := by
      intro r
      have hm := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hmod_match i (List.mem_finRange i)) r (List.mem_finRange r))
      have hc := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hcol_match j (List.mem_finRange j)) r (List.mem_finRange r))
      have hM : M3 i r = (((M_fwd33_mod3_rows.getD i.val []).getD r.val 0 : ℕ) : ZMod 3) := by
        dsimp [M3]; rw [← hcastZ, hm]; simp [f3]
      have hMi : Mi3 r j = (((M_fwd33_inv_cols.getD j.val []).getD r.val 0 : ℕ) : ZMod 3) := by
        dsimp [Mi3]; rw [hc]
      rw [hM, hMi, Nat.cast_mul]
    have hsum : ((List.finRange 33).map fun r => M3 i r * Mi3 r j).sum =
        (((((List.finRange 33).map fun r =>
          (M_fwd33_mod3_rows.getD i.val []).getD r.val 0 * (M_fwd33_inv_cols.getD j.val []).getD r.val 0).sum) % 3 : ℕ) : ZMod 3) := by
      rw [hcastN, Nat.cast_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r _
      exact hterm r
    rw [hsum, hdot]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  intro hdet0
  have hdet3 : M3.det * Mi3.det = (1 : ZMod 3) := by
    rw [← Matrix.det_mul, hmul3, Matrix.det_one]
  have hM3det : M3.det = 0 := by
    rw [show M3 = f3.mapMatrix M_fwd33 from rfl, ← RingHom.map_det, hdet0, map_zero]
  rw [hM3det, zero_mul] at hdet3
  exact absurd hdet3 (by decide)

private def pL_snf : Equiv.Perm (Fin 33) :=
  { toFun := fun i =>
      if h0 : i.val = 0 then ⟨31, by omega⟩
      else if h1 : i.val = 1 then ⟨0, by omega⟩
      else if h2 : i.val = 2 then ⟨32, by omega⟩
      else ⟨i.val - 2, by omega⟩
    invFun := fun i =>
      if h31 : i.val = 31 then ⟨0, by omega⟩
      else if h0 : i.val = 0 then ⟨1, by omega⟩
      else if h32 : i.val = 32 then ⟨2, by omega⟩
      else ⟨i.val + 2, by omega⟩
    left_inv := by decide
    right_inv := by decide }

private def pR_snf : Equiv.Perm (Fin 33) :=
  { toFun := fun j =>
      if h0 : j.val = 0 then ⟨31, by omega⟩
      else if h1 : j.val = 1 then ⟨32, by omega⟩
      else if h2 : j.val = 2 then ⟨0, by omega⟩
      else ⟨j.val - 2, by omega⟩
    invFun := fun j =>
      if h31 : j.val = 31 then ⟨0, by omega⟩
      else if h32 : j.val = 32 then ⟨1, by omega⟩
      else if h0 : j.val = 0 then ⟨2, by omega⟩
      else ⟨j.val + 2, by omega⟩
    left_inv := by decide
    right_inv := by decide }

private lemma W_fwd_eq_mkPoly (u v : Fin 4) : W_fwd u v = mkPoly (fwdListMat u v) := by
  fin_cases u <;> fin_cases v <;>
    first | (simp [W_fwd, fwdListMat, mkPoly]; done) | (simp [W_fwd, fwdListMat, mkPoly]; ring)

private lemma fwd33_B_null1 :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin ((1 + !![(8 : ℤ), 0, 0; 0, -1, 1; 0, 0, -1]).map (Int.castRingHom ℚ)))) = 1 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, 0, 0; 0, -1, 1; 0, 0, -1]
  have hkerB : LinearMap.ker (Matrix.mulVecLin ((1 + B).map (Int.castRingHom ℚ))) =
      Submodule.span ℚ ({Pi.single (1 : Fin 3) (1 : ℚ)} : Set (Fin 3 → ℚ)) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B] at h0 h1
      have hv0 : v 0 = 0 := h0.resolve_left (by norm_num)
      refine ⟨v 1, ?_⟩
      funext i; fin_cases i <;> simp [hv0, h1]
    · rintro ⟨c, rfl⟩
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B]
  rw [hkerB, finrank_span_singleton]
  intro h0; exact absurd (congrFun h0 1) (by simp)

private lemma fwd33_B_null2 (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + !![(8 : ℤ), 0, 0; 0, -1, 1; 0, 0, -1]).map (Int.castRingHom ℚ)) ^ k))) = 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, 0, 0; 0, -1, 1; 0, 0, -1]
  have hB1 : (1 + B).map (Int.castRingHom ℚ) = !![(9 : ℚ), 0, 0; 0, 0, 1; 0, 0, 0] := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB2 : ((1 + B).map (Int.castRingHom ℚ)) ^ 2 = !![(9 : ℚ) ^ 2, 0, 0; 0, 0, 0; 0, 0, 0] := by
    rw [sq, hB1]; funext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hBpow : ((1 + B).map (Int.castRingHom ℚ)) ^ k = !![(9 : ℚ) ^ k, 0, 0; 0, 0, 0; 0, 0, 0] := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => simpa using hB2
    | succ m ih =>
      rw [← add_assoc, pow_succ, ih, hB1]
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
  change Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + B).map (Int.castRingHom ℚ)) ^ k))) = 2
  rw [hBpow]
  have hkerB2 : LinearMap.ker (Matrix.mulVecLin (!![(9 : ℚ) ^ k, 0, 0; 0, 0, 0; 0, 0, 0])) =
      Submodule.span ℚ (Set.range fun j : Fin 2 => Pi.single (j.succ : Fin 3) (1 : ℚ)) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      have h0 := congrFun hv 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
      have hv0 : v 0 = 0 := h0
      have hdecomp : v = v 1 • Pi.single (1 : Fin 3) (1 : ℚ) + v 2 • Pi.single (2 : Fin 3) (1 : ℚ) := by
        funext i; fin_cases i <;> simp [hv0]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        fin_cases j <;> (funext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      · simp
      · intro x y _ _ hx hy; rw [Matrix.mulVec_add, hx, hy, add_zero]
      · intro c x _ hx; rw [Matrix.mulVec_smul, hx, smul_zero]
  rw [hkerB2, finrank_span_eq_card]
  · simp
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrFun hg j.succ
    fin_cases j <;> simpa [Fin.sum_univ_two] using h

set_option maxHeartbeats 800000 in
/-- **Forward order-33 certificate for `B = diag(8, J_2(-1))` (`example_forward_diag8_J2_order33`)**:
Directly on the explicit canonical destination-suffix matrix `fwd33Mat`, proves primitivity,
exact `102` nonzero entries, reversed and ordinary characteristic polynomials, Smith normal form
`diag(1^[31], 9, 0)` of `I + fwd33Mat` over `ℤ`, exact rational nullities `1` and `2` of
`(I + fwd33Mat)^1` and `(I + fwd33Mat)^k` (`k ≥ 2`), all four explicit lag-21 integer
shift-equivalence identities with `R_fwd33, V_fwd33`, and strong shift equivalence over `ℤ`. -/
theorem example_forward_diag8_J2_order33 :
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
    ShiftEquivalent A B := by
  intro B A D_snf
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
  have hdeg_lt33 : ∀ i : Fin 33, (fwd33VertMap i).2 < inDeg W_fwd (fwd33VertMap i).1 := by
    intro i; fin_cases i <;> simp [fwd33VertMap, hin0, hin1, hin2, hin3]
  let e33 : ExpandVert W_fwd ≃ Fin 33 :=
    { toFun := fun v => fwd33VertInv v.1 v.2.val
      invFun := fun i => ⟨(fwd33VertMap i).1, ⟨(fwd33VertMap i).2, hdeg_lt33 i⟩⟩
      left_inv := by
        rintro ⟨v, ⟨k, hk⟩⟩
        fin_cases v
        · change k < inDeg W_fwd 0 at hk; rw [hin0] at hk; interval_cases k <;> simp [fwd33VertInv, fwd33VertMap]
        · change k < inDeg W_fwd 1 at hk; rw [hin1] at hk; interval_cases k <;> simp [fwd33VertInv, fwd33VertMap]
        · change k < inDeg W_fwd 2 at hk; rw [hin2] at hk; interval_cases k <;> simp [fwd33VertInv, fwd33VertMap]
        · change k < inDeg W_fwd 3 at hk; rw [hin3] at hk; interval_cases k <;> simp [fwd33VertInv, fwd33VertMap]
      right_inv := fun i => by
        change fwd33VertInv (fwd33VertMap i).1 (fwd33VertMap i).2 = i
        revert i; decide }
  let e_tot33 : Fin (expandOrder W_fwd) ≃ Fin 33 := (expandEquiv W_fwd).symm.trans e33
  have hA_reindex : A = (expandMat W_fwd).reindex e_tot33 e_tot33 := by
    funext i j
    simp only [A, fwd33Mat, expandMat, e_tot33, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_trans_apply, Equiv.symm_symm, expandMatSigma]
    rw [Equiv.symm_apply_apply (expandEquiv W_fwd), Equiv.symm_apply_apply (expandEquiv W_fwd)]
    dsimp only [e33]
    change (if (fwd33VertMap i).2 = 0 then (fwdListMat (fwd33VertMap i).1 (fwd33VertMap j).1).getD ((fwd33VertMap j).2 + 1) 0
      else if (fwd33VertMap i).1 = (fwd33VertMap j).1 ∧ (fwd33VertMap j).2 + 1 = (fwd33VertMap i).2 then 1 else 0) =
      (if (fwd33VertMap i).2 = 0 then (W_fwd (fwd33VertMap i).1 (fwd33VertMap j).1).coeff ((fwd33VertMap j).2 + 1)
      else if (fwd33VertMap i).1 = (fwd33VertMap j).1 ∧ (fwd33VertMap j).2 + 1 = (fwd33VertMap i).2 then 1 else 0)
    rw [W_fwd_eq_mkPoly, coeff_mkPoly]
  have hprim_A : IsPrimitiveInt A := by
    rw [hA_reindex]; exact isPrimitiveInt_reindex e_tot33 hprim_W
  have hSSE_A : StrongShiftEquivalent A B := by
    rw [hA_reindex]; exact (StrongShiftEquivalent.of_equiv e_tot33 (expandMat W_fwd)).symm.trans hSSE_W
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
    let e : ExpandVert W_fwd ≃ Fin 33 := e33
    have hA_eq : ∀ p : Fin 33 × Fin 33, A p.1 p.2 = expandMatSigma W_fwd (e.symm p.1) (e.symm p.2) := by
      intro p
      have := congrFun (congrFun hA_reindex p.1) p.2
      simpa [expandMat, e_tot33, e, Matrix.reindex_apply, Matrix.submatrix_apply] using this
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
  -- Smith normal form of `1 + A` over `ℤ`: evaluate `IsElemPoly` equivalence at `X = -1` and permute!
  have hSNF_A : ∃ U Ui V Vi : Matrix (Fin 33) (Fin 33) ℤ,
      U * Ui = 1 ∧ Ui * U = 1 ∧ V * Vi = 1 ∧ Vi * V = 1 ∧ U * (1 + A) * V = D_snf := by
    rcases elemPoly_expandMat_of_elemPoly_pad W_fwd B hW_eval0 hW_in hU_w hV_w hUV_w with
      ⟨hmN, Up, Vp, hUp, hVp, hUVp⟩
    rcases hUp.exists_inv with ⟨Upi, _, hUp_r, hUp_l⟩
    rcases hVp.exists_inv with ⟨Vpi, _, hVp_r, hVp_l⟩
    let ev : ℤ[X] →+* ℤ := Polynomial.evalRingHom (-1)
    let U0 : Matrix (Fin 33) (Fin 33) ℤ := (Up.map ev).reindex (finCongr hord) e_tot33
    let U0i : Matrix (Fin 33) (Fin 33) ℤ := (Upi.map ev).reindex e_tot33 (finCongr hord)
    let V0 : Matrix (Fin 33) (Fin 33) ℤ := (Vp.map ev).reindex e_tot33 (finCongr hord)
    let V0i : Matrix (Fin 33) (Fin 33) ℤ := (Vpi.map ev).reindex (finCongr hord) e_tot33
    have hre_mul : ∀ {n₁ n₂ n₃ m₁ m₂ m₃ : ℕ}
        (e₁ : Fin n₁ ≃ Fin m₁) (e₂ : Fin n₂ ≃ Fin m₂) (e₃ : Fin n₃ ≃ Fin m₃)
        (M₁ : Matrix (Fin n₁) (Fin n₂) ℤ) (M₂ : Matrix (Fin n₂) (Fin n₃) ℤ),
        M₁.reindex e₁ e₂ * M₂.reindex e₂ e₃ = (M₁ * M₂).reindex e₁ e₃ := fun e₁ e₂ e₃ M₁ M₂ => by
      funext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e₂.symm fun r => M₁ (e₁.symm i) r * M₂ r (e₃.symm j)
    have hU0_r : U0 * U0i = 1 := by
      dsimp only [U0, U0i]; rw [hre_mul]
      have hmul : Up.map ev * Upi.map ev = 1 := by
        change ev.mapMatrix Up * ev.mapMatrix Upi = 1; rw [← map_mul, hUp_r, map_one]
      rw [hmul]; funext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hU0_l : U0i * U0 = 1 := by
      dsimp only [U0, U0i]; rw [hre_mul]
      have hmul : Upi.map ev * Up.map ev = 1 := by
        change ev.mapMatrix Upi * ev.mapMatrix Up = 1; rw [← map_mul, hUp_l, map_one]
      rw [hmul]; funext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hV0_r : V0 * V0i = 1 := by
      dsimp only [V0, V0i]; rw [hre_mul]
      have hmul : Vp.map ev * Vpi.map ev = 1 := by
        change ev.mapMatrix Vp * ev.mapMatrix Vpi = 1; rw [← map_mul, hVp_r, map_one]
      rw [hmul]; funext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hV0_l : V0i * V0 = 1 := by
      dsimp only [V0, V0i]; rw [hre_mul]
      have hmul : Vpi.map ev * Vp.map ev = 1 := by
        change ev.mapMatrix Vpi * ev.mapMatrix Vp = 1; rw [← map_mul, hVp_l, map_one]
      rw [hmul]; funext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
    have hev_eq : U0 * (1 + A) * V0 =
        Matrix.of fun i j : Fin 33 =>
          if i.val = 0 ∧ j.val = 0 then 9
          else if i.val = 1 ∧ j.val = 2 then 1
          else if 3 ≤ i.val ∧ i = j then 1
          else 0 := by
      have h1A_ev : 1 + A = (((1 : Matrix (Fin (expandOrder W_fwd)) (Fin (expandOrder W_fwd)) ℤ[X]) -
          (Polynomial.X : ℤ[X]) • (expandMat W_fwd).map Polynomial.C).map ev).reindex e_tot33 e_tot33 := by
        rw [hA_reindex]; funext i j
        by_cases hij : i = j <;>
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, hij, ev]
      rw [h1A_ev]
      dsimp only [U0, V0]
      rw [hre_mul, hre_mul]
      have hev_prod : Up.map ev *
          ((1 : Matrix (Fin (expandOrder W_fwd)) (Fin (expandOrder W_fwd)) ℤ[X]) -
            (Polynomial.X : ℤ[X]) • (expandMat W_fwd).map Polynomial.C).map ev * Vp.map ev =
          ((Matrix.fromBlocks
            ((1 : Matrix (Fin 3) (Fin 3) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C)
            0 0 (1 : Matrix (Fin (expandOrder W_fwd - 3)) (Fin (expandOrder W_fwd - 3)) ℤ[X])).reindex
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN)))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN)))).map ev := by
        change ev.mapMatrix Up * ev.mapMatrix _ * ev.mapMatrix Vp = ev.mapMatrix _
        rw [← map_mul, ← map_mul, hUVp]
      rw [hev_prod]
      funext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply]
      let eBlk := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hmN))
      have he_inv : ∀ r : Fin 33, eBlk.symm ((finCongr hord).symm r) =
          if hr : r.val < 3 then Sum.inl ⟨r.val, hr⟩ else Sum.inr ⟨r.val - 3, by omega⟩ := by
        intro r
        apply eBlk.injective
        rw [Equiv.apply_symm_apply]
        split_ifs with hr
        · simp [eBlk]; exact Fin.ext (by simp)
        · simp [eBlk]; exact Fin.ext (by simp; omega)
      rw [he_inv i, he_inv j]
      by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
      · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sub, map_mul, ev]
        have hijv : (i.val = 0 ∨ i.val = 1 ∨ i.val = 2) ∧ (j.val = 0 ∨ j.val = 1 ∨ j.val = 2) := by omega
        rcases hijv with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> simp [h1, h2, B]
      · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, map_zero]
        split_ifs <;> omega
      · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, map_zero]
        split_ifs <;> omega
      · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp [ev, show 3 ≤ i.val by omega, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
        · have hne : (⟨i.val - 3, by omega⟩ : Fin (expandOrder W_fwd - 3)) ≠ ⟨j.val - 3, by omega⟩ := by
            intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
          simp [hne, hij, ev, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
    let pL : Equiv.Perm (Fin 33) := pL_snf
    let pR : Equiv.Perm (Fin 33) := pR_snf
    let PL : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun i j => if pL j = i then 1 else 0
    let PLi : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun i j => if pL i = j then 1 else 0
    let PR : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun i j => if pR i = j then 1 else 0
    let PRi : Matrix (Fin 33) (Fin 33) ℤ := Matrix.of fun i j => if pR j = i then 1 else 0
    have hPL_r : PL * PLi = 1 := by
      funext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (pL.symm i)]
      · simp [PL, PLi, Matrix.one_apply]
      · intro r _ hr; simp [PL, PLi, show pL r ≠ i from fun h => hr (by rw [← h, Equiv.symm_apply_apply])]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPL_l : PLi * PL = 1 := by
      funext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (pL i)]
      · simp [PL, PLi, Matrix.one_apply, pL.injective.eq_iff, eq_comm]
      · intro r _ hr; simp [PL, PLi, show pL i ≠ r from Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPR_r : PR * PRi = 1 := by
      funext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (pR i)]
      · simp [PR, PRi, Matrix.one_apply, pR.injective.eq_iff, eq_comm]
      · intro r _ hr; simp [PR, PRi, show pR i ≠ r from Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPR_l : PRi * PR = 1 := by
      funext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (pR.symm i)]
      · simp [PR, PRi, Matrix.one_apply]
      · intro r _ hr; simp [PR, PRi, show pR r ≠ i from fun h => hr (by rw [← h, Equiv.symm_apply_apply])]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨PL * U0, U0i * PLi, V0 * PR, PRi * V0i, ?_, ?_, ?_, ?_, ?_⟩
    · calc PL * U0 * (U0i * PLi) = PL * (U0 * U0i) * PLi := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU0_r, Matrix.mul_one, hPL_r]
    · calc U0i * PLi * (PL * U0) = U0i * (PLi * PL) * U0 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPL_l, Matrix.mul_one, hU0_l]
    · calc V0 * PR * (PRi * V0i) = V0 * (PR * PRi) * V0i := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hPR_r, Matrix.mul_one, hV0_r]
    · calc PRi * V0i * (V0 * PR) = PRi * (V0i * V0) * PR := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hV0_l, Matrix.mul_one, hPR_l]
    · calc PL * U0 * (1 + A) * (V0 * PR) = PL * (U0 * (1 + A) * V0) * PR := by simp only [Matrix.mul_assoc]
        _ = D_snf := by
          rw [hev_eq]
          funext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single (pR.symm j)]
          · simp only [PR, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
            rw [Matrix.mul_apply, Finset.sum_eq_single (pL.symm i)]
            · simp only [PL, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
              dsimp [D_snf]
              have hall : ((List.finRange 33).all fun a => (List.finRange 33).all fun b =>
                  decide ((if (pL.symm a).val = 0 ∧ (pR.symm b).val = 0 then (9 : ℤ)
                    else if (pL.symm a).val = 1 ∧ (pR.symm b).val = 2 then 1
                    else if 3 ≤ (pL.symm a).val ∧ pL.symm a = pR.symm b then 1
                    else 0) =
                    (if a = b then (if a.val < 31 then (1 : ℤ) else if a.val = 31 then 9 else 0) else 0))) = true := by
                decide
              have hi' := List.all_eq_true.mp hall i (List.mem_finRange i)
              have hj' := of_decide_eq_true (List.all_eq_true.mp hi' j (List.mem_finRange j))
              simpa [Matrix.diagonal_apply] using hj'
            · intro r _ hr
              simp [PL, show pL r ≠ i from fun h => hr (by rw [← h, Equiv.symm_apply_apply])]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr
            simp [PR, show pR r ≠ j from fun h => hr (by rw [← h, Equiv.symm_apply_apply])]
          · intro h; exact absurd (Finset.mem_univ _) h
  -- Explicit lag-21 integer shift equivalence `A ~ B` via `R_fwd33, V_fwd33` and Krylov basis `N_fwd33`!
  have hAR33 : A * R_fwd33 = R_fwd33 * B := matMul_eq_matMul_of_bool A R_fwd33 R_fwd33 B (by decide)
  have hVA33 : V_fwd33 * A = B * V_fwd33 := matMul_eq_matMul_of_bool V_fwd33 A B V_fwd33 (by decide)
  have hB21 : B ^ 21 = !![9223372036854775808, 0, 0; 0, -1, 21; 0, 0, -1] := by
    have h2 : B ^ 2 = B * B := sq B
    have h4 : B ^ 4 = B ^ 2 * B ^ 2 := by rw [← pow_add]
    have h8 : B ^ 8 = B ^ 4 * B ^ 4 := by rw [← pow_add]
    have h16 : B ^ 16 = B ^ 8 * B ^ 8 := by rw [← pow_add]
    have h21 : B ^ 21 = B ^ 16 * B ^ 4 * B := by simp only [← pow_add, ← pow_succ]
    have v2 : B ^ 2 = !![64, 0, 0; 0, 1, -2; 0, 0, 1] := by rw [h2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v4 : B ^ 4 = !![4096, 0, 0; 0, 1, -4; 0, 0, 1] := by rw [h4, v2]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v8 : B ^ 8 = !![16777216, 0, 0; 0, 1, -8; 0, 0, 1] := by rw [h8, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
    have v16 : B ^ 16 = !![281474976710656, 0, 0; 0, 1, -16; 0, 0, 1] := by rw [h16, v8]; funext i j; fin_cases i <;> fin_cases j <;> decide
    rw [h21, v16, v4]; funext i j; fin_cases i <;> fin_cases j <;> decide
  have hVR33 : V_fwd33 * R_fwd33 = B ^ 21 := by
    rw [hB21]; exact matMul_eq_of_bool V_fwd33 R_fwd33 _ (by decide)
  have hVN33 : V_fwd33 * N_fwd33 = 0 := matMul_eq_of_bool V_fwd33 N_fwd33 0 (by decide)
  have hAN33 : A * N_fwd33 = N_fwd33 * J_fwd33 := by
    have hNJ : ∀ i : Fin 33, ∀ j : Fin 30, (N_fwd33 * J_fwd33) i j =
        if h : (j.val < 20 ∨ (21 ≤ j.val ∧ j.val < 29)) then N_fwd33 i ⟨j.val + 1, by omega⟩ else 0 := by
      intro i j
      rw [Matrix.mul_apply]
      by_cases hj : j.val < 20 ∨ (21 ≤ j.val ∧ j.val < 29)
      · rw [dif_pos hj, Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp [J_fwd33, hj]
        · intro r _ hr
          have hr' : r.val ≠ j.val + 1 := fun h => hr (Fin.ext h)
          simp [J_fwd33, hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hj, Finset.sum_eq_zero]
        intro r _
        have : J_fwd33 r j = 0 := by dsimp [J_fwd33]; split_ifs <;> omega
        rw [this, mul_zero]
    let prev33 : Fin 33 → Fin 33 := fun i =>
      if i.val = 4 then 0
      else if i.val = 11 then 1
      else if i.val = 18 then 2
      else if i.val = 25 then 3
      else ⟨i.val - 1, by omega⟩
    have hA_suffix : ∀ i : Fin 33, 4 ≤ i.val → ∀ r : Fin 33, A i r = if r = prev33 i then 1 else 0 := by
      intro i hi r
      have hall : ((List.finRange 33).all fun a => (List.finRange 33).all fun b =>
          decide (a.val < 4 ∨ A a b = if b = prev33 a then 1 else 0)) = true := by decide
      have h1 := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i)) r (List.mem_finRange r))
      rcases h1 with hlt | heq
      · omega
      · exact heq
    have hAN_top : ((List.finRange 4).all fun i4 => (List.finRange 30).all fun j =>
        decide (((List.finRange 33).map fun r => A ⟨i4.val, by omega⟩ r * N_fwd33 r j).sum =
          if h : (j.val < 20 ∨ (21 ≤ j.val ∧ j.val < 29)) then N_fwd33 ⟨i4.val, by omega⟩ ⟨j.val + 1, by omega⟩ else 0)) = true := by
      decide
    have hAN_bot : ((List.finRange 33).all fun i => (List.finRange 30).all fun j =>
        decide (i.val < 4 ∨ N_fwd33 (prev33 i) j =
          if h : (j.val < 20 ∨ (21 ≤ j.val ∧ j.val < 29)) then N_fwd33 i ⟨j.val + 1, by omega⟩ else 0)) = true := by
      decide
    funext i j
    rw [hNJ i j, Matrix.mul_apply]
    by_cases hi : i.val < 4
    · rw [Fin.sum_univ_def]
      have h1 := of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp hAN_top ⟨i.val, hi⟩ (List.mem_finRange _)) j (List.mem_finRange j))
      exact h1
    · have hi4 : 4 ≤ i.val := by omega
      rw [Finset.sum_eq_single (prev33 i)]
      · rw [hA_suffix i hi4 (prev33 i), if_pos rfl, one_mul]
        have h1 := of_decide_eq_true
          (List.all_eq_true.mp (List.all_eq_true.mp hAN_bot i (List.mem_finRange i)) j (List.mem_finRange j))
        rcases h1 with hlt | heq
        · omega
        · exact heq
      · intro r _ hr; rw [hA_suffix i hi4 r, if_neg hr, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hRV33 : R_fwd33 * V_fwd33 = A ^ 21 := by
    have hApowR : A ^ 21 * R_fwd33 = R_fwd33 * B ^ 21 := by
      have hstep : ∀ k : ℕ, A ^ k * R_fwd33 = R_fwd33 * B ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAR33, Matrix.mul_assoc]
      exact hstep 21
    have hApowN : A ^ 21 * N_fwd33 = 0 := by
      have hstep : ∀ k : ℕ, A ^ k * N_fwd33 = N_fwd33 * J_fwd33 ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAN33, Matrix.mul_assoc]
      rw [hstep 21, J_fwd33_pow21, Matrix.mul_zero]
    have hdiffR : (R_fwd33 * V_fwd33 - A ^ 21) * R_fwd33 = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hVR33, hApowR, sub_self]
    have hdiffN : (R_fwd33 * V_fwd33 - A ^ 21) * N_fwd33 = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hVN33, Matrix.mul_zero, hApowN, sub_self]
    have hdiffM : (R_fwd33 * V_fwd33 - A ^ 21) * M_fwd33 = 0 := by
      funext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      by_cases hj : j.val < 3
      · have hcol : ∀ r : Fin 33, M_fwd33 r j = R_fwd33 r ⟨j.val, hj⟩ := fun r => by simp [M_fwd33, hj]
        simp_rw [hcol]
        simpa [Matrix.mul_apply] using congrFun (congrFun hdiffR i) ⟨j.val, hj⟩
      · have hcol : ∀ r : Fin 33, M_fwd33 r j = N_fwd33 r ⟨j.val - 3, by omega⟩ := fun r => by simp [M_fwd33, hj]
        simp_rw [hcol]
        simpa [Matrix.mul_apply] using congrFun (congrFun hdiffN i) ⟨j.val - 3, by omega⟩
    let fQ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hMQ_unit : IsUnit (M_fwd33.map fQ) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      rw [show M_fwd33.map fQ = fQ.mapMatrix M_fwd33 from rfl, ← RingHom.map_det]
      dsimp [fQ]; exact Int.cast_ne_zero.mpr M_fwd33_det_ne_zero
    rcases hMQ_unit with ⟨uM, huM⟩
    have hQ0 : (R_fwd33 * V_fwd33 - A ^ 21).map fQ = 0 := by
      have h1 : (R_fwd33 * V_fwd33 - A ^ 21).map fQ * M_fwd33.map fQ = 0 := by
        change fQ.mapMatrix (R_fwd33 * V_fwd33 - A ^ 21) * fQ.mapMatrix M_fwd33 = 0
        rw [← map_mul, hdiffM, map_zero]
      calc (R_fwd33 * V_fwd33 - A ^ 21).map fQ
          = (R_fwd33 * V_fwd33 - A ^ 21).map fQ * (uM.val * uM.inv) := by rw [uM.val_inv, Matrix.mul_one]
        _ = ((R_fwd33 * V_fwd33 - A ^ 21).map fQ * M_fwd33.map fQ) * uM.inv := by rw [← Matrix.mul_assoc, huM]
        _ = 0 := by rw [h1, Matrix.zero_mul]
    have hsub0 : R_fwd33 * V_fwd33 - A ^ 21 = 0 := by
      funext i j
      have hij := congrFun (congrFun hQ0 i) j
      exact Int.cast_injective (by simpa [fQ] using hij)
    exact sub_eq_zero.mp hsub0
  -- Exact rational nullities of `(I + A)^1` (nullity 1) and `(I + A)^k` for all `k ≥ 2` (nullity 2)!
  have hnull1 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin ((1 + A).map (Int.castRingHom ℚ)))) = 1 := by
    have htr := finrank_ker_one_add_pow_of_shiftEquiv A B R_fwd33 V_fwd33 hAR33 hVA33 hRV33 hVR33 1
    have hp1 : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin p) ℚ), M ^ 1 = M := fun M => pow_one M
    rw [hp1, hp1] at htr
    rw [htr]
    exact fwd33_B_null1
  have hnull2 : ∀ k : ℕ, 2 ≤ k →
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (((1 + A).map (Int.castRingHom ℚ)) ^ k))) = 2 := by
    intro k hk
    rw [finrank_ker_one_add_pow_of_shiftEquiv A B R_fwd33 V_fwd33 hAR33 hVA33 hRV33 hVR33 k]
    exact fwd33_B_null2 k hk
  exact ⟨hprim_A, hnnz_A, hrev_A, hchar_A, hSNF_A, hnull1, hnull2, hAR33, hVA33, hRV33, hVR33, hSSE_A, hSE_A⟩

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
  -- Exact determinant `(Ps.det : ℝ) = 2 ^ 28` via the `decide`-verified denominator-cleared PLU identity!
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
