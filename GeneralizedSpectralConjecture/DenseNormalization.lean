import Mathlib
import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.SubringDichotomy
import GeneralizedSpectralConjecture.HolomorphicRing

/-!
# Dense-Ring Holomorphic Pencil Normalization (Section 3.1)

This module proves exact elementary equivalence over `DiskRing r S` transforming `I - t B` to
`diag(revCharPoly B, 1, ..., 1)` whenever `S : Subring ℝ` is dense in `ℝ`, `B ∈ M_l(S)` has a
simple positive dominant eigenvalue `ρ` with all other eigenvalues of modulus `≤ σ < ρ`, and
`0 < r < 1 / σ`.
-/

namespace GeneralizedSpectralConjecture

open scoped BigOperators Topology Polynomial Matrix

/-! ### 1. Six-transvection formula for `diag(u, u⁻¹)` and `SL_l(ℝ)` transvection factorization -/

/-- The 3-transvection signed swap `W(i, j; a, b) = E_{ij}(a) E_{ji}(-b) E_{ij}(a)`. -/
def signedSwapElem {R : Type*} [CommRing R] {l : ℕ} (i j : Fin l) (a b : R) :
    Matrix (Fin l) (Fin l) R :=
  Matrix.transvection i j a * Matrix.transvection j i (-b) * Matrix.transvection i j a

lemma signedSwapElem_apply {R : Type*} [CommRing R] {l : ℕ} {i j : Fin l}
    (hij : i ≠ j) {a b : R} (hab : a * b = 1) (r c : Fin l) :
    signedSwapElem i j a b r c =
      if r = i ∧ c = j then a
      else if r = j ∧ c = i then -b
      else if r = c ∧ r ≠ i ∧ r ≠ j then 1
      else 0 := by
  unfold signedSwapElem
  have h1 : ∀ x y : Fin l, (Matrix.transvection i j a * Matrix.transvection j i (-b)) x y =
      (if x = y then 1 else 0) + (if x = i ∧ y = j then a else 0) +
      (if x = j ∧ y = i then -b else 0) + (if x = i ∧ y = i then -(a * b) else 0) := by
    intro x y
    by_cases hxi : x = i
    · subst x
      rw [Matrix.transvection_mul_apply_same]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hyi : y = i
      · subst y; simp [hij, hij.symm]
      · by_cases hyj : y = j
        · subst y; simp [hij, hij.symm]
        · simp [hyi, hyj, Ne.symm hyi, Ne.symm hyj, hij, hij.symm]
    · rw [Matrix.transvection_mul_apply_of_ne i j x y hxi]
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hxj : x = j
      · subst x
        by_cases hyi : y = i
        · subst y; simp [hij, hij.symm]
        · by_cases hyj : y = j
          · subst y; simp [hij, hij.symm]
          · simp [hyi, hyj, Ne.symm hyi, Ne.symm hyj, hij.symm]
      · by_cases hxy : x = y
        · subst y; simp [hxi, hxj, Ne.symm hxj]
        · simp [hxi, hxj, hxy, Ne.symm hxj]
  by_cases hcj : c = j
  · subst c
    rw [Matrix.mul_transvection_apply_same, h1 r j, h1 r i, hab]
    by_cases hri : r = i
    · subst r; simp [hij, hij.symm]
    · by_cases hrj : r = j
      · subst r; simp [hij, hij.symm, hab]
      · simp [hri, hrj, hij, hij.symm]
  · rw [Matrix.mul_transvection_apply_of_ne i j r c hcj, h1 r c, hab]
    by_cases hri : r = i
    · subst r
      by_cases hci : c = i
      · subst c; simp [hij]
      · simp [hci, hcj, Ne.symm hci]
    · by_cases hrj : r = j
      · subst r
        by_cases hci : c = i
        · subst c; simp [hij.symm]
        · simp [hci, hcj, Ne.symm hcj, hij.symm]
      · by_cases hrc : r = c
        · subst c; simp [hri, hrj]
        · simp [hri, hrj, hrc]

/-- **Six-transvection identity** for `diag(u, v)` (`u * v = 1`) over any commutative ring `R`. -/
lemma diagPair_eq_transvections {R : Type*} [CommRing R] {l : ℕ}
    {i j : Fin l} (hij : i ≠ j) {u v : R} (huv : u * v = 1) :
    signedSwapElem i j u v * signedSwapElem i j (-1) (-1) =
      Matrix.diagonal (fun k => if k = i then u else if k = j then v else 1) := by
  refine Matrix.ext fun r c => ?_
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have h1 : (-1 : R) * (-1 : R) = 1 := by ring
  by_cases hri : r = i
  · subst r
    rw [Finset.sum_eq_single j]
    · rw [signedSwapElem_apply hij huv, signedSwapElem_apply hij h1]
      by_cases hci : c = i
      · subst c; simp [hij.symm]
      · simp [hij.symm, hci, Ne.symm hci]
    · intro k _ hkj
      rw [signedSwapElem_apply hij huv]
      simp [hkj, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · by_cases hrj : r = j
    · subst r
      rw [Finset.sum_eq_single i]
      · rw [signedSwapElem_apply hij huv, signedSwapElem_apply hij h1]
        by_cases hcj : c = j
        · subst c; simp [hij, hij.symm]
        · simp [hij, hij.symm, hcj, Ne.symm hcj]
      · intro k _ hki
        rw [signedSwapElem_apply hij huv]
        simp [hij.symm, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single r]
      · rw [signedSwapElem_apply hij huv, signedSwapElem_apply hij h1]
        by_cases hrc : r = c
        · subst c; simp [hri, hrj]
        · simp [hri, hrj, hrc]
      · intro k _ hkr
        rw [signedSwapElem_apply hij huv]
        simp [hri, hrj, Ne.symm hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr

lemma isElemDisk_signedSwap {r : ℝ} {S : Subring ℝ} {l : ℕ}
    {i j : Fin l} (hij : i ≠ j) (a b : DiskRing r S) :
    IsElemDisk r S (signedSwapElem i j a b) :=
  IsElemDisk.mul
    (IsElemDisk.mul (IsElemDisk.transvection i j hij a) (IsElemDisk.transvection j i hij.symm (-b)))
    (IsElemDisk.transvection i j hij a)

lemma isElemDisk_diagPair {r : ℝ} {S : Subring ℝ} {l : ℕ}
    {i j : Fin l} (hij : i ≠ j) {u v : DiskRing r S} (huv : u * v = 1) :
    IsElemDisk r S (Matrix.diagonal (fun k => if k = i then u else if k = j then v else 1)) := by
  rw [← diagPair_eq_transvections hij huv]
  exact IsElemDisk.mul (isElemDisk_signedSwap hij u v) (isElemDisk_signedSwap hij (-1) (-1))

/-- Every matrix `P ∈ SL_l(ℝ)` (`P.det = 1`) is a finite product of `TransvectionStruct`s. -/
lemma exists_transvection_list_of_det_one {l : ℕ} (P : Matrix (Fin l) (Fin l) ℝ) (hP : P.det = 1) :
    ∃ L : List (Matrix.TransvectionStruct (Fin l) ℝ),
      (L.map Matrix.TransvectionStruct.toMatrix).prod = P := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · refine ⟨[], ?_⟩; ext i; exact Fin.elim0 i
  rcases Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec P with ⟨L₁, L₂, D, hdec⟩
  have hDdet : (Matrix.diagonal D).det = 1 := by
    have h1 := congrArg Matrix.det hdec
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, one_mul, mul_one, hP] at h1
    exact h1.symm
  rw [Matrix.det_diagonal] at hDdet
  have hDne : ∀ k : Fin l, D k ≠ 0 := by
    intro k hk
    have h0 : ∏ x : Fin l, D x = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk
    linarith
  let i₀ : Fin l := ⟨0, hl⟩
  let pairList (k : Fin l) (hk : i₀ ≠ k) (u v : ℝ) : List (Matrix.TransvectionStruct (Fin l) ℝ) :=
    [⟨i₀, k, hk, u⟩, ⟨k, i₀, hk.symm, -v⟩, ⟨i₀, k, hk, u⟩,
     ⟨i₀, k, hk, -1⟩, ⟨k, i₀, hk.symm, 1⟩, ⟨i₀, k, hk, -1⟩]
  have hpair_prod : ∀ (k : Fin l) (hk : i₀ ≠ k) (u v : ℝ), u * v = 1 →
      ((pairList k hk u v).map Matrix.TransvectionStruct.toMatrix).prod =
        Matrix.diagonal (fun x => if x = i₀ then u else if x = k then v else 1) := by
    intro k hk u v huv
    rw [← diagPair_eq_transvections hk huv]
    simp [pairList, signedSwapElem, Matrix.TransvectionStruct.toMatrix, Matrix.mul_assoc]
  have hdiag_list : ∀ s : Finset (Fin l), i₀ ∉ s →
      ∃ Ld : List (Matrix.TransvectionStruct (Fin l) ℝ),
        (Ld.map Matrix.TransvectionStruct.toMatrix).prod =
          Matrix.diagonal (fun x => if x = i₀ then (∏ k ∈ s, D k)⁻¹ else if x ∈ s then D x else 1) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨[], ?_⟩
      ext a b; by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    | @insert k s hks ih =>
      have hk_ne : i₀ ≠ k := fun h => hs (h ▸ Finset.mem_insert_self k s)
      have hs' : i₀ ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
      rcases ih hs' with ⟨Ld, hLd⟩
      refine ⟨pairList k hk_ne (D k)⁻¹ (D k) ++ Ld, ?_⟩
      rw [List.map_append, List.prod_append, hpair_prod k hk_ne (D k)⁻¹ (D k) (inv_mul_cancel₀ (hDne k)),
        hLd, Matrix.diagonal_mul_diagonal]
      congr 1; funext x
      by_cases hx0 : x = i₀
      · subst x
        rw [if_pos rfl, if_pos rfl, if_pos rfl, Finset.prod_insert hks, mul_inv]
      · by_cases hxk : x = k
        · subst x
          rw [if_neg hx0, if_pos rfl, if_neg hx0, if_neg hks, mul_one, if_neg hx0, if_pos (Finset.mem_insert_self k s)]
        · rw [if_neg hx0, if_neg hxk, one_mul, if_neg hx0, if_neg hx0]
          by_cases hxs : x ∈ s
          · rw [if_pos hxs, if_pos (Finset.mem_insert_of_mem hxs)]
          · rw [if_neg hxs, if_neg (by simp [hxk, hxs])]
  rcases hdiag_list (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _) with ⟨Ld, hLd⟩
  have hdiag_eq : Matrix.diagonal D = (Ld.map Matrix.TransvectionStruct.toMatrix).prod := by
    rw [hLd]
    congr 1; funext x
    by_cases hx0 : x = i₀
    · subst x
      rw [if_pos rfl]
      have hmul : D i₀ * ∏ k ∈ Finset.univ.erase i₀, D k = 1 := by
        rw [Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i₀), hDdet]
      exact (eq_inv_of_mul_eq_one_left hmul)
    · rw [if_neg hx0, if_pos (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩)]
  refine ⟨L₁ ++ Ld ++ L₂, ?_⟩
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, ← hdiag_eq, ← hdec]

/-! ### 2. Basis extension, block embeddings, and real block-upper-triangularization -/

/-- Given `k ≤ n` linearly independent vectors `v : Fin k → (Fin n → ℝ)`, construct an invertible
matrix `Q : (Matrix (Fin n) (Fin n) ℝ)ˣ` whose first `k` columns are `v 0, ..., v (k - 1)`. -/
lemma exists_unit_matrix_with_first_cols {n k : ℕ} (hk : k ≤ n)
    (v : Fin k → (Fin n → ℝ)) (hv : LinearIndependent ℝ v) :
    ∃ Q : (Matrix (Fin n) (Fin n) ℝ)ˣ,
      ∀ (c : Fin k) (r : Fin n), Q.val r ⟨c.val, by omega⟩ = v c r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨1, fun _ r => Fin.elim0 r⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range v)
  rcases Submodule.exists_isCompl W with ⟨W', hcompl⟩
  let bW' := Module.finBasis ℝ W'
  have hdimW : Module.finrank ℝ W = k := by
    have h1 := finrank_span_eq_card hv; simpa [W] using h1
  have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ W' = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hcompl, Module.finrank_fin_fun]
  have hdimW' : Module.finrank ℝ W' = n - k := by omega
  let w : Fin n → (Fin n → ℝ) := fun i =>
    if h : i.val < k then v ⟨i.val, h⟩
    else (bW' ⟨i.val - k, by omega⟩ : Fin n → ℝ)
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let s₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
    let s₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => ¬ i.val < k)
    have hsplit : ∑ i : Fin n, g i • w i = (∑ i ∈ s₁, g i • w i) + (∑ i ∈ s₂, g i • w i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
    have h1_mem : (∑ i ∈ s₁, g i • w i) ∈ W := by
      refine Submodule.sum_mem W fun i hi => ?_
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      refine Submodule.smul_mem W _ ?_
      dsimp only [w]; rw [dif_pos hlt]
      exact Submodule.subset_span ⟨⟨i.val, hlt⟩, rfl⟩
    have h2_mem : (∑ i ∈ s₂, g i • w i) ∈ W' := by
      refine Submodule.sum_mem W' fun i hi => ?_
      have hge : ¬ i.val < k := (Finset.mem_filter.mp hi).2
      refine Submodule.smul_mem W' _ ?_
      dsimp only [w]; rw [dif_neg hge]
      exact (bW' ⟨i.val - k, by omega⟩).2
    have h1_zero : ∑ i ∈ s₁, g i • w i = 0 := by
      have hneg : -(∑ i ∈ s₁, g i • w i) = ∑ i ∈ s₂, g i • w i := by
        rw [hsplit] at hg; exact neg_eq_of_add_eq_zero_right hg
      have hmem' : ∑ i ∈ s₁, g i • w i ∈ W' := by
        have := Submodule.neg_mem W' (hneg ▸ h2_mem); simpa using this
      exact (Submodule.disjoint_def.mp hcompl.disjoint) _ h1_mem hmem'
    have h2_zero : ∑ i ∈ s₂, g i • w i = 0 := by
      rw [hsplit, h1_zero, zero_add] at hg; exact hg
    intro i
    by_cases hi : i.val < k
    · have hsum_v : ∑ c : Fin k, g ⟨c.val, by omega⟩ • v c = 0 := by
        rw [← h1_zero]
        refine Finset.sum_bij (fun (c : Fin k) _ => (⟨c.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩
        · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg (Fin.val (n := n)) h)
        · intro x hx
          have hxlt : x.val < k := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x.val, hxlt⟩, Finset.mem_univ _, by ext; rfl⟩
        · intro c _; dsimp only [w]; rw [dif_pos c.isLt]
      exact (Fintype.linearIndependent_iff.mp hv (fun c => g ⟨c.val, by omega⟩) hsum_v) ⟨i.val, hi⟩
    · have hsum_w' : ∑ j : Fin (Module.finrank ℝ W'), g ⟨k + j.val, by omega⟩ • bW' j = 0 := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, ← h2_zero]
        refine Finset.sum_bij (fun (j : Fin (Module.finrank ℝ W')) _ => (⟨k + j.val, by omega⟩ : Fin n))
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j₁ _ j₂ _ h
          have hv' : k + j₁.val = k + j₂.val := congrArg (Fin.val (n := n)) h
          exact Fin.ext (by omega)
        · intro x hx
          have hxge : ¬ x.val < k := (Finset.mem_filter.mp hx).2
          exact ⟨⟨x.val - k, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
        · intro j _
          dsimp only [w]; rw [dif_neg (by omega)]
          have hidx : (⟨k + j.val - k, by omega⟩ : Fin (Module.finrank ℝ W')) = j := by ext; dsimp; omega
          rw [hidx]; rfl
      have h0 := (Fintype.linearIndependent_iff.mp bW'.linearIndependent
        (fun j => g ⟨k + j.val, by omega⟩) hsum_w') ⟨i.val - k, by omega⟩
      have hi_eq : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := by ext; dsimp; omega
      simpa [hi_eq] using h0
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hw_li (by simp)
  let e := Pi.basisFun ℝ (Fin n)
  let Q : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e⟩
  refine ⟨Q, fun c r => ?_⟩
  change e.toMatrix b r ⟨c.val, by omega⟩ = v c r
  rw [Module.Basis.toMatrix_apply]
  simp [e, b, w, c.isLt]

/-- Trailing `(n - j) × (n - j)` principal submatrix of `A : Matrix (Fin n) (Fin n) R`. -/
def trailingSubmatrix {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    Matrix (Fin (n - j)) (Fin (n - j)) R :=
  A.submatrix (fun i : Fin (n - j) => ⟨j + i.val, by omega⟩)
    (fun i : Fin (n - j) => ⟨j + i.val, by omega⟩)

/-- Helper: similarity over `ℝ` preserves complex `charpoly`. -/
private lemma charpoly_conj_real {m : ℕ} (Q : (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    ((Q.inv * A * Q.val).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
  let φ := Complex.ofRealHom.mapMatrix (m := Fin m)
  have hmap : ∀ M : Matrix (Fin m) (Fin m) ℝ, M.map Complex.ofReal = φ M := fun _ => rfl
  rw [hmap, hmap, map_mul, map_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    ← map_mul, Q.val_inv, map_one, Matrix.one_mul]

/-- Block-upper-triangular `charpoly` factorization: if `A : Matrix (Fin n) (Fin n) ℂ` has zero
lower-left `(n - k) × k` block (`k ≤ n`), then `A.charpoly = topLeft.charpoly * trailing.charpoly`. -/
lemma charpoly_block_upper_tri {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hzero : ∀ (r : Fin (n - k)) (c : Fin k), A ⟨k + r.val, by omega⟩ ⟨c.val, by omega⟩ = 0) :
    A.charpoly =
      (A.submatrix (fun i : Fin k => ⟨i.val, by omega⟩) (fun i : Fin k => ⟨i.val, by omega⟩)).charpoly *
        (trailingSubmatrix A k).charpoly := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let B : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) ℂ :=
    Matrix.reindex e.symm e.symm A
  have hchar : B.charpoly = A.charpoly := Matrix.charpoly_reindex e.symm A
  rw [← hchar]
  let A₁₁ : Matrix (Fin k) (Fin k) ℂ :=
    A.submatrix (fun i : Fin k => ⟨i.val, by omega⟩) (fun i : Fin k => ⟨i.val, by omega⟩)
  let A₁₂ : Matrix (Fin k) (Fin (n - k)) ℂ :=
    A.submatrix (fun i : Fin k => ⟨i.val, by omega⟩) (fun j : Fin (n - k) => ⟨k + j.val, by omega⟩)
  let A₂₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℂ := trailingSubmatrix A k
  have hB_eq : B = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂ := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [B, A₁₁, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁, finCongr_apply]
        congr 1
      | inr j =>
        simp only [B, A₁₂, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Matrix.fromBlocks_apply₁₂, finCongr_apply]
        congr 1
    | inr i =>
      cases y with
      | inl j =>
        simp only [B, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        exact hzero i j
      | inr j =>
        simp only [B, A₂₂, trailingSubmatrix, e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Equiv.trans_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
          finCongr_apply]
        congr 1
  rw [hB_eq, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Block-diagonal embedding `diag(d • I_k, X)` of size `m` (`k ≤ m`). -/
private def embedDiagBlock {m k : ℕ} (hk : k ≤ m) (d : ℝ)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r c =>
    if hr : r.val < k then (if r = c then d else 0)
    else if hc : c.val < k then 0
    else X ⟨r.val - k, by omega⟩ ⟨c.val - k, by omega⟩

private lemma embedDiagBlock_mul {m k : ℕ} (hk : k ≤ m) (a b : ℝ)
    (X Y : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedDiagBlock hk a X * embedDiagBlock hk b Y = embedDiagBlock hk (a * b) (X * Y) := by
  ext r c
  rw [Matrix.mul_apply]
  by_cases hr : r.val < k
  · rw [Finset.sum_eq_single r]
    · by_cases hrc : r = c
      · subst hrc; simp [embedDiagBlock, hr]
      · simp [embedDiagBlock, hr, hrc]
    · intro x _ hxr; simp [embedDiagBlock, hr, Ne.symm hxr]
    · intro h; exact absurd (Finset.mem_univ r) h
  · by_cases hc : c.val < k
    · rw [show embedDiagBlock hk (a * b) (X * Y) r c = 0 by simp [embedDiagBlock, hr, hc]]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x.val < k <;> simp [embedDiagBlock, hr, hc, hx]
    · simp only [embedDiagBlock, Matrix.of_apply, dif_neg hr, dif_neg hc, Matrix.mul_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin m => ¬ x.val < k)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin m => ¬ ¬ x.val < k),
          (if hx : x.val < k then 0 else X ⟨r.val - k, by omega⟩ ⟨x.val - k, by omega⟩) *
          (if hx' : x.val < k then (if x = c then b else 0) else
            Y ⟨x.val - k, by omega⟩ ⟨c.val - k, by omega⟩) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxl : x.val < k := by simpa using (Finset.mem_filter.mp hx).2
        simp [hxl]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun (x : Fin m) hx => (⟨x.val - k, by
        have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin (m - k))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
        exact Fin.ext (by have := congrArg (Fin.val (n := m - k)) h; dsimp at this; omega)
      · intro j _
        exact ⟨⟨j.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩
      · intro x hx
        have hxl : ¬ x.val < k := (Finset.mem_filter.mp hx).2
        rw [dif_neg hxl, dif_neg hxl]

private lemma embedDiagBlock_one {m k : ℕ} (hk : k ≤ m) :
    embedDiagBlock hk 1 (1 : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) = 1 := by
  ext r c
  by_cases hr : r.val < k
  · by_cases hrc : r = c
    · subst hrc; simp [embedDiagBlock, hr]
    · simp [embedDiagBlock, hr, hrc]
  · by_cases hc : c.val < k
    · have hrc : r ≠ c := fun h => hr (h ▸ hc)
      simp [embedDiagBlock, hr, hc, hrc]
    · by_cases hrc : r = c
      · subst hrc; simp [embedDiagBlock, hr]
      · have hne : (⟨r.val - k, by omega⟩ : Fin (m - k)) ≠ ⟨c.val - k, by omega⟩ := by
          intro h; apply hrc; apply Fin.ext
          have := congrArg (Fin.val (n := m - k)) h; dsimp at this; omega
        simp [embedDiagBlock, hr, hc, hrc, hne]

private lemma embedDiagBlock_det_one {m : ℕ} (hm : 1 ≤ m) (a : ℝ)
    (X : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ) :
    (embedDiagBlock hm a X).det = a * X.det := by
  let e : Fin 1 ⊕ Fin (m - 1) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  rw [← Matrix.det_reindex_self e.symm (embedDiagBlock hm a X)]
  have hblk : Matrix.reindex e.symm e.symm (embedDiagBlock hm a X) =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) => a) 0 0 X := by
    ext x y
    cases x with
    | inl i =>
      have hi : i = 0 := Fin.eq_zero i; subst hi
      cases y with
      | inl j => have hj : j = 0 := Fin.eq_zero j; subst hj; simp [embedDiagBlock, e, Matrix.reindex_apply]
      | inr j =>
        simp only [embedDiagBlock, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, finCongr_apply]
        have hlt : (Fin.cast (Nat.add_sub_of_le hm) (Fin.castAdd (m - 1) (0 : Fin 1))).val < 1 := by simp
        have hne : Fin.cast (Nat.add_sub_of_le hm) (Fin.castAdd (m - 1) (0 : Fin 1)) ≠
            Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd 1 j) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [dif_pos hlt, if_neg hne]
    | inr i =>
      cases y with
      | inl j =>
        have hj : j = 0 := Fin.eq_zero j; subst hj
        simp only [embedDiagBlock, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, finCongr_apply]
        have hnlt : ¬ (Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd 1 i)).val < 1 := by simp
        have hlt : (Fin.cast (Nat.add_sub_of_le hm) (Fin.castAdd (m - 1) (0 : Fin 1))).val < 1 := by simp
        rw [dif_neg hnlt, dif_pos hlt]
      | inr j =>
        simp only [embedDiagBlock, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.trans_apply, finSumFinEquiv_apply_right, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
          finCongr_apply]
        have hi : ¬ (Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd 1 i)).val < 1 := by simp
        have hj : ¬ (Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd 1 j)).val < 1 := by simp
        rw [dif_neg hi, dif_neg hj]
        congr 1 <;> ext <;> simp
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one]
  simp

/-- Bottom-right block action of `diag(d⁻¹ I_k, Q₂⁻¹) * M₁ * diag(d I_k, Q₂)` on indices `≥ k`. -/
private lemma embedDiagBlock_conj_trailing {m k : ℕ} (hk : k ≤ m)
    {d : ℝ} (_hd : d ≠ 0) (Q₂ : (Matrix (Fin (m - k)) (Fin (m - k)) ℝ)ˣ)
    (M₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin (m - k)) :
    (embedDiagBlock hk d⁻¹ Q₂.inv * M₁ * embedDiagBlock hk d Q₂.val)
      ⟨x.val + k, by omega⟩ ⟨y.val + k, by omega⟩ =
      (Q₂.inv * trailingSubmatrix M₁ k * Q₂.val) x y := by
  have hleft : ∀ z : Fin (m - k),
      (embedDiagBlock hk d⁻¹ Q₂.inv * M₁) ⟨x.val + k, by omega⟩ ⟨z.val + k, by omega⟩ =
      (Q₂.inv * trailingSubmatrix M₁ k) x z := by
    intro z
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => ¬ t.val < k)]
    have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ ¬ t.val < k),
        embedDiagBlock hk d⁻¹ Q₂.inv ⟨x.val + k, by omega⟩ t * M₁ t ⟨z.val + k, by omega⟩ = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have htl : t.val < k := by simpa using (Finset.mem_filter.mp ht).2
      simp [embedDiagBlock, htl]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun (t : Fin m) ht => (⟨t.val - k, by
      have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (m - k))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
      exact Fin.ext (by have := congrArg (Fin.val (n := m - k)) h; dsimp at this; omega)
    · intro j _
      exact ⟨⟨j.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩
    · intro t ht
      have htl : ¬ t.val < k := (Finset.mem_filter.mp ht).2
      simp only [embedDiagBlock, Matrix.of_apply, show ¬ x.val + k < k by omega, ↓reduceDIte,
        dif_neg htl, Nat.add_sub_cancel, trailingSubmatrix, Matrix.submatrix_apply]
      have ht_eq : (⟨k + (t.val - k), by omega⟩ : Fin m) = t := by ext; dsimp; omega
      have hz_eq : (⟨k + z.val, by omega⟩ : Fin m) = ⟨z.val + k, by omega⟩ := by ext; dsimp; omega
      rw [ht_eq, hz_eq]
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin m => ¬ t.val < k)]
  have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ ¬ t.val < k),
      (embedDiagBlock hk d⁻¹ Q₂.inv * M₁) ⟨x.val + k, by omega⟩ t *
        embedDiagBlock hk d Q₂.val t ⟨y.val + k, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have htl : t.val < k := by simpa using (Finset.mem_filter.mp ht).2
    have hne : t ≠ ⟨y.val + k, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [embedDiagBlock, htl, hne]
  rw [h0, add_zero]
  refine Finset.sum_bij (fun (t : Fin m) ht => (⟨t.val - k, by
    have := (Finset.mem_filter.mp ht).2; omega⟩ : Fin (m - k))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro t₁ ht₁ t₂ ht₂ h
    have h1 := (Finset.mem_filter.mp ht₁).2; have h2 := (Finset.mem_filter.mp ht₂).2
    exact Fin.ext (by have := congrArg (Fin.val (n := m - k)) h; dsimp at this; omega)
  · intro j _
    exact ⟨⟨j.val + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; simp⟩
  · intro t ht
    have htl : ¬ t.val < k := (Finset.mem_filter.mp ht).2
    have ht_eq : t = ⟨(t.val - k) + k, by omega⟩ := by ext; dsimp; omega
    conv_lhs => rw [ht_eq]
    rw [hleft ⟨t.val - k, by omega⟩]
    simp [embedDiagBlock]

/-- Helper: given a nonzero real eigenvector `u` with eigenvalue `a`, produce `Q₁ ∈ GL_m(ℝ)`
whose conjugation `M₁ = Q₁⁻¹ A Q₁` has first column `(a, 0, ..., 0)ᵀ`. -/
private lemma real_eig_first_col {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin m) (Fin m) ℝ)
    {a : ℝ} {u : Fin m → ℝ} (hu_ne : u ≠ 0) (hu_eig : A *ᵥ u = a • u) :
    ∃ Q₁ : (Matrix (Fin m) (Fin m) ℝ)ˣ,
      ∀ r : Fin m, (Q₁.inv * A * Q₁.val) r ⟨0, hm⟩ = if r.val = 0 then a else 0 := by
  have hli : LinearIndependent ℝ (fun _ : Fin 1 => u) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    exact Fin.eq_zero i ▸ (smul_eq_zero.mp hg).resolve_right hu_ne
  rcases exists_unit_matrix_with_first_cols hm (fun _ : Fin 1 => u) hli with ⟨Q₁, hQ₁⟩
  refine ⟨Q₁, fun r => ?_⟩
  let M₁ := Q₁.inv * A * Q₁.val
  have hQ10 : Q₁.val *ᵥ Pi.single ⟨0, hm⟩ 1 = u := by
    ext x
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp; exact hQ₁ 0 x
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol : M₁ *ᵥ Pi.single ⟨0, hm⟩ 1 = a • Pi.single ⟨0, hm⟩ 1 := by
    calc M₁ *ᵥ Pi.single ⟨0, hm⟩ 1
        = Q₁.inv *ᵥ (A *ᵥ (Q₁.val *ᵥ Pi.single ⟨0, hm⟩ 1)) := by
            dsimp [M₁]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = Q₁.inv *ᵥ (a • u) := by rw [hQ10, hu_eig]
      _ = a • (Q₁.inv *ᵥ (Q₁.val *ᵥ Pi.single ⟨0, hm⟩ 1)) := by rw [Matrix.mulVec_smul, hQ10]
      _ = a • Pi.single ⟨0, hm⟩ 1 := by rw [Matrix.mulVec_mulVec, Q₁.inv_val, Matrix.one_mulVec]
  have hr := congrFun hcol r
  have hlhs : (M₁ *ᵥ Pi.single ⟨0, hm⟩ 1) r = M₁ r ⟨0, hm⟩ := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs] at hr
  change M₁ r ⟨0, hm⟩ = _
  rw [hr]
  by_cases hr0 : r.val = 0
  · have : r = ⟨0, hm⟩ := Fin.ext hr0; subst r; simp
  · have : r ≠ ⟨0, hm⟩ := fun h => hr0 (congrArg Fin.val h)
    simp [hr0, Pi.single_eq_of_ne this]

/-- Helper: given a nonreal complex eigenpair `(lam, v)` (`lam.im ≠ 0`), produce `Q₁ ∈ GL_m(ℝ)`
whose conjugation `M₁ = Q₁⁻¹ A Q₁` has top-left 2×2 block `[[lam.re, lam.im], [-lam.im, lam.re]]`
and zeros below it in the first two columns. -/
private lemma complex_eig_first_two_cols {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {lam : ℂ} (him : lam.im ≠ 0) {v : Fin m → ℂ} (hv_ne : v ≠ 0)
    (hv_eig : (A.map Complex.ofReal) *ᵥ v = lam • v) :
    ∃ (hm2 : 2 ≤ m) (Q₁ : (Matrix (Fin m) (Fin m) ℝ)ˣ),
      (∀ r : Fin m, (Q₁.inv * A * Q₁.val) r ⟨0, by omega⟩ =
        if r.val = 0 then lam.re else if r.val = 1 then -lam.im else 0) ∧
      (∀ r : Fin m, (Q₁.inv * A * Q₁.val) r ⟨1, by omega⟩ =
        if r.val = 0 then lam.im else if r.val = 1 then lam.re else 0) := by
  let AC := A.map Complex.ofReal
  let u₁ : Fin m → ℝ := fun r => (v r).re
  let u₂ : Fin m → ℝ := fun r => (v r).im
  have hAC_re : A *ᵥ u₁ = lam.re • u₁ - lam.im • u₂ := by
    ext r
    have hr := congrArg Complex.re (congrFun hv_eig r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr ⊢
    exact hr
  have hAC_im : A *ᵥ u₂ = lam.im • u₁ + lam.re • u₂ := by
    ext r
    have hr := congrArg Complex.im (congrFun hv_eig r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at hr ⊢
    simpa [add_comm] using hr
  have hu_li : LinearIndependent ℝ (fun c : Fin 2 => if c.val = 0 then u₁ else u₂) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hg
    by_contra hne
    push Not at hne
    rcases hne with ⟨c, hc⟩
    have hex : ∃ (w : Fin m → ℝ) (α : ℂ), w ≠ 0 ∧ α ≠ 0 ∧ v = fun r => α * (w r : ℂ) := by
      by_cases hg0 : g 0 = 0
      · have hg1 : g 1 ≠ 0 := by
          fin_cases c
          · exact absurd hg0 hc
          · dsimp at hc; exact hc
        have hu2 : u₂ = 0 := by
          rw [hg0, zero_smul, zero_add] at hg
          exact (smul_eq_zero.mp hg).resolve_left hg1
        refine ⟨u₁, 1, fun hu1 => hv_ne (funext fun r => Complex.ext (congrFun hu1 r) (congrFun hu2 r)),
          one_ne_zero, funext fun r => ?_⟩
        apply Complex.ext
        · simp [u₁]
        · have h2 : (v r).im = 0 := congrFun hu2 r
          simp [h2]
      · have hu1_eq : u₁ = (-(g 1 / g 0)) • u₂ := by
          have h1 : g 0 • u₁ = -(g 1 • u₂) := eq_neg_of_add_eq_zero_left hg
          ext r
          have hr := congrFun h1 r
          simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hr ⊢
          field_simp [hg0]; linarith
        refine ⟨u₂, Complex.mk (-(g 1 / g 0)) 1, ?_, ?_, funext fun r => ?_⟩
        · intro hu2
          have hu1 : u₁ = 0 := by rw [hu1_eq, hu2, smul_zero]
          exact hv_ne (funext fun r => Complex.ext (congrFun hu1 r) (congrFun hu2 r))
        · intro hα; have := congrArg Complex.im hα; simp at this
        · apply Complex.ext
          · have := congrFun hu1_eq r
            simp only [Pi.smul_apply, smul_eq_mul] at this
            simp [u₁, u₂, this]
          · simp [u₂]
    rcases hex with ⟨w, α, hw_ne, hα_ne, hv_eq⟩
    have hw_eig : AC *ᵥ (fun r => (w r : ℂ)) = lam • (fun r => (w r : ℂ)) := by
      have h1 : α • (AC *ᵥ (fun r => (w r : ℂ))) = α • (lam • (fun r => (w r : ℂ))) := by
        rw [← Matrix.mulVec_smul, smul_comm α lam]
        have hv_smul : α • (fun r => (w r : ℂ)) = v := by ext r; simp [hv_eq]
        rw [hv_smul, hv_eig]
      exact smul_right_injective _ hα_ne h1
    rcases Function.ne_iff.mp hw_ne with ⟨r, hwr⟩
    have hrim := congrArg Complex.im (congrFun hw_eig r)
    simp only [Matrix.mulVec, dotProduct, AC, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero] at hrim
    exact him ((mul_eq_zero.mp hrim.symm).resolve_right hwr)
  have hm2 : 2 ≤ m := by
    have hcard := hu_li.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun] using hcard
  rcases exists_unit_matrix_with_first_cols hm2 (fun c : Fin 2 => if c.val = 0 then u₁ else u₂) hu_li with
    ⟨Q₁, hQ₁⟩
  let M₁ := Q₁.inv * A * Q₁.val
  have hQcol : ∀ (idx : Fin 2) (target : Fin m → ℝ), (∀ r, Q₁.val r ⟨idx.val, by omega⟩ = target r) →
      Q₁.val *ᵥ Pi.single ⟨idx.val, by omega⟩ 1 = target := by
    intro idx target ht; ext x
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨idx.val, by omega⟩ : Fin m)]
    · simp [ht x]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0 : Q₁.val *ᵥ Pi.single ⟨0, by omega⟩ 1 = u₁ := hQcol 0 u₁ (fun r => by simpa using hQ₁ 0 r)
  have h1 : Q₁.val *ᵥ Pi.single ⟨1, by omega⟩ 1 = u₂ := hQcol 1 u₂ (fun r => by simpa using hQ₁ 1 r)
  have hcol_extract : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (j r : Fin m),
      (M *ᵥ Pi.single j 1) r = M r j := by
    intro M j r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hm2, Q₁, ?_, ?_⟩
  · have hcol : M₁ *ᵥ Pi.single ⟨0, by omega⟩ 1 =
        lam.re • Pi.single ⟨0, by omega⟩ 1 - lam.im • Pi.single ⟨1, by omega⟩ 1 := by
      calc M₁ *ᵥ Pi.single ⟨0, by omega⟩ 1
          = Q₁.inv *ᵥ (A *ᵥ u₁) := by dsimp [M₁]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0]
        _ = Q₁.inv *ᵥ (lam.re • (Q₁.val *ᵥ Pi.single ⟨0, by omega⟩ 1) -
              lam.im • (Q₁.val *ᵥ Pi.single ⟨1, by omega⟩ 1)) := by rw [hAC_re, h0, h1]
        _ = lam.re • Pi.single ⟨0, by omega⟩ 1 - lam.im • Pi.single ⟨1, by omega⟩ 1 := by
              simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Q₁.inv_val, Matrix.one_mulVec]
    intro r
    have hr := congrFun hcol r
    rw [hcol_extract] at hr
    change M₁ r ⟨0, by omega⟩ = _
    rw [hr]
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hreq]; simp
    · by_cases hr1 : r.val = 1
      · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hreq]; simp
      · have hne0 : r ≠ ⟨0, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
        have hne1 : r ≠ ⟨1, by omega⟩ := fun h => hr1 (congrArg Fin.val h)
        simp [hr0, hr1, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]
  · have hcol : M₁ *ᵥ Pi.single ⟨1, by omega⟩ 1 =
        lam.im • Pi.single ⟨0, by omega⟩ 1 + lam.re • Pi.single ⟨1, by omega⟩ 1 := by
      calc M₁ *ᵥ Pi.single ⟨1, by omega⟩ 1
          = Q₁.inv *ᵥ (A *ᵥ u₂) := by dsimp [M₁]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
        _ = Q₁.inv *ᵥ (lam.im • (Q₁.val *ᵥ Pi.single ⟨0, by omega⟩ 1) +
              lam.re • (Q₁.val *ᵥ Pi.single ⟨1, by omega⟩ 1)) := by rw [hAC_im, h0, h1]
        _ = lam.im • Pi.single ⟨0, by omega⟩ 1 + lam.re • Pi.single ⟨1, by omega⟩ 1 := by
              simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Q₁.inv_val, Matrix.one_mulVec]
    intro r
    have hr := congrFun hcol r
    rw [hcol_extract] at hr
    change M₁ r ⟨1, by omega⟩ = _
    rw [hr]
    by_cases hr0 : r.val = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [hreq]; simp
    · by_cases hr1 : r.val = 1
      · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1; rw [hreq]; simp
      · have hne0 : r ≠ ⟨0, by omega⟩ := fun h => hr0 (congrArg Fin.val h)
        have hne1 : r ≠ ⟨1, by omega⟩ := fun h => hr1 (congrArg Fin.val h)
        simp [hr0, hr1, Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1]

/-- Strong induction: every real `m × m` matrix whose complex eigenvalues have modulus `≤ σ`
is `GL_m(ℝ)`-similar to a real matrix ALL of whose trailing principal submatrices have all
complex eigenvalues of modulus `≤ σ`. -/
lemma exists_gl_trailing_eigenvalues_le {σ : ℝ} (_hσ : 0 ≤ σ) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
      (∀ μ ∈ (A.map Complex.ofReal).charpoly.roots, ‖μ‖ ≤ σ) →
      ∃ Q : (Matrix (Fin m) (Fin m) ℝ)ˣ,
        ∀ j ≤ m, ∀ μ ∈ ((trailingSubmatrix (Q.inv * A * Q.val) j).map Complex.ofReal).charpoly.roots,
          ‖μ‖ ≤ σ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hA
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨1, fun j hj μ hμ => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have hcard : ((trailingSubmatrix ((1 : (Matrix (Fin 0) (Fin 0) ℝ)ˣ).inv * A *
          (1 : (Matrix (Fin 0) (Fin 0) ℝ)ˣ).val) 0).map Complex.ofReal).charpoly.roots.card = 0 := by
        have h1 := Polynomial.card_roots' ((trailingSubmatrix ((1 : (Matrix (Fin 0) (Fin 0) ℝ)ˣ).inv * A *
          (1 : (Matrix (Fin 0) (Fin 0) ℝ)ˣ).val) 0).map Complex.ofReal).charpoly
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
        omega
      rw [Multiset.card_eq_zero.mp hcard] at hμ
      exact absurd hμ (Multiset.notMem_zero μ)
    let AC : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal
    have hroots_ne : AC.charpoly.roots ≠ 0 := by
      intro h0
      have hcard := (IsAlgClosed.splits AC.charpoly).natDegree_eq_card_roots
      rw [Matrix.charpoly_natDegree_eq_dim, h0, Multiset.card_zero] at hcard; simp at hcard; omega
    rcases Multiset.exists_mem_of_ne_zero hroots_ne with ⟨lam, hlam_mem⟩
    have hlam_norm : ‖lam‖ ≤ σ := hA lam hlam_mem
    have hdet0 : (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - AC).det = 0 := by
      have hsc : lam • (1 : Matrix (Fin m) (Fin m) ℂ) = Matrix.scalar (Fin m) lam := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hsc, ← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots AC.charpoly_monic.ne_zero).mp hlam_mem
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
    have hv_eig : AC *ᵥ v = lam • v := by
      have h1 : lam • v - AC *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv0
      exact (sub_eq_zero.mp h1).symm
    by_cases him : lam.im = 0
    · -- Real eigenvalue case
      let u₁ : Fin m → ℝ := fun r => (v r).re
      let u₂ : Fin m → ℝ := fun r => (v r).im
      have hu_ex : ∃ u : Fin m → ℝ, u ≠ 0 ∧ A *ᵥ u = lam.re • u := by
        have h1 : A *ᵥ u₁ = lam.re • u₁ := by
          ext r; have hr := congrArg Complex.re (congrFun hv_eig r)
          simp only [Matrix.mulVec, dotProduct, AC, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
            Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            him, zero_mul, sub_zero] at hr ⊢; exact hr
        have h2 : A *ᵥ u₂ = lam.re • u₂ := by
          ext r; have hr := congrArg Complex.im (congrFun hv_eig r)
          simp only [Matrix.mulVec, dotProduct, AC, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
            Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            him, zero_mul, add_zero] at hr ⊢; exact hr
        by_cases hu1 : u₁ = 0
        · exact ⟨u₂, fun hu2 => hv_ne (funext fun r => Complex.ext (congrFun hu1 r) (congrFun hu2 r)), h2⟩
        · exact ⟨u₁, hu1, h1⟩
      rcases hu_ex with ⟨u, hu_ne, hu_eig⟩
      rcases real_eig_first_col hm_pos A hu_ne hu_eig with ⟨Q₁, hM₁_col0⟩
      let M₁ := Q₁.inv * A * Q₁.val
      let A₁ := trailingSubmatrix M₁ 1
      have hA₁_roots : ∀ μ ∈ (A₁.map Complex.ofReal).charpoly.roots, ‖μ‖ ≤ σ := by
        have hblk := charpoly_block_upper_tri hm_pos (M₁.map Complex.ofReal) (fun r c => by
          have hc0 : c = 0 := Fin.eq_zero c; subst hc0
          simp only [Matrix.map_apply]
          dsimp only [M₁]
          rw [show (⟨(0 : Fin 1).val, _⟩ : Fin m) = ⟨0, hm_pos⟩ from rfl,
            hM₁_col0 ⟨1 + r.val, by omega⟩, if_neg (by dsimp; omega), Complex.ofReal_zero])
        intro μ hμ
        apply hA μ
        rw [← charpoly_conj_real Q₁ A]
        change μ ∈ (M₁.map Complex.ofReal).charpoly.roots
        rw [hblk, Polynomial.roots_mul
          (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]
        have htr_map : trailingSubmatrix (M₁.map Complex.ofReal) 1 = A₁.map Complex.ofReal := by ext a b; rfl
        rw [htr_map]
        exact Multiset.mem_add.mpr (Or.inr hμ)
      rcases ih (m - 1) (by omega) A₁ hA₁_roots with ⟨Q₂, hQ₂⟩
      let B₂ : (Matrix (Fin m) (Fin m) ℝ)ˣ :=
        ⟨embedDiagBlock hm_pos 1 Q₂.val, embedDiagBlock hm_pos 1 Q₂.inv,
         by rw [embedDiagBlock_mul, one_mul, Q₂.val_inv, embedDiagBlock_one],
         by rw [embedDiagBlock_mul, one_mul, Q₂.inv_val, embedDiagBlock_one]⟩
      refine ⟨Q₁ * B₂, fun j hj μ hμ => ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        have hsim : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) 0).map Complex.ofReal).charpoly =
            AC.charpoly := by
          have h1 : (trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) 0).map Complex.ofReal =
              Matrix.reindex (finCongr (Nat.sub_zero m)).symm (finCongr (Nat.sub_zero m)).symm
                (((Q₁ * B₂).inv * A * (Q₁ * B₂).val).map Complex.ofReal) := by
            ext a b; simp [trailingSubmatrix, Matrix.reindex_apply]
          rw [h1, Matrix.charpoly_reindex, charpoly_conj_real (Q₁ * B₂) A]
        rw [hsim] at hμ; exact hA μ hμ
      · have hconj : (Q₁ * B₂).inv * A * (Q₁ * B₂).val =
            embedDiagBlock hm_pos 1⁻¹ Q₂.inv * M₁ * embedDiagBlock hm_pos 1 Q₂.val := by
          simp [B₂, M₁, Matrix.mul_assoc]
        have htr_eq : trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j =
            (trailingSubmatrix (Q₂.inv * A₁ * Q₂.val) (j - 1)).submatrix
              (finCongr (by omega : m - j = (m - 1) - (j - 1)))
              (finCongr (by omega : m - j = (m - 1) - (j - 1))) := by
          rw [hconj]; ext r c
          simp only [trailingSubmatrix, Matrix.submatrix_apply, finCongr_apply]
          have hr_eq : (⟨j + r.val, by omega⟩ : Fin m) = ⟨(j - 1 + r.val) + 1, by omega⟩ := by ext; dsimp; omega
          have hc_eq : (⟨j + c.val, by omega⟩ : Fin m) = ⟨(j - 1 + c.val) + 1, by omega⟩ := by ext; dsimp; omega
          rw [hr_eq, hc_eq]
          exact embedDiagBlock_conj_trailing hm_pos one_ne_zero Q₂ M₁ ⟨j - 1 + r.val, by omega⟩ ⟨j - 1 + c.val, by omega⟩
        have hchar_eq : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j).map Complex.ofReal).charpoly =
            ((trailingSubmatrix (Q₂.inv * A₁ * Q₂.val) (j - 1)).map Complex.ofReal).charpoly := by
          have hmap : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j).map Complex.ofReal) =
              Matrix.reindex (finCongr (by omega : m - j = (m - 1) - (j - 1))).symm
                (finCongr (by omega : m - j = (m - 1) - (j - 1))).symm
                ((trailingSubmatrix (Q₂.inv * A₁ * Q₂.val) (j - 1)).map Complex.ofReal) := by
            rw [htr_eq]; ext a b; rfl
          rw [hmap, Matrix.charpoly_reindex]
        rw [hchar_eq] at hμ
        exact hQ₂ (j - 1) (by omega) μ hμ
    · -- Nonreal eigenvalue case (`lam.im ≠ 0`)
      rcases complex_eig_first_two_cols A him hv_ne hv_eig with ⟨hm2, Q₁, hM₁_col0, hM₁_col1⟩
      let M₁ := Q₁.inv * A * Q₁.val
      let A₂ := trailingSubmatrix M₁ 2
      have hA₂_roots : ∀ μ ∈ (A₂.map Complex.ofReal).charpoly.roots, ‖μ‖ ≤ σ := by
        have hblk := charpoly_block_upper_tri hm2 (M₁.map Complex.ofReal) (fun r c => by
          fin_cases c
          · simp only [Matrix.map_apply]; dsimp only [M₁]
            rw [hM₁_col0 ⟨2 + r.val, by omega⟩, if_neg (by dsimp; omega), if_neg (by dsimp; omega), Complex.ofReal_zero]
          · simp only [Matrix.map_apply]; dsimp only [M₁]
            rw [hM₁_col1 ⟨2 + r.val, by omega⟩, if_neg (by dsimp; omega), if_neg (by dsimp; omega), Complex.ofReal_zero])
        intro μ hμ
        apply hA μ
        rw [← charpoly_conj_real Q₁ A]
        change μ ∈ (M₁.map Complex.ofReal).charpoly.roots
        rw [hblk, Polynomial.roots_mul
          (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)]
        have htr_map : trailingSubmatrix (M₁.map Complex.ofReal) 2 = A₂.map Complex.ofReal := by ext a b; rfl
        rw [htr_map]
        exact Multiset.mem_add.mpr (Or.inr hμ)
      rcases ih (m - 2) (by omega) A₂ hA₂_roots with ⟨Q₂, hQ₂⟩
      let B₂ : (Matrix (Fin m) (Fin m) ℝ)ˣ :=
        ⟨embedDiagBlock hm2 1 Q₂.val, embedDiagBlock hm2 1 Q₂.inv,
         by rw [embedDiagBlock_mul, one_mul, Q₂.val_inv, embedDiagBlock_one],
         by rw [embedDiagBlock_mul, one_mul, Q₂.inv_val, embedDiagBlock_one]⟩
      refine ⟨Q₁ * B₂, fun j hj μ hμ => ?_⟩
      have hconj : (Q₁ * B₂).inv * A * (Q₁ * B₂).val =
          embedDiagBlock hm2 1⁻¹ Q₂.inv * M₁ * embedDiagBlock hm2 1 Q₂.val := by
        simp [B₂, M₁, Matrix.mul_assoc]
      by_cases hj0 : j = 0
      · subst hj0
        have hsim : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) 0).map Complex.ofReal).charpoly =
            AC.charpoly := by
          have h1 : (trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) 0).map Complex.ofReal =
              Matrix.reindex (finCongr (Nat.sub_zero m)).symm (finCongr (Nat.sub_zero m)).symm
                (((Q₁ * B₂).inv * A * (Q₁ * B₂).val).map Complex.ofReal) := by
            ext a b; simp [trailingSubmatrix, Matrix.reindex_apply]
          rw [h1, Matrix.charpoly_reindex, charpoly_conj_real (Q₁ * B₂) A]
        rw [hsim] at hμ; exact hA μ hμ
      · by_cases hj1 : j = 1
        · subst hj1
          rw [hconj] at hμ
          let N₂ := embedDiagBlock hm2 1⁻¹ Q₂.inv * M₁ * embedDiagBlock hm2 1 Q₂.val
          have hcol1 : ∀ r : Fin m, N₂ r ⟨1, by omega⟩ = M₁ r ⟨1, by omega⟩ := by
            intro r
            have hright : ∀ a : Fin m, N₂ a ⟨1, by omega⟩ =
                (embedDiagBlock hm2 1⁻¹ Q₂.inv * M₁) a ⟨1, by omega⟩ := by
              intro a
              dsimp only [N₂]
              rw [Matrix.mul_apply, Finset.sum_eq_single (⟨1, by omega⟩ : Fin m)]
              · simp only [embedDiagBlock, Matrix.of_apply]
                rw [dif_pos (by omega), if_pos trivial, mul_one]
              · intro k _ hk
                simp only [embedDiagBlock, Matrix.of_apply]
                by_cases hkl : k.val < 2
                · rw [dif_pos hkl, if_neg hk, mul_zero]
                · rw [dif_neg hkl, dif_pos (by omega), mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hright r, Matrix.mul_apply]
            by_cases hr : r.val < 2
            · rw [Finset.sum_eq_single r]
              · simp only [embedDiagBlock, Matrix.of_apply]
                rw [dif_pos hr, if_pos trivial, inv_one, one_mul]
              · intro k _ hkr
                simp only [embedDiagBlock, Matrix.of_apply]
                rw [dif_pos hr, if_neg (Ne.symm hkr), zero_mul]
              · intro h; exact absurd (Finset.mem_univ r) h
            · have hM1_r0 : M₁ r ⟨1, by omega⟩ = 0 := by
                dsimp only [M₁]; rw [hM₁_col1 r, if_neg (by omega), if_neg (by omega)]
              rw [hM1_r0]
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hkl : k.val < 2
              · simp only [embedDiagBlock, Matrix.of_apply]
                rw [dif_neg hr, dif_pos hkl, zero_mul]
              · dsimp only [M₁]; rw [hM₁_col1 k, if_neg (by omega), if_neg (by omega), mul_zero]
          let T₁ := trailingSubmatrix N₂ 1
          have hT₁_char := charpoly_block_upper_tri (by omega : 1 ≤ m - 1) (T₁.map Complex.ofReal) (fun r c => by
            have hc0 : c = 0 := Fin.eq_zero c; subst hc0
            simp only [T₁, trailingSubmatrix, Matrix.map_apply, Matrix.submatrix_apply]
            rw [show (⟨1 + (0 : Fin 1).val, _⟩ : Fin m) = ⟨1, by omega⟩ from rfl, hcol1]
            dsimp only [M₁]; rw [hM₁_col1]
            simp only [show ¬ 1 + (1 + r.val) = 0 by omega, ↓reduceIte,
              show ¬ 1 + (1 + r.val) = 1 by omega, Complex.ofReal_zero])
          change μ ∈ (T₁.map Complex.ofReal).charpoly.roots at hμ
          rw [hT₁_char, Polynomial.roots_mul
            (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
            Multiset.mem_add] at hμ
          rcases hμ with hμ1 | hμ2
          · have h11 : ((T₁.map Complex.ofReal).submatrix (fun i : Fin 1 => ⟨i.val, by omega⟩)
                (fun i : Fin 1 => ⟨i.val, by omega⟩)) = Matrix.of (fun _ _ => (lam.re : ℂ)) := by
              ext a b; have ha : a = 0 := Fin.eq_zero a; have hb : b = 0 := Fin.eq_zero b; subst ha hb
              simp only [T₁, trailingSubmatrix, Matrix.map_apply, Matrix.submatrix_apply, Matrix.of_apply]
              rw [show (⟨1 + (0 : Fin 1).val, _⟩ : Fin m) = ⟨1, by omega⟩ from rfl, hcol1]
              dsimp only [M₁]; rw [hM₁_col1]; simp
            rw [h11] at hμ1
            have hcp1 : (Matrix.of (fun (_ _ : Fin 1) => (lam.re : ℂ))).charpoly =
                Polynomial.X - Polynomial.C (lam.re : ℂ) := by
              rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
            rw [hcp1, Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hμ1
            rw [hμ1, Complex.norm_real, Real.norm_eq_abs]
            exact (Complex.abs_re_le_norm lam).trans hlam_norm
          · have hbr : trailingSubmatrix (T₁.map Complex.ofReal) 1 =
                Matrix.reindex (finCongr (by omega : m - 1 - 1 = m - 2 - 0)).symm
                  (finCongr (by omega : m - 1 - 1 = m - 2 - 0)).symm
                  ((trailingSubmatrix (Q₂.inv * A₂ * Q₂.val) 0).map Complex.ofReal) := by
              ext r c
              simp only [T₁, trailingSubmatrix, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
                Equiv.symm_symm, finCongr_apply]
              have hr_eq : (⟨1 + (1 + r.val), by omega⟩ : Fin m) = ⟨r.val + 2, by omega⟩ := by ext; dsimp; omega
              have hc_eq : (⟨1 + (1 + c.val), by omega⟩ : Fin m) = ⟨c.val + 2, by omega⟩ := by ext; dsimp; omega
              dsimp only [N₂]
              rw [hr_eq, hc_eq, embedDiagBlock_conj_trailing hm2 one_ne_zero Q₂ M₁ ⟨r.val, by omega⟩ ⟨c.val, by omega⟩]
              apply congrArg Complex.ofReal; exact congrArg₂ (Q₂.inv * A₂ * Q₂.val) (by ext; simp) (by ext; simp)
            rw [hbr, Matrix.charpoly_reindex] at hμ2
            exact hQ₂ 0 (Nat.zero_le _) μ hμ2
        · have htr_eq : trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j =
              (trailingSubmatrix (Q₂.inv * A₂ * Q₂.val) (j - 2)).submatrix
                (finCongr (by omega : m - j = (m - 2) - (j - 2)))
                (finCongr (by omega : m - j = (m - 2) - (j - 2))) := by
            rw [hconj]; ext r c
            simp only [trailingSubmatrix, Matrix.submatrix_apply, finCongr_apply]
            have hr_eq : (⟨j + r.val, by omega⟩ : Fin m) = ⟨(j - 2 + r.val) + 2, by omega⟩ := by ext; dsimp; omega
            have hc_eq : (⟨j + c.val, by omega⟩ : Fin m) = ⟨(j - 2 + c.val) + 2, by omega⟩ := by ext; dsimp; omega
            rw [hr_eq, hc_eq]
            exact embedDiagBlock_conj_trailing hm2 one_ne_zero Q₂ M₁ ⟨j - 2 + r.val, by omega⟩ ⟨j - 2 + c.val, by omega⟩
          have hchar_eq : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j).map Complex.ofReal).charpoly =
              ((trailingSubmatrix (Q₂.inv * A₂ * Q₂.val) (j - 2)).map Complex.ofReal).charpoly := by
            have hmap : ((trailingSubmatrix ((Q₁ * B₂).inv * A * (Q₁ * B₂).val) j).map Complex.ofReal) =
                Matrix.reindex (finCongr (by omega : m - j = (m - 2) - (j - 2))).symm
                  (finCongr (by omega : m - j = (m - 2) - (j - 2))).symm
                  ((trailingSubmatrix (Q₂.inv * A₂ * Q₂.val) (j - 2)).map Complex.ofReal) := by
              rw [htr_eq]; ext a b; rfl
            rw [hmap, Matrix.charpoly_reindex]
          rw [hchar_eq] at hμ
          exact hQ₂ (j - 2) (by omega) μ hμ

/-- Construct `P ∈ SL_l(ℝ)` (`P.det = 1`) such that every proper trailing principal minor
(`1 ≤ j < l`) of `I - z • P⁻¹ B_ℝ P` is nonzero on `closedBall 0 r`. -/
lemma exists_sl_trailing_minors_ne_zero {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ r : ℝ}
    (hσ0 : 0 ≤ σ) (hr_lt : r * σ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ P : (Matrix (Fin l) (Fin l) ℝ)ˣ, P.val.det = 1 ∧
      ∀ (j : ℕ), 1 ≤ j → j < l → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ((1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) -
          z • (trailingSubmatrix (P.inv * B.map (algebraMap S ℝ) * P.val) j).map Complex.ofReal).det ≠ 0 := by
  let BR : Matrix (Fin l) (Fin l) ℝ := B.map (algebraMap S ℝ)
  let BC : Matrix (Fin l) (Fin l) ℂ := toComplexMatrix B
  have hBC_eq : BR.map Complex.ofReal = BC := by
    ext i j; simp only [BR, BC, toComplexMatrix, Matrix.map_apply, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Subring.coe_subtype]; rfl
  have hρ_mem : (ρ : ℂ) ∈ BC.charpoly.roots := Multiset.count_pos.mp (by rw [hdom.2.1]; exact zero_lt_one)
  have hdet0 : ((ρ : ℂ) • (1 : Matrix (Fin l) (Fin l) ℂ) - BC).det = 0 := by
    have hsc : (ρ : ℂ) • (1 : Matrix (Fin l) (Fin l) ℂ) = Matrix.scalar (Fin l) (ρ : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hsc, ← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots BC.charpoly_monic.ne_zero).mp hρ_mem
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨v, hv_ne, hv0⟩
  have hv_eig : BC *ᵥ v = (ρ : ℂ) • v := by
    have h1 : (ρ : ℂ) • v - BC *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv0
    exact (sub_eq_zero.mp h1).symm
  have hu_ex : ∃ u : Fin l → ℝ, u ≠ 0 ∧ BR *ᵥ u = ρ • u := by
    let u₁ : Fin l → ℝ := fun i => (v i).re
    let u₂ : Fin l → ℝ := fun i => (v i).im
    have h1 : BR *ᵥ u₁ = ρ • u₁ := by
      ext i; have hi := congrArg Complex.re (congrFun hv_eig i)
      simp only [Matrix.mulVec, dotProduct, ← hBC_eq, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hi ⊢
      exact hi
    have h2 : BR *ᵥ u₂ = ρ • u₂ := by
      ext i; have hi := congrArg Complex.im (congrFun hv_eig i)
      simp only [Matrix.mulVec, dotProduct, ← hBC_eq, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hi ⊢
      exact hi
    by_cases hu1 : u₁ = 0
    · exact ⟨u₂, fun hu2 => hv_ne (funext fun i => Complex.ext (congrFun hu1 i) (congrFun hu2 i)), h2⟩
    · exact ⟨u₁, hu1, h1⟩
  rcases hu_ex with ⟨u, hu_ne, hu_eig⟩
  rcases real_eig_first_col hl BR hu_ne hu_eig with ⟨Q₀, hM₀_col0⟩
  let M₀ : Matrix (Fin l) (Fin l) ℝ := Q₀.inv * BR * Q₀.val
  let A_sub : Matrix (Fin (l - 1)) (Fin (l - 1)) ℝ := trailingSubmatrix M₀ 1
  have hA_sub_roots : ∀ μ ∈ (A_sub.map Complex.ofReal).charpoly.roots, ‖μ‖ ≤ σ := by
    have hchar : BC.charpoly = (Polynomial.X - Polynomial.C (ρ : ℂ)) * (A_sub.map Complex.ofReal).charpoly := by
      rw [← hBC_eq, ← charpoly_conj_real Q₀ BR]
      have hblk := charpoly_block_upper_tri hl (M₀.map Complex.ofReal) (fun r c => by
        have hc0 : c = 0 := Fin.eq_zero c; subst hc0
        simp only [Matrix.map_apply]; dsimp only [M₀]
        rw [show (⟨(0 : Fin 1).val, _⟩ : Fin l) = ⟨0, hl⟩ from rfl,
          hM₀_col0 ⟨1 + r.val, by omega⟩, if_neg (by dsimp; omega), Complex.ofReal_zero])
      have h11 : ((M₀.map Complex.ofReal).submatrix (fun i : Fin 1 => ⟨i.val, by omega⟩)
          (fun i : Fin 1 => ⟨i.val, by omega⟩)).charpoly = Polynomial.X - Polynomial.C (ρ : ℂ) := by
        have hmat : ((M₀.map Complex.ofReal).submatrix (fun i : Fin 1 => ⟨i.val, by omega⟩)
            (fun i : Fin 1 => ⟨i.val, by omega⟩)) = Matrix.of (fun _ _ => (ρ : ℂ)) := by
          ext a b; have ha : a = 0 := Fin.eq_zero a; have hb : b = 0 := Fin.eq_zero b; subst ha hb
          simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply]; dsimp only [M₀]
          rw [show (⟨(0 : Fin 1).val, _⟩ : Fin l) = ⟨0, hl⟩ from rfl, hM₀_col0]; simp
        rw [hmat, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]; simp
      have htr_map : trailingSubmatrix (M₀.map Complex.ofReal) 1 = A_sub.map Complex.ofReal := by ext a b; rfl
      rw [h11, htr_map] at hblk
      exact hblk
    intro μ hμ
    have hroots_eq : BC.charpoly.roots = (ρ : ℂ) ::ₘ (A_sub.map Complex.ofReal).charpoly.roots := by
      rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.monic_X_sub_C _).ne_zero
        (Matrix.charpoly_monic _).ne_zero), Polynomial.roots_X_sub_C, Multiset.singleton_add]
    have hμ_mem : μ ∈ BC.charpoly.roots := by rw [hroots_eq]; exact Multiset.mem_cons_of_mem hμ
    have hμ_ne : μ ≠ (ρ : ℂ) := by
      intro heq; subst heq
      have hcnt : BC.charpoly.roots.count (ρ : ℂ) ≥ 2 := by
        rw [hroots_eq, Multiset.count_cons_self]
        have := Multiset.count_pos.mpr hμ; omega
      have h1 : BC.charpoly.roots.count (ρ : ℂ) = 1 := hdom.2.1; omega
    exact hsub μ hμ_mem hμ_ne
  rcases exists_gl_trailing_eigenvalues_le hσ0 (l - 1) A_sub hA_sub_roots with ⟨Q_sub, hQ_sub⟩
  have hQ0_ne : Q₀.val.det ≠ 0 := by
    intro h0; have := congrArg Matrix.det Q₀.val_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hQs_ne : Q_sub.val.det ≠ 0 := by
    intro h0; have := congrArg Matrix.det Q_sub.val_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let d : ℝ := (Q₀.val.det * Q_sub.val.det)⁻¹
  have hd_ne : d ≠ 0 := inv_ne_zero (mul_ne_zero hQ0_ne hQs_ne)
  let B_sub : (Matrix (Fin l) (Fin l) ℝ)ˣ :=
    ⟨embedDiagBlock hl d Q_sub.val, embedDiagBlock hl d⁻¹ Q_sub.inv,
     by rw [embedDiagBlock_mul, mul_inv_cancel₀ hd_ne, Q_sub.val_inv, embedDiagBlock_one],
     by rw [embedDiagBlock_mul, inv_mul_cancel₀ hd_ne, Q_sub.inv_val, embedDiagBlock_one]⟩
  let P : (Matrix (Fin l) (Fin l) ℝ)ˣ := Q₀ * B_sub
  refine ⟨P, ?_, ?_⟩
  · change (Q₀.val * embedDiagBlock hl d Q_sub.val).det = 1
    rw [Matrix.det_mul, embedDiagBlock_det_one hl]
    dsimp [d]; field_simp [hQ0_ne, hQs_ne]
  · intro j hj1 hjl z hz
    have htr_eq : trailingSubmatrix (P.inv * BR * P.val) j =
        (trailingSubmatrix (Q_sub.inv * A_sub * Q_sub.val) (j - 1)).submatrix
          (finCongr (by omega : l - j = (l - 1) - (j - 1)))
          (finCongr (by omega : l - j = (l - 1) - (j - 1))) := by
      have hconj : P.inv * BR * P.val =
          embedDiagBlock hl d⁻¹ Q_sub.inv * M₀ * embedDiagBlock hl d Q_sub.val := by
        simp [P, B_sub, M₀, Matrix.mul_assoc]
      rw [hconj]; ext a b
      simp only [trailingSubmatrix, Matrix.submatrix_apply, finCongr_apply]
      have ha_eq : (⟨j + a.val, by omega⟩ : Fin l) = ⟨(j - 1 + a.val) + 1, by omega⟩ := by ext; dsimp; omega
      have hb_eq : (⟨j + b.val, by omega⟩ : Fin l) = ⟨(j - 1 + b.val) + 1, by omega⟩ := by ext; dsimp; omega
      rw [ha_eq, hb_eq]
      exact embedDiagBlock_conj_trailing hl hd_ne Q_sub M₀ ⟨j - 1 + a.val, by omega⟩ ⟨j - 1 + b.val, by omega⟩
    let C : Matrix (Fin (l - j)) (Fin (l - j)) ℂ :=
      (trailingSubmatrix (P.inv * BR * P.val) j).map Complex.ofReal
    have hC_roots : ∀ μ ∈ C.charpoly.roots, ‖μ‖ ≤ σ := by
      intro μ hμ
      have hchar : C.charpoly =
          ((trailingSubmatrix (Q_sub.inv * A_sub * Q_sub.val) (j - 1)).map Complex.ofReal).charpoly := by
        have hmap : C = Matrix.reindex (finCongr (by omega : l - j = (l - 1) - (j - 1))).symm
            (finCongr (by omega : l - j = (l - 1) - (j - 1))).symm
            ((trailingSubmatrix (Q_sub.inv * A_sub * Q_sub.val) (j - 1)).map Complex.ofReal) := by
          dsimp only [C]; rw [htr_eq]; ext a b; rfl
        rw [hmap, Matrix.charpoly_reindex]
      rw [hchar] at hμ
      exact hQ_sub (j - 1) (by omega) μ hμ
    intro hdet_zero
    by_cases hz0 : z = 0
    · subst hz0; simp at hdet_zero
    · have hz_inv_det : (z⁻¹ • (1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) - C).det = 0 := by
        have hfac : z⁻¹ • (1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) - C =
            z⁻¹ • ((1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) - z • C) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul]
        rw [hfac, Matrix.det_smul, hdet_zero, mul_zero]
      have hroot : z⁻¹ ∈ C.charpoly.roots := by
        have hsc : z⁻¹ • (1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) = Matrix.scalar (Fin (l - j)) z⁻¹ := by
          ext a b; by_cases hab : a = b <;> simp [hab]
        rw [Polynomial.mem_roots C.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly, ← hsc]
        exact hz_inv_det
      have hle : ‖z⁻¹‖ ≤ σ := hC_roots z⁻¹ hroot
      rw [norm_inv] at hle
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have h1 : 1 ≤ ‖z‖ * σ := by
        have := mul_le_mul_of_nonneg_left hle hznorm.le
        rwa [mul_inv_cancel₀ hznorm.ne'] at this
      have h2 : ‖z‖ * σ ≤ r * σ := mul_le_mul_of_nonneg_right hz hσ0
      linarith

/-! ### 3. Dense approximation of `SL_l(ℝ)` by `SL_l(S)` -/

/-- Approximate `P ∈ SL_l(ℝ)` by a matrix `W ∈ SL_l(S)` preserving zero-freeness of all proper
trailing principal minors of `I - z • W⁻¹ B W` on `closedBall 0 r`. -/
lemma exists_sl_subring_trailing_minors_ne_zero {S : Subring ℝ} (hdense : Dense (S : Set ℝ))
    {l : ℕ} (hl : 1 ≤ l) (B : Matrix (Fin l) (Fin l) S) {ρ σ r : ℝ}
    (hσ0 : 0 ≤ σ) (hr_pos : 0 < r) (hr_lt : r * σ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ W : (Matrix (Fin l) (Fin l) S)ˣ, W.val.det = 1 ∧
      ∀ (j : ℕ), 1 ≤ j → j < l → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ((1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) -
          z • (trailingSubmatrix (W.inv * B * W.val) j).map (Complex.ofRealHom.comp S.subtype)).det ≠ 0 := by
  rcases exists_sl_trailing_minors_ne_zero hl B hσ0 hr_lt hdom hsub with ⟨P, hPdet, hPminors⟩
  rcases exists_transvection_list_of_det_one P.val hPdet with ⟨L, hL⟩
  let N := L.length
  let idxI : Fin N → Fin l := fun k => (L.get k).i
  let idxJ : Fin N → Fin l := fun k => (L.get k).j
  have hidx_ne : ∀ k : Fin N, idxI k ≠ idxJ k := fun k => (L.get k).hij
  let c₀ : Fin N → ℝ := fun k => (L.get k).c
  let prodR (c : Fin N → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
    ((List.ofFn fun k : Fin N => Matrix.transvection (idxI k) (idxJ k) (c k))).prod
  let invR (c : Fin N → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
    ((List.ofFn fun k : Fin N => Matrix.transvection (idxI k) (idxJ k) (-c k)).reverse).prod
  have hprod_c₀ : prodR c₀ = P.val := by
    rw [← hL]
    dsimp only [prodR, c₀, idxI, idxJ]
    congr 1
    refine List.ext_getElem (by simp [N]) fun k h1 h2 => by simp [Matrix.TransvectionStruct.toMatrix]
  have hprod_inv : ∀ c : Fin N → ℝ, invR c * prodR c = 1 ∧ prodR c * invR c = 1 := by
    intro c
    let Lc : List (Matrix.TransvectionStruct (Fin l) ℝ) :=
      List.ofFn fun k : Fin N => ⟨idxI k, idxJ k, hidx_ne k, c k⟩
    have h1 : prodR c = (Lc.map Matrix.TransvectionStruct.toMatrix).prod := by
      dsimp [prodR, Lc]; congr 1
      refine List.ext_getElem (by simp) fun k _ _ => by simp [Matrix.TransvectionStruct.toMatrix]
    have h2 : invR c = (Lc.reverse.map (Matrix.TransvectionStruct.toMatrix ∘ Matrix.TransvectionStruct.inv)).prod := by
      dsimp [invR, Lc]; congr 1
      refine List.ext_getElem (by simp) fun k h1' h2' => by
        simp [List.getElem_reverse, Matrix.TransvectionStruct.toMatrix, Matrix.TransvectionStruct.inv]
    rw [h1, h2]
    exact ⟨Matrix.TransvectionStruct.reverse_inv_prod_mul_prod Lc,
      Matrix.TransvectionStruct.prod_mul_reverse_inv_prod Lc⟩
  have hinv_c₀ : invR c₀ = P.inv := by
    have h1 := (hprod_inv c₀).1
    rw [hprod_c₀] at h1
    calc invR c₀ = (invR c₀ * P.val) * P.inv := by rw [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
      _ = P.inv := by rw [h1, Matrix.one_mul]
  have hcont_list_prod : ∀ (M : ℕ) (f : Fin M → (Fin N → ℝ) → Matrix (Fin l) (Fin l) ℝ),
      (∀ k, Continuous (f k)) → Continuous (fun c => (List.ofFn fun k : Fin M => f k c).prod) := by
    intro M
    induction M with
    | zero => intro _ _; simpa using continuous_const
    | succ M ih =>
      intro f hf
      have h1 : (fun c => (List.ofFn fun k : Fin (M + 1) => f k c).prod) =
          fun c => f 0 c * (List.ofFn fun k : Fin M => f k.succ c).prod := by
        ext c r s; simp [List.ofFn_succ]
      rw [h1]
      exact (hf 0).mul (ih (fun k => f k.succ) (fun k => hf k.succ))
  have hcont_transv : ∀ (i j : Fin l) (k : Fin N),
      Continuous (fun c : Fin N → ℝ => Matrix.transvection i j (c k)) := by
    intro i j k
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hij : i = a ∧ j = b
    · simp only [if_pos hij]; exact continuous_const.add (continuous_apply k)
    · simp only [if_neg hij]; exact continuous_const
  have hcont_prodR : Continuous prodR := hcont_list_prod N _ (fun k => hcont_transv (idxI k) (idxJ k) k)
  have hcont_invR : Continuous invR := by
    have heq : invR = fun c => (List.ofFn fun k : Fin N =>
        Matrix.transvection (idxI (Fin.rev k)) (idxJ (Fin.rev k)) (-c (Fin.rev k))).prod := by
      funext c; dsimp only [invR]; congr 1
      refine List.ext_getElem (by simp) fun k h1 h2 => by
        simp only [List.length_reverse, List.length_ofFn] at h1
        simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.rev]
        have hk_eq : (⟨N - 1 - k, by omega⟩ : Fin N) = ⟨N - (k + 1), by omega⟩ := by ext; dsimp; omega
        rw [hk_eq]
    rw [heq]
    refine hcont_list_prod N _ fun k => ?_
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hij : idxI (Fin.rev k) = a ∧ idxJ (Fin.rev k) = b
    · simp only [if_pos hij]; exact continuous_const.add (continuous_apply (Fin.rev k)).neg
    · simp only [if_neg hij]; exact continuous_const
  let BR : Matrix (Fin l) (Fin l) ℝ := B.map (algebraMap S ℝ)
  let F (j : ℕ) (p : (Fin N → ℝ) × ℂ) : ℂ :=
    ((1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) -
      p.2 • (trailingSubmatrix (invR p.1 * BR * prodR p.1) j).map Complex.ofReal).det
  have hcont_F : ∀ j : ℕ, Continuous (F j) := by
    intro j
    apply Continuous.matrix_det
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
      trailingSubmatrix, Matrix.submatrix_apply]
    have hconj_cont : Continuous (fun p : (Fin N → ℝ) × ℂ => invR p.1 * BR * prodR p.1) :=
      ((hcont_invR.comp continuous_fst).mul continuous_const).mul (hcont_prodR.comp continuous_fst)
    have hent : Continuous (fun p : (Fin N → ℝ) × ℂ =>
        (invR p.1 * BR * prodR p.1) ⟨j + a.val, by omega⟩ ⟨j + b.val, by omega⟩) :=
      (continuous_apply _).comp ((continuous_apply _).comp hconj_cont)
    exact continuous_const.sub (continuous_snd.mul (Complex.continuous_ofReal.comp hent))
  have hδ_each : ∀ j : Fin l, 1 ≤ j.val → ∃ δ : ℝ, 0 < δ ∧
      ∀ c : Fin N → ℝ, (∀ k : Fin N, |c k - c₀ k| < δ) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) r, F j.val (c, z) ≠ 0 := by
    intro j hj1
    have hcomp_z : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall (0 : ℂ) r
    have hne_z : (Metric.closedBall (0 : ℂ) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr_pos.le⟩
    have hcont_norm : ContinuousOn (fun z => ‖F j.val (c₀, z)‖) (Metric.closedBall (0 : ℂ) r) :=
      ((hcont_F j.val).comp (continuous_const.prodMk continuous_id)).norm.continuousOn
    rcases hcomp_z.exists_isMinOn hne_z hcont_norm with ⟨z₀, hz₀_mem, hz₀_min⟩
    let m₀ : ℝ := ‖F j.val (c₀, z₀)‖
    have hm₀_pos : 0 < m₀ := by
      dsimp [m₀]; rw [norm_pos_iff]
      have hne := hPminors j.val hj1 j.isLt z₀ hz₀_mem
      simpa [F, hprod_c₀, hinv_c₀, BR] using hne
    have hcomp_prod : IsCompact (Metric.closedBall c₀ 1 ×ˢ Metric.closedBall (0 : ℂ) r) :=
      (isCompact_closedBall c₀ 1).prod hcomp_z
    have huc : UniformContinuousOn (F j.val) (Metric.closedBall c₀ 1 ×ˢ Metric.closedBall (0 : ℂ) r) :=
      hcomp_prod.uniformContinuousOn_of_continuous (hcont_F j.val).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc (m₀ / 2) (half_pos hm₀_pos) with ⟨δ', hδ'_pos, hδ'⟩
    refine ⟨min (δ' / 2) 1, lt_min (half_pos hδ'_pos) zero_lt_one, fun c hc z hz => ?_⟩
    have hdist_c : dist c c₀ < min (δ' / 2) 1 := by
      rw [dist_pi_lt_iff (lt_min (half_pos hδ'_pos) zero_lt_one)]
      intro k; rw [Real.dist_eq]; exact hc k
    have hc_mem : c ∈ Metric.closedBall c₀ 1 := by
      rw [Metric.mem_closedBall]; exact (hdist_c.trans_le (min_le_right _ _)).le
    have hc₀_mem : c₀ ∈ Metric.closedBall c₀ 1 := Metric.mem_closedBall_self zero_le_one
    have hdist_pair : dist (c, z) (c₀, z) < δ' := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (hdist_c.trans_le (min_le_left _ _)).trans (half_lt_self hδ'_pos)
    have hdiff : ‖F j.val (c, z) - F j.val (c₀, z)‖ < m₀ / 2 := by
      have h := hδ' (c, z) ⟨hc_mem, hz⟩ (c₀, z) ⟨hc₀_mem, hz⟩ hdist_pair
      rwa [dist_eq_norm] at h
    have hge : m₀ ≤ ‖F j.val (c₀, z)‖ := hz₀_min hz
    intro h0; rw [h0, zero_sub, norm_neg] at hdiff; linarith
  let δs : Fin l → ℝ := fun j => if hj : 1 ≤ j.val then (hδ_each j hj).choose else 1
  have hδs_pos : ∀ j : Fin l, 0 < δs j := by
    intro j; dsimp [δs]; split_ifs with hj
    · exact (hδ_each j hj).choose_spec.1
    · exact zero_lt_one
  let δ : ℝ := Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ δs
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ => hδs_pos j
  have hs_ex : ∀ k : Fin N, ∃ sk : S, |(sk : ℝ) - c₀ k| < δ := by
    intro k
    rcases hdense.inter_open_nonempty (Metric.ball (c₀ k) δ) Metric.isOpen_ball
        ⟨c₀ k, Metric.mem_ball_self hδ_pos⟩ with ⟨x, hx_ball, hx_S⟩
    exact ⟨⟨x, hx_S⟩, by simpa [Metric.mem_ball, Real.dist_eq] using hx_ball⟩
  choose s hs using hs_ex
  let L_S : List (Matrix.TransvectionStruct (Fin l) S) :=
    List.ofFn fun k : Fin N => ⟨idxI k, idxJ k, hidx_ne k, s k⟩
  let W : (Matrix (Fin l) (Fin l) S)ˣ :=
    ⟨(L_S.map Matrix.TransvectionStruct.toMatrix).prod,
     (L_S.reverse.map (Matrix.TransvectionStruct.toMatrix ∘ Matrix.TransvectionStruct.inv)).prod,
     Matrix.TransvectionStruct.prod_mul_reverse_inv_prod L_S,
     Matrix.TransvectionStruct.reverse_inv_prod_mul_prod L_S⟩
  refine ⟨W, Matrix.TransvectionStruct.det_toMatrix_prod L_S, fun j hj1 hjl z hz => ?_⟩
  have hmap_transv : ∀ (i₀ j₀ : Fin l) (x : S),
      (algebraMap S ℝ).mapMatrix (Matrix.transvection i₀ j₀ x) = Matrix.transvection i₀ j₀ (x : ℝ) := by
    intro i₀ j₀ x; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, map_add]
    by_cases hab : a = b
    · subst hab; by_cases hij : i₀ = a ∧ j₀ = a
      · simp [hij]; rfl
      · simp [hij]
    · by_cases hij : i₀ = a ∧ j₀ = b
      · simp [hab, hij]; rfl
      · simp [hab, hij]
  have hW_map : W.val.map (algebraMap S ℝ) = prodR (fun k => (s k : ℝ)) := by
    change ((algebraMap S ℝ).mapMatrix (L_S.map Matrix.TransvectionStruct.toMatrix).prod) = _
    rw [map_list_prod]
    dsimp [prodR, L_S]
    congr 1
    refine List.ext_getElem (by simp) fun k h1 h2 => by
      simp only [List.getElem_map, List.getElem_ofFn, Matrix.TransvectionStruct.toMatrix]
      exact hmap_transv _ _ _
  have hWinv_map : W.inv.map (algebraMap S ℝ) = invR (fun k => (s k : ℝ)) := by
    change ((algebraMap S ℝ).mapMatrix
      (L_S.reverse.map (Matrix.TransvectionStruct.toMatrix ∘ Matrix.TransvectionStruct.inv)).prod) = _
    rw [map_list_prod]
    dsimp [invR, L_S]
    congr 1
    refine List.ext_getElem (by simp) fun k h1 h2 => by
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, Function.comp_apply,
        Matrix.TransvectionStruct.toMatrix, Matrix.TransvectionStruct.inv, List.length_ofFn]
      simpa using hmap_transv _ _ (-s ⟨N - 1 - k, by simp at h1; omega⟩)
  have hconj_eq : (trailingSubmatrix (W.inv * B * W.val) j).map (Complex.ofRealHom.comp S.subtype) =
      (trailingSubmatrix (invR (fun k => (s k : ℝ)) * BR * prodR (fun k => (s k : ℝ))) j).map Complex.ofReal := by
    ext a b
    have h1 : (W.inv * B * W.val).map (algebraMap S ℝ) =
        invR (fun k => (s k : ℝ)) * BR * prodR (fun k => (s k : ℝ)) := by
      have hmul := ((algebraMap S ℝ).mapMatrix (m := Fin l)).map_mul
      change (algebraMap S ℝ).mapMatrix (W.inv * B * W.val) = _
      rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hWinv_map rfl) hW_map
    have h2 := congrFun (congrFun h1 ⟨j + a.val, by omega⟩) ⟨j + b.val, by omega⟩
    simp only [trailingSubmatrix, Matrix.map_apply, Matrix.submatrix_apply, RingHom.comp_apply,
      Complex.ofRealHom_eq_coe, Subring.coe_subtype] at h2 ⊢
    exact congrArg Complex.ofReal h2
  rw [hconj_eq]
  have hδ_le : δ ≤ (hδ_each ⟨j, hjl⟩ hj1).choose := by
    have h : δ ≤ δs ⟨j, hjl⟩ := Finset.inf'_le (f := δs) (Finset.mem_univ (⟨j, hjl⟩ : Fin l))
    simp only [δs, dif_pos hj1] at h
    exact h
  exact (hδ_each ⟨j, hjl⟩ hj1).choose_spec.2 (fun k => (s k : ℝ))
    (fun k => (hs k).trans_le hδ_le) z hz

/-! ### 4. Downward Schur-complement elimination and diagonal normalization over `DiskRing r S` -/

lemma det_trailingSubmatrix_transvection_mul {R : Type*} [CommRing R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) {i m : Fin l} (him : i.val < m.val) (c : R)
    {j : ℕ} (hjm : j ≤ m.val) :
    (trailingSubmatrix (Matrix.transvection i m c * M) j).det = (trailingSubmatrix M j).det := by
  by_cases hji : j ≤ i.val
  · let i' : Fin (l - j) := ⟨i.val - j, by omega⟩
    let m' : Fin (l - j) := ⟨m.val - j, by omega⟩
    have hne' : i' ≠ m' := fun h => by have := congrArg Fin.val h; dsimp [i', m'] at this; omega
    have hsub : trailingSubmatrix (Matrix.transvection i m c * M) j =
        Matrix.transvection i' m' c * trailingSubmatrix M j := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubmatrix, Matrix.submatrix_apply]
      by_cases ha : a = i'
      · subst a
        have ha_eq : (⟨j + i'.val, by omega⟩ : Fin l) = i := by ext; dsimp [i']; omega
        have hm_eq : (⟨j + m'.val, by omega⟩ : Fin l) = m := by ext; dsimp [m']; omega
        rw [ha_eq, Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_same]
        simp only [Matrix.submatrix_apply, ha_eq, hm_eq]
      · have ha_ne : (⟨j + a.val, by omega⟩ : Fin l) ≠ i := by
          intro h; apply ha; apply Fin.ext; have := congrArg Fin.val h; dsimp [i'] at this ⊢; omega
        rw [Matrix.transvection_mul_apply_of_ne i m _ _ ha_ne, Matrix.transvection_mul_apply_of_ne i' m' _ _ ha]
        rfl
    rw [hsub, Matrix.det_mul, Matrix.det_transvection_of_ne i' m' hne' c, one_mul]
  · have hsub : trailingSubmatrix (Matrix.transvection i m c * M) j = trailingSubmatrix M j := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubmatrix, Matrix.submatrix_apply]
      have ha_ne : (⟨j + a.val, by omega⟩ : Fin l) ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Matrix.transvection_mul_apply_of_ne i m _ _ ha_ne c M
    rw [hsub]

lemma det_trailingSubmatrix_mul_transvection {R : Type*} [CommRing R] {l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) {m k : Fin l} (hkm : k.val < m.val) (c : R)
    {j : ℕ} (hjm : j ≤ m.val) :
    (trailingSubmatrix (M * Matrix.transvection m k c) j).det = (trailingSubmatrix M j).det := by
  by_cases hjk : j ≤ k.val
  · let m' : Fin (l - j) := ⟨m.val - j, by omega⟩
    let k' : Fin (l - j) := ⟨k.val - j, by omega⟩
    have hne' : m' ≠ k' := fun h => by have := congrArg Fin.val h; dsimp [m', k'] at this; omega
    have hsub : trailingSubmatrix (M * Matrix.transvection m k c) j =
        trailingSubmatrix M j * Matrix.transvection m' k' c := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubmatrix, Matrix.submatrix_apply]
      by_cases hb : b = k'
      · subst b
        have hb_eq : (⟨j + k'.val, by omega⟩ : Fin l) = k := by ext; dsimp [k']; omega
        have hm_eq : (⟨j + m'.val, by omega⟩ : Fin l) = m := by ext; dsimp [m']; omega
        rw [hb_eq, Matrix.mul_transvection_apply_same, Matrix.mul_transvection_apply_same]
        simp only [Matrix.submatrix_apply, hb_eq, hm_eq]
      · have hb_ne : (⟨j + b.val, by omega⟩ : Fin l) ≠ k := by
          intro h; apply hb; apply Fin.ext; have := congrArg Fin.val h; dsimp [k'] at this ⊢; omega
        rw [Matrix.mul_transvection_apply_of_ne m k _ _ hb_ne, Matrix.mul_transvection_apply_of_ne m' k' _ _ hb]
        rfl
    rw [hsub, Matrix.det_mul, Matrix.det_transvection_of_ne m' k' hne' c, mul_one]
  · have hsub : trailingSubmatrix (M * Matrix.transvection m k c) j = trailingSubmatrix M j := by
      refine Matrix.ext fun a b => ?_
      simp only [trailingSubmatrix, Matrix.submatrix_apply]
      have hb_ne : (⟨j + b.val, by omega⟩ : Fin l) ≠ k := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact Matrix.mul_transvection_apply_of_ne m k _ _ hb_ne c M
    rw [hsub]

/-- **Trailing-to-leading Schur-complement elimination and diagonal normalization over `DiskRing r S`**. -/
lemma schur_elim_disk_of_trailing_minors {r : ℝ} {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (M : Matrix (Fin l) (Fin l) (DiskRing r S))
    (hunits : ∀ j : ℕ, 1 ≤ j → j < l → IsUnit (trailingSubmatrix M j).det) :
    ∃ U V : Matrix (Fin l) (Fin l) (DiskRing r S),
      IsElemDisk r S U ∧ IsElemDisk r S V ∧ U.det = 1 ∧ V.det = 1 ∧
      U * M * V = Matrix.diagonal (fun i : Fin l => if i.val = 0 then M.det else 1) := by
  have hstep : ∀ steps : ℕ, steps ≤ l - 1 →
      ∃ U V : Matrix (Fin l) (Fin l) (DiskRing r S),
        IsElemDisk r S U ∧ IsElemDisk r S V ∧ U.det = 1 ∧ V.det = 1 ∧
        let N := U * M * V
        (∀ a b : Fin l, l - steps ≤ a.val → a ≠ b → N a b = 0 ∧ N b a = 0) ∧
        (∀ a : Fin l, l - steps ≤ a.val → IsUnit (N a a)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ l - 1 - steps → (trailingSubmatrix N j).det = (trailingSubmatrix M j).det) := by
    intro steps
    induction steps with
    | zero =>
      intro _
      refine ⟨1, 1, IsElemDisk.one r S, IsElemDisk.one r S, Matrix.det_one, Matrix.det_one, ?_, ?_, ?_⟩
      · intro a _ ha; omega
      · intro a ha; omega
      · intro j _ _; simp
    | succ s ih =>
      intro hs
      rcases ih (by omega) with ⟨U, V, hU, hV, hUdet, hVdet, hclear, hdiagU, hminors⟩
      let N := U * M * V
      let m : Fin l := ⟨l - 1 - s, by omega⟩
      have hm1 : 1 ≤ m.val := by dsimp [m]; omega
      have hml : m.val < l := m.isLt
      have htr_diag : trailingSubmatrix N m.val =
          Matrix.diagonal (fun x : Fin (l - m.val) => N ⟨m.val + x.val, by omega⟩ ⟨m.val + x.val, by omega⟩) := by
        refine Matrix.ext fun a b => ?_
        simp only [trailingSubmatrix, Matrix.submatrix_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst b; simp
        · rw [if_neg hab]
          have hne : (⟨m.val + a.val, by omega⟩ : Fin l) ≠ ⟨m.val + b.val, by omega⟩ := fun h =>
            hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          by_cases ha0 : a.val = 0
          · have hb_ge : l - s ≤ m.val + b.val := by
              have hb_pos : 0 < b.val := by by_contra h0; apply hab; apply Fin.ext; omega
              dsimp [m]; omega
            exact (hclear ⟨m.val + b.val, by omega⟩ ⟨m.val + a.val, by omega⟩ hb_ge hne.symm).2
          · have ha_ge : l - s ≤ m.val + a.val := by dsimp [m]; omega
            exact (hclear ⟨m.val + a.val, by omega⟩ ⟨m.val + b.val, by omega⟩ ha_ge hne).1
      have hNm_unit : IsUnit (N m m) := by
        have hdet_eq : (trailingSubmatrix N m.val).det = (trailingSubmatrix M m.val).det :=
          hminors m.val hm1 (by dsimp [m]; omega)
        have hdet_u : IsUnit (trailingSubmatrix N m.val).det := hdet_eq ▸ hunits m.val hm1 hml
        rw [htr_diag, Matrix.det_diagonal] at hdet_u
        have h0_mem : (⟨0, by omega⟩ : Fin (l - m.val)) ∈ (Finset.univ : Finset (Fin (l - m.val))) :=
          Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0_mem] at hdet_u
        have hNm_eq : N ⟨m.val + 0, by omega⟩ ⟨m.val + 0, by omega⟩ = N m m := rfl
        rw [hNm_eq] at hdet_u
        exact isUnit_of_mul_isUnit_left hdet_u
      rcases hNm_unit with ⟨u_m, hu_m⟩
      let inv_m : DiskRing r S := u_m.inv
      have hmul_inv : N m m * inv_m = 1 := by rw [← hu_m]; exact u_m.val_inv
      have hinv_mul : inv_m * N m m = 1 := by rw [← hu_m]; exact u_m.inv_val
      have hleft_clear : ∀ k ≤ m.val,
          ∃ L : Matrix (Fin l) (Fin l) (DiskRing r S),
            IsElemDisk r S L ∧ L.det = 1 ∧
            (∀ a b : Fin l, m.val ≤ a.val → (L * N) a b = N a b) ∧
            (∀ a b : Fin l, l - s ≤ b.val → a ≠ b → (L * N) a b = 0) ∧
            (∀ a : Fin l, a.val < k → (L * N) a m = 0) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ m.val → (trailingSubmatrix (L * N) j).det = (trailingSubmatrix N j).det) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨1, IsElemDisk.one r S, Matrix.det_one, fun _ _ _ => by simp,
            fun a b hb hab => by simpa using (hclear b a hb hab.symm).2,
            fun _ h => by omega, fun _ _ _ => by simp⟩
        | succ k ihk =>
          intro hk
          rcases ihk (by omega) with ⟨L, hL, hLdet, hLbot, hLright, hLcol, hLmin⟩
          let i : Fin l := ⟨k, by omega⟩
          have him : i.val < m.val := by dsimp [i]; omega
          have hine : i ≠ m := fun h => by have := congrArg Fin.val h; dsimp [i] at this; omega
          let c : DiskRing r S := -((L * N) i m * inv_m)
          let E := Matrix.transvection i m c
          refine ⟨E * L, IsElemDisk.mul (IsElemDisk.transvection i m hine c) hL,
            by rw [Matrix.det_mul, Matrix.det_transvection_of_ne i m hine c, one_mul, hLdet], ?_, ?_, ?_, ?_⟩
          · intro a b ha
            rw [Matrix.mul_assoc]
            have hne : a ≠ i := fun h => by have := congrArg Fin.val h; dsimp [i] at this; omega
            dsimp only [E]
            rw [Matrix.transvection_mul_apply_of_ne i m a b hne, hLbot a b ha]
          · intro a b hb hab
            rw [Matrix.mul_assoc]
            dsimp only [E]
            by_cases ha : a = i
            · subst a
              rw [Matrix.transvection_mul_apply_same, hLright i b hb hab]
              have hmb : m ≠ b := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              rw [hLbot m b le_rfl]; dsimp only [N]; rw [(hclear b m hb hmb.symm).2, mul_zero, add_zero]
            · rw [Matrix.transvection_mul_apply_of_ne i m a b ha]
              exact hLright a b hb hab
          · intro a ha
            rw [Matrix.mul_assoc]
            dsimp only [E]
            by_cases hai : a = i
            · subst a
              rw [Matrix.transvection_mul_apply_same, hLbot m m le_rfl]
              dsimp [c]
              calc (L * N) i m + -((L * N) i m * inv_m) * N m m
                  = (L * N) i m - (L * N) i m * (inv_m * N m m) := by ring
                _ = 0 := by rw [hinv_mul, mul_one, sub_self]
            · rw [Matrix.transvection_mul_apply_of_ne i m a m hai]
              have hak : a.val < k := by have : a.val ≠ k := fun h => hai (Fin.ext h); omega
              exact hLcol a hak
          · intro j hj1 hjm
            rw [Matrix.mul_assoc]
            dsimp only [E]
            rw [det_trailingSubmatrix_transvection_mul (L * N) him c hjm]
            exact hLmin j hj1 hjm
      rcases hleft_clear m.val le_rfl with ⟨L, hL, hLdet, hLbot, hLright, hLcol, hLmin⟩
      let N₁ := L * N
      have hright_clear : ∀ k ≤ m.val,
          ∃ R : Matrix (Fin l) (Fin l) (DiskRing r S),
            IsElemDisk r S R ∧ R.det = 1 ∧
            (∀ a b : Fin l, m.val ≤ b.val → (N₁ * R) a b = N₁ a b) ∧
            (∀ a b : Fin l, l - s ≤ a.val → a ≠ b → (N₁ * R) a b = 0) ∧
            (∀ b : Fin l, b.val < k → (N₁ * R) m b = 0) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ m.val → (trailingSubmatrix (N₁ * R) j).det = (trailingSubmatrix N₁ j).det) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨1, IsElemDisk.one r S, Matrix.det_one, fun _ _ _ => by simp,
            fun a b ha hab => by
              dsimp only [N₁]
              rw [Matrix.mul_one, hLbot a b (by dsimp [m]; omega)]
              exact (hclear a b ha hab).1,
            fun _ h => by omega, fun _ _ _ => by simp⟩
        | succ k ihk =>
          intro hk
          rcases ihk (by omega) with ⟨R, hR, hRdet, hRright, hRbot, hRrow, hRmin⟩
          let col : Fin l := ⟨k, by omega⟩
          have hcm : col.val < m.val := by dsimp [col]; omega
          have hne : m ≠ col := fun h => by have := congrArg Fin.val h; dsimp [col] at this; omega
          let c : DiskRing r S := -(inv_m * (N₁ * R) m col)
          let E := Matrix.transvection m col c
          refine ⟨R * E, IsElemDisk.mul hR (IsElemDisk.transvection m col hne c),
            by rw [Matrix.det_mul, hRdet, Matrix.det_transvection_of_ne m col hne c, mul_one], ?_, ?_, ?_, ?_⟩
          · intro a b hb
            rw [← Matrix.mul_assoc]
            have hbc : b ≠ col := fun h => by have := congrArg Fin.val h; dsimp [col] at this; omega
            dsimp only [E]
            rw [Matrix.mul_transvection_apply_of_ne m col a b hbc, hRright a b hb]
          · intro a b ha hab
            rw [← Matrix.mul_assoc]
            dsimp only [E]
            by_cases hb : b = col
            · subst b
              rw [Matrix.mul_transvection_apply_same, hRbot a col ha hab]
              have ham : a ≠ m := fun h => by have := congrArg Fin.val h; dsimp [m] at this; omega
              rw [hRright a m le_rfl]
              dsimp only [N₁]
              rw [hLbot a m (by dsimp [m]; omega)]; dsimp only [N]; rw [(hclear a m ha ham).1, mul_zero, add_zero]
            · rw [Matrix.mul_transvection_apply_of_ne m col a b hb]
              exact hRbot a b ha hab
          · intro b hb
            rw [← Matrix.mul_assoc]
            dsimp only [E]
            by_cases hbc : b = col
            · subst b
              rw [Matrix.mul_transvection_apply_same, hRright m m le_rfl]
              have hN1mm : N₁ m m = N m m := hLbot m m le_rfl
              rw [hN1mm]
              dsimp [c]
              calc (N₁ * R) m col + -(inv_m * (N₁ * R) m col) * N m m
                  = (N₁ * R) m col - (N m m * inv_m) * (N₁ * R) m col := by ring
                _ = 0 := by rw [hmul_inv, one_mul, sub_self]
            · rw [Matrix.mul_transvection_apply_of_ne m col m b hbc]
              have hbk : b.val < k := by have : b.val ≠ k := fun h => hbc (Fin.ext h); omega
              exact hRrow b hbk
          · intro j hj1 hjm
            rw [← Matrix.mul_assoc]
            dsimp only [E]
            rw [det_trailingSubmatrix_mul_transvection (N₁ * R) hcm c hjm]
            exact hRmin j hj1 hjm
      rcases hright_clear m.val le_rfl with ⟨R, hR, hRdet, hRright, hRbot, hRrow, hRmin⟩
      refine ⟨L * U, V * R, IsElemDisk.mul hL hU, IsElemDisk.mul hV hR,
        by rw [Matrix.det_mul, hLdet, hUdet, one_mul],
        by rw [Matrix.det_mul, hVdet, hRdet, one_mul], ?_, ?_, ?_⟩
      · intro a b ha hab
        have hN2 : (L * U) * M * (V * R) = N₁ * R := by simp [N₁, N, Matrix.mul_assoc]
        rw [hN2]
        by_cases ham : a = m
        · subst a
          constructor
          · by_cases hbm : b.val < m.val
            · exact hRrow b hbm
            · rw [hRright m b (by omega)]
              dsimp only [N₁]
              rw [hLbot m b le_rfl]
              have hb_ge : l - s ≤ b.val := by
                have hne : b.val ≠ m.val := fun h => hab (Fin.ext h.symm)
                dsimp [m] at *; omega
              exact (hclear b m hb_ge hab.symm).2
          · rw [hRright b m le_rfl]
            dsimp only [N₁]
            by_cases hbm : b.val < m.val
            · exact hLcol b hbm
            · rw [hLbot b m (by omega)]
              have hb_ge : l - s ≤ b.val := by
                have hne : b.val ≠ m.val := fun h => hab (Fin.ext h.symm)
                dsimp [m] at *; omega
              exact (hclear b m hb_ge hab.symm).1
        · have ha_ge : l - s ≤ a.val := by
            have hne : a.val ≠ m.val := fun h => ham (Fin.ext h)
            dsimp [m] at *; omega
          constructor
          · exact hRbot a b ha_ge hab
          · rw [hRright b a (by dsimp [m]; omega)]
            exact hLright b a ha_ge hab.symm
      · intro a ha
        have hN2 : (L * U) * M * (V * R) = N₁ * R := by simp [N₁, N, Matrix.mul_assoc]
        rw [hN2, hRright a a (by dsimp [m]; omega)]
        dsimp only [N₁]
        rw [hLbot a a (by dsimp [m]; omega)]
        by_cases ham : a = m
        · subst a; exact ⟨u_m, hu_m⟩
        · have ha_ge : l - s ≤ a.val := by
            have hne : a.val ≠ m.val := fun h => ham (Fin.ext h)
            dsimp [m] at *; omega
          exact hdiagU a ha_ge
      · intro j hj1 hjm
        have hN2 : (L * U) * M * (V * R) = N₁ * R := by simp [N₁, N, Matrix.mul_assoc]
        rw [hN2, hRmin j hj1 (by dsimp [m]; omega), hLmin j hj1 (by dsimp [m]; omega),
          hminors j hj1 (by omega)]
  rcases hstep (l - 1) le_rfl with ⟨U, V, hU, hV, hUdet, hVdet, hclear, hdiagU, _⟩
  let N := U * M * V
  have hN_diag : N = Matrix.diagonal (fun a : Fin l => N a a) := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst b; simp
    · rw [if_neg hab]
      by_cases ha0 : a.val = 0
      · have hb1 : l - (l - 1) ≤ b.val := by
          have hb0 : b.val ≠ 0 := fun h => hab (Fin.ext (by omega))
          omega
        exact (hclear b a hb1 (Ne.symm hab)).2
      · exact (hclear a b (by omega) hab).1
  let i₀ : Fin l := ⟨0, hl⟩
  have hnorm : ∀ s : Finset (Fin l), i₀ ∉ s →
      ∃ D_L : Matrix (Fin l) (Fin l) (DiskRing r S),
        IsElemDisk r S D_L ∧ D_L.det = 1 ∧
        D_L * Matrix.diagonal (fun a : Fin l => N a a) =
          Matrix.diagonal (fun a : Fin l =>
            if a = i₀ then N i₀ i₀ * ∏ k ∈ s, N k k
            else if a ∈ s then 1 else N a a) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, IsElemDisk.one r S, Matrix.det_one, ?_⟩
      rw [Matrix.one_mul]; congr 1; funext a; by_cases ha : a = i₀ <;> simp [ha]
    | @insert k s hks ih =>
      have hk0 : i₀ ≠ k := fun h => hs (h ▸ Finset.mem_insert_self k s)
      have hs' : i₀ ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
      rcases ih hs' with ⟨D_L, hDL, hDLdet, hDL_eq⟩
      have hk_ge : l - (l - 1) ≤ k.val := by
        have hk1 : k.val ≠ 0 := fun h => hk0 (Fin.ext h.symm)
        omega
      rcases hdiagU k hk_ge with ⟨uk, huk⟩
      let E := Matrix.diagonal (fun x : Fin l => if x = i₀ then (uk : DiskRing r S) else if x = k then uk.inv else 1)
      have hE_el : IsElemDisk r S E := isElemDisk_diagPair hk0 uk.val_inv
      have hE_det : E.det = 1 := by
        dsimp only [E]
        rw [← diagPair_eq_transvections hk0 uk.val_inv]
        simp [signedSwapElem, Matrix.det_mul, Matrix.det_transvection_of_ne i₀ k hk0,
          Matrix.det_transvection_of_ne k i₀ hk0.symm]
      refine ⟨E * D_L, IsElemDisk.mul hE_el hDL, by rw [Matrix.det_mul, hE_det, hDLdet, one_mul], ?_⟩
      rw [Matrix.mul_assoc, hDL_eq, Matrix.diagonal_mul_diagonal]
      congr 1; funext a
      by_cases ha0 : a = i₀
      · subst a
        rw [if_pos rfl, if_pos rfl, if_pos rfl, Finset.prod_insert hks, huk]
        change (U * M * V) k k * (N i₀ i₀ * ∏ x ∈ s, N x x) = N i₀ i₀ * (N k k * ∏ x ∈ s, N x x)
        dsimp only [N]; ring
      · by_cases hak : a = k
        · subst a
          rw [if_neg ha0, if_pos rfl, if_neg ha0, if_neg hks, if_neg ha0, if_pos (Finset.mem_insert_self k s)]
          change uk.inv * (U * M * V) k k = 1
          rw [← huk, uk.inv_val]
        · rw [if_neg ha0, if_neg hak, one_mul, if_neg ha0, if_neg ha0]
          by_cases has : a ∈ s
          · rw [if_pos has, if_pos (Finset.mem_insert_of_mem has)]
          · rw [if_neg has, if_neg (by simp [hak, has])]
  rcases hnorm (Finset.univ.erase i₀) (Finset.notMem_erase i₀ _) with ⟨D_L, hDL, hDLdet, hDL_eq⟩
  refine ⟨D_L * U, V, IsElemDisk.mul hDL hU, hV,
    by rw [Matrix.det_mul, hDLdet, hUdet, one_mul], hVdet, ?_⟩
  have hprod : (D_L * U) * M * V = D_L * N := by simp [N, Matrix.mul_assoc]
  rw [hprod, hN_diag, hDL_eq]
  have hdet_N : N i₀ i₀ * ∏ k ∈ Finset.univ.erase i₀, N k k = M.det := by
    have h1 : N.det = M.det := by
      dsimp [N]; rw [Matrix.det_mul, Matrix.det_mul, hUdet, hVdet, one_mul, mul_one]
    rw [← h1]
    conv_rhs => rw [hN_diag, Matrix.det_diagonal]
    exact Finset.mul_prod_erase Finset.univ (fun a : Fin l => N a a) (Finset.mem_univ i₀)
  congr 1; funext a
  by_cases ha0 : a.val = 0
  · have ha : a = i₀ := Fin.ext ha0
    rw [if_pos ha, if_pos ha0, hdet_N]
  · have ha : a ≠ i₀ := fun h => ha0 (congrArg Fin.val h)
    rw [if_neg ha, if_pos (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩), if_neg ha0]

/-! ### 5. Section 3.1 Main Theorem (`dense_disk_normalization`) -/

/-- **Section 3.1 (Dense-ring holomorphic normalization)**. -/
theorem dense_disk_normalization {S : Subring ℝ} (hdense : Dense (S : Set ℝ))
    {l : ℕ} (hl : 1 ≤ l) (B : Matrix (Fin l) (Fin l) S)
    {ρ σ r : ℝ} (hσ0 : 0 ≤ σ) (hr_pos : 0 < r) (hr_lt : r * σ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ U V : Matrix (Fin l) (Fin l) (DiskRing r S),
      IsElemDisk r S U ∧ IsElemDisk r S V ∧
      U * (((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C).map (polyToDisk r S)) * V =
        (diagTargetPoly (revCharPoly B)).map (polyToDisk r S) := by
  rcases exists_sl_subring_trailing_minors_ne_zero hdense hl B hσ0 hr_pos hr_lt hdom hsub with
    ⟨W, _, hWminors⟩
  let B' : Matrix (Fin l) (Fin l) S := W.inv * B * W.val
  let M_poly : Matrix (Fin l) (Fin l) S[X] :=
    (1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C
  let M'_poly : Matrix (Fin l) (Fin l) S[X] :=
    (1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B'.map Polynomial.C
  let M' : Matrix (Fin l) (Fin l) (DiskRing r S) := M'_poly.map (polyToDisk r S)
  have hconj : W.inv.map (constToDisk r S) * M_poly.map (polyToDisk r S) * W.val.map (constToDisk r S) = M' := by
    have hpoly : W.inv.map Polynomial.C * M_poly * W.val.map Polynomial.C = M'_poly := by
      dsimp only [M_poly, M'_poly, B']
      have h1 : W.inv.map Polynomial.C * (1 : Matrix (Fin l) (Fin l) S[X]) * W.val.map Polynomial.C = 1 := by
        rw [Matrix.mul_one, ← Matrix.map_mul, W.inv_val]
        exact Matrix.map_one Polynomial.C (map_zero _) (map_one _)
      have h2 : W.inv.map Polynomial.C * ((Polynomial.X : S[X]) • B.map Polynomial.C) * W.val.map Polynomial.C =
          (Polynomial.X : S[X]) • (W.inv * B * W.val).map Polynomial.C := by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    have hmap := congrArg ((polyToDisk r S).mapMatrix) hpoly
    simpa [M', constToDisk, Matrix.map_mul, Matrix.map_map] using hmap
  have hunits : ∀ j : ℕ, 1 ≤ j → j < l → IsUnit (trailingSubmatrix M' j).det := by
    intro j hj1 hjl
    let f : DiskRing r S := (trailingSubmatrix M' j).det
    have hf0 : PowerSeries.constantCoeff f.val = (1 : Sˣ) := by
      have hsub_poly : trailingSubmatrix M' j = (trailingSubmatrix M'_poly j).map (polyToDisk r S) := rfl
      have hdet_poly : f = polyToDisk r S (trailingSubmatrix M'_poly j).det := by
        dsimp [f]; rw [hsub_poly]
        change ((polyToDisk r S).mapMatrix (trailingSubmatrix M'_poly j)).det = _
        rw [← RingHom.map_det]
      rw [hdet_poly]
      change PowerSeries.constantCoeff ((trailingSubmatrix M'_poly j).det : PowerSeries S) = 1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      change (Polynomial.evalRingHom (0 : S)) (trailingSubmatrix M'_poly j).det = 1
      rw [RingHom.map_det]
      have h1 : (Polynomial.evalRingHom (0 : S)).mapMatrix (trailingSubmatrix M'_poly j) = 1 := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, trailingSubmatrix, Matrix.submatrix_apply,
          M'_poly, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          zero_mul, sub_zero]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (⟨j + a.val, by omega⟩ : Fin l) ≠ ⟨j + b.val, by omega⟩ := fun h =>
            hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hab, hne]
      rw [h1, Matrix.det_one]
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z ≠ 0 := by
      intro z hz
      have hzr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [show evalDisk f z = evalDisk (trailingSubmatrix M' j).det z from rfl, evalDisk_det _ hzr]
      have hmat : (trailingSubmatrix M' j).map (fun g => evalDisk g z) =
          (1 : Matrix (Fin (l - j)) (Fin (l - j)) ℂ) -
            z • (trailingSubmatrix B' j).map (Complex.ofRealHom.comp S.subtype) := by
        ext a b
        simp only [Matrix.map_apply, trailingSubmatrix, Matrix.submatrix_apply, M', M'_poly,
          Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, evalDisk_polyToDisk,
          Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        by_cases hab : a = b
        · subst hab; simp
        · have hne' : (⟨j + a.val, by omega⟩ : Fin l) ≠ ⟨j + b.val, by omega⟩ := fun h =>
            hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hab, hne']
      rw [hmat]
      exact hWminors j hj1 hjl z hz
    rcases disk_inv_of_ne_zero hr_pos f 1 hf0 hne with ⟨g, hfg⟩
    exact isUnit_iff_exists_inv.mpr ⟨g, hfg⟩
  rcases schur_elim_disk_of_trailing_minors hl M' hunits with ⟨U', V', hU', hV', _, _, hdiag⟩
  refine ⟨U' * W.inv.map (constToDisk r S), W.val.map (constToDisk r S) * V',
    IsElemDisk.mul hU' (IsElemDisk.constUnit W⁻¹),
    IsElemDisk.mul (IsElemDisk.constUnit W) hV', ?_⟩
  have hprod : (U' * W.inv.map (constToDisk r S)) * M_poly.map (polyToDisk r S) *
      (W.val.map (constToDisk r S) * V') = U' * M' * V' := by
    rw [← hconj]; simp [Matrix.mul_assoc]
  rw [hprod, hdiag]
  have hdetM' : M'.det = polyToDisk r S (revCharPoly B) := by
    have h1 : M'.det = (M_poly.map (polyToDisk r S)).det := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (M_poly.map (polyToDisk r S)).det,
        mul_assoc, ← Matrix.det_mul]
      have hWW : W.inv.map (constToDisk r S) * W.val.map (constToDisk r S) = 1 := by
        rw [← Matrix.map_mul, W.inv_val]
        exact Matrix.map_one (constToDisk r S) (map_zero _) (map_one _)
      rw [hWW, Matrix.det_one, mul_one]
    rw [h1]
    change ((polyToDisk r S).mapMatrix M_poly).det = _
    rw [← RingHom.map_det]; rfl
  rw [hdetM']
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst j
    by_cases hi0 : i.val = 0 <;> simp [diagTargetPoly, hi0]
  · simp [diagTargetPoly, hij]

end GeneralizedSpectralConjecture
