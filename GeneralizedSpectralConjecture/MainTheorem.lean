import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.SubringDichotomy
import GeneralizedSpectralConjecture.ShiftEquivAlgebra
import GeneralizedSpectralConjecture.WeightedSeries
import GeneralizedSpectralConjecture.StrongShiftEquiv
import GeneralizedSpectralConjecture.ScalarRenewal
import GeneralizedSpectralConjecture.HolomorphicRing
import GeneralizedSpectralConjecture.IntegerNormalization
import GeneralizedSpectralConjecture.GraphAssembly

/-!
# Presentation Equivalence and the Generalized Spectral Conjecture (§6 & Theorem 1.1)

This file completes the proof of both the weak and strong Generalized Spectral Conjecture
(Theorem 1.1) for every unital subring `S : Subring ℝ`:

* **Elementary polynomial elimination of destination-suffix expansion (`expandMat_elemPoly_equiv`)**:
  for any zero-constant delay graph `W ∈ M_M(R[X])` with every vertex having incoming degree `≥ 1`,
  `I - X • expandMat W` is `IsElemPoly`-equivalent over `R[X]` to `(I - W) ⊕ I_{N - M}`.
* **Elementary polynomial elimination of the shared stage chain (`stage_pencil_elemPoly_equiv`)**:
  using the pure-polynomial 2-transvection pivot identity `[1 - X q, -X] E(-q) E(X) = [1, 0]` over
  `S[X]`, `I - stageDelayGraph ga` is `IsElemPoly`-equivalent over `S[X]` to `(I - X • B) ⊕ I_m`.
* **Proposition 6.1 (`proposition_6_1_graph_module`)**: over `S[T;T⁻¹]`, the Laurent presentations
  `I - T A` and `I - T B` are unimodularly equivalent after adjoining identity blocks.
* **Theorem 1.1 (`theorem_1_1_generalized_spectral_conjecture`)**: every finite matrix `B ∈ M_l(S)`
  over any unital subring `S ⊆ ℝ` satisfying the dominant simple positive eigenvalue condition and
  the trace conditions (`DenseTraceCondition` when `S ≠ ⊥`, `SubringIntegerTraceCondition` when
  `S = ⊥`) is both strongly shift equivalent and shift equivalent over `S` to a primitive matrix
  `A ∈ M_N(S)`. No external comparison theorem is needed because the stage-and-expansion reduction
  is already realized by `IsElemPoly` over `S[X]`.
-/

open scoped Matrix Polynomial BigOperators
open Filter Topology LaurentPolynomial

namespace GeneralizedSpectralConjecture

/-! ### Part 1: Elementary polynomial matrix utilities (`IsElemPoly`) -/

/-- Any unitriangular polynomial matrix with respect to a strict rank ordering `rk : Fin N → ℕ`
is elementary (`IsElemPoly`). -/
lemma isElemPoly_of_rank_unitriangular {R : Type*} [CommRing R] {N : ℕ}
    (rk : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) R[X])
    (hdiag : ∀ i : Fin N, M i i = 1)
    (hoff : ∀ i j : Fin N, i ≠ j → M i j ≠ 0 → rk j < rk i) :
    IsElemPoly M := by
  classical
  have hstrong : ∀ k : ℕ, ∀ M : Matrix (Fin N) (Fin N) R[X],
      (∀ i, M i i = 1) →
      (∀ i j, i ≠ j → M i j ≠ 0 → rk j < rk i) →
      (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0).card ≤ k →
      IsElemPoly M := by
    intro k
    induction k with
    | zero =>
      intro M hdiag hoff hcard
      have hM1 : M = 1 := by
        funext i j
        rw [Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl]; exact hdiag i
        · rw [if_neg hij]
          by_contra hne
          have hmem : (i, j) ∈ Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hne⟩
          have hpos : 0 < (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0).card :=
            Finset.card_pos.mpr ⟨(i, j), hmem⟩
          omega
      rw [hM1]; exact IsElemPoly.one
    | succ k ih =>
      intro M hdiag hoff hcard
      let S_nz := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0
      by_cases hemp : S_nz = ∅
      · exact ih M hdiag hoff (by rw [show (Finset.univ.filter _) = S_nz from rfl, hemp]; simp)
      · have hne : S_nz.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        rcases Finset.exists_min_image S_nz (fun p : Fin N × Fin N => rk p.2) hne with ⟨⟨i₀, j₀⟩, hp₀_mem, hp₀_min⟩
        have hp₀_props := (Finset.mem_filter.mp hp₀_mem).2
        have hij₀ : i₀ ≠ j₀ := hp₀_props.1
        have hM_nz : M i₀ j₀ ≠ 0 := hp₀_props.2
        -- Row `j₀` has zero off-diagonal entries by minimality of `rk j₀`!
        have hrow_j0 : ∀ c : Fin N, c ≠ j₀ → M j₀ c = 0 := by
          intro c hc
          by_contra hne_c
          have hc_mem : (j₀, c) ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm, hne_c⟩
          have hle : rk j₀ ≤ rk c := hp₀_min (j₀, c) hc_mem
          have hlt := hoff j₀ c hc.symm hne_c
          omega
        let E : Matrix (Fin N) (Fin N) R[X] := Matrix.transvection i₀ j₀ (-M i₀ j₀)
        let E_inv : Matrix (Fin N) (Fin N) R[X] := Matrix.transvection i₀ j₀ (M i₀ j₀)
        let M' : Matrix (Fin N) (Fin N) R[X] := E * M
        have hM'_entry : ∀ i j : Fin N, M' i j = if i = i₀ ∧ j = j₀ then 0 else M i j := by
          intro i j
          dsimp only [M', E]
          by_cases hi : i = i₀
          · subst hi
            rw [Matrix.transvection_mul_apply_same]
            by_cases hj : j = j₀
            · rw [hj, if_pos ⟨rfl, rfl⟩, hdiag j₀, mul_one, add_neg_cancel]
            · rw [if_neg (fun h => hj h.2), hrow_j0 j hj, mul_zero, add_zero]
          · rw [Matrix.transvection_mul_apply_of_ne _ _ i j hi, if_neg (fun h => hi h.1)]
        have hM'_diag : ∀ i : Fin N, M' i i = 1 := by
          intro i; rw [hM'_entry i i]
          rw [if_neg (fun h => hij₀ (h.1.symm.trans h.2))]; exact hdiag i
        have hM'_off : ∀ i j : Fin N, i ≠ j → M' i j ≠ 0 → rk j < rk i := by
          intro i j hij hne'
          rw [hM'_entry i j] at hne'
          split_ifs at hne'
          · exact absurd rfl hne'
          · exact hoff i j hij hne'
        have hcard' : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M' p.1 p.2 ≠ 0).card ≤ k := by
          have hsub : (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2 ∧ M' p.1 p.2 ≠ 0) ⊆
              S_nz.erase (i₀, j₀) := by
            intro ⟨i, j⟩ hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨hij, hne'⟩
            rw [hM'_entry i j] at hne'
            have hne_pair : (i, j) ≠ (i₀, j₀) := by
              intro heq
              have h1 : i = i₀ := congrArg Prod.fst heq
              have h2 : j = j₀ := congrArg Prod.snd heq
              rw [if_pos ⟨h1, h2⟩] at hne'; exact hne' rfl
            rw [if_neg (fun h => hne_pair (Prod.ext h.1 h.2))] at hne'
            exact Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hne'⟩⟩
          have hle1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hp₀_mem] at hle1
          have hpos : 1 ≤ S_nz.card := Finset.one_le_card.mpr hne
          change S_nz.card ≤ k + 1 at hcard
          omega
        have hM'_elem : IsElemPoly M' := ih M' hM'_diag hM'_off hcard'
        have hM_eq : M = E_inv * M' := by
          dsimp only [M', E_inv, E]
          rw [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same i₀ j₀ hij₀, add_neg_cancel,
            Matrix.transvection_zero, Matrix.one_mul]
        rw [hM_eq]
        exact IsElemPoly.mul (IsElemPoly.transv i₀ j₀ hij₀ (M i₀ j₀)) hM'_elem
  exact hstrong _ M hdiag hoff le_rfl

/-- Permutation matrix `permMat σ i j = (if σ j = i then 1 else 0)`. -/
def permMat {R : Type*} [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if σ j = i then 1 else 0

lemma permMat_mul_symm {R : Type*} [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N) :
    permMat (R := R) σ * permMat (R := R) σ.symm = 1 := by
  funext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [permMat, eq_comm]
  · intro k _ hk
    have : σ k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [permMat, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_symm_mul {R : Type*} [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N) :
    permMat (R := R) σ.symm * permMat (R := R) σ = 1 := by
  simpa using permMat_mul_symm (R := R) σ.symm

lemma isElemPoly_permMat {R : Type*} [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N) :
    IsElemPoly ((permMat (R := R) σ).map Polynomial.C) :=
  IsElemPoly.const ⟨permMat σ, permMat σ.symm, permMat_mul_symm σ, permMat_symm_mul σ⟩

lemma permMat_conj {R : Type*} [CommRing R] {N : ℕ} (σ : Fin N ≃ Fin N)
    (M : Matrix (Fin N) (Fin N) R[X]) :
    (permMat (R := R) σ).map Polynomial.C * M * (permMat (R := R) σ.symm).map Polynomial.C =
      M.reindex σ σ := by
  funext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, permMat,
    Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro a _ ha
      have : σ a ≠ i := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    have : σ.symm j ≠ b := hb.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every `IsElemPoly` matrix maps under `Polynomial.toLaurent` to a unit over `R[T;T⁻¹]`. -/
lemma IsElemPoly.toLaurentUnit {R : Type*} [CommRing R] {n : ℕ}
    {U : Matrix (Fin n) (Fin n) R[X]} (hU : IsElemPoly U) :
    ∃ u : (Matrix (Fin n) (Fin n) R[T;T⁻¹])ˣ, u.val = U.map Polynomial.toLaurent := by
  rcases hU.exists_inv with ⟨V, _, hUV, hVU⟩
  let toL : R[X] →+* R[T;T⁻¹] := Polynomial.toLaurentAlg.toRingHom
  have h1 : toL.mapMatrix U * toL.mapMatrix V = 1 := by rw [← map_mul, hUV, map_one]
  have h2 : toL.mapMatrix V * toL.mapMatrix U = 1 := by rw [← map_mul, hVU, map_one]
  refine ⟨⟨toL.mapMatrix U, toL.mapMatrix V, h1, h2⟩, ?_⟩
  funext i j; simp [toL]

/-- Reindexing an `IsElemPoly` matrix by `finCongr h` preserves `IsElemPoly`. -/
lemma isElemPoly_finCongr {R : Type*} [CommRing R] {m n : ℕ} (h : m = n)
    {A : Matrix (Fin m) (Fin m) R[X]} (hA : IsElemPoly A) :
    IsElemPoly (A.reindex (finCongr h) (finCongr h)) := by
  subst h; simpa using hA

/-! ### Part 2: Elementary Polynomial Elimination of Destination-Suffix Expansion -/

lemma expandOrder_ge {R : Type*} [CommRing R] {M : ℕ}
    {W : Matrix (Fin M) (Fin M) R[X]} (hin : ∀ u : Fin M, 1 ≤ inDeg W u) :
    M ≤ expandOrder W := by
  dsimp [expandOrder]
  have hinj : Function.Injective (fun u : Fin M => (⟨u, ⟨0, hin u⟩⟩ : ExpandVert W)) := by
    intro u₁ u₂ h; exact congrArg Sigma.fst h
  simpa using Fintype.card_le_of_injective _ hinj

/-- **Destination-suffix expansion preserves the `IsElemPoly` class**:
For any zero-constant polynomial matrix `W ∈ M_M(R[X])` with `1 ≤ inDeg W u` for every `u`,
`I - X • expandMat W` is `IsElemPoly`-equivalent over `R[X]` to `(I - W) ⊕ I_{N - M}`. -/
theorem expandMat_elemPoly_equiv {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X])
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hin : ∀ u : Fin M, 1 ≤ inDeg W u) :
    ∃ (U V : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) R[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin (expandOrder W)) (Fin (expandOrder W)) R[X]) -
        (Polynomial.X : R[X]) • (expandMat W).map Polynomial.C) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin M) (Fin M) R[X]) - W)
        0 0 (1 : Matrix (Fin (expandOrder W - M)) (Fin (expandOrder W - M)) R[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (expandOrder_ge hin))))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (expandOrder_ge hin))))) := by
  let N : ℕ := expandOrder W
  have hMN : M ≤ N := expandOrder_ge hin
  have hsz : M + (N - M) = N := Nat.add_sub_of_le hMN
  -- Build splitting equivalence `e_split : Fin M ⊕ Fin (N - M) ≃ ExpandVert W` sending `inl u ↦ ⟨u, 0⟩`.
  let e_main : {x : ExpandVert W // x.2.val = 0} ≃ Fin M :=
    { toFun := fun x => x.1.1
      invFun := fun u => ⟨⟨u, ⟨0, hin u⟩⟩, rfl⟩
      left_inv := fun ⟨⟨u, s⟩, hs⟩ =>
        Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using hs.symm))))
      right_inv := fun _ => rfl }
  have hcard_main : Fintype.card {x : ExpandVert W // x.2.val = 0} = M :=
    (Fintype.card_congr e_main).trans (Fintype.card_fin M)
  have hcard_rem : Fintype.card {x : ExpandVert W // ¬ x.2.val = 0} = N - M := by
    have hsum := Fintype.card_subtype_compl (fun x : ExpandVert W => x.2.val = 0)
    rw [hcard_main] at hsum
    change Fintype.card {x : ExpandVert W // ¬ x.2.val = 0} = Fintype.card (ExpandVert W) - M
    omega
  let e_rem : {x : ExpandVert W // ¬ x.2.val = 0} ≃ Fin (N - M) := Fintype.equivFinOfCardEq hcard_rem
  let e_split : Fin M ⊕ Fin (N - M) ≃ ExpandVert W :=
    (Equiv.sumCongr e_main.symm e_rem.symm).trans (Equiv.sumCompl (fun x : ExpandVert W => x.2.val = 0))
  let e_block : Fin M ⊕ Fin (N - M) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz)
  let e_target : ExpandVert W ≃ Fin N := e_split.symm.trans e_block
  have he_inl : ∀ u : Fin M, e_split (Sum.inl u) = ⟨u, ⟨0, hin u⟩⟩ := fun _ => rfl
  have he_inr : ∀ k : Fin (N - M), (e_split (Sum.inr k)).2.val ≠ 0 := fun k => (e_rem.symm k).2
  -- Define `P_sig = 1 - X • expandMatSigma W`, unitriangular `V_sig` and `U_sig`.
  let P_sig : Matrix (ExpandVert W) (ExpandVert W) R[X] :=
    1 - (Polynomial.X : R[X]) • (expandMatSigma W).map Polynomial.C
  let V_sig : Matrix (ExpandVert W) (ExpandVert W) R[X] :=
    Matrix.of fun x y => if x.1 = y.1 ∧ y.2.val ≤ x.2.val then Polynomial.X ^ (x.2.val - y.2.val) else 0
  have hPV_suffix : ∀ x y : ExpandVert W, x.2.val ≠ 0 →
      (P_sig * V_sig) x y = if x = y then 1 else 0 := by
    intro x y hx
    rw [Matrix.mul_apply]
    let xprev : ExpandVert W := ⟨x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩⟩
    have hx_ne_prev : x ≠ xprev := by
      intro h
      have h2 : x.2.val = xprev.2.val := by
        have := congrArg (fun z : ExpandVert W => z.2.val) h; exact this
      dsimp [xprev] at h2; omega
    have hsub : ({x, xprev} : Finset (ExpandVert W)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hx_ne_prev]
      have hPx : P_sig x x = 1 := by
        simp only [P_sig, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
          expandMatSigma, Matrix.of_apply, hx, ↓reduceIte, smul_eq_mul]
        simp
      have hPprev : P_sig x xprev = -Polynomial.X := by
        simp only [P_sig, Matrix.sub_apply, Matrix.one_apply, hx_ne_prev, ↓reduceIte, Matrix.smul_apply,
          Matrix.map_apply, expandMatSigma, Matrix.of_apply, hx, smul_eq_mul]
        have hcond : x.1 = xprev.1 ∧ xprev.2.val + 1 = x.2.val := ⟨rfl, by dsimp [xprev]; omega⟩
        rw [if_pos hcond, map_one, mul_one, zero_sub]
      rw [hPx, one_mul, hPprev, neg_mul]
      dsimp only [V_sig, Matrix.of_apply]
      by_cases hxy : x = y
      · subst hxy
        have hnot : ¬ (x.2.val ≤ xprev.2.val) := by dsimp [xprev]; omega
        simp [hnot]
      · rw [if_neg hxy]
        by_cases h1 : x.1 = y.1
        · by_cases h2 : y.2.val ≤ x.2.val
          · have hlt : y.2.val < x.2.val := by
              by_contra hge
              have heq2 : x.2.val = y.2.val := by omega
              apply hxy
              cases x; cases y; dsimp at h1 heq2; subst h1; congr; exact Fin.ext heq2
            have hle_prev : y.2.val ≤ xprev.2.val := by dsimp [xprev]; omega
            rw [if_pos ⟨h1, h2⟩, if_pos ⟨h1, hle_prev⟩]
            have hpow : (Polynomial.X : R[X]) ^ (x.2.val - y.2.val) =
                (Polynomial.X : R[X]) * (Polynomial.X : R[X]) ^ (xprev.2.val - y.2.val) := by
              dsimp [xprev]; rw [← pow_succ']; congr 1; omega
            rw [hpow, add_neg_cancel]
          · have hnot_prev : ¬ (xprev.1 = y.1 ∧ y.2.val ≤ xprev.2.val) := by dsimp [xprev]; omega
            rw [if_neg (fun h => h2 h.2), if_neg hnot_prev, mul_zero, neg_zero, add_zero]
        · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1), mul_zero, neg_zero, add_zero]
    · intro z _ hz
      have hzx : z ≠ x := fun h => hz (by simp [h])
      have hzprev : z ≠ xprev := fun h => hz (by simp [h])
      have hPxz : P_sig x z = 0 := by
        simp only [P_sig, Matrix.sub_apply, Matrix.one_apply, hzx.symm, ↓reduceIte, Matrix.smul_apply,
          Matrix.map_apply, expandMatSigma, Matrix.of_apply, hx, smul_eq_mul]
        have hnot : ¬ (x.1 = z.1 ∧ z.2.val + 1 = x.2.val) := by
          rintro ⟨h1, h2⟩
          apply hzprev
          have hz2 : z.2.val = xprev.2.val := by dsimp [xprev]; omega
          cases z with | mk z1 z2 =>
          cases x with | mk x1 x2 =>
          dsimp [xprev] at h1 hz2 ⊢; subst h1; congr; exact Fin.ext hz2
        rw [if_neg hnot, map_zero, mul_zero, sub_zero]
      rw [hPxz, zero_mul]
  have hPV_main : ∀ u v : Fin M,
      (P_sig * V_sig) ⟨u, ⟨0, hin u⟩⟩ ⟨v, ⟨0, hin v⟩⟩ = (if u = v then 1 else 0) - W u v := by
    intro u v
    rw [Matrix.mul_apply]
    have hsplit_sum : ∀ z : ExpandVert W,
        P_sig ⟨u, ⟨0, hin u⟩⟩ z * V_sig z ⟨v, ⟨0, hin v⟩⟩ =
        (if ⟨u, ⟨0, hin u⟩⟩ = z then (1 : R[X]) else 0) * V_sig z ⟨v, ⟨0, hin v⟩⟩ -
        (if z.1 = v then Polynomial.C ((W u v).coeff (z.2.val + 1)) * Polynomial.X ^ (z.2.val + 1) else 0) := by
      intro z
      simp only [P_sig, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        expandMatSigma, Matrix.of_apply, ↓reduceIte, smul_eq_mul, sub_mul]
      congr 1
      dsimp only [V_sig, Matrix.of_apply]
      by_cases hzv : z.1 = v
      · subst hzv
        rw [if_pos ⟨rfl, Nat.zero_le _⟩, if_pos rfl, Nat.sub_zero]
        rw [pow_succ']; ring
      · rw [if_neg (fun h => hzv h.1), if_neg hzv, mul_zero]
    simp_rw [hsplit_sum, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (⟨u, ⟨0, hin u⟩⟩ : ExpandVert W)]
      · dsimp only [V_sig, Matrix.of_apply]; rw [if_pos rfl, one_mul]
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv]
      · intro z _ hzu; rw [if_neg hzu.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · -- Sum over `z : ExpandVert W` with `z.1 = v` equals `∑ d : Fin (inDeg W v), C ((W u v).coeff (d+1)) * X^(d+1) = W u v`!
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single v]
      · have hdeg_le : (W u v).natDegree ≤ inDeg W v :=
          Finset.le_sup (f := fun x : Fin M => (W x v).natDegree) (Finset.mem_univ u)
        simp only [↓reduceIte]
        have hW_eq : W u v = ∑ k ∈ Finset.range (inDeg W v + 1), Polynomial.C ((W u v).coeff k) * Polynomial.X ^ k :=
          Polynomial.as_sum_range_C_mul_X_pow' (W u v) (Nat.lt_succ_of_le hdeg_le)
        conv_rhs => rw [hW_eq, Finset.sum_range_succ']
        have hc0 : (W u v).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0 u v]
        rw [hc0, map_zero, zero_mul, add_zero]
        exact Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((W u v).coeff (k + 1)) * Polynomial.X ^ (k + 1)) (inDeg W v)
      · intro w _ hwv
        exact Finset.sum_eq_zero fun s _ => if_neg hwv
      · intro h; exact absurd (Finset.mem_univ v) h
  -- Define row-clearing `U_sig`.
  let U_sig : Matrix (ExpandVert W) (ExpandVert W) R[X] :=
    Matrix.of fun x y =>
      if x = y then 1 else if x.2.val = 0 ∧ y.2.val ≠ 0 then -((P_sig * V_sig) x y) else 0
  have hUPV : ∀ x y : ExpandVert W,
      (U_sig * (P_sig * V_sig)) x y =
        if hx : x.2.val = 0 then
          if hy : y.2.val = 0 then (if x.1 = y.1 then 1 else 0) - W x.1 y.1 else 0
        else if x = y then 1 else 0 := by
    intro x y
    rw [Matrix.mul_apply]
    by_cases hx : x.2.val = 0
    · rw [dif_pos hx]
      by_cases hy : y.2.val = 0
      · rw [dif_pos hy]
        have hx_eq : x = ⟨x.1, ⟨0, hin x.1⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext hx))
        have hy_eq : y = ⟨y.1, ⟨0, hin y.1⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext hy))
        rw [Finset.sum_eq_single x]
        · dsimp only [U_sig, Matrix.of_apply]; rw [if_pos rfl, one_mul]
          rw [hx_eq, hy_eq]; exact hPV_main x.1 y.1
        · intro z _ hzx
          dsimp only [U_sig, Matrix.of_apply]; rw [if_neg hzx.symm]
          by_cases hz : z.2.val = 0
          · rw [if_neg (fun h => h.2 hz), zero_mul]
          · rw [if_pos ⟨hx, hz⟩, hPV_suffix z y hz]
            have hzy : z ≠ y := fun h => hz (by rw [h]; exact hy)
            rw [if_neg hzy, mul_zero]
        · intro h; exact absurd (Finset.mem_univ x) h
      · rw [dif_neg hy]
        have hxy : x ≠ y := fun h => hy (by rw [← h]; exact hx)
        have hsub : ({x, y} : Finset (ExpandVert W)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair hxy]
          dsimp only [U_sig, Matrix.of_apply]
          rw [if_pos rfl, one_mul, if_neg hxy, if_pos ⟨hx, hy⟩, hPV_suffix y y hy, if_pos rfl, mul_one,
            add_neg_cancel]
        · intro z _ hz
          have hzx : z ≠ x := fun h => hz (by simp [h])
          have hzy : z ≠ y := fun h => hz (by simp [h])
          dsimp only [U_sig, Matrix.of_apply]; rw [if_neg hzx.symm]
          by_cases hz0 : z.2.val = 0
          · rw [if_neg (fun h => h.2 hz0), zero_mul]
          · rw [if_pos ⟨hx, hz0⟩, hPV_suffix z y hz0, if_neg hzy, mul_zero]
    · rw [dif_neg hx]
      rw [Finset.sum_eq_single x]
      · dsimp only [U_sig, Matrix.of_apply]; rw [if_pos rfl, one_mul, hPV_suffix x y hx]
      · intro z _ hzx
        dsimp only [U_sig, Matrix.of_apply]; rw [if_neg hzx.symm, if_neg (fun h => hx h.1), zero_mul]
      · intro h; exact absurd (Finset.mem_univ x) h
  -- Reindex `U_sig`, `V_sig` by `e_target`, prove `IsElemPoly` via `isElemPoly_of_rank_unitriangular`,
  -- and conjugate by the permutation `π := e_target.trans (expandEquiv W).symm`!
  let U_t : Matrix (Fin N) (Fin N) R[X] := U_sig.reindex e_target e_target
  let V_t : Matrix (Fin N) (Fin N) R[X] := V_sig.reindex e_target e_target
  have hU_t : IsElemPoly U_t := by
    refine isElemPoly_of_rank_unitriangular (fun i => if (e_target.symm i).2.val = 0 then 1 else 0) U_t ?_ ?_
    · intro i; simp [U_t, U_sig, Matrix.reindex_apply]
    · intro i j hij hne
      simp only [U_t, U_sig, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply] at hne
      have hne_sym : e_target.symm i ≠ e_target.symm j := fun h => hij (e_target.symm.injective h)
      rw [if_neg hne_sym] at hne
      split_ifs at hne with hcond
      · simp [hcond.1, hcond.2]
      · exact absurd rfl hne
  have hV_t : IsElemPoly V_t := by
    refine isElemPoly_of_rank_unitriangular (fun i => (e_target.symm i).2.val) V_t ?_ ?_
    · intro i; simp [V_t, V_sig, Matrix.reindex_apply]
    · intro i j hij hne
      simp only [V_t, V_sig, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply] at hne
      split_ifs at hne with hcond
      · rcases hcond with ⟨h1, h2⟩
        by_contra hge
        have heq2 : (e_target.symm i).2.val = (e_target.symm j).2.val := by omega
        apply hij
        apply e_target.symm.injective
        cases hi : e_target.symm i with | mk i1 i2 =>
        cases hj : e_target.symm j with | mk j1 j2 =>
        rw [hi, hj] at h1 heq2
        dsimp at h1 heq2; subst h1; congr; exact Fin.ext heq2
      · exact absurd rfl hne
  let π : Fin N ≃ Fin N := (expandEquiv W).symm.trans e_target
  let P_perm : Matrix (Fin N) (Fin N) R[X] := (permMat (R := R) π).map Polynomial.C
  let P_perm_inv : Matrix (Fin N) (Fin N) R[X] := (permMat (R := R) π.symm).map Polynomial.C
  refine ⟨U_t * P_perm, P_perm_inv * V_t,
    IsElemPoly.mul hU_t (isElemPoly_permMat π),
    IsElemPoly.mul (isElemPoly_permMat π.symm) hV_t, ?_⟩
  have hconj : P_perm * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (expandMat W).map Polynomial.C) *
      P_perm_inv = P_sig.reindex e_target e_target := by
    rw [permMat_conj π]
    funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, expandMat, P_sig, π, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have : e_target.symm i ≠ e_target.symm j := fun h => hij (e_target.symm.injective h)
      simp [this]
  have hmul_re : ∀ A B : Matrix (ExpandVert W) (ExpandVert W) R[X],
      A.reindex e_target e_target * B.reindex e_target e_target = (A * B).reindex e_target e_target := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e_target.symm fun k => A (e_target.symm i) k * B k (e_target.symm j)
  calc (U_t * P_perm) * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (expandMat W).map Polynomial.C) *
          (P_perm_inv * V_t)
      = U_t * (P_perm * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (expandMat W).map Polynomial.C) *
          P_perm_inv) * V_t := by simp only [Matrix.mul_assoc]
    _ = U_t * (P_sig.reindex e_target e_target * V_t) := by rw [hconj, Matrix.mul_assoc]
    _ = (U_sig * (P_sig * V_sig)).reindex e_target e_target := by
        dsimp only [U_t, V_t]; rw [hmul_re, hmul_re]
    _ = _ := by
        funext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hUPV]
        have hsym : ∀ k : Fin N, e_target.symm k = e_split (e_block.symm k) := fun k => by
          dsimp [e_target]
        rw [hsym i, hsym j]
        cases hi : e_block.symm i with
        | inl u =>
          cases hj : e_block.symm j with
          | inl v =>
            rw [he_inl u, he_inl v, dif_pos rfl, dif_pos rfl]
            simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
          | inr k =>
            rw [he_inl u, dif_pos rfl, dif_neg (he_inr k)]
            simp [Matrix.fromBlocks_apply₁₂]
        | inr k =>
          cases hj : e_block.symm j with
          | inl v =>
            rw [he_inl v, dif_neg (he_inr k)]
            have hne : e_split (Sum.inr k) ≠ ⟨v, ⟨0, hin v⟩⟩ := fun h => he_inr k (by rw [h])
            rw [if_neg hne]
            simp [Matrix.fromBlocks_apply₂₁]
          | inr r =>
            rw [dif_neg (he_inr k)]
            have hiff : e_split (Sum.inr k) = e_split (Sum.inr r) ↔ k = r := by
              constructor
              · intro h; exact Sum.inr.inj (e_split.injective h)
              · intro h; rw [h]
            simp [hiff, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-! ### Part 2b: Elementary Polynomial Elimination of Private-Path Subdivision -/

lemma privOrder_ge {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X]) : M ≤ privOrder W := by
  let _ : Fintype (PrivVert W) := privFintype W
  have hinj : Function.Injective (Sum.inl : Fin M → PrivVert W) := Sum.inl_injective
  simpa [privOrder] using Fintype.card_le_of_injective _ hinj

/-- **Private-path subdivision preserves the `IsElemPoly` class**:
For any zero-constant polynomial delay matrix `W ∈ M_M(R[X])` over an arbitrary commutative ring `R`,
`I - X • privMat W` is `IsElemPoly`-equivalent over `R[X]` to `(I - W) ⊕ I_{privOrder W - M}`. -/
theorem privMat_elemPoly_equiv {R : Type*} [CommRing R] {M : ℕ}
    (W : Matrix (Fin M) (Fin M) R[X])
    (h0 : ∀ u v, (W u v).eval 0 = 0) :
    ∃ (U V : Matrix (Fin (privOrder W)) (Fin (privOrder W)) R[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin (privOrder W)) (Fin (privOrder W)) R[X]) -
        (Polynomial.X : R[X]) • (privMat W).map Polynomial.C) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin M) (Fin M) R[X]) - W)
        0 0 (1 : Matrix (Fin (privOrder W - M)) (Fin (privOrder W - M)) R[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (privOrder_ge W))))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (privOrder_ge W))))) := by
  let _ : DecidableEq R := Classical.decEq R
  let _ : Fintype (PrivInternal W) := Fintype.ofFinite (PrivInternal W)
  let _ : DecidableEq (PrivInternal W) := Classical.decEq (PrivInternal W)
  let N : ℕ := privOrder W
  have hMN : M ≤ N := privOrder_ge W
  have hsz : M + (N - M) = N := Nat.add_sub_of_le hMN
  have hcard_sum : M + Fintype.card (PrivInternal W) = N := by
    have h1 : Fintype.card (PrivVert W) = Fintype.card (Fin M) + Fintype.card (PrivInternal W) :=
      Fintype.card_sum
    have h2 : N = Fintype.card (PrivVert W) := by
      dsimp [N, privOrder]
      exact @Fintype.card_congr _ _ (privFintype W) _ (Equiv.refl _)
    rw [h2, h1, Fintype.card_fin]
  have hcard_int : Fintype.card (PrivInternal W) = N - M := by omega
  let e_int : Fin (N - M) ≃ PrivInternal W :=
    (finCongr hcard_int.symm).trans (Fintype.equivFin (PrivInternal W)).symm
  let e_split : Fin M ⊕ Fin (N - M) ≃ PrivVert W :=
    Equiv.sumCongr (Equiv.refl (Fin M)) e_int
  let e_block : Fin M ⊕ Fin (N - M) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz)
  let e_target : PrivVert W ≃ Fin N := e_split.symm.trans e_block
  let P_sum : Matrix (PrivVert W) (PrivVert W) R[X] :=
    (1 : Matrix (PrivVert W) (PrivVert W) R[X]) -
      (Polynomial.X : R[X]) • (privMatSum W).map Polynomial.C
  let V_sum : Matrix (PrivVert W) (PrivVert W) R[X] :=
    Matrix.of fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => if u = v then 1 else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr x, Sum.inl v =>
        if x.1.2.1 = v then (Polynomial.X : R[X]) ^ (x.1.2.2.1.val - 1 - x.1.2.2.2.val) else 0
      | Sum.inr x, Sum.inr y =>
        if x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.1.2.2.1 = y.1.2.2.1 ∧
           x.1.2.2.2.val ≤ y.1.2.2.2.val then
          (Polynomial.X : R[X]) ^ (y.1.2.2.2.val - x.1.2.2.2.val)
        else 0
  have hPV_inr : ∀ (x : PrivInternal W) (b : PrivVert W),
      (P_sum * V_sum) (Sum.inr x) b = if Sum.inr x = b then 1 else 0 := by
    intro x b
    rcases x with ⟨⟨u, v, deg, s⟩, hdeg2, hc_ne, hs⟩
    dsimp only at hdeg2 hc_ne hs
    rw [Matrix.mul_apply]
    by_cases hlast : s.val + 2 = deg.val
    · have hne_pair : (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ : PrivVert W) ≠ Sum.inl v := by simp
      have hsub : ({Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩, Sum.inl v} : Finset (PrivVert W)) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_pair]
        have hP_diag : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩)
            (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) = 1 := by
          simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
            privMatSum, Matrix.of_apply, ↓reduceIte, smul_eq_mul]
          simp
        have hP_exit : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) (Sum.inl v) = -Polynomial.X := by
          simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
            privMatSum, Matrix.of_apply, smul_eq_mul, hne_pair, ↓reduceIte, hlast, and_self, map_one,
            mul_one, zero_sub]
        rw [hP_diag, hP_exit, one_mul]
        cases b with
        | inl w =>
          rw [if_neg (by simp)]
          dsimp only [V_sum, Matrix.of_apply]
          have hexp : deg.val - 1 - s.val = 1 := by omega
          rw [hexp, pow_one]
          by_cases hvw : v = w
          · subst hvw; simp
          · simp [hvw]
        | inr y =>
          dsimp only [V_sum, Matrix.of_apply]
          rw [mul_zero, add_zero]
          by_cases hxy : (⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ : PrivInternal W) = y
          · subst hxy; simp
          · rw [if_neg (fun h => hxy (Sum.inr.inj h))]
            have hcond : ¬ (u = y.1.1 ∧ v = y.1.2.1 ∧ deg = y.1.2.2.1 ∧ s.val ≤ y.1.2.2.2.val) := by
              rintro ⟨h1, h2, h3, h4⟩
              apply hxy
              rcases y with ⟨⟨uy, vy, degy, sy⟩, _, _, hsy⟩
              dsimp only at h1 h2 h3 h4 hsy
              subst h1 h2 h3
              have hseq : s = sy := Fin.ext (by omega)
              subst hseq; rfl
            rw [if_neg hcond]
      · intro z _ hz
        have hz1 : z ≠ Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ := fun h => hz (by simp [h])
        have hz2 : z ≠ Sum.inl v := fun h => hz (by simp [h])
        have hPz : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) z = 0 := by
          cases z with
          | inl w =>
            have hvw : v ≠ w := fun h => hz2 (by rw [h])
            simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              privMatSum, Matrix.of_apply, smul_eq_mul]
            rw [if_neg hz1.symm, if_neg (fun h => hvw h.1), map_zero, mul_zero, sub_zero]
          | inr y =>
            simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              privMatSum, Matrix.of_apply, smul_eq_mul]
            rw [if_neg hz1.symm]
            have hnot : ¬ (u = y.1.1 ∧ v = y.1.2.1 ∧ deg = y.1.2.2.1 ∧ s.val + 1 = y.1.2.2.2.val) := by
              rintro ⟨_, _, h3, h4⟩
              have hsy := y.2.2.2
              rw [← h3] at hsy
              omega
            rw [if_neg hnot, map_zero, mul_zero, sub_zero]
        rw [hPz, zero_mul]
    · have hsnext_lt : s.val + 1 < maxEdgeDeg W := by have := deg.isLt; omega
      let snext : Fin (maxEdgeDeg W) := ⟨s.val + 1, hsnext_lt⟩
      have hsnext : snext.val + 1 < deg.val := by dsimp [snext]; omega
      let xnext : PrivInternal W := ⟨(u, v, deg, snext), hdeg2, hc_ne, hsnext⟩
      have hne_pair : (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ : PrivVert W) ≠ Sum.inr xnext := by
        intro h
        have h1 := congrArg (fun a : PrivInternal W => a.1.2.2.2.val) (Sum.inr.inj h)
        dsimp [xnext, snext] at h1; omega
      have hsub : ({Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩, Sum.inr xnext} : Finset (PrivVert W)) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_pair]
        have hP_diag : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩)
            (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) = 1 := by
          simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
            privMatSum, Matrix.of_apply, ↓reduceIte, smul_eq_mul]
          simp
        have hP_next : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) (Sum.inr xnext) = -Polynomial.X := by
          simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
            privMatSum, Matrix.of_apply, smul_eq_mul, hne_pair, ↓reduceIte, xnext, snext,
            and_self, map_one, mul_one, zero_sub]
        rw [hP_diag, hP_next, one_mul]
        cases b with
        | inl w =>
          rw [if_neg (by simp)]
          dsimp only [V_sum, Matrix.of_apply, xnext, snext]
          by_cases hvw : v = w
          · subst hvw
            rw [if_pos rfl, if_pos rfl]
            have hexp : deg.val - 1 - s.val = (deg.val - 1 - (s.val + 1)) + 1 := by omega
            rw [hexp, pow_succ']; ring
          · simp [hvw]
        | inr y =>
          dsimp only [V_sum, Matrix.of_apply, xnext, snext]
          by_cases hxy : (⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ : PrivInternal W) = y
          · subst hxy
            rw [if_pos rfl, if_pos ⟨rfl, rfl, rfl, le_rfl⟩, Nat.sub_self, pow_zero]
            have hnot : ¬ (u = u ∧ v = v ∧ deg = deg ∧ s.val + 1 ≤ s.val) := by omega
            rw [if_neg hnot, mul_zero, add_zero]
          · rw [if_neg (fun h => hxy (Sum.inr.inj h))]
            by_cases hsame : u = y.1.1 ∧ v = y.1.2.1 ∧ deg = y.1.2.2.1 ∧ s.val ≤ y.1.2.2.2.val
            · rcases hsame with ⟨h1, h2, h3, h4⟩
              have hlt : s.val + 1 ≤ y.1.2.2.2.val := by
                by_contra hge
                apply hxy
                rcases y with ⟨⟨uy, vy, degy, sy⟩, _, _, _⟩
                dsimp only at h1 h2 h3 h4 hge
                subst h1 h2 h3
                have hseq : s = sy := Fin.ext (by omega)
                subst hseq; rfl
              rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos ⟨h1, h2, h3, hlt⟩]
              have hexp : y.1.2.2.2.val - s.val = (y.1.2.2.2.val - (s.val + 1)) + 1 := by omega
              rw [hexp, pow_succ']; ring
            · have hnot2 : ¬ (u = y.1.1 ∧ v = y.1.2.1 ∧ deg = y.1.2.2.1 ∧ s.val + 1 ≤ y.1.2.2.2.val) := by
                rintro ⟨h1, h2, h3, h4⟩; exact hsame ⟨h1, h2, h3, by omega⟩
              rw [if_neg hsame, if_neg hnot2, mul_zero, add_zero]
      · intro z _ hz
        have hz1 : z ≠ Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩ := fun h => hz (by simp [h])
        have hz2 : z ≠ Sum.inr xnext := fun h => hz (by simp [h])
        have hPz : P_sum (Sum.inr ⟨(u, v, deg, s), hdeg2, hc_ne, hs⟩) z = 0 := by
          cases z with
          | inl w =>
            simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              privMatSum, Matrix.of_apply, smul_eq_mul]
            rw [if_neg hz1.symm, if_neg (fun h => hlast h.2), map_zero, mul_zero, sub_zero]
          | inr y =>
            simp only [P_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
              privMatSum, Matrix.of_apply, smul_eq_mul]
            rw [if_neg hz1.symm]
            have hnot : ¬ (u = y.1.1 ∧ v = y.1.2.1 ∧ deg = y.1.2.2.1 ∧ s.val + 1 = y.1.2.2.2.val) := by
              rintro ⟨h1, h2, h3, h4⟩
              apply hz2
              congr 1
              rcases y with ⟨⟨uy, vy, degy, sy⟩, _, _, _⟩
              dsimp only at h1 h2 h3 h4
              subst h1 h2 h3
              have hseq : sy = snext := Fin.ext (by dsimp [snext]; omega)
              subst hseq; rfl
            rw [if_neg hnot, map_zero, mul_zero, sub_zero]
        rw [hPz, zero_mul]
  have hPV_main : ∀ u v : Fin M,
      (P_sum * V_sum) (Sum.inl u) (Sum.inl v) = (if u = v then 1 else 0) - W u v := by
    intro u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have hsum_inl : ∑ w : Fin M, P_sum (Sum.inl u) (Sum.inl w) * V_sum (Sum.inl w) (Sum.inl v) =
        (if u = v then 1 else 0) - Polynomial.C ((W u v).coeff 1) * Polynomial.X := by
      rw [Finset.sum_eq_single v]
      · simp only [P_sum, V_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, privMatSum, Matrix.of_apply, ↓reduceIte, mul_one, smul_eq_mul,
          Sum.inl.injEq]
        ring
      · intro w _ hwv; simp [V_sum, hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hsum_inr : ∑ x : PrivInternal W, P_sum (Sum.inl u) (Sum.inr x) * V_sum (Sum.inr x) (Sum.inl v) =
        -(∑ d ∈ Finset.range (maxEdgeDeg W + 1),
          if 2 ≤ d then Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d else 0) := by
      have hterm : ∀ x : PrivInternal W,
          P_sum (Sum.inl u) (Sum.inr x) * V_sum (Sum.inr x) (Sum.inl v) =
          -(if x.1.1 = u ∧ x.1.2.1 = v ∧ x.1.2.2.2.val = 0 then
            Polynomial.C ((W u v).coeff x.1.2.2.1.val) * Polynomial.X ^ x.1.2.2.1.val else 0) := by
        intro x
        simp only [P_sum, V_sum, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
          Matrix.map_apply, privMatSum, Matrix.of_apply, smul_eq_mul, reduceCtorEq, ↓reduceIte, zero_sub]
        by_cases h1 : x.1.1 = u ∧ x.1.2.2.2.val = 0
        · by_cases h2 : x.1.2.1 = v
          · rw [if_pos h1, if_pos h2, if_pos ⟨h1.1, h2, h1.2⟩, h2, h1.2, Nat.sub_zero]
            have hdeg2 : 2 ≤ x.1.2.2.1.val := x.2.1
            have hxpow : (Polynomial.X : R[X]) * Polynomial.X ^ (x.1.2.2.1.val - 1) =
                Polynomial.X ^ x.1.2.2.1.val := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            calc -(Polynomial.X * Polynomial.C ((W u v).coeff x.1.2.2.1.val)) *
                  Polynomial.X ^ (x.1.2.2.1.val - 1)
                = -(Polynomial.C ((W u v).coeff x.1.2.2.1.val) *
                    (Polynomial.X * Polynomial.X ^ (x.1.2.2.1.val - 1))) := by ring
              _ = -(Polynomial.C ((W u v).coeff x.1.2.2.1.val) * Polynomial.X ^ x.1.2.2.1.val) := by
                    rw [hxpow]
          · simp [h1, h2]
        · simp [h1]; intro ha _ hb; exact absurd ⟨ha, hb⟩ h1
      simp_rw [hterm, Finset.sum_neg_distrib]
      congr 1
      let S_lhs : Finset (PrivInternal W) :=
        Finset.univ.filter fun x : PrivInternal W => x.1.1 = u ∧ x.1.2.1 = v ∧ x.1.2.2.2.val = 0
      let S_rhs : Finset ℕ :=
        (Finset.range (maxEdgeDeg W + 1)).filter fun d => 2 ≤ d ∧ (W u v).coeff d ≠ 0
      have hlhs_eq : (∑ x : PrivInternal W,
          if x.1.1 = u ∧ x.1.2.1 = v ∧ x.1.2.2.2.val = 0 then
            Polynomial.C ((W u v).coeff x.1.2.2.1.val) * Polynomial.X ^ x.1.2.2.1.val else 0) =
          ∑ x ∈ S_lhs, Polynomial.C ((W u v).coeff x.1.2.2.1.val) * Polynomial.X ^ x.1.2.2.1.val := by
        rw [Finset.sum_filter]
      have hrhs_eq : (∑ d ∈ Finset.range (maxEdgeDeg W + 1),
          if 2 ≤ d then Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d else 0) =
          ∑ d ∈ S_rhs, Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases h2 : 2 ≤ d
        · by_cases hc : (W u v).coeff d ≠ 0
          · rw [if_pos h2, if_pos ⟨h2, hc⟩]
          · push Not at hc; rw [if_pos h2, if_neg (fun h => h.2 hc), hc, map_zero, zero_mul]
        · rw [if_neg h2, if_neg (fun h => h2 h.1)]
      rw [hlhs_eq, hrhs_eq]
      refine Finset.sum_nbij (fun x : PrivInternal W => x.1.2.2.1.val) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' : x.1.1 = u ∧ x.1.2.1 = v ∧ x.1.2.2.2.val = 0 := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.1.2.2.1.isLt, x.2.1, ?_⟩
        rw [← hx'.1, ← hx'.2.1]; exact x.2.2.1
      · intro x hx y hy hxy
        have hx' : x.1.1 = u ∧ x.1.2.1 = v ∧ x.1.2.2.2.val = 0 :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' : y.1.1 = u ∧ y.1.2.1 = v ∧ y.1.2.2.2.val = 0 :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        apply Subtype.ext
        rcases x with ⟨⟨ux, vx, degx, sx⟩, _, _, _⟩
        rcases y with ⟨⟨uy, vy, degy, sy⟩, _, _, _⟩
        dsimp only at hx' hy' hxy
        have hux : ux = uy := hx'.1.trans hy'.1.symm
        have hvx : vx = vy := hx'.2.1.trans hy'.2.1.symm
        have hdeg : degx = degy := Fin.ext hxy
        have hsx : sx = sy := Fin.ext (hx'.2.2.trans hy'.2.2.symm)
        subst hux hvx hdeg hsx; rfl
      · intro d hd
        have hd_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
        have hd_lt : d < maxEdgeDeg W + 1 := Finset.mem_range.mp hd_mem.1
        have hd2 : 2 ≤ d := hd_mem.2.1
        have hdc : (W u v).coeff d ≠ 0 := hd_mem.2.2
        have hmax_pos : 0 < maxEdgeDeg W := by omega
        let x : PrivInternal W := ⟨(u, v, ⟨d, hd_lt⟩, ⟨0, hmax_pos⟩), hd2, hdc, by dsimp; omega⟩
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl, rfl, rfl⟩), rfl⟩
      · intro _ _; rfl
    rw [hsum_inl, hsum_inr]
    have hdeg_le : (W u v).natDegree ≤ maxEdgeDeg W :=
      Finset.le_sup (f := fun p : Fin M × Fin M => (W p.1 p.2).natDegree) (Finset.mem_univ (u, v))
    have hW_eq : W u v = ∑ d ∈ Finset.range (maxEdgeDeg W + 1),
        Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d :=
      Polynomial.as_sum_range_C_mul_X_pow' (W u v) (Nat.lt_succ_of_le hdeg_le)
    have hsplit_W : W u v = Polynomial.C ((W u v).coeff 1) * Polynomial.X +
        ∑ d ∈ Finset.range (maxEdgeDeg W + 1),
          if 2 ≤ d then Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d else 0 := by
      have hc0 : (W u v).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, h0 u v]
      by_cases hM0 : maxEdgeDeg W = 0
      · have hW0 : W u v = 0 := by
          have hd0 : (W u v).natDegree = 0 := by omega
          have := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hc0, map_zero] at this; exact this
        rw [hW0, hM0]; simp
      · conv_lhs => rw [hW_eq]
        have hsub0 : ∑ d ∈ Finset.range (maxEdgeDeg W + 1),
            Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d =
            (∑ d ∈ Finset.range (maxEdgeDeg W + 1),
              if d = 1 then Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d else 0) +
            (∑ d ∈ Finset.range (maxEdgeDeg W + 1),
              if 2 ≤ d then Polynomial.C ((W u v).coeff d) * Polynomial.X ^ d else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          rcases d with _ | _ | d
          · simp [hc0]
          · simp
          · simp
        rw [hsub0]
        congr 1
        rw [Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_range.mpr (by omega)), pow_one]
    conv_rhs => rw [hsplit_W]
    ring
  let U_sum : Matrix (PrivVert W) (PrivVert W) R[X] :=
    Matrix.of fun a b =>
      match a, b with
      | Sum.inl u, Sum.inl v => if u = v then 1 else 0
      | Sum.inl u, Sum.inr y => -((P_sum * V_sum) (Sum.inl u) (Sum.inr y))
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr x, Sum.inr y => if x = y then 1 else 0
  have hUPV : ∀ a b : PrivVert W,
      (U_sum * (P_sum * V_sum)) a b =
        match a, b with
        | Sum.inl u, Sum.inl v => (if u = v then 1 else 0) - W u v
        | Sum.inl _, Sum.inr _ => 0
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr x, Sum.inr y => if x = y then 1 else 0 := by
    intro a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        have h1 : ∑ w : Fin M, U_sum (Sum.inl u) (Sum.inl w) * (P_sum * V_sum) (Sum.inl w) (Sum.inl v) =
            (if u = v then 1 else 0) - W u v := by
          rw [Finset.sum_eq_single u]
          · dsimp only [U_sum, Matrix.of_apply]; rw [if_pos rfl, one_mul]; exact hPV_main u v
          · intro w _ hwu; dsimp only [U_sum, Matrix.of_apply]; rw [if_neg hwu.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ u) h
        have h2 : ∑ x : PrivInternal W, U_sum (Sum.inl u) (Sum.inr x) * (P_sum * V_sum) (Sum.inr x) (Sum.inl v) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [hPV_inr x (Sum.inl v), if_neg (by simp), mul_zero]
        rw [h1, h2, add_zero]
      | inr y =>
        have h1 : ∑ w : Fin M, U_sum (Sum.inl u) (Sum.inl w) * (P_sum * V_sum) (Sum.inl w) (Sum.inr y) =
            (P_sum * V_sum) (Sum.inl u) (Sum.inr y) := by
          rw [Finset.sum_eq_single u]
          · dsimp only [U_sum, Matrix.of_apply]; rw [if_pos rfl, one_mul]
          · intro w _ hwu; dsimp only [U_sum, Matrix.of_apply]; rw [if_neg hwu.symm, zero_mul]
          · intro h; exact absurd (Finset.mem_univ u) h
        have h2 : ∑ x : PrivInternal W, U_sum (Sum.inl u) (Sum.inr x) * (P_sum * V_sum) (Sum.inr x) (Sum.inr y) =
            -((P_sum * V_sum) (Sum.inl u) (Sum.inr y)) := by
          rw [Finset.sum_eq_single y]
          · dsimp only [U_sum, Matrix.of_apply]; rw [hPV_inr y (Sum.inr y), if_pos rfl, mul_one]
          · intro x _ hxy; rw [hPV_inr x (Sum.inr y), if_neg (fun h => hxy (Sum.inr.inj h)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [h1, h2, add_neg_cancel]
    | inr x =>
      have h1 : ∑ w : Fin M, U_sum (Sum.inr x) (Sum.inl w) * (P_sum * V_sum) (Sum.inl w) b = 0 :=
        Finset.sum_eq_zero fun w _ => by simp [U_sum]
      have h2 : ∑ z : PrivInternal W, U_sum (Sum.inr x) (Sum.inr z) * (P_sum * V_sum) (Sum.inr z) b =
          (P_sum * V_sum) (Sum.inr x) b := by
        rw [Finset.sum_eq_single x]
        · dsimp only [U_sum, Matrix.of_apply]; rw [if_pos rfl, one_mul]
        · intro z _ hzx; dsimp only [U_sum, Matrix.of_apply]; rw [if_neg hzx.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [h1, zero_add, h2, hPV_inr x b]
      cases b with
      | inl _ => simp
      | inr y => simp [Sum.inr.injEq]
  let U_t : Matrix (Fin N) (Fin N) R[X] := U_sum.reindex e_target e_target
  let V_t : Matrix (Fin N) (Fin N) R[X] := V_sum.reindex e_target e_target
  have hU_t : IsElemPoly U_t := by
    refine isElemPoly_of_rank_unitriangular
      (fun i => match e_target.symm i with | Sum.inl _ => 1 | Sum.inr _ => 0) U_t ?_ ?_
    · intro i
      simp only [U_t, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases e_target.symm i <;> simp [U_sum]
    · intro i j hij hne
      simp only [U_t, Matrix.reindex_apply, Matrix.submatrix_apply] at hne
      have hne_sym : e_target.symm i ≠ e_target.symm j := fun h => hij (e_target.symm.injective h)
      cases hi : e_target.symm i with
      | inl u =>
        cases hj : e_target.symm j with
        | inl v =>
          rw [hi, hj] at hne hne_sym
          have huv : u ≠ v := fun h => hne_sym (by rw [h])
          simp [U_sum, huv] at hne
        | inr y => simp
      | inr x =>
        cases hj : e_target.symm j with
        | inl v => rw [hi, hj] at hne; simp [U_sum] at hne
        | inr y =>
          rw [hi, hj] at hne hne_sym
          have hxy : x ≠ y := fun h => hne_sym (by rw [h])
          simp [U_sum, hxy] at hne
  have hV_t : IsElemPoly V_t := by
    refine isElemPoly_of_rank_unitriangular
      (fun i => match e_target.symm i with | Sum.inl _ => 0 | Sum.inr x => x.1.2.2.1.val - x.1.2.2.2.val)
      V_t ?_ ?_
    · intro i
      simp only [V_t, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases e_target.symm i with
      | inl u => simp [V_sum]
      | inr x => simp [V_sum]
    · intro i j hij hne
      simp only [V_t, Matrix.reindex_apply, Matrix.submatrix_apply] at hne
      have hne_sym : e_target.symm i ≠ e_target.symm j := fun h => hij (e_target.symm.injective h)
      cases hi : e_target.symm i with
      | inl u =>
        cases hj : e_target.symm j with
        | inl v =>
          rw [hi, hj] at hne hne_sym
          have huv : u ≠ v := fun h => hne_sym (by rw [h])
          simp [V_sum, huv] at hne
        | inr y => rw [hi, hj] at hne; simp [V_sum] at hne
      | inr x =>
        cases hj : e_target.symm j with
        | inl v =>
          have hxs := x.2.2.2
          dsimp; omega
        | inr y =>
          rw [hi, hj] at hne hne_sym
          have hxy : x ≠ y := fun h => hne_sym (by rw [h])
          dsimp only [V_sum, Matrix.of_apply] at hne
          split_ifs at hne with hcond
          · rcases hcond with ⟨h1, h2, h3, h4⟩
            have hlt : x.1.2.2.2.val < y.1.2.2.2.val := by
              by_contra hge
              apply hxy
              apply Subtype.ext
              rcases x with ⟨⟨ux, vx, degx, sx⟩, _, _, _⟩
              rcases y with ⟨⟨uy, vy, degy, sy⟩, _, _, _⟩
              dsimp only at h1 h2 h3 h4 hge
              subst h1 h2 h3
              have hseq : sx = sy := Fin.ext (by omega)
              subst hseq; rfl
            have hys := y.2.2.2
            dsimp; rw [← h3]; omega
          · exact absurd rfl hne
  let π : Fin N ≃ Fin N := (privEquiv W).symm.trans e_target
  let P_perm : Matrix (Fin N) (Fin N) R[X] := (permMat (R := R) π).map Polynomial.C
  let P_perm_inv : Matrix (Fin N) (Fin N) R[X] := (permMat (R := R) π.symm).map Polynomial.C
  refine ⟨U_t * P_perm, P_perm_inv * V_t,
    IsElemPoly.mul hU_t (isElemPoly_permMat π),
    IsElemPoly.mul (isElemPoly_permMat π.symm) hV_t, ?_⟩
  have hconj : P_perm * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (privMat W).map Polynomial.C) *
      P_perm_inv = P_sum.reindex e_target e_target := by
    rw [permMat_conj π]
    funext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, privMat, P_sum, π, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.symm_apply_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have : e_target.symm i ≠ e_target.symm j := fun h => hij (e_target.symm.injective h)
      simp [this]
  have hmul_re : ∀ A B : Matrix (PrivVert W) (PrivVert W) R[X],
      A.reindex e_target e_target * B.reindex e_target e_target = (A * B).reindex e_target e_target := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e_target.symm fun k => A (e_target.symm i) k * B k (e_target.symm j)
  calc (U_t * P_perm) * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (privMat W).map Polynomial.C) *
          (P_perm_inv * V_t)
      = U_t * (P_perm * ((1 : Matrix (Fin N) (Fin N) R[X]) - (Polynomial.X : R[X]) • (privMat W).map Polynomial.C) *
          P_perm_inv) * V_t := by simp only [Matrix.mul_assoc]
    _ = U_t * (P_sum.reindex e_target e_target * V_t) := by rw [hconj, Matrix.mul_assoc]
    _ = (U_sum * (P_sum * V_sum)).reindex e_target e_target := by
        dsimp only [U_t, V_t]; rw [hmul_re, hmul_re]
    _ = _ := by
        funext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hUPV]
        have hsym : ∀ k : Fin N, e_target.symm k = e_split (e_block.symm k) := fun k => by
          dsimp [e_target]
        rw [hsym i, hsym j]
        cases hi : e_block.symm i with
        | inl u =>
          cases hj : e_block.symm j with
          | inl v => simp [e_split, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
          | inr k => simp [e_split, Matrix.fromBlocks_apply₁₂]
        | inr k =>
          cases hj : e_block.symm j with
          | inl v => simp [e_split, Matrix.fromBlocks_apply₂₁]
          | inr r => simp [e_split, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

/-! ### Part 3: Pure-Polynomial 2-Transvection Stage Elimination -/

/-- One-step pure-polynomial pivot elimination over `R[X]`:
Given `M ∈ M_n(R[X])` whose row `q` has `-X` at `p ≠ q`, `Q = 1 - X * q_poly` at `q`, and `0`
elsewhere, there exist `IsElemPoly` matrices `U, V` such that `U * M * V` decouples row/col `q`
into a diagonal `1` and updates column `p` of every row `i ≠ q` to `Q * M i p + X * M i q`. -/
lemma elem_elim_pivot_step {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) {p q : Fin n} (hpq : p ≠ q)
    {Q q_poly : R[X]} (hQ : Q = 1 - Polynomial.X * q_poly)
    (hrow_q : ∀ j : Fin n, M q j = if j = p then -Polynomial.X else if j = q then Q else 0) :
    ∃ U V : Matrix (Fin n) (Fin n) R[X],
      IsElemPoly U ∧ IsElemPoly V ∧
      ∀ i j : Fin n, (U * M * V) i j =
        if i = q then (if j = q then 1 else 0)
        else if j = q then 0
        else if j = p then Q * M i p + Polynomial.X * M i q
        else M i j := by
  let V₁ : Matrix (Fin n) (Fin n) R[X] := Matrix.transvection p q (-q_poly)
  let V₂ : Matrix (Fin n) (Fin n) R[X] := Matrix.transvection q p Polynomial.X
  let V : Matrix (Fin n) (Fin n) R[X] := V₁ * V₂
  have hV : IsElemPoly V :=
    IsElemPoly.mul (IsElemPoly.transv p q hpq (-q_poly)) (IsElemPoly.transv q p hpq.symm Polynomial.X)
  let M₁ : Matrix (Fin n) (Fin n) R[X] := M * V₁
  have hM₁_entry : ∀ i j : Fin n, M₁ i j = if j = q then M i q - q_poly * M i p else M i j := by
    intro i j; dsimp only [M₁, V₁]
    by_cases hj : j = q
    · subst hj; rw [if_pos rfl, Matrix.mul_transvection_apply_same]; ring
    · rw [if_neg hj, Matrix.mul_transvection_apply_of_ne p q i j hj]
  let M₂ : Matrix (Fin n) (Fin n) R[X] := M₁ * V₂
  have hM₂_entry : ∀ i j : Fin n, M₂ i j =
      if j = p then Q * M i p + Polynomial.X * M i q
      else if j = q then M i q - q_poly * M i p
      else M i j := by
    intro i j; dsimp only [M₂, V₂]
    by_cases hjp : j = p
    · rw [hjp, if_pos rfl, Matrix.mul_transvection_apply_same, hM₁_entry i p, hM₁_entry i q,
        if_neg hpq, if_pos rfl, hQ]; ring
    · rw [if_neg hjp, Matrix.mul_transvection_apply_of_ne q p i j hjp, hM₁_entry i j]
  have hM₂_row_q : ∀ j : Fin n, M₂ q j = if j = q then 1 else 0 := by
    intro j; rw [hM₂_entry q j]
    by_cases hjp : j = p
    · rw [hjp, if_pos rfl, if_neg hpq, hrow_q p, hrow_q q, if_pos rfl, if_neg hpq.symm, if_pos rfl]; ring
    · rw [if_neg hjp]
      by_cases hjq : j = q
      · rw [hjq, if_pos rfl, if_pos rfl, hrow_q q, hrow_q p, if_neg hpq.symm, if_pos rfl, if_pos rfl, hQ]; ring
      · rw [if_neg hjq, if_neg hjq, hrow_q j, if_neg hjp, if_neg hjq]
  let U : Matrix (Fin n) (Fin n) R[X] := Matrix.of fun i j =>
    if i = j then 1 else if j = q then -(M₂ i q) else 0
  have hU : IsElemPoly U := by
    refine isElemPoly_of_rank_unitriangular (fun i => if i = q then 0 else 1) U ?_ ?_
    · intro i; simp [U]
    · intro i j hij hne
      simp only [U, Matrix.of_apply, if_neg hij] at hne
      split_ifs at hne with hjq
      · subst hjq; simp [hij]
      · exact absurd rfl hne
  refine ⟨U, V, hU, hV, fun i j => ?_⟩
  have hassoc : U * M * V = U * M₂ := by dsimp only [M₂, M₁, V]; simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  by_cases hiq : i = q
  · rw [hiq, if_pos rfl, Finset.sum_eq_single q]
    · dsimp only [U, Matrix.of_apply]; rw [if_pos rfl, one_mul]; exact hM₂_row_q j
    · intro k _ hkq; simp [U, hkq, hkq.symm]
    · intro h; exact absurd (Finset.mem_univ q) h
  · rw [if_neg hiq]
    have hsub : ({i, q} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hiq]
      dsimp only [U, Matrix.of_apply]
      rw [if_pos rfl, one_mul, if_neg hiq, if_pos rfl, hM₂_row_q j]
      by_cases hjq : j = q
      · rw [hjq]; simp
      · rw [if_neg hjq, mul_zero, add_zero, hM₂_entry i j]
        by_cases hjp : j = p
        · rw [hjp, if_pos rfl, if_neg hpq, if_pos rfl]
        · simp [hjp, hjq]
    · intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkq : k ≠ q := fun h => hk (by simp [h])
      simp [U, hki.symm, hkq]

/-- Suffix product `∏_{a ≤ b < m} (1 - h_b)` for `a ≤ m`. -/
noncomputable def suffixProd {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) (a : ℕ) : R[X] :=
  ∏ b : Fin m, if a ≤ b.val then (1 - h b) else 1

lemma suffixProd_full {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) :
    suffixProd h m = 1 := by
  dsimp [suffixProd]
  refine Finset.prod_eq_one fun b _ => if_neg (by have := b.isLt; omega)

lemma suffixProd_zero {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) :
    suffixProd h 0 = prefixProd h m := by
  dsimp [suffixProd, prefixProd]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [if_pos b.isLt]

lemma suffixProd_step {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) {a : ℕ} (ha : a < m) :
    suffixProd h a = (1 - h ⟨a, ha⟩) * suffixProd h (a + 1) := by
  dsimp [suffixProd]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : Fin m)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : Fin m))]
  have h1 : (if a ≤ (⟨a, ha⟩ : Fin m).val then 1 - h ⟨a, ha⟩ else 1) = 1 - h ⟨a, ha⟩ := by simp
  have h2 : (if a + 1 ≤ (⟨a, ha⟩ : Fin m).val then 1 - h ⟨a, ha⟩ else 1) = 1 := by simp
  rw [h1, h2, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun b hb => ?_
  have hne : b.val ≠ a := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
  have hiff : a ≤ b.val ↔ a + 1 ≤ b.val := by omega
  simp [hiff]

lemma prefixProd_mul_suffixProd {R : Type*} [CommRing R] {m : ℕ} (h : Fin m → R[X]) {a : ℕ} (_ha : a ≤ m) :
    prefixProd h a * suffixProd h a = prefixProd h m := by
  dsimp [prefixProd, suffixProd]
  simp_rw [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [if_pos b.isLt]
  by_cases hba : b.val < a
  · rw [if_pos hba, if_neg (by omega), mul_one]
  · rw [if_neg hba, if_pos (by omega), one_mul]

lemma suffixProd_eval_zero {R : Type*} [CommRing R] {m : ℕ} {h : Fin m → R[X]}
    (hh0 : ∀ i, (h i).eval 0 = 0) (a : ℕ) : (suffixProd h a).eval 0 = 1 := by
  dsimp [suffixProd]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  split_ifs
  · simp [hh0 b]
  · simp

lemma exists_one_sub_X_mul_of_eval_zero_eq_one {R : Type*} [CommRing R] {P : R[X]}
    (hP : P.eval 0 = 1) : ∃ q : R[X], P = 1 - Polynomial.X * q := by
  refine ⟨-(P - 1).divX, ?_⟩
  have h1 := Polynomial.divX_mul_X_add (P - 1)
  have hc0 : (P - 1).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, hP, Polynomial.eval_one, sub_self]
  rw [hc0, map_zero, add_zero] at h1
  calc P = 1 + (P - 1) := by ring
    _ = 1 + (P - 1).divX * Polynomial.X := by rw [h1]
    _ = 1 - Polynomial.X * -(P - 1).divX := by ring

private lemma mul_neg_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : R) (f : ι → R) :
    x * -(∑ b ∈ s, f b) = -(∑ b ∈ s, x * f b) := by
  rw [mul_neg, Finset.mul_sum]

private lemma finSumFinEquiv_symm_zero_right {N : ℕ} (i : Fin (N + 0)) :
    (finSumFinEquiv (m := N) (n := 0)).symm i = Sum.inl i := by
  apply (finSumFinEquiv (m := N) (n := 0)).injective
  rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  exact Fin.ext (by simp)

/-- Inductive pure-polynomial elimination of stages `rd.m - 1, rd.m - 2, ..., 1` (leaving stage `0` active). -/
private lemma stage_pencil_elim_stages {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    ∀ k : ℕ, k ≤ rd.m - 1 →
      ∃ U V : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X],
        IsElemPoly U ∧ IsElemPoly V ∧
        ∀ u v : Fin (l + rd.m),
          (U * ((1 : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X]) - stageDelayGraph ga) * V) u v =
          if hu : u.val < l then
            if hv : v.val < l then (if u = v then 1 else 0) - ga.G ⟨u.val, hu⟩ ⟨v.val, hv⟩
            else if v.val < l + (rd.m - 1 - k) then -ga.H_tilde ⟨v.val - l, by omega⟩ ⟨u.val, hu⟩
            else if v.val = l + (rd.m - 1 - k) then
              -(∑ b : Fin rd.m, if rd.m - 1 - k ≤ b.val then
                Polynomial.X ^ (b.val - (rd.m - 1 - k)) * suffixProd rd.h (b.val + 1) * ga.H_tilde b ⟨u.val, hu⟩ else 0)
            else 0
          else if u.val < l + (rd.m - 1 - k) then
            if hv : v.val < l then
              if u.val = l then -(Polynomial.X * Polynomial.X ^ (gm.a_exp ⟨v.val, hv⟩)) else 0
            else if u.val = v.val then 1 - rd.h ⟨u.val - l, by omega⟩
            else if u.val = v.val + 1 then -Polynomial.X
            else 0
          else if u.val = l + (rd.m - 1 - k) then
            if hv : v.val < l then
              if rd.m - 1 - k = 0 then -(Polynomial.X * Polynomial.X ^ (gm.a_exp ⟨v.val, hv⟩)) else 0
            else if v.val = l + (rd.m - 1 - k) then suffixProd rd.h (rd.m - 1 - k)
            else if 1 ≤ rd.m - 1 - k ∧ v.val + 1 = l + (rd.m - 1 - k) then -Polynomial.X
            else 0
          else if u = v then 1 else 0 := by
  let M₀ : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X] := 1 - stageDelayGraph ga
  change ∀ k : ℕ, k ≤ rd.m - 1 →
      ∃ U V : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X],
        IsElemPoly U ∧ IsElemPoly V ∧
        ∀ u v : Fin (l + rd.m), (U * M₀ * V) u v = _
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨1, 1, IsElemPoly.one, IsElemPoly.one, fun u v => ?_⟩
    rw [Matrix.one_mul, Matrix.mul_one]
    have hm1 : rd.m - 1 - 0 = rd.m - 1 := Nat.sub_zero _
    dsimp only [M₀, stageDelayGraph, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    rw [hm1]
    by_cases hu : u.val < l
    · rw [dif_pos hu, dif_pos hu]
      by_cases hv : v.val < l
      · rw [dif_pos hv, dif_pos hv]
      · rw [dif_neg hv, dif_neg hv, if_neg (fun h : u = v => hv (h ▸ hu)), zero_sub]
        by_cases hvlt : v.val < l + (rd.m - 1)
        · rw [if_pos hvlt]
        · have hveq : v.val = l + (rd.m - 1) := by have := v.isLt; have := rd.hm; omega
          rw [if_neg hvlt, if_pos hveq]
          congr 1
          let blast : Fin rd.m := ⟨rd.m - 1, by have := rd.hm; omega⟩
          rw [Finset.sum_eq_single blast]
          · have hsub : blast.val + 1 = rd.m := by dsimp [blast]; have := rd.hm; omega
            have hidx : (⟨v.val - l, by omega⟩ : Fin rd.m) = blast := Fin.ext (by dsimp [blast]; omega)
            rw [if_pos (by dsimp [blast]; omega), hsub, suffixProd_full, hidx]
            simp [blast]
          · intro b _ hb
            have : ¬ (rd.m - 1 ≤ b.val) := by
              have := b.isLt; have hne : b.val ≠ rd.m - 1 := fun h => hb (Fin.ext h); omega
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ blast) h
    · rw [dif_neg hu, dif_neg hu]
      by_cases hult : u.val < l + (rd.m - 1)
      · rw [if_pos hult]
        by_cases hv : v.val < l
        · rw [dif_pos hv, dif_pos hv, if_neg (fun h : u = v => hu (h.symm ▸ hv)), zero_sub]
          split_ifs <;> simp
        · rw [dif_neg hv, dif_neg hv]
          by_cases huv : u.val = v.val
          · have heq : u = v := Fin.ext huv
            rw [if_pos heq, if_pos huv, if_pos huv]
          · have hne : u ≠ v := fun h => huv (congrArg Fin.val h)
            rw [if_neg hne, if_neg huv, if_neg huv, zero_sub]
            split_ifs <;> simp
      · have hueq : u.val = l + (rd.m - 1) := by have := u.isLt; have := rd.hm; omega
        rw [if_neg hult, if_pos hueq]
        by_cases hv : v.val < l
        · rw [dif_pos hv, dif_pos hv, if_neg (fun h : u = v => hu (h.symm ▸ hv)), zero_sub]
          by_cases hm0 : rd.m - 1 = 0
          · rw [if_pos hm0, if_pos (by omega)]
          · rw [if_neg hm0, if_neg (by omega), neg_zero]
        · rw [dif_neg hv, dif_neg hv]
          by_cases hveq : v.val = l + (rd.m - 1)
          · have heq : u = v := Fin.ext (by omega)
            rw [if_pos heq, if_pos (by omega), if_pos hveq]
            have hstep := suffixProd_step rd.h (a := rd.m - 1) (by have := rd.hm; omega)
            rw [show rd.m - 1 + 1 = rd.m by have := rd.hm; omega, suffixProd_full, mul_one] at hstep
            rw [hstep]; congr 2; ext; dsimp; omega
          · have hne : u ≠ v := fun h => hveq (by rw [← h]; exact hueq)
            rw [if_neg hne, if_neg (by omega), if_neg hveq, zero_sub]
            by_cases hprev : 1 ≤ rd.m - 1 ∧ v.val + 1 = l + (rd.m - 1)
            · rw [if_pos (by omega), if_pos hprev]
            · have hnot : u.val ≠ v.val + 1 := by omega
              rw [if_neg hnot, if_neg hprev, neg_zero]
  | succ k ihk =>
    intro hk
    rcases ihk (by omega) with ⟨U_prev, V_prev, hUp, hVp, hM_prev⟩
    set cur : ℕ := rd.m - 1 - k with hcur_def
    have hcur_ge1 : 1 ≤ cur := by rw [hcur_def]; omega
    have hcur_lt : cur < rd.m := by rw [hcur_def]; have := rd.hm; omega
    set cur' : ℕ := rd.m - 1 - (k + 1) with hcur'_def
    have hcur'_eq : cur' + 1 = cur := by rw [hcur_def, hcur'_def]; omega
    let q_idx : Fin (l + rd.m) := ⟨l + cur, by omega⟩
    let p_idx : Fin (l + rd.m) := ⟨l + cur', by omega⟩
    have hpq : p_idx ≠ q_idx := fun h => by
      have := congrArg Fin.val h; dsimp [p_idx, q_idx] at this; omega
    rcases exists_one_sub_X_mul_of_eval_zero_eq_one (suffixProd_eval_zero rd.h_eval_zero cur) with ⟨q_poly, hQ_eq⟩
    obtain ⟨M_prev, hMp_def⟩ : ∃ X : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X], X = U_prev * M₀ * V_prev := ⟨_, rfl⟩
    rw [← hMp_def] at hM_prev
    have hrow_q : ∀ j : Fin (l + rd.m), M_prev q_idx j =
        if j = p_idx then -Polynomial.X else if j = q_idx then suffixProd rd.h cur else 0 := by
      intro j
      rw [hM_prev q_idx j, dif_neg (by dsimp [q_idx]; omega), if_neg (by dsimp [q_idx]; omega),
        if_pos (by dsimp [q_idx])]
      by_cases hj : j.val < l
      · rw [dif_pos hj, if_neg (by omega), if_neg (fun h => by rw [h] at hj; dsimp [p_idx] at hj; omega),
          if_neg (fun h => by rw [h] at hj; dsimp [q_idx] at hj; omega)]
      · rw [dif_neg hj]
        by_cases hjp : j = p_idx
        · rw [hjp, if_pos rfl, if_neg (by dsimp [p_idx]; omega), if_pos ⟨hcur_ge1, by dsimp [p_idx]; omega⟩]
        · rw [if_neg hjp]
          by_cases hjq : j = q_idx
          · rw [hjq, if_pos rfl, if_pos (by dsimp [q_idx])]
          · have hne1 : j.val ≠ l + cur := fun h => hjq (Fin.ext h)
            have hne2 : ¬ (1 ≤ cur ∧ j.val + 1 = l + cur) := fun ⟨_, h⟩ => hjp (Fin.ext (by dsimp [p_idx]; omega))
            rw [if_neg hjq, if_neg hne1, if_neg hne2]
    rcases elem_elim_pivot_step M_prev hpq hQ_eq hrow_q with ⟨U_st, V_st, hU_st, hV_st, hstep_eq⟩
    refine ⟨U_st * U_prev, V_prev * V_st, IsElemPoly.mul hU_st hUp, IsElemPoly.mul hVp hV_st, fun u v => ?_⟩
    have hprod_eq : U_st * U_prev * M₀ * (V_prev * V_st) = U_st * M_prev * V_st := by
      rw [hMp_def]; simp only [Matrix.mul_assoc]
    rw [hprod_eq, hstep_eq u v]
    by_cases hu : u.val < l
    · have huq : u ≠ q_idx := fun h => by rw [h] at hu; dsimp [q_idx] at hu; omega
      rw [if_neg huq, dif_pos hu]
      by_cases hv : v.val < l
      · have hvq : v ≠ q_idx := fun h => by rw [h] at hv; dsimp [q_idx] at hv; omega
        have hvp : v ≠ p_idx := fun h => by rw [h] at hv; dsimp [p_idx] at hv; omega
        rw [if_neg hvq, if_neg hvp, dif_pos hv, hM_prev u v, dif_pos hu, dif_pos hv]
      · rw [dif_neg hv]
        by_cases hvq : v = q_idx
        · have hv_val : v.val = l + cur := congrArg Fin.val hvq
          rw [if_pos hvq, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg hvq]
          by_cases hvp : v = p_idx
          · have hv_val : v.val = l + cur' := congrArg Fin.val hvp
            rw [if_pos hvp, if_neg (by omega), if_pos hv_val]
            rw [hM_prev u p_idx, hM_prev u q_idx, dif_pos hu, dif_pos hu,
              dif_neg (by dsimp [p_idx]; omega), dif_neg (by dsimp [q_idx]; omega),
              if_pos (by dsimp [p_idx]; omega), if_neg (by dsimp [q_idx]; omega), if_pos (by dsimp [q_idx])]
            let b0 : Fin rd.m := ⟨cur', by omega⟩
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
            have hb0_term : (if cur' ≤ b0.val then
                Polynomial.X ^ (b0.val - cur') * suffixProd rd.h (b0.val + 1) * ga.H_tilde b0 ⟨u.val, hu⟩ else 0) =
                suffixProd rd.h cur * ga.H_tilde ⟨p_idx.val - l, by dsimp [p_idx]; omega⟩ ⟨u.val, hu⟩ := by
              rw [if_pos (by dsimp [b0]; exact le_rfl)]
              have h1 : b0.val - cur' = 0 := by dsimp [b0]; omega
              have h2 : b0.val + 1 = cur := by dsimp [b0]; omega
              have h3 : b0 = ⟨p_idx.val - l, by dsimp [p_idx]; omega⟩ := Fin.ext (by dsimp [b0, p_idx]; omega)
              rw [h1, pow_zero, one_mul, h2, h3]
            have hrest : ∑ b ∈ Finset.univ.erase b0,
                (if cur' ≤ b.val then
                  Polynomial.X ^ (b.val - cur') * suffixProd rd.h (b.val + 1) * ga.H_tilde b ⟨u.val, hu⟩ else 0) =
                Polynomial.X * ∑ b : Fin rd.m,
                  (if cur ≤ b.val then
                    Polynomial.X ^ (b.val - cur) * suffixProd rd.h (b.val + 1) * ga.H_tilde b ⟨u.val, hu⟩ else 0) := by
              rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
              have h0_b0 : Polynomial.X * (if cur ≤ b0.val then
                  Polynomial.X ^ (b0.val - cur) * suffixProd rd.h (b0.val + 1) * ga.H_tilde b0 ⟨u.val, hu⟩ else 0) = 0 := by
                rw [if_neg (by dsimp [b0]; omega), mul_zero]
              rw [h0_b0, zero_add]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hne : b.val ≠ cur' := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
              have hiff : cur' ≤ b.val ↔ cur ≤ b.val := by omega
              by_cases hge : cur ≤ b.val
              · rw [if_pos (hiff.mpr hge), if_pos hge]
                have hpow : (Polynomial.X : S[X]) ^ (b.val - cur') = (Polynomial.X : S[X]) * (Polynomial.X : S[X]) ^ (b.val - cur) := by
                  rw [← pow_succ']; congr 1; omega
                rw [hpow]; ring
              · rw [if_neg (fun h => hge (hiff.mp h)), if_neg hge, mul_zero]
            rw [hb0_term, hrest]; ring
          · rw [if_neg hvp, hM_prev u v, dif_pos hu, dif_neg hv]
            have hne_p : v.val ≠ l + cur' := fun h => hvp (Fin.ext h)
            have hne_q : v.val ≠ l + cur := fun h => hvq (Fin.ext h)
            by_cases hvlt : v.val < l + cur'
            · rw [if_pos (by omega), if_pos hvlt]
            · rw [if_neg (by omega), if_neg hne_q, if_neg hvlt, if_neg hne_p]
    · rw [dif_neg hu]
      by_cases huq : u = q_idx
      · have hu_val : u.val = l + cur := congrArg Fin.val huq
        have hu1 : ¬ u.val < l + cur' := by omega
        have hu2 : u.val ≠ l + cur' := by omega
        rw [if_pos huq, if_neg hu1, if_neg hu2]
        by_cases hvq : v = q_idx <;> simp [huq, hvq, eq_comm]
      · rw [if_neg huq]
        by_cases hup : u = p_idx
        · have hu_val : u.val = l + cur' := congrArg Fin.val hup
          have hu1 : ¬ u.val < l + cur' := by omega
          rw [if_neg hu1, if_pos hu_val]
          by_cases hvq : v = q_idx
          · have hv_val : v.val = l + cur := congrArg Fin.val hvq
            rw [if_pos hvq, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
          · rw [if_neg hvq]
            by_cases hvp : v = p_idx
            · have hv_val : v.val = l + cur' := congrArg Fin.val hvp
              rw [if_pos hvp, dif_neg (by omega), if_pos hv_val, hup]
              have hMp : M_prev p_idx p_idx = 1 - rd.h ⟨p_idx.val - l, by dsimp [p_idx]; omega⟩ := by
                rw [hM_prev p_idx p_idx, dif_neg (by dsimp [p_idx]; omega), if_pos (by dsimp [p_idx]; omega),
                  dif_neg (by dsimp [p_idx]; omega), if_pos rfl]
              have hMq : M_prev p_idx q_idx = 0 := by
                rw [hM_prev p_idx q_idx, dif_neg (by dsimp [p_idx]; omega), if_pos (by dsimp [p_idx]; omega),
                  dif_neg (by dsimp [q_idx]; omega), if_neg (by dsimp [p_idx, q_idx]; omega),
                  if_neg (by dsimp [p_idx, q_idx]; omega)]
              rw [hMp, hMq, mul_zero, add_zero, mul_comm]
              have hstep := suffixProd_step rd.h (a := cur') (by omega)
              rw [hcur'_eq] at hstep
              have hidx : (⟨p_idx.val - l, by dsimp [p_idx]; omega⟩ : Fin rd.m) = ⟨cur', by omega⟩ := Fin.ext (by dsimp [p_idx]; omega)
              rw [hstep, hidx]
            · rw [if_neg hvp, hup, hM_prev p_idx v, dif_neg (by dsimp [p_idx]; omega), if_pos (by dsimp [p_idx]; omega)]
              by_cases hv : v.val < l
              · rw [dif_pos hv, dif_pos hv]
                have hiff : p_idx.val = l ↔ cur' = 0 := by dsimp [p_idx]; omega
                simp [hiff]
              · rw [dif_neg hv, dif_neg hv]
                have hne_p : v.val ≠ l + cur' := fun h => hvp (Fin.ext h)
                rw [if_neg (by dsimp [p_idx]; omega), if_neg hne_p]
                have hiff : p_idx.val = v.val + 1 ↔ (1 ≤ cur' ∧ v.val + 1 = l + cur') := by
                  dsimp [p_idx]; omega
                simp [hiff]
        · have hne_p : u.val ≠ l + cur' := fun h => hup (Fin.ext h)
          have hne_q : u.val ≠ l + cur := fun h => huq (Fin.ext h)
          by_cases hult : u.val < l + cur'
          · rw [if_pos hult]
            by_cases hvq : v = q_idx
            · have hv_val : v.val = l + cur := congrArg Fin.val hvq
              rw [if_pos hvq, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
            · rw [if_neg hvq]
              by_cases hvp : v = p_idx
              · have hv_val : v.val = l + cur' := congrArg Fin.val hvp
                rw [if_pos hvp, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
                have hMp : M_prev u p_idx = 0 := by
                  rw [hM_prev u p_idx, dif_neg hu, if_pos (by omega), dif_neg (by dsimp [p_idx]; omega),
                    if_neg (by dsimp [p_idx]; omega), if_neg (by dsimp [p_idx]; omega)]
                have hMq : M_prev u q_idx = 0 := by
                  rw [hM_prev u q_idx, dif_neg hu, if_pos (by omega), dif_neg (by dsimp [q_idx]; omega),
                    if_neg (by dsimp [q_idx]; omega), if_neg (by dsimp [q_idx]; omega)]
                rw [hMp, hMq, mul_zero, mul_zero, add_zero]
              · rw [if_neg hvp, hM_prev u v, dif_neg hu, if_pos (by omega)]
          · have hugt : l + cur < u.val := by omega
            rw [if_neg hult, if_neg hne_p]
            by_cases hvq : v = q_idx
            · rw [if_pos hvq, if_neg (by rw [hvq]; exact huq)]
            · rw [if_neg hvq]
              by_cases hvp : v = p_idx
              · rw [if_pos hvp, if_neg (by rw [hvp]; exact hup)]
                have hMp : M_prev u p_idx = 0 := by
                  rw [hM_prev u p_idx, dif_neg hu, if_neg (by omega), if_neg (by omega), if_neg hup]
                have hMq : M_prev u q_idx = 0 := by
                  rw [hM_prev u q_idx, dif_neg hu, if_neg (by omega), if_neg (by omega), if_neg huq]
                rw [hMp, hMq, mul_zero, mul_zero, add_zero]
              · rw [if_neg hvp, hM_prev u v, dif_neg hu, if_neg (by omega), if_neg (by omega)]

/-- Hub polynomial identity after eliminating stage `0`:
`((1 - G) * T) * diag(D, 1, ..., 1) - (∑_b H_b * suffixProd (b+1)) * e_0^T = T * P_L`. -/
private lemma stage_pencil_hub_identity {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm)
    (hwT : ∀ j : Fin l, ∑ a : Fin l, Polynomial.X ^ (gm.a_exp a) * gm.T a j = if j = ⟨0, hl⟩ then 1 else 0)
    (i j : Fin l) :
    let P_L : Matrix (Fin l) (Fin l) S[X] :=
      gm.U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * gm.V_L
    let D : S[X] := prefixProd rd.h rd.m
    (if j.val = 0 then
      D * ((1 - ga.G) * gm.T) i j +
        Polynomial.X * -(∑ b : Fin rd.m, Polynomial.X ^ b.val * suffixProd rd.h (b.val + 1) * ga.H_tilde b i)
    else ((1 - ga.G) * gm.T) i j) = (gm.T * P_L) i j := by
  intro P_L D
  have hD_eval0 : D.eval 0 = 1 := prefixProd_eval_zero rd.h_eval_zero rd.m
  apply Polynomial.coe_injective (R := S)
  let coePS : S[X] →+* PowerSeries S := Polynomial.coeToPowerSeries.ringHom
  have h1K_mat : (1 - gm.K) * (gm.T.map coePS *
      Matrix.diagonal (fun a : Fin l => if a.val = 0 then (D : PowerSeries S) else 1)) =
      gm.T.map coePS * P_L.map coePS := by
    have hTT : gm.T_inv.map coePS * gm.T.map coePS = 1 := by
      change coePS.mapMatrix gm.T_inv * coePS.mapMatrix gm.T = 1
      rw [← map_mul, gm.hT_inv_mul, map_one]
    have hDinv_mul : (Matrix.diagonal fun a : Fin l => if a.val = 0 then polyInvOne D else (1 : PowerSeries S)) *
        (Matrix.diagonal fun a : Fin l => if a.val = 0 then (D : PowerSeries S) else 1) = 1 := by
      funext a b; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos rfl]
        split_ifs
        · exact polyInvOne_mul_poly hD_eval0
        · exact mul_one 1
      · rw [if_neg hab, if_neg hab]
    have h1K : 1 - gm.K = gm.T.map coePS * P_L.map coePS *
        (Matrix.diagonal fun a : Fin l => if a.val = 0 then polyInvOne D else 1) * gm.T_inv.map coePS := by
      rw [gm.hK_def]; abel
    rw [h1K]
    calc gm.T.map coePS * P_L.map coePS *
          (Matrix.diagonal fun a : Fin l => if a.val = 0 then polyInvOne D else 1) *
          gm.T_inv.map coePS * (gm.T.map coePS * Matrix.diagonal fun a : Fin l => if a.val = 0 then (D : PowerSeries S) else 1)
        = gm.T.map coePS * P_L.map coePS *
          ((Matrix.diagonal fun a : Fin l => if a.val = 0 then polyInvOne D else 1) *
            ((gm.T_inv.map coePS * gm.T.map coePS) *
              Matrix.diagonal fun a : Fin l => if a.val = 0 then (D : PowerSeries S) else 1)) := by
            simp only [Matrix.mul_assoc]
      _ = gm.T.map coePS * P_L.map coePS := by
            rw [hTT, Matrix.one_mul, hDinv_mul, Matrix.mul_one]
  have hTP_entry := congrFun (congrFun h1K_mat i) j
  have hRHS_eq : (gm.T.map coePS * P_L.map coePS) i j = ((gm.T * P_L) i j : PowerSeries S) := by
    change (coePS.mapMatrix gm.T * coePS.mapMatrix P_L) i j = coePS ((gm.T * P_L) i j)
    rw [← map_mul]; rfl
  rw [hRHS_eq] at hTP_entry
  conv_rhs => rw [← hTP_entry, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  have hterm_K : ∀ a : Fin l, (1 - gm.K) i a =
      (((1 - ga.G) i a : S[X]) : PowerSeries S) -
      ∑ b : Fin rd.m, ((ga.H b i * Polynomial.X ^ (gm.a_exp a) : S[X]) : PowerSeries S) *
        polyInvOne (prefixProd rd.h (b.val + 1)) := by
    intro a
    rw [Matrix.sub_apply, Matrix.one_apply, ga.hK_decomp i a]
    have h1 : (if i = a then (1 : PowerSeries S) else 0) - (ga.G i a : PowerSeries S) =
        (((1 - ga.G) i a : S[X]) : PowerSeries S) := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Polynomial.coe_sub]
      split_ifs <;> simp
    calc (if i = a then (1 : PowerSeries S) else 0) -
            ((ga.G i a : PowerSeries S) +
              ∑ b : Fin rd.m, ((ga.H b i * Polynomial.X ^ gm.a_exp a : S[X]) : PowerSeries S) *
                polyInvOne (prefixProd rd.h (b.val + 1)))
        = ((if i = a then (1 : PowerSeries S) else 0) - (ga.G i a : PowerSeries S)) -
            ∑ b : Fin rd.m, ((ga.H b i * Polynomial.X ^ gm.a_exp a : S[X]) : PowerSeries S) *
              polyInvOne (prefixProd rd.h (b.val + 1)) := by ring
      _ = _ := by rw [h1]
  conv_rhs => simp only [hterm_K, sub_mul, Finset.sum_sub_distrib]
  have hpart1 : ∑ a : Fin l, (((1 - ga.G) i a : S[X]) : PowerSeries S) *
      (gm.T.map coePS a j * (if j.val = 0 then (D : PowerSeries S) else 1)) =
      (((1 - ga.G) * gm.T) i j : PowerSeries S) * (if j.val = 0 then (D : PowerSeries S) else 1) := by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    congr 1
    change ∑ a : Fin l, coePS ((1 - ga.G) i a) * coePS (gm.T a j) = coePS (((1 - ga.G) * gm.T) i j)
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => (map_mul coePS _ _).symm
  have hpart2 : ∑ a : Fin l, (∑ b : Fin rd.m,
        ((ga.H b i * Polynomial.X ^ gm.a_exp a : S[X]) : PowerSeries S) *
          polyInvOne (prefixProd rd.h (b.val + 1))) *
      (gm.T.map coePS a j * (if j.val = 0 then (D : PowerSeries S) else 1)) =
      if j.val = 0 then
        ∑ b : Fin rd.m, ((ga.H b i * suffixProd rd.h (b.val + 1) : S[X]) : PowerSeries S)
      else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin rd.m,
        ∑ a : Fin l, ((ga.H b i * Polynomial.X ^ gm.a_exp a : S[X]) : PowerSeries S) *
          polyInvOne (prefixProd rd.h (b.val + 1)) *
          (gm.T.map coePS a j * (if j.val = 0 then (D : PowerSeries S) else 1)) =
        if j.val = 0 then ((ga.H b i * suffixProd rd.h (b.val + 1) : S[X]) : PowerSeries S) else 0 := by
      intro b
      have hpull : ∑ a : Fin l, ((ga.H b i * Polynomial.X ^ gm.a_exp a : S[X]) : PowerSeries S) *
          polyInvOne (prefixProd rd.h (b.val + 1)) *
          (gm.T.map coePS a j * (if j.val = 0 then (D : PowerSeries S) else 1)) =
          (ga.H b i : PowerSeries S) * polyInvOne (prefixProd rd.h (b.val + 1)) *
          (if j.val = 0 then (D : PowerSeries S) else 1) *
          coePS (∑ a : Fin l, Polynomial.X ^ gm.a_exp a * gm.T a j) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.map_apply, map_mul, coePS, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_mul]
        ring
      rw [hpull, hwT j]
      by_cases hj0 : j = ⟨0, hl⟩
      · subst hj0
        simp only [↓reduceIte, map_one, mul_one]
        have hfac : (D : PowerSeries S) =
            (prefixProd rd.h (b.val + 1) : PowerSeries S) * (suffixProd rd.h (b.val + 1) : PowerSeries S) := by
          rw [← Polynomial.coe_mul, prefixProd_mul_suffixProd rd.h (by have := b.isLt; omega)]
        rw [hfac]
        calc (ga.H b i : PowerSeries S) * polyInvOne (prefixProd rd.h (b.val + 1)) *
              ((prefixProd rd.h (b.val + 1) : PowerSeries S) * (suffixProd rd.h (b.val + 1) : PowerSeries S))
            = (ga.H b i : PowerSeries S) * (polyInvOne (prefixProd rd.h (b.val + 1)) *
              (prefixProd rd.h (b.val + 1) : PowerSeries S)) * (suffixProd rd.h (b.val + 1) : PowerSeries S) := by ring
          _ = (ga.H b i : PowerSeries S) * (suffixProd rd.h (b.val + 1) : PowerSeries S) := by
              rw [polyInvOne_mul_poly (prefixProd_eval_zero rd.h_eval_zero _), mul_one]
          _ = ((ga.H b i * suffixProd rd.h (b.val + 1) : S[X]) : PowerSeries S) := (Polynomial.coe_mul _ _).symm
      · have hjval : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        simp only [if_neg hj0, if_neg hjval, map_zero, mul_zero]
    simp_rw [hinner]
    split_ifs
    · rfl
    · simp
  rw [hpart1, hpart2]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    have hH_sum : (Polynomial.X : S[X]) * -(∑ b : Fin rd.m, Polynomial.X ^ b.val * suffixProd rd.h (b.val + 1) * ga.H_tilde b i) =
        -(∑ b : Fin rd.m, ga.H b i * suffixProd rd.h (b.val + 1)) := by
      rw [mul_neg_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      rw [ga.hH_eq b i, pow_succ']; ring
    rw [hH_sum]
    change coePS (D * ((1 - ga.G) * gm.T) i j + -(∑ b : Fin rd.m, ga.H b i * suffixProd rd.h (b.val + 1))) = _
    rw [map_add, map_neg, map_mul, map_sum]
    simp only [coePS, Polynomial.coeToPowerSeries.ringHom_apply, D]; ring
  · simp only [if_neg hj0, mul_one, sub_zero]

/-- **Pure-polynomial `IsElemPoly` equivalence of the shared stage pencil**:
`1 - stageDelayGraph ga` is `IsElemPoly`-equivalent over `S[X]` to `(1 - X • B) ⊕ I_m`! -/
theorem stage_pencil_elemPoly_equiv {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    ∃ (U V : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X]) - stageDelayGraph ga) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin rd.m) (Fin rd.m) S[X])).reindex finSumFinEquiv finSumFinEquiv) := by
  let M₀ : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X] := 1 - stageDelayGraph ga
  -- Extract the `k = rd.m - 1` (`cur = 0`) reduced matrix!
  rcases stage_pencil_elim_stages ga (rd.m - 1) le_rfl with ⟨U_st, V_st, hU_st, hV_st, hM_st⟩
  obtain ⟨M_st, hMst_def⟩ : ∃ X : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X], X = U_st * M₀ * V_st := ⟨_, rfl⟩
  rw [← hMst_def] at hM_st
  have hcur0 : rd.m - 1 - (rd.m - 1) = 0 := Nat.sub_self _
  -- Multiply on the right by `padId (k := rd.m) gm.T`!
  let T_pad : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X] := padId (k := rd.m) gm.T
  let Ti_pad : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X] := padId (k := rd.m) gm.T_inv
  have hT_pad : IsElemPoly T_pad := IsElemPoly.padId gm.hT
  have hTi_pad : IsElemPoly Ti_pad := IsElemPoly.padId gm.hT_inv
  obtain ⟨M_T, hMT_def⟩ : ∃ X : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X], X = M_st * T_pad := ⟨_, rfl⟩
  -- Check `w * T = e_0^T` from `gm.hT_inv_mul` and `gm.hT_inv_row0`!
  have hwT : ∀ j : Fin l, ∑ a : Fin l, Polynomial.X ^ (gm.a_exp a) * gm.T a j = if j = ⟨0, hl⟩ then 1 else 0 := by
    intro j
    have h1 := congrFun (congrFun gm.hT_inv_mul ⟨0, hl⟩) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hterm : ∀ a : Fin l, gm.T_inv ⟨0, hl⟩ a * gm.T a j = Polynomial.X ^ (gm.a_exp a) * gm.T a j :=
      fun a => by rw [gm.hT_inv_row0 a]
    simp_rw [hterm] at h1
    rw [h1]; by_cases hj : j = ⟨0, hl⟩ <;> simp [hj, Ne.symm]
  -- Evaluate entries of `M_T = M_st * T_pad`!
  let p0 : Fin (l + rd.m) := ⟨0, by have := rd.hm; omega⟩
  let ql : Fin (l + rd.m) := ⟨l, by have := rd.hm; omega⟩
  have hp0q : p0 ≠ ql := fun h => by have := congrArg Fin.val h; dsimp [p0, ql] at this; omega
  have hTpad_apply : ∀ u v : Fin (l + rd.m), T_pad u v =
      if hu : u.val < l then if hv : v.val < l then gm.T ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
      else if u = v then 1 else 0 := by
    intro u v
    dsimp [T_pad, padId, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hu : u.val < l
    · rw [dif_pos hu]
      have hlu : finSumFinEquiv.symm u = Sum.inl ⟨u.val, hu⟩ := by
        apply finSumFinEquiv.injective; simp
      by_cases hv : v.val < l
      · rw [dif_pos hv]
        have hlv : finSumFinEquiv.symm v = Sum.inl ⟨v.val, hv⟩ := by
          apply finSumFinEquiv.injective; simp
        rw [hlu, hlv, Matrix.fromBlocks_apply₁₁]
      · rw [dif_neg hv]
        have hlv : finSumFinEquiv.symm v = Sum.inr ⟨v.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [hlu, hlv, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [dif_neg hu]
      have hlu : finSumFinEquiv.symm u = Sum.inr ⟨u.val - l, by omega⟩ := by
        apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
      by_cases hv : v.val < l
      · have hlv : finSumFinEquiv.symm v = Sum.inl ⟨v.val, hv⟩ := by
          apply finSumFinEquiv.injective; simp
        rw [hlu, hlv, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, if_neg (fun h : u = v => hu (h ▸ hv))]
      · have hlv : finSumFinEquiv.symm v = Sum.inr ⟨v.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [hlu, hlv, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        have hiff : (⟨u.val - l, by omega⟩ : Fin rd.m) = ⟨v.val - l, by omega⟩ ↔ u = v := by
          simp only [Fin.ext_iff]; omega
        simp [hiff]
  have hMT_row_ql : ∀ j : Fin (l + rd.m), M_T ql j =
      if j = p0 then -Polynomial.X else if j = ql then suffixProd rd.h 0 else 0 := by
    intro j
    rw [hMT_def, Matrix.mul_apply]
    by_cases hj : j.val < l
    · have hjl : j ≠ ql := fun h => by rw [h] at hj; dsimp [ql] at hj; omega
      rw [if_neg hjl]
      have hsum : ∑ k : Fin (l + rd.m), M_st ql k * T_pad k j =
          ∑ a : Fin l, -(Polynomial.X * Polynomial.X ^ (gm.a_exp a)) * gm.T a ⟨j.val, hj⟩ := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        have hright : ∑ b : Fin rd.m, M_st ql (finSumFinEquiv (Sum.inr b)) *
            T_pad (finSumFinEquiv (Sum.inr b)) j = 0 := by
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hTpad_apply, dif_neg (by simp), if_neg (by intro h; rw [← h] at hj; simp at hj), mul_zero]
        rw [hright, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hM_st ql (finSumFinEquiv (Sum.inl a)), hcur0, dif_neg (by dsimp [ql]; omega),
          if_neg (by dsimp [ql]; omega), if_pos (by dsimp [ql]), dif_pos (by simp [a.isLt]),
          if_pos rfl, hTpad_apply, dif_pos (by simp [a.isLt]), dif_pos hj]
        simp
      rw [hsum]
      have hpull : ∑ a : Fin l, -(Polynomial.X * Polynomial.X ^ gm.a_exp a) * gm.T a ⟨j.val, hj⟩ =
          -Polynomial.X * ∑ a : Fin l, Polynomial.X ^ gm.a_exp a * gm.T a ⟨j.val, hj⟩ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hpull, hwT ⟨j.val, hj⟩]
      by_cases hjp0 : j = p0
      · have h0 : (⟨j.val, hj⟩ : Fin l) = ⟨0, hl⟩ := Fin.ext (by change j.val = 0; rw [hjp0])
        rw [if_pos hjp0, if_pos h0, mul_one]
      · have hne0 : (⟨j.val, hj⟩ : Fin l) ≠ ⟨0, hl⟩ := fun h =>
          hjp0 (Fin.ext (by simpa [p0] using congrArg Fin.val h))
        simp [hjp0, hne0]
    · have hjp0 : j ≠ p0 := fun h => by rw [h] at hj; dsimp [p0] at hj; omega
      rw [if_neg hjp0, Finset.sum_eq_single j]
      · rw [hTpad_apply j j, dif_neg hj, if_pos rfl, mul_one, hM_st ql j, hcur0,
          dif_neg (by dsimp [ql]; omega), if_neg (by dsimp [ql]; omega), if_pos (by dsimp [ql]),
          dif_neg hj]
        by_cases hjl : j = ql
        · rw [hjl]; simp [ql]
        · have hne : j.val ≠ l := fun h => hjl (Fin.ext (by dsimp [ql]; omega))
          simp [hjl, hne]
      · intro k _ hkj
        rw [hTpad_apply k j]
        by_cases hk : k.val < l
        · rw [dif_pos hk, dif_neg hj, mul_zero]
        · rw [dif_neg hk, if_neg hkj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
  -- Apply `elem_elim_pivot_step` ONE final time at `(p0, ql)` with `Q = suffixProd rd.h 0 = D`!
  rcases exists_one_sub_X_mul_of_eval_zero_eq_one (suffixProd_eval_zero rd.h_eval_zero 0) with ⟨qD, hD_eq⟩
  rcases elem_elim_pivot_step M_T hp0q hD_eq hMT_row_ql with ⟨U_fin, V_fin, hU_fin, hV_fin, hfin_eq⟩
  let P_L : Matrix (Fin l) (Fin l) S[X] :=
    gm.U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * gm.V_L
  have hhub_eq_TP : ∀ i j : Fin l,
      (U_fin * M_T * V_fin) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = (gm.T * P_L) i j := by
    intro i j
    have hi_ne : (⟨i.val, by omega⟩ : Fin (l + rd.m)) ≠ ql := fun h => by
      have := congrArg Fin.val h; dsimp [ql] at this; have := i.isLt; omega
    have hj_ne : (⟨j.val, by omega⟩ : Fin (l + rd.m)) ≠ ql := fun h => by
      have := congrArg Fin.val h; dsimp [ql] at this; have := j.isLt; omega
    rw [hfin_eq _ _, if_neg hi_ne, if_neg hj_ne]
    have hMT_ij : ∀ a b : Fin l, M_T ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ =
        ((1 - ga.G) * gm.T) a b := by
      intro a b
      rw [hMT_def, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hright : ∑ c : Fin rd.m, M_st ⟨a.val, by omega⟩ (finSumFinEquiv (Sum.inr c)) *
          T_pad (finSumFinEquiv (Sum.inr c)) ⟨b.val, by omega⟩ = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [hTpad_apply, dif_neg (by simp), if_neg (by intro h; have := congrArg Fin.val h; simp at this; have := b.isLt; omega),
          mul_zero]
      rw [hright, add_zero, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hM_st ⟨a.val, by omega⟩ (finSumFinEquiv (Sum.inl c)), hcur0, dif_pos a.isLt,
        dif_pos (by simp [c.isLt]), hTpad_apply, dif_pos (by simp [c.isLt]), dif_pos b.isLt]
      simp [Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff]
    have hMT_iql : M_T ⟨i.val, by omega⟩ ql =
        -(∑ b : Fin rd.m, Polynomial.X ^ b.val * suffixProd rd.h (b.val + 1) * ga.H_tilde b i) := by
      rw [hMT_def, Matrix.mul_apply, Finset.sum_eq_single ql]
      · rw [hTpad_apply ql ql, dif_neg (by dsimp [ql]; omega), if_pos rfl, mul_one,
          hM_st ⟨i.val, by omega⟩ ql, hcur0, dif_pos i.isLt, dif_neg (by dsimp [ql]; omega),
          if_neg (by dsimp [ql]; omega), if_pos (by dsimp [ql])]
        simp
      · intro k _ hk
        rw [hTpad_apply k ql]
        by_cases hkl : k.val < l
        · rw [dif_pos hkl, dif_neg (by dsimp [ql]; omega), mul_zero]
        · rw [dif_neg hkl, if_neg hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ ql) h
    have hid := stage_pencil_hub_identity ga hwT i j
    dsimp only at hid
    by_cases hjp : (⟨j.val, by omega⟩ : Fin (l + rd.m)) = p0
    · have hj0 : j.val = 0 := congrArg Fin.val hjp
      rw [if_pos hjp, ← hjp, hMT_ij i j, hMT_iql, suffixProd_zero]
      rw [if_pos hj0] at hid
      exact hid
    · have hj0 : j.val ≠ 0 := fun h => hjp (Fin.ext h)
      rw [if_neg hjp, hMT_ij i j]
      rw [if_neg hj0] at hid
      exact hid
  -- Now multiply on left by `padId (U_L⁻¹ * T_inv)` and on right by `padId V_L⁻¹`!
  rcases gm.hU_L.exists_inv with ⟨U_L_inv, hUL_inv, hUL_mul, hUL_inv_mul⟩
  rcases gm.hV_L.exists_inv with ⟨V_L_inv, hVL_inv, hVL_mul, hVL_inv_mul⟩
  let UL_pad := padId (k := rd.m) U_L_inv
  let VL_pad := padId (k := rd.m) V_L_inv
  refine ⟨UL_pad * Ti_pad * U_fin * U_st, V_st * T_pad * V_fin * VL_pad,
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hUL_inv) hTi_pad) hU_fin) hU_st,
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul hV_st hT_pad) hV_fin) (IsElemPoly.padId hVL_inv), ?_⟩
  have hmid_block : U_fin * M_T * V_fin =
      ((Matrix.fromBlocks (gm.T * P_L) 0 0 (1 : Matrix (Fin rd.m) (Fin rd.m) S[X])).reindex
        finSumFinEquiv finSumFinEquiv) := by
    funext u v
    by_cases hu : u.val < l
    · by_cases hv : v.val < l
      · have hlu : finSumFinEquiv.symm u = Sum.inl ⟨u.val, hu⟩ := by
          apply finSumFinEquiv.injective; simp
        have hlv : finSumFinEquiv.symm v = Sum.inl ⟨v.val, hv⟩ := by
          apply finSumFinEquiv.injective; simp
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hlu, hlv, Matrix.fromBlocks_apply₁₁]
        exact hhub_eq_TP ⟨u.val, hu⟩ ⟨v.val, hv⟩
      · have hlu : finSumFinEquiv.symm u = Sum.inl ⟨u.val, hu⟩ := by
          apply finSumFinEquiv.injective; simp
        have hlv : finSumFinEquiv.symm v = Sum.inr ⟨v.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hlu, hlv, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have huq : u ≠ ql := fun h => by rw [h] at hu; dsimp [ql] at hu; omega
        rw [hfin_eq u v, if_neg huq]
        by_cases hvq : v = ql
        · rw [if_pos hvq]
        · have hvp : v ≠ p0 := fun h => by rw [h] at hv; dsimp [p0] at hv; omega
          rw [if_neg hvq, if_neg hvp, hMT_def, Matrix.mul_apply, Finset.sum_eq_single v]
          · rw [hTpad_apply v v, dif_neg hv, if_pos rfl, mul_one, hM_st u v, hcur0, dif_pos hu, dif_neg hv,
              if_neg (by omega), if_neg (fun h : v.val = l + 0 => hvq (Fin.ext (by dsimp [ql]; omega)))]
          · intro k _ hkv
            rw [hTpad_apply k v]
            by_cases hk : k.val < l
            · rw [dif_pos hk, dif_neg hv, mul_zero]
            · rw [dif_neg hk, if_neg hkv, mul_zero]
          · intro h; exact absurd (Finset.mem_univ v) h
    · have hlu : finSumFinEquiv.symm u = Sum.inr ⟨u.val - l, by omega⟩ := by
        apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
      by_cases hv : v.val < l
      · have hlv : finSumFinEquiv.symm v = Sum.inl ⟨v.val, hv⟩ := by
          apply finSumFinEquiv.injective; simp
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hlu, hlv, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        by_cases huq : u = ql
        · rw [huq, hfin_eq ql v, if_pos rfl, if_neg (fun h => by rw [h] at hv; dsimp [ql] at hv; omega)]
        · have hvq : v ≠ ql := fun h => by rw [h] at hv; dsimp [ql] at hv; omega
          rw [hfin_eq u v, if_neg huq, if_neg hvq]
          have hMT_u_any : ∀ w : Fin (l + rd.m), w.val < l → M_T u w = 0 := by
            intro w hw
            rw [hMT_def, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
            have h1 : ∑ a : Fin l, M_st u (finSumFinEquiv (Sum.inl a)) * T_pad (finSumFinEquiv (Sum.inl a)) w = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [hM_st u _, hcur0, dif_neg hu, if_neg (by omega),
                if_neg (fun h : u.val = l + 0 => huq (Fin.ext (by dsimp [ql]; omega))),
                if_neg (by intro h; rw [h] at hu; simp at hu), zero_mul]
            have h2 : ∑ b : Fin rd.m, M_st u (finSumFinEquiv (Sum.inr b)) * T_pad (finSumFinEquiv (Sum.inr b)) w = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [hTpad_apply, dif_neg (by simp), if_neg (by intro h; rw [← h] at hw; simp at hw), mul_zero]
            rw [h1, h2, add_zero]
          have hMT_u_ql : M_T u ql = 0 := by
            rw [hMT_def, Matrix.mul_apply, Finset.sum_eq_single ql]
            · rw [hTpad_apply ql ql, dif_neg (by dsimp [ql]; omega), if_pos rfl, mul_one,
                hM_st u ql, hcur0, dif_neg hu, if_neg (by omega),
                if_neg (fun h : u.val = l + 0 => huq (Fin.ext (by dsimp [ql]; omega))), if_neg huq]
            · intro k _ hk
              rw [hTpad_apply k ql]
              by_cases hkl : k.val < l
              · rw [dif_pos hkl, dif_neg (by dsimp [ql]; omega), mul_zero]
              · rw [dif_neg hkl, if_neg hk, mul_zero]
            · intro h; exact absurd (Finset.mem_univ ql) h
          split_ifs
          · rw [hMT_u_any p0 (by dsimp [p0]; omega), hMT_u_ql, mul_zero, mul_zero, add_zero]
          · exact hMT_u_any v hv
      · have hlv : finSumFinEquiv.symm v = Sum.inr ⟨v.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hlu, hlv, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        have hiff : (⟨u.val - l, by omega⟩ : Fin rd.m) = ⟨v.val - l, by omega⟩ ↔ u = v := by
          simp only [Fin.ext_iff]; omega
        simp only [hiff]
        by_cases huq : u = ql
        · rw [huq, hfin_eq ql v, if_pos rfl]; by_cases h : v = ql <;> simp [h, eq_comm]
        · rw [hfin_eq u v, if_neg huq]
          by_cases hvq : v = ql
          · rw [hvq, if_pos rfl, if_neg huq]
          · have hvp : v ≠ p0 := fun h => by rw [h] at hv; dsimp [p0] at hv; omega
            rw [if_neg hvq, if_neg hvp, hMT_def, Matrix.mul_apply, Finset.sum_eq_single v]
            · rw [hTpad_apply v v, dif_neg hv, if_pos rfl, mul_one, hM_st u v, hcur0, dif_neg hu,
                if_neg (by omega), if_neg (fun h : u.val = l + 0 => huq (Fin.ext (by dsimp [ql]; omega)))]
            · intro k _ hkv
              rw [hTpad_apply k v]
              by_cases hk : k.val < l
              · rw [dif_pos hk, dif_neg hv, mul_zero]
              · rw [dif_neg hk, if_neg hkv, mul_zero]
            · intro h; exact absurd (Finset.mem_univ v) h
  have hreassoc : (UL_pad * Ti_pad * U_fin * U_st) * M₀ * (V_st * T_pad * V_fin * VL_pad) =
      UL_pad * Ti_pad * (U_fin * M_T * V_fin) * VL_pad := by
    rw [hMT_def, hMst_def]; simp only [Matrix.mul_assoc]
  rw [hreassoc, hmid_block]
  have hmul_fromBlocks : ∀ A₁ A₂ : Matrix (Fin l) (Fin l) S[X],
      (Matrix.fromBlocks A₁ 0 0 (1 : Matrix (Fin rd.m) (Fin rd.m) S[X])).reindex finSumFinEquiv finSumFinEquiv *
      (Matrix.fromBlocks A₂ 0 0 (1 : Matrix (Fin rd.m) (Fin rd.m) S[X])).reindex finSumFinEquiv finSumFinEquiv =
      (Matrix.fromBlocks (A₁ * A₂) 0 0 (1 : Matrix (Fin rd.m) (Fin rd.m) S[X])).reindex finSumFinEquiv finSumFinEquiv := by
    intro A₁ A₂
    funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp [Matrix.mul_apply, Matrix.one_apply]
  dsimp only [UL_pad, Ti_pad, VL_pad, padId]
  rw [hmul_fromBlocks, hmul_fromBlocks, hmul_fromBlocks]
  have htop : U_L_inv * gm.T_inv * (gm.T * P_L) * V_L_inv =
      (1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C := by
    dsimp only [P_L]
    calc U_L_inv * gm.T_inv * (gm.T * (gm.U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * gm.V_L)) * V_L_inv
        = U_L_inv * ((gm.T_inv * gm.T) * (gm.U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C))) * (gm.V_L * V_L_inv) := by
          simp only [Matrix.mul_assoc]
      _ = (U_L_inv * gm.U_L) * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * 1 := by
          rw [gm.hT_inv_mul, Matrix.one_mul, hVL_mul, ← Matrix.mul_assoc U_L_inv gm.U_L]
      _ = (1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C := by
          rw [hUL_inv_mul, Matrix.one_mul, Matrix.mul_one]
  rw [htop]

/-! ### Part 4: Full Presentation Equivalence, Proposition 6.1, and Main Theorem 1.1 -/

/-- Combined pure-polynomial `IsElemPoly` equivalence between `I - X • A` (where
`A = expandMat (stageDelayGraph ga)`) and `(I - X • B) ⊕ I_{N - l}`. -/
theorem stageExpandGraph_elemPoly_equiv {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    let W := stageDelayGraph ga
    let N := expandOrder W
    ∃ (hNl : l ≤ N) (U V : Matrix (Fin N) (Fin N) S[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (expandMat W).map Polynomial.C) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin (N - l)) (Fin (N - l)) S[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) := by
  let W := stageDelayGraph ga
  let N := expandOrder W
  have hin : ∀ u : Fin (l + rd.m), 1 ≤ inDeg W u := fun u =>
    inDeg_pos_of_incoming (stageDelayGraph_eval_zero ga) (stageDelayGraph_has_incoming ga u)
  have hMN : l + rd.m ≤ N := expandOrder_ge hin
  have hNl : l ≤ N := by omega
  rcases expandMat_elemPoly_equiv W (stageDelayGraph_eval_zero ga) hin with ⟨U₁, V₁, hU₁, hV₁, hUV₁⟩
  rcases stage_pencil_elemPoly_equiv ga with ⟨U₂, V₂, hU₂, hV₂, hUV₂⟩
  have hsz1 : (l + rd.m) + (N - (l + rd.m)) = N := Nat.add_sub_of_le hMN
  let U₂_pad : Matrix (Fin N) (Fin N) S[X] :=
    (padId (k := N - (l + rd.m)) U₂).reindex (finCongr hsz1) (finCongr hsz1)
  let V₂_pad : Matrix (Fin N) (Fin N) S[X] :=
    (padId (k := N - (l + rd.m)) V₂).reindex (finCongr hsz1) (finCongr hsz1)
  have hU₂_pad : IsElemPoly U₂_pad := isElemPoly_finCongr hsz1 (IsElemPoly.padId hU₂)
  have hV₂_pad : IsElemPoly V₂_pad := isElemPoly_finCongr hsz1 (IsElemPoly.padId hV₂)
  refine ⟨hNl, U₂_pad * U₁, V₁ * V₂_pad, IsElemPoly.mul hU₂_pad hU₁, IsElemPoly.mul hV₁ hV₂_pad, ?_⟩
  have hassoc : (U₂_pad * U₁) * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (expandMat W).map Polynomial.C) * (V₁ * V₂_pad) =
      U₂_pad * (U₁ * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (expandMat W).map Polynomial.C) * V₁) * V₂_pad := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hUV₁]
  -- Multiply the `fromBlocks` matrices via `finCongr hsz1` and `finSumFinEquiv`!
  let e1 : Fin (l + rd.m) ⊕ Fin (N - (l + rd.m)) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz1)
  have hmul_re : ∀ A B : Matrix (Fin (l + rd.m) ⊕ Fin (N - (l + rd.m))) (Fin (l + rd.m) ⊕ Fin (N - (l + rd.m))) S[X],
      A.reindex e1 e1 * B.reindex e1 e1 = (A * B).reindex e1 e1 := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e1.symm fun k => A (e1.symm i) k * B k (e1.symm j)
  have hU2_re : U₂_pad = (Matrix.fromBlocks U₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X])).reindex e1 e1 := by
    funext i j; simp [U₂_pad, padId, e1, Matrix.reindex_apply]
  have hV2_re : V₂_pad = (Matrix.fromBlocks V₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X])).reindex e1 e1 := by
    funext i j; simp [V₂_pad, padId, e1, Matrix.reindex_apply]
  rw [hU2_re, hV2_re, hmul_re, hmul_re]
  have hblk_prod :
      Matrix.fromBlocks U₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X]) *
      Matrix.fromBlocks ((1 : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X]) - W) 0 0 1 *
      Matrix.fromBlocks V₂ 0 0 1 =
      Matrix.fromBlocks (U₂ * (1 - W) * V₂) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  rw [hblk_prod, hUV₂]
  -- Both sides are block-diagonal `((1 - X • B) ⊕ I_{rd.m}) ⊕ I_{N - (l + rd.m)} = (1 - X • B) ⊕ I_{N - l}`!
  funext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : i.val < l
  · have h1i : e1.symm i = Sum.inl ⟨i.val, by omega⟩ := by
      apply e1.injective; simp [e1]
    have h2i : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
    have h3i : finSumFinEquiv.symm (⟨i.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective; simp
    by_cases hj : j.val < l
    · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by
        apply e1.injective; simp [e1]
      have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
      have h3j : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨j.val, hj⟩ := by
        apply finSumFinEquiv.injective; simp
      rw [h1i, h1j, h2i, h2j, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁,
        Matrix.submatrix_apply, h3i, h3j, Matrix.fromBlocks_apply₁₁]
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inr ⟨j.val - l, by omega⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
      rw [h1i, h2i, h2j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      by_cases hjm : j.val < l + rd.m
      · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by
          apply e1.injective; simp [e1]
        have h3j : finSumFinEquiv.symm (⟨j.val, hjm⟩ : Fin (l + rd.m)) = Sum.inr ⟨j.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [h1j, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        rw [h1j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have h2i : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i = Sum.inr ⟨i.val - l, by omega⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
    by_cases hj : j.val < l
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
      have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by
        apply e1.injective; simp [e1]
      have h3j : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨j.val, hj⟩ := by
        apply finSumFinEquiv.injective; simp
      rw [h1j, h2i, h2j, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      by_cases him : i.val < l + rd.m
      · have h1i : e1.symm i = Sum.inl ⟨i.val, him⟩ := by
          apply e1.injective; simp [e1]
        have h3i : finSumFinEquiv.symm (⟨i.val, him⟩ : Fin (l + rd.m)) = Sum.inr ⟨i.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [h1i, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · have h1i : e1.symm i = Sum.inr ⟨i.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        rw [h1i, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inr ⟨j.val - l, by omega⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
      rw [h2i, h2j, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have hiff_ij : (⟨i.val - l, by omega⟩ : Fin (N - l)) = ⟨j.val - l, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp only [hiff_ij]
      by_cases him : i.val < l + rd.m
      · have h1i : e1.symm i = Sum.inl ⟨i.val, him⟩ := by
          apply e1.injective; simp [e1]
        have h3i : finSumFinEquiv.symm (⟨i.val, him⟩ : Fin (l + rd.m)) = Sum.inr ⟨i.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        by_cases hjm : j.val < l + rd.m
        · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by
            apply e1.injective; simp [e1]
          have h3j : finSumFinEquiv.symm (⟨j.val, hjm⟩ : Fin (l + rd.m)) = Sum.inr ⟨j.val - l, by omega⟩ := by
            apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hiff2 : (⟨i.val - l, by omega⟩ : Fin rd.m) = ⟨j.val - l, by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simp [hiff2]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
            apply e1.injective; simp [e1, Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, if_neg (fun h : i = j => hjm (h ▸ him))]
      · have h1i : e1.symm i = Sum.inr ⟨i.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        by_cases hjm : j.val < l + rd.m
        · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by
            apply e1.injective; simp [e1]
          rw [h1i, h1j, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, if_neg (fun h : i = j => him (h.symm ▸ hjm))]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
            apply e1.injective; simp [e1, Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hiff2 : (⟨i.val - (l + rd.m), by omega⟩ : Fin (N - (l + rd.m))) =
              ⟨j.val - (l + rd.m), by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simp [hiff2]

/-- **Proposition 6.1 (`proposition_6_1_graph_module`)**:
Over `S[T;T⁻¹]`, the Laurent presentations `I - T A` and `I - T B` (for `A = expandMat (stageDelayGraph ga)`)
are unimodularly equivalent after adjoining identity blocks. -/
theorem proposition_6_1_graph_module {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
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
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) := by
  rcases stageExpandGraph_elemPoly_equiv ga with ⟨hNl, U, V, hU, hV, hUV⟩
  rcases hU.toLaurentUnit with ⟨uU, huU⟩
  rcases hV.toLaurentUnit with ⟨uV, huV⟩
  let toL : S[X] →+* S[T;T⁻¹] := Polynomial.toLaurentAlg.toRingHom
  refine ⟨hNl, uU, uV, ?_⟩
  have hmap := congrArg toL.mapMatrix hUV
  simp only [map_mul] at hmap
  have h1 : toL.mapMatrix U = uU.val := by
    rw [huU]; funext i j; simp [toL]
  have h2 : toL.mapMatrix V = uV.val := by
    rw [huV]; funext i j; simp [toL]
  rw [h1, h2] at hmap
  have hpen : ∀ {k : ℕ} (C : Matrix (Fin k) (Fin k) S),
      toL.mapMatrix ((1 : Matrix (Fin k) (Fin k) S[X]) - (Polynomial.X : S[X]) • C.map Polynomial.C) =
      DimensionModule.laurentPencil C := by
    intro k C; funext i j
    simp only [toL, DimensionModule.laurentPencil, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      map_one]
  have hLHS : toL.mapMatrix ((1 : Matrix (Fin (expandOrder (stageDelayGraph ga))) (Fin (expandOrder (stageDelayGraph ga))) S[X]) -
        (Polynomial.X : S[X]) • (expandMat (stageDelayGraph ga)).map Polynomial.C) =
      (Matrix.fromBlocks (DimensionModule.laurentPencil (expandMat (stageDelayGraph ga))) 0 0
        (1 : Matrix (Fin 0) (Fin 0) S[T;T⁻¹])).reindex finSumFinEquiv finSumFinEquiv := by
    rw [hpen]
    funext i j
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero_right]
  have hRHS : toL.mapMatrix
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin (expandOrder (stageDelayGraph ga) - l)) (Fin (expandOrder (stageDelayGraph ga) - l)) S[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) =
      (Matrix.fromBlocks (DimensionModule.laurentPencil B) 0 0
        (1 : Matrix (Fin (expandOrder (stageDelayGraph ga) - l)) (Fin (expandOrder (stageDelayGraph ga) - l)) S[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))) := by
    funext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i with
    | inl a =>
      cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₁₁]
        have h := congrFun (congrFun (hpen B) a) b
        simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h
      | inr b => simp
    | inr a =>
      cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j with
      | inl b => simp
      | inr b => simp [Matrix.one_apply]
  rw [hLHS, hRHS] at hmap
  exact hmap

/-- Strong shift equivalence of `expandMat (stageDelayGraph ga)` and `B` over `S` directly from
`stageExpandGraph_elemPoly_equiv` and `strongShiftEquivalent_of_elemPolyEquiv`. -/
theorem stageExpandGraph_strongShiftEquivalent {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    StrongShiftEquivalent (expandMat (stageDelayGraph ga)) B := by
  rcases stageExpandGraph_elemPoly_equiv ga with ⟨hNl, U, V, hU, hV, hUV⟩
  let N := expandOrder (stageDelayGraph ga)
  have hsz : N + 0 = l + (N - l) := (Nat.add_sub_of_le hNl).symm
  refine strongShiftEquivalent_of_elemPolyEquiv hsz hU hV ?_
  have hLHS : ((Matrix.fromBlocks
      ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (expandMat (stageDelayGraph ga)).map Polynomial.C)
      0 0 (1 : Matrix (Fin 0) (Fin 0) S[X])).reindex finSumFinEquiv finSumFinEquiv) =
      (1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (expandMat (stageDelayGraph ga)).map Polynomial.C := by
    funext i j
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero_right]
  rw [hLHS, hUV]

/-- Combined pure-polynomial `IsElemPoly` equivalence between `I - X • A_priv` (where
`A_priv = privMat (stageDelayGraph ga)` is the literal private-path subdivision of Sections 5–6)
and `(I - X • B) ⊕ I_{N_priv - l}`. -/
theorem stagePrivGraph_elemPoly_equiv {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    let W := stageDelayGraph ga
    let N := privOrder W
    ∃ (hNl : l ≤ N) (U V : Matrix (Fin N) (Fin N) S[X]),
      IsElemPoly U ∧ IsElemPoly V ∧
      U * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (privMat W).map Polynomial.C) * V =
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin (N - l)) (Fin (N - l)) S[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) := by
  let W := stageDelayGraph ga
  let N := privOrder W
  have hMN : l + rd.m ≤ N := privOrder_ge W
  have hNl : l ≤ N := by omega
  rcases privMat_elemPoly_equiv W (stageDelayGraph_eval_zero ga) with ⟨U₁, V₁, hU₁, hV₁, hUV₁⟩
  rcases stage_pencil_elemPoly_equiv ga with ⟨U₂, V₂, hU₂, hV₂, hUV₂⟩
  have hsz1 : (l + rd.m) + (N - (l + rd.m)) = N := Nat.add_sub_of_le hMN
  let U₂_pad : Matrix (Fin N) (Fin N) S[X] :=
    (padId (k := N - (l + rd.m)) U₂).reindex (finCongr hsz1) (finCongr hsz1)
  let V₂_pad : Matrix (Fin N) (Fin N) S[X] :=
    (padId (k := N - (l + rd.m)) V₂).reindex (finCongr hsz1) (finCongr hsz1)
  have hU₂_pad : IsElemPoly U₂_pad := isElemPoly_finCongr hsz1 (IsElemPoly.padId hU₂)
  have hV₂_pad : IsElemPoly V₂_pad := isElemPoly_finCongr hsz1 (IsElemPoly.padId hV₂)
  refine ⟨hNl, U₂_pad * U₁, V₁ * V₂_pad, IsElemPoly.mul hU₂_pad hU₁, IsElemPoly.mul hV₁ hV₂_pad, ?_⟩
  have hassoc : (U₂_pad * U₁) * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (privMat W).map Polynomial.C) * (V₁ * V₂_pad) =
      U₂_pad * (U₁ * ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (privMat W).map Polynomial.C) * V₁) * V₂_pad := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hUV₁]
  let e1 : Fin (l + rd.m) ⊕ Fin (N - (l + rd.m)) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz1)
  have hmul_re : ∀ A B : Matrix (Fin (l + rd.m) ⊕ Fin (N - (l + rd.m))) (Fin (l + rd.m) ⊕ Fin (N - (l + rd.m))) S[X],
      A.reindex e1 e1 * B.reindex e1 e1 = (A * B).reindex e1 e1 := by
    intro A B; funext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e1.symm fun k => A (e1.symm i) k * B k (e1.symm j)
  have hU2_re : U₂_pad = (Matrix.fromBlocks U₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X])).reindex e1 e1 := by
    funext i j; simp [U₂_pad, padId, e1, Matrix.reindex_apply]
  have hV2_re : V₂_pad = (Matrix.fromBlocks V₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X])).reindex e1 e1 := by
    funext i j; simp [V₂_pad, padId, e1, Matrix.reindex_apply]
  rw [hU2_re, hV2_re, hmul_re, hmul_re]
  have hblk_prod :
      Matrix.fromBlocks U₂ 0 0 (1 : Matrix (Fin (N - (l + rd.m))) (Fin (N - (l + rd.m))) S[X]) *
      Matrix.fromBlocks ((1 : Matrix (Fin (l + rd.m)) (Fin (l + rd.m)) S[X]) - W) 0 0 1 *
      Matrix.fromBlocks V₂ 0 0 1 =
      Matrix.fromBlocks (U₂ * (1 - W) * V₂) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  rw [hblk_prod, hUV₂]
  funext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : i.val < l
  · have h2i : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i = Sum.inl ⟨i.val, hi⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
    have h1i : e1.symm i = Sum.inl ⟨i.val, by omega⟩ := by apply e1.injective; simp [e1]
    have h3i : finSumFinEquiv.symm (⟨i.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨i.val, hi⟩ := by
      apply finSumFinEquiv.injective; simp
    rw [h1i, h2i]
    by_cases hj : j.val < l
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
      have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
      have h3j : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨j.val, hj⟩ := by
        apply finSumFinEquiv.injective; simp
      rw [h1j, h2j, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁]
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inr ⟨j.val - l, by omega⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
      rw [h2j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      by_cases hjm : j.val < l + rd.m
      · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by apply e1.injective; simp [e1]
        have h3j : finSumFinEquiv.symm (⟨j.val, hjm⟩ : Fin (l + rd.m)) = Sum.inr ⟨j.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [h1j, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        rw [h1j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · have h2i : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i = Sum.inr ⟨i.val - l, by omega⟩ := by
      apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
    by_cases hj : j.val < l
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp
      have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
      have h3j : finSumFinEquiv.symm (⟨j.val, by omega⟩ : Fin (l + rd.m)) = Sum.inl ⟨j.val, hj⟩ := by
        apply finSumFinEquiv.injective; simp
      rw [h1j, h2i, h2j, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      by_cases him : i.val < l + rd.m
      · have h1i : e1.symm i = Sum.inl ⟨i.val, him⟩ := by apply e1.injective; simp [e1]
        have h3i : finSumFinEquiv.symm (⟨i.val, him⟩ : Fin (l + rd.m)) = Sum.inr ⟨i.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        rw [h1i, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · have h1i : e1.symm i = Sum.inr ⟨i.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        rw [h1i, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · have h2j : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j = Sum.inr ⟨j.val - l, by omega⟩ := by
        apply (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).injective; simp [Fin.ext_iff]; omega
      rw [h2i, h2j, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      have hiff_ij : (⟨i.val - l, by omega⟩ : Fin (N - l)) = ⟨j.val - l, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]; omega
      simp only [hiff_ij]
      by_cases him : i.val < l + rd.m
      · have h1i : e1.symm i = Sum.inl ⟨i.val, him⟩ := by apply e1.injective; simp [e1]
        have h3i : finSumFinEquiv.symm (⟨i.val, him⟩ : Fin (l + rd.m)) = Sum.inr ⟨i.val - l, by omega⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        by_cases hjm : j.val < l + rd.m
        · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by apply e1.injective; simp [e1]
          have h3j : finSumFinEquiv.symm (⟨j.val, hjm⟩ : Fin (l + rd.m)) = Sum.inr ⟨j.val - l, by omega⟩ := by
            apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, h3i, h3j,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hiff2 : (⟨i.val - l, by omega⟩ : Fin rd.m) = ⟨j.val - l, by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simp [hiff2]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
            apply e1.injective; simp [e1, Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, if_neg (fun h : i = j => hjm (h ▸ him))]
      · have h1i : e1.symm i = Sum.inr ⟨i.val - (l + rd.m), by omega⟩ := by
          apply e1.injective; simp [e1, Fin.ext_iff]; omega
        by_cases hjm : j.val < l + rd.m
        · have h1j : e1.symm j = Sum.inl ⟨j.val, hjm⟩ := by apply e1.injective; simp [e1]
          rw [h1i, h1j, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, if_neg (fun h : i = j => him (h.symm ▸ hjm))]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - (l + rd.m), by omega⟩ := by
            apply e1.injective; simp [e1, Fin.ext_iff]; omega
          rw [h1i, h1j, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hiff2 : (⟨i.val - (l + rd.m), by omega⟩ : Fin (N - (l + rd.m))) =
              ⟨j.val - (l + rd.m), by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simp [hiff2]

/-- **Proposition 6.1 (Private-path subdivision form, `proposition_6_1_graph_module_privatePath`)**:
Over `S[T;T⁻¹]`, the Laurent presentations `I - T A_priv` (for the literal private-path
subdivision `A_priv = privMat (stageDelayGraph ga)` of Sections 5–6) and `I - T B` are
unimodularly equivalent after adjoining identity blocks. -/
theorem proposition_6_1_graph_module_privatePath {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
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
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) := by
  rcases stagePrivGraph_elemPoly_equiv ga with ⟨hNl, U, V, hU, hV, hUV⟩
  rcases hU.toLaurentUnit with ⟨uU, huU⟩
  rcases hV.toLaurentUnit with ⟨uV, huV⟩
  let toL : S[X] →+* S[T;T⁻¹] := Polynomial.toLaurentAlg.toRingHom
  refine ⟨hNl, uU, uV, ?_⟩
  have hmap := congrArg toL.mapMatrix hUV
  simp only [map_mul] at hmap
  have h1 : toL.mapMatrix U = uU.val := by rw [huU]; funext i j; simp [toL]
  have h2 : toL.mapMatrix V = uV.val := by rw [huV]; funext i j; simp [toL]
  rw [h1, h2] at hmap
  have hpen : ∀ {k : ℕ} (C : Matrix (Fin k) (Fin k) S),
      toL.mapMatrix ((1 : Matrix (Fin k) (Fin k) S[X]) - (Polynomial.X : S[X]) • C.map Polynomial.C) =
      DimensionModule.laurentPencil C := by
    intro k C; funext i j
    simp only [toL, DimensionModule.laurentPencil, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
      map_one]
  have hLHS : toL.mapMatrix ((1 : Matrix (Fin (privOrder (stageDelayGraph ga))) (Fin (privOrder (stageDelayGraph ga))) S[X]) -
        (Polynomial.X : S[X]) • (privMat (stageDelayGraph ga)).map Polynomial.C) =
      (Matrix.fromBlocks (DimensionModule.laurentPencil (privMat (stageDelayGraph ga))) 0 0
        (1 : Matrix (Fin 0) (Fin 0) S[T;T⁻¹])).reindex finSumFinEquiv finSumFinEquiv := by
    rw [hpen]; funext i j; simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero_right]
  have hRHS : toL.mapMatrix
      ((Matrix.fromBlocks
        ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C)
        0 0 (1 : Matrix (Fin (privOrder (stageDelayGraph ga) - l)) (Fin (privOrder (stageDelayGraph ga) - l)) S[X])).reindex
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))) =
      (Matrix.fromBlocks (DimensionModule.laurentPencil B) 0 0
        (1 : Matrix (Fin (privOrder (stageDelayGraph ga) - l)) (Fin (privOrder (stageDelayGraph ga) - l)) S[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))) := by
    funext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm i with
    | inl a =>
      cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₁₁]
        simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using congrFun (congrFun (hpen B) a) b
      | inr b => simp
    | inr a =>
      cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNl))).symm j with
      | inl b => simp
      | inr b => simp [Matrix.one_apply]
  rw [hLHS, hRHS] at hmap
  exact hmap

/-- Strong shift equivalence of the private-path subdivided matrix `privMat (stageDelayGraph ga)`
and `B` over `S`. -/
theorem stagePrivGraph_strongShiftEquivalent {S : Subring ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : Matrix (Fin l) (Fin l) S} {ρ β : ℝ} {N₀ : ℕ}
    {rd : ScalarRenewalData S B ρ β N₀} {gm : GraphMixingData S hl B rd}
    (ga : GraphAssemblyData S hl B rd gm) :
    StrongShiftEquivalent (privMat (stageDelayGraph ga)) B := by
  rcases stagePrivGraph_elemPoly_equiv ga with ⟨hNl, U, V, hU, hV, hUV⟩
  let N := privOrder (stageDelayGraph ga)
  have hsz : N + 0 = l + (N - l) := (Nat.add_sub_of_le hNl).symm
  refine strongShiftEquivalent_of_elemPolyEquiv hsz hU hV ?_
  have hLHS : ((Matrix.fromBlocks
      ((1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (privMat (stageDelayGraph ga)).map Polynomial.C)
      0 0 (1 : Matrix (Fin 0) (Fin 0) S[X])).reindex finSumFinEquiv finSumFinEquiv) =
      (1 : Matrix (Fin N) (Fin N) S[X]) - (Polynomial.X : S[X]) • (privMat (stageDelayGraph ga)).map Polynomial.C := by
    funext i j
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero_right]
  rw [hLHS, hUV]

/-- **Theorem 1.1 (`theorem_1_1_generalized_spectral_conjecture`)** — BOTH Weak and Strong
Generalized Spectral Conjecture over every unital subring `S : Subring ℝ`:
Let `S : Subring ℝ` and `B ∈ M_l(S)` have a simple positive eigenvalue `ρ` strictly exceeding
every other eigenvalue in modulus. Suppose `DenseTraceCondition B` when `S ≠ ⊥` (i.e. `Dense S`)
and `SubringIntegerTraceCondition B` when `S = ⊥` (i.e. `S ≅ ℤ`).
Then there exists a primitive nonnegative matrix `A ∈ M_N(S)` that is BOTH strongly shift
equivalent and shift equivalent over `S` to `B`. -/
theorem theorem_1_1_generalized_spectral_conjecture {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (htr_dense : Dense (S : Set ℝ) → DenseTraceCondition B)
    (htr_int : S = ⊥ → SubringIntegerTraceCondition B) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S),
      IsPrimitive A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B := by
  have hρ_pos : 0 < ρ := hdom.1
  have hl : 1 ≤ l := by
    have hmem : (ρ : ℂ) ∈ (toComplexMatrix B).charpoly.roots :=
      Multiset.count_pos.mp (by rw [hdom.2.1]; exact Nat.one_pos)
    have hdeg_pos : 0 < (toComplexMatrix B).charpoly.natDegree := by
      have hcard := Polynomial.card_roots' (toComplexMatrix B).charpoly
      have hpos : 0 < (toComplexMatrix B).charpoly.roots.card :=
        Multiset.card_pos.mpr (by intro h; rw [h] at hmem; exact Multiset.notMem_zero _ hmem)
      omega
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg_pos
    exact hdeg_pos
  -- Uniform subdominant bound `σ = max_{μ ≠ ρ} ‖μ‖ < ρ`.
  let rest_fin : Finset ℂ := ((toComplexMatrix B).charpoly.roots.erase (ρ : ℂ)).toFinset
  let σ_nn : NNReal := rest_fin.sup fun μ => ‖μ‖₊
  let σ : ℝ := (σ_nn : ℝ)
  have hσ0 : 0 ≤ σ := σ_nn.coe_nonneg
  have hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ := by
    intro μ hμ hne
    have hmem_er : μ ∈ (toComplexMatrix B).charpoly.roots.erase (ρ : ℂ) :=
      (Multiset.mem_erase_of_ne hne).mpr hμ
    have hle_nn : ‖μ‖₊ ≤ σ_nn :=
      Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (Multiset.mem_toFinset.mpr hmem_er)
    exact_mod_cast hle_nn
  have hσ_lt_ρ : σ < ρ := by
    by_cases hemp : rest_fin = ∅
    · have : σ = 0 := by dsimp [σ, σ_nn]; rw [hemp]; simp
      rw [this]; exact hρ_pos
    · have hne : rest_fin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      rcases Finset.exists_mem_eq_sup rest_fin hne (fun μ : ℂ => ‖μ‖₊) with ⟨μ₀, hμ₀_mem, hμ₀_eq⟩
      have hμ₀_er : μ₀ ∈ (toComplexMatrix B).charpoly.roots.erase (ρ : ℂ) :=
        Multiset.mem_toFinset.mp hμ₀_mem
      have hμ₀_in : μ₀ ∈ (toComplexMatrix B).charpoly.roots := Multiset.mem_of_mem_erase hμ₀_er
      have hμ₀_ne : μ₀ ≠ (ρ : ℂ) := by
        intro heq; subst heq
        have hmem_ρ : (ρ : ℂ) ∈ (toComplexMatrix B).charpoly.roots :=
          Multiset.count_pos.mp (by rw [hdom.2.1]; exact Nat.one_pos)
        have hcnt : (toComplexMatrix B).charpoly.roots.count (ρ : ℂ) ≥ 2 := by
          rw [← Multiset.cons_erase hmem_ρ, Multiset.count_cons_self]
          have := Multiset.count_pos.mpr hμ₀_er; omega
        have h1 := hdom.2.1; omega
      have hσ_eq : σ = ‖μ₀‖ := by
        dsimp [σ, σ_nn]; rw [hμ₀_eq]; rfl
      rw [hσ_eq]; exact hdom.2.2 μ₀ hμ₀_in hμ₀_ne
  rcases subring_eq_bot_or_dense S with hbot | hdense
  · -- Integral case `S = ⊥`: `1 ≤ ρ`, split into `ρ = 1` vs `ρ > 1`.
    subst hbot
    let B_int : Matrix (Fin l) (Fin l) ℤ := B.map subringBotEquivInt
    have hmap_C : intToComplexMatrix B_int = toComplexMatrix B := by
      funext i j
      simp only [intToComplexMatrix, toComplexMatrix, B_int, Matrix.map_apply, RingHom.comp_apply,
        Int.coe_castRingHom]
      have hval : ((subringBotEquivInt (B i j) : ℤ) : ℝ) = ((B i j : (⊥ : Subring ℝ)) : ℝ) := by
        have := subringBotEquivInt.symm_apply_apply (B i j)
        have h2 := congrArg (fun x : (⊥ : Subring ℝ) => (x : ℝ)) this
        simpa [subringBotEquivInt] using h2
      rw [← Complex.ofReal_intCast, hval]; rfl
    have hdom_int : HasDominantSimplePositiveEigenvalueInt B_int ρ := by
      dsimp [HasDominantSimplePositiveEigenvalueInt, HasDominantSimplePositiveEigenvalue] at hdom ⊢
      rw [hmap_C]; exact hdom
    have hρ_ge1 : 1 ≤ ρ := (int_dominant_eigenvalue_ge_one B_int hdom_int).1
    by_cases hρ1 : ρ = 1
    · -- Edge case `ρ = 1`: strong shift equivalence to the `1 × 1` primitive matrix `(1)`.
      subst hρ1
      have hsse_int : StrongShiftEquivalent B_int (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
        int_rho_eq_one_strongShiftEquivalent_one B_int hdom_int
      have hB_back : B_int.map subringBotEquivInt.symm.toRingHom = B := by
        funext i j; exact subringBotEquivInt.symm_apply_apply (B i j)
      have hsse_bot : StrongShiftEquivalent (1 : Matrix (Fin 1) (Fin 1) (⊥ : Subring ℝ)) B := by
        have h1 := hsse_int.map subringBotEquivInt.symm.toRingHom
        rw [hB_back] at h1
        have h1_one : (1 : Matrix (Fin 1) (Fin 1) ℤ).map subringBotEquivInt.symm.toRingHom =
            (1 : Matrix (Fin 1) (Fin 1) (⊥ : Subring ℝ)) := by
          funext i j; fin_cases i; fin_cases j; simp
        rw [h1_one] at h1
        exact h1.symm
      have hprim1 : IsPrimitive (1 : Matrix (Fin 1) (Fin 1) (⊥ : Subring ℝ)) := by
        refine ⟨Nat.one_pos, fun i j => ?_, 1, le_rfl, fun i j => ?_⟩
        · fin_cases i; fin_cases j; simp
        · fin_cases i; fin_cases j; simp
      exact ⟨1, 1, hprim1, hsse_bot, hsse_bot.toShiftEquivalent⟩
    · -- Main integral case `1 < ρ`: choose `max (sqrt ρ⁻¹) (σ / ρ) < β < 1`.
      have hρ_gt1 : 1 < ρ := lt_of_le_of_ne hρ_ge1 (Ne.symm hρ1)
      have hinv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
      have hsqrt_lt1 : Real.sqrt ρ⁻¹ < 1 := by
        rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hinv_lt1
      have hσρ_lt1 : σ / ρ < 1 := (div_lt_one hρ_pos).mpr hσ_lt_ρ
      let β : ℝ := (max (Real.sqrt ρ⁻¹) (σ / ρ) + 1) / 2
      have hβ_lt1 : β < 1 := by dsimp [β]; linarith [max_lt hsqrt_lt1 hσρ_lt1]
      have hβ_sqrt : Real.sqrt ρ⁻¹ < β := by
        dsimp [β]; linarith [le_max_left (Real.sqrt ρ⁻¹) (σ / ρ), max_lt hsqrt_lt1 hσρ_lt1]
      have hβ_σρ : σ / ρ < β := by
        dsimp [β]; linarith [le_max_right (Real.sqrt ρ⁻¹) (σ / ρ), max_lt hsqrt_lt1 hσρ_lt1]
      have hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β := fun μ hμ hne =>
        lt_of_le_of_lt (div_le_div_of_nonneg_right (hsub μ hμ hne) (le_of_lt hρ_pos)) hβ_σρ
      rcases proposition_2_1_scalar_renewal_int B hdom hρ_gt1 (htr_int rfl) hβ_lt1 hβ_sqrt hβ_gt 1 with ⟨rd⟩
      have hβ_pos : 0 < β := lt_of_le_of_lt (Real.sqrt_nonneg _) hβ_sqrt
      have hδσ : rd.δ * σ < 1 := by
        have h1 : rd.δ * σ ≤ (1 / (ρ * β)) * σ := by
          by_cases hσ_eq : σ = 0
          · rw [hσ_eq, mul_zero, mul_zero]
          · exact le_of_lt (mul_lt_mul_of_pos_right rd.hδ_hi (lt_of_le_of_ne hσ0 (Ne.symm hσ_eq)))
        have h2 : (1 / (ρ * β)) * σ < 1 := by
          rw [one_div_mul_eq_div, div_lt_one (mul_pos hρ_pos hβ_pos)]
          exact (div_lt_iff₀ hρ_pos).mp hβ_σρ |>.trans_eq (mul_comm β ρ)
        exact lt_of_le_of_lt h1 h2
      have hδ_lt1 : (⊥ : Subring ℝ) = ⊥ → rd.δ < 1 := by
        intro _
        have hinv_lt_sqrt : ρ⁻¹ < Real.sqrt ρ⁻¹ := by
          have hsq_pos : 0 < Real.sqrt ρ⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hρ_pos)
          calc ρ⁻¹ = Real.sqrt ρ⁻¹ * Real.sqrt ρ⁻¹ := (Real.mul_self_sqrt (inv_nonneg.mpr (le_of_lt hρ_pos))).symm
            _ < Real.sqrt ρ⁻¹ * 1 := mul_lt_mul_of_pos_left hsqrt_lt1 hsq_pos
            _ = Real.sqrt ρ⁻¹ := mul_one _
        have h1_lt : 1 < ρ * β := by
          calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ (ne_of_gt hρ_pos)).symm
            _ < ρ * β := mul_lt_mul_of_pos_left (lt_trans hinv_lt_sqrt hβ_sqrt) hρ_pos
        exact lt_trans rd.hδ_hi (by rw [one_div]; exact inv_lt_one_of_one_lt₀ h1_lt)
      rcases lemma_4_1_graph_mixing hl B hσ0 hdom hsub rd hδσ hδ_lt1 with ⟨gm⟩
      rcases lemma_5_1_graph_assembly hl B hdom rd gm with ⟨ga⟩
      have hprim := isPrimitive_stageExpandGraph le_rfl ga
      have hsse := stageExpandGraph_strongShiftEquivalent ga
      exact ⟨expandOrder (stageDelayGraph ga), expandMat (stageDelayGraph ga),
        hprim, hsse, hsse.toShiftEquivalent⟩
  · -- Dense case `Dense (S : Set ℝ)`: choose `max (1 / 2) (σ / ρ) < β < 1`.
    have hσρ_lt1 : σ / ρ < 1 := (div_lt_one hρ_pos).mpr hσ_lt_ρ
    let β : ℝ := (max (1 / 2 : ℝ) (σ / ρ) + 1) / 2
    have hβ_lt1 : β < 1 := by dsimp [β]; linarith [max_lt (by norm_num : (1 / 2 : ℝ) < 1) hσρ_lt1]
    have hβ_pos : 0 < β := by dsimp [β]; linarith [le_max_left (1 / 2 : ℝ) (σ / ρ)]
    have hβ_σρ : σ / ρ < β := by
      dsimp [β]; linarith [le_max_right (1 / 2 : ℝ) (σ / ρ), max_lt (by norm_num : (1 / 2 : ℝ) < 1) hσρ_lt1]
    have hβ_gt : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ / ρ < β := fun μ hμ hne =>
      lt_of_le_of_lt (div_le_div_of_nonneg_right (hsub μ hμ hne) (le_of_lt hρ_pos)) hβ_σρ
    rcases proposition_2_1_scalar_renewal_dense hdense B hdom (htr_dense hdense) hβ_pos hβ_lt1 hβ_gt 1 with ⟨rd⟩
    have hδσ : rd.δ * σ < 1 := by
      have h1 : rd.δ * σ ≤ (1 / (ρ * β)) * σ := by
        by_cases hσ_eq : σ = 0
        · rw [hσ_eq, mul_zero, mul_zero]
        · exact le_of_lt (mul_lt_mul_of_pos_right rd.hδ_hi (lt_of_le_of_ne hσ0 (Ne.symm hσ_eq)))
      have h2 : (1 / (ρ * β)) * σ < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (mul_pos hρ_pos hβ_pos)]
        exact (div_lt_iff₀ hρ_pos).mp hβ_σρ |>.trans_eq (mul_comm β ρ)
      exact lt_of_le_of_lt h1 h2
    have hδ_int : S = ⊥ → rd.δ < 1 := fun h => by
      exfalso
      subst h
      have hnd : ¬ Dense ((⊥ : Subring ℝ) : Set ℝ) := by
        intro hd
        rcases hd.exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := (1 : ℝ))) ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ with ⟨x, hxS, hxI⟩
        rcases (Subring.mem_bot.mp hxS) with ⟨k, rfl⟩
        have h1 : (0 : ℝ) < (k : ℝ) := hxI.1
        have h2 : (k : ℝ) < 1 := hxI.2
        have hk0 : (0 : ℤ) < k := by exact_mod_cast h1
        have hk1 : k < 1 := by exact_mod_cast h2
        omega
      exact hnd hdense
    rcases lemma_4_1_graph_mixing hl B hσ0 hdom hsub rd hδσ hδ_int with ⟨gm⟩
    rcases lemma_5_1_graph_assembly hl B hdom rd gm with ⟨ga⟩
    have hprim := isPrimitive_stageExpandGraph le_rfl ga
    have hsse := stageExpandGraph_strongShiftEquivalent ga
    exact ⟨expandOrder (stageDelayGraph ga), expandMat (stageDelayGraph ga),
      hprim, hsse, hsse.toShiftEquivalent⟩

/-- Integer specialization of Theorem 1.1 stated directly over `ℤ`. -/
theorem theorem_1_1_integer_gsc {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt B ρ)
    (htr : IntegerTraceCondition B) :
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ),
      IsPrimitiveInt A ∧ StrongShiftEquivalent A B ∧ ShiftEquivalent A B := by
  let B_bot : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ) := B.map subringBotEquivInt.symm.toRingHom
  have hmap_C : toComplexMatrix B_bot = intToComplexMatrix B := by
    funext i j
    simp [toComplexMatrix, intToComplexMatrix, B_bot, subringBotEquivInt]
  have hdom_bot : HasDominantSimplePositiveEigenvalue B_bot ρ := by
    dsimp [HasDominantSimplePositiveEigenvalue, HasDominantSimplePositiveEigenvalueInt] at hdom ⊢
    rw [hmap_C]; exact hdom
  have htr_bot : SubringIntegerTraceCondition B_bot := by
    intro n hn
    have h1 := htr n hn
    have hcast : (0 : ℝ) ≤ ((∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow B e : ℤ) : ℝ) := by
      exact_mod_cast h1
    have htr_eq : ∀ e : ℕ, ((tracePow B_bot e : (⊥ : Subring ℝ)) : ℝ) = ((tracePow B e : ℤ) : ℝ) := by
      intro e
      have hpow : B_bot ^ e = (B ^ e).map subringBotEquivInt.symm.toRingHom := by
        change (subringBotEquivInt.symm.toRingHom.mapMatrix B) ^ e = subringBotEquivInt.symm.toRingHom.mapMatrix (B ^ e)
        rw [map_pow]
      dsimp [tracePow]
      rw [hpow, Matrix.trace, Matrix.trace]
      simp [subringBotEquivInt]
    simp_rw [htr_eq]
    simpa [Int.cast_sum, Int.cast_mul] using hcast
  have hnot_dense : Dense ((⊥ : Subring ℝ) : Set ℝ) → DenseTraceCondition B_bot := fun hd => by
    exfalso
    rcases hd.exists_mem_open (isOpen_Ioo (a := (0 : ℝ)) (b := (1 : ℝ))) ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ with ⟨x, hxS, hxI⟩
    rcases (Subring.mem_bot.mp hxS) with ⟨k, rfl⟩
    have h1 : (0 : ℝ) < (k : ℝ) := hxI.1
    have h2 : (k : ℝ) < 1 := hxI.2
    have hk0 : (0 : ℤ) < k := by exact_mod_cast h1
    have hk1 : k < 1 := by exact_mod_cast h2
    omega
  rcases theorem_1_1_generalized_spectral_conjecture B_bot hdom_bot hnot_dense (fun _ => htr_bot) with
    ⟨N, A_bot, hprim, hsse, _⟩
  let A : Matrix (Fin N) (Fin N) ℤ := A_bot.map subringBotEquivInt.toRingHom
  have hB_back : B_bot.map subringBotEquivInt.toRingHom = B := by
    funext i j; simp [B_bot]
  have hsse_int : StrongShiftEquivalent A B := by
    have h1 := hsse.map subringBotEquivInt.toRingHom
    rwa [hB_back] at h1
  have hcoe_eq : ∀ x : (⊥ : Subring ℝ), ((subringBotEquivInt x : ℤ) : ℝ) = (x : ℝ) := by
    intro x
    have := congrArg (fun y : (⊥ : Subring ℝ) => (y : ℝ)) (subringBotEquivInt.symm_apply_apply x)
    simpa [subringBotEquivInt] using this
  have hprim_int : IsPrimitiveInt A := by
    rcases hprim with ⟨hN, hnn, m, hm, hpos⟩
    refine ⟨hN, fun i j => ?_, m, hm, fun i j => ?_⟩
    · have := hnn i j
      rw [← hcoe_eq (A_bot i j)] at this
      exact_mod_cast this
    · have hpow : A ^ m = (A_bot ^ m).map subringBotEquivInt.toRingHom := by
        change (subringBotEquivInt.toRingHom.mapMatrix A_bot) ^ m =
          subringBotEquivInt.toRingHom.mapMatrix (A_bot ^ m)
        rw [map_pow]
      rw [hpow, Matrix.map_apply]
      have := hpos i j
      rw [← hcoe_eq ((A_bot ^ m) i j)] at this
      exact_mod_cast this
  exact ⟨N, A, hprim_int, hsse_int, hsse_int.toShiftEquivalent⟩

end GeneralizedSpectralConjecture
