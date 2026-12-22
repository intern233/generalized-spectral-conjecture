import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.WeightedSeries
import GeneralizedSpectralConjecture.StrongShiftEquiv
import GeneralizedSpectralConjecture.HolomorphicRing
import GeneralizedSpectralConjecture.GraphAssembly
import GeneralizedSpectralConjecture.MainTheorem
import GeneralizedSpectralConjecture.Necessity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Direct Realization and Explicit Size Bound for 2×2 Integral Matrices (§7)

This module formalizes Section 7 of the manuscript:
* **Proposition 7.1 (`proposition_7_1_quadratic_direct`)**: Every `2 × 2` integral matrix `A`
  with an irrational simple positive eigenvalue `ρ` strictly dominating its other eigenvalue
  is strongly shift equivalent (and hence shift equivalent) over `ℤ` to a primitive integral matrix.
* **Proposition 7.2 (`proposition_7_2_quadratic_size_bound`)**: With `a = tr A` and `b = |det A|`,
  if `det A > 0` there is a primitive realization of order `2`; if `det A < 0` there is a
  primitive realization of order at most `9 L + 27`, where
  `L = 4 + ⌈(1 + √b / a) log(2^18 b^12)⌉`.

The proof follows `quadratic.tex` and `quadratic_bound.tex` faithfully:
1. Unimodular lattice-basis bracketing (`exists_unimodular_bracketing`) of the irrational Perron
   eigenline puts `A` into a `GL_2(ℤ)`-conjugate `B` with strictly positive off-diagonal entries;
   if `det A > 0` or both diagonal entries are nonnegative, `B` is already primitive of order 2,
   and otherwise `B = [[a + e, m], [n, -e]]` with `a, e, m, n ≥ 1`.
2. Explicit 7-factor Taylor truncation `P_L` over `ℤ[X]` with quantitative `weightedNorm δ`
   telescoping bound `‖P_L - diag(p, 1)‖_δ ≤ 3^7 b^7 κ^L`.
3. Exact 3-vertex delay graph `W` with shared destination-suffix expansion `expandMat W` of
   order `≤ 9 L + 25 ≤ 9 L + 27`, proved primitive via `isPrimitive_expandMat` and strongly shift
   equivalent to `B` via `expandMat_elemPoly_equiv`, `elem_elim_pivot_step`, and
   `strongShiftEquivalent_of_elemPolyEquiv`.
-/

open scoped Matrix Polynomial BigOperators
open Filter Topology

namespace GeneralizedSpectralConjecture

/-! ### Part 1: Integer Destination-Suffix Expansion Primitivity Wrapper -/

/-- Integer specialization of `isPrimitive_expandMat`: for a polynomial delay graph `W ∈ M_M(ℤ[X])`
with nonnegative coefficients, zero constant terms, every vertex having an incoming edge, strongly
connected support, and closed self-loops of two consecutive positive lengths `d` and `d + 1`
(`1 ≤ d`) at some vertex `v₀`, `expandMat W` is primitive over `ℤ`. -/
theorem isPrimitiveInt_expandMat {M : ℕ} (hM : 0 < M)
    {W : Matrix (Fin M) (Fin M) ℤ[X]}
    (hnn : ∀ u v n, 0 ≤ (W u v).coeff n)
    (h0 : ∀ u v, (W u v).eval 0 = 0)
    (hin : ∀ u : Fin M, ∃ v, W v u ≠ 0)
    (hreach : ∀ u v : Fin M, ∃ path : List (Fin M),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ k : ℕ, (hk : k + 1 < path.length) →
        W (path[k]'(by omega)) (path[k + 1]'hk) ≠ 0)
    (v₀ : Fin M) {d : ℕ} (hd : 1 ≤ d) (hc1 : 0 < (W v₀ v₀).coeff d) (hc2 : 0 < (W v₀ v₀).coeff (d + 1)) :
    IsPrimitiveInt (expandMat W) := by
  let e : ℤ ≃+* (⊥ : Subring ℝ) := subringBotEquivInt.symm
  let ePoly : ℤ[X] →+* ((⊥ : Subring ℝ))[X] := Polynomial.mapRingHom e.toRingHom
  let W_bot : Matrix (Fin M) (Fin M) ((⊥ : Subring ℝ))[X] := W.map ePoly
  have hcoe_e : ∀ z : ℤ, ((e z : (⊥ : Subring ℝ)) : ℝ) = (z : ℝ) := fun z => by
    simp [e, subringBotEquivInt]
  have hdeg_eq : ∀ u v : Fin M, (W_bot u v).natDegree = (W u v).natDegree := fun u v =>
    Polynomial.natDegree_map_eq_of_injective e.injective (W u v)
  have hinDeg_eq : ∀ u : Fin M, inDeg W_bot u = inDeg W u := fun u => by
    dsimp [inDeg]; congr 1; funext x; exact hdeg_eq x u
  have hW_ne : ∀ u v : Fin M, W_bot u v ≠ 0 ↔ W u v ≠ 0 := fun u v => by
    constructor
    · intro h h0'; apply h; change ePoly (W u v) = 0; rw [h0', map_zero]
    · intro h h0'; apply h
      have h1 : (W u v).map e.toRingHom = 0 := h0'
      exact (Polynomial.map_eq_zero_iff e.injective).mp h1
  have hprim_bot : IsPrimitive (expandMat W_bot) := by
    refine isPrimitive_expandMat hM (fun u v n => ?_) (fun u v => ?_) (fun u => ?_) (fun u v => ?_) (u₀ := v₀) (d := d) hd ?_ ?_
    · dsimp [W_bot, ePoly]; rw [Polynomial.coeff_map]
      change (0 : ℝ) ≤ ((e ((W u v).coeff n) : (⊥ : Subring ℝ)) : ℝ)
      rw [hcoe_e]; exact_mod_cast hnn u v n
    · dsimp [W_bot, ePoly]; rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
        Polynomial.coeff_zero_eq_eval_zero, h0 u v, map_zero]
    · rcases hin u with ⟨v, hv⟩; exact ⟨v, (hW_ne v u).mpr hv⟩
    · rcases hreach u v with ⟨path, h1, h2, h3⟩
      exact ⟨path, h1, h2, fun k hk => (hW_ne _ _).mpr (h3 k hk)⟩
    · dsimp [W_bot, ePoly]; rw [Polynomial.coeff_map]
      change (0 : ℝ) < ((e ((W v₀ v₀).coeff d) : (⊥ : Subring ℝ)) : ℝ)
      rw [hcoe_e]; exact_mod_cast hc1
    · dsimp [W_bot, ePoly]; rw [Polynomial.coeff_map]
      change (0 : ℝ) < ((e ((W v₀ v₀).coeff (d + 1)) : (⊥ : Subring ℝ)) : ℝ)
      rw [hcoe_e]; exact_mod_cast hc2
  -- Transfer primitivity from `expandMat W_bot` to `expandMat W` via the exact vertex bijection!
  let ev : ExpandVert W ≃ ExpandVert W_bot :=
    Equiv.sigmaCongrRight fun u => finCongr (hinDeg_eq u).symm
  have hord : expandOrder W = expandOrder W_bot := Fintype.card_congr ev
  let σ : Fin (expandOrder W) ≃ Fin (expandOrder W_bot) :=
    (expandEquiv W).symm.trans (ev.trans (expandEquiv W_bot))
  have hmap_sig : ∀ x y : ExpandVert W,
      e (expandMatSigma W x y) = expandMatSigma W_bot (ev x) (ev y) := by
    intro ⟨u, s⟩ ⟨v, t⟩
    change e (if s.val = 0 then (W u v).coeff (t.val + 1)
        else if u = v ∧ t.val + 1 = s.val then 1 else 0) =
      if s.val = 0 then (W_bot u v).coeff (t.val + 1)
      else if u = v ∧ t.val + 1 = s.val then 1 else 0
    by_cases hs : s.val = 0
    · rw [if_pos hs, if_pos hs]
      change e ((W u v).coeff (t.val + 1)) = (ePoly (W u v)).coeff (t.val + 1)
      dsimp [ePoly]; rw [Polynomial.coeff_map]; rfl
    · rw [if_neg hs, if_neg hs]
      split_ifs
      · exact map_one e
      · exact map_zero e
  have hA_eq : ∀ i j : Fin (expandOrder W),
      e (expandMat W i j) = expandMat W_bot (σ i) (σ j) := by
    intro i j
    simp only [expandMat, Matrix.reindex_apply, Matrix.submatrix_apply, σ, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact hmap_sig _ _
  have hpow_eq : ∀ k : ℕ, ∀ i j : Fin (expandOrder W),
      e ((expandMat W ^ k) i j) = (expandMat W_bot ^ k) (σ i) (σ j) := by
    intro k
    induction k with
    | zero =>
      intro i j; simp only [pow_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [map_one]
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun r _ => by rw [map_mul, ih i r, hA_eq r j]
  rcases hprim_bot with ⟨hN_pos, hnn_bot, m, hm, hpos_bot⟩
  refine ⟨by omega, fun i j => ?_, m, hm, fun i j => ?_⟩
  · have h1 := hnn_bot (σ i) (σ j)
    rw [← hA_eq i j, hcoe_e] at h1
    exact_mod_cast h1
  · have h1 := hpos_bot (σ i) (σ j)
    rw [← hpow_eq m i j, hcoe_e] at h1
    exact_mod_cast h1

/-! ### Part 2: Unimodular Lattice-Basis Bracketing of an Irrational Ray -/

/-- **Unimodular mediant bracketing of an irrational real number**:
For any irrational `θ ∈ ℝ` and `ε > 0`, there exist integers `p₁, q₁, p₂, q₂` with `q₁ ≥ 1, q₂ ≥ 1`,
`p₂ q₁ - p₁ q₂ = 1`, `p₁ / q₁ < θ < p₂ / q₂`, and `p₂ / q₂ - p₁ / q₁ < ε`. -/
lemma exists_unimodular_bracketing {θ : ℝ} (hirr : Irrational θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₁ q₁ p₂ q₂ : ℤ,
      1 ≤ q₁ ∧ 1 ≤ q₂ ∧ p₂ * q₁ - p₁ * q₂ = 1 ∧
      (p₁ : ℝ) / (q₁ : ℝ) < θ ∧ θ < (p₂ : ℝ) / (q₂ : ℝ) ∧
      (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) < ε := by
  -- Helper: given a valid bracket `(p₁, q₁, p₂, q₂)`, we can strictly increase `q₁` while keeping `q₂` fixed.
  have hstep_left : ∀ p₁ q₁ p₂ q₂ : ℤ,
      1 ≤ q₁ → 1 ≤ q₂ → p₂ * q₁ - p₁ * q₂ = 1 →
      (p₁ : ℝ) / (q₁ : ℝ) < θ → θ < (p₂ : ℝ) / (q₂ : ℝ) →
      ∃ p₁' q₁' p₂' q₂' : ℤ,
        q₁ + 1 ≤ q₁' ∧ q₂ ≤ q₂' ∧ p₂' * q₁' - p₁' * q₂' = 1 ∧
        (p₁' : ℝ) / (q₁' : ℝ) < θ ∧ θ < (p₂' : ℝ) / (q₂' : ℝ) := by
    intro p₁ q₁ p₂ q₂ hq1 hq2 hdet hlt1 hlt2
    have hq1R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁)
    have hq2R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂)
    have hgap1 : 0 < θ * (q₁ : ℝ) - (p₁ : ℝ) := by
      have := (div_lt_iff₀ hq1R).mp hlt1; linarith
    have hgap2 : 0 < (p₂ : ℝ) - θ * (q₂ : ℝ) := by
      have := (lt_div_iff₀ hq2R).mp hlt2; linarith
    -- For `k : ℕ`, let `P(k) : Prop := (k * p₁ + p₂ : ℝ) < θ * (k * q₁ + q₂ : ℝ)`.
    -- `P(0)` is false, and `P(k)` holds for `k > (p₂ - θ q₂) / (θ q₁ - p₁)`.
    have hex : ∃ k : ℕ, ((k : ℤ) * p₁ + p₂ : ℝ) < θ * ((k : ℤ) * q₁ + q₂ : ℝ) := by
      rcases exists_nat_gt (((p₂ : ℝ) - θ * (q₂ : ℝ)) / (θ * (q₁ : ℝ) - (p₁ : ℝ))) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : (p₂ : ℝ) - θ * (q₂ : ℝ) < (k : ℝ) * (θ * (q₁ : ℝ) - (p₁ : ℝ)) :=
        (div_lt_iff₀ hgap1).mp hk
      push_cast; linarith
    classical
    let k := Nat.find hex
    have hk_spec : ((k : ℤ) * p₁ + p₂ : ℝ) < θ * ((k : ℤ) * q₁ + q₂ : ℝ) := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec; simp at hk_spec; linarith
    have hk_prev : ¬ (((k - 1 : ℕ) : ℤ) * p₁ + p₂ : ℝ) < θ * (((k - 1 : ℕ) : ℤ) * q₁ + q₂ : ℝ) :=
      Nat.find_min hex (by omega)
    let p₁' : ℤ := (k : ℤ) * p₁ + p₂
    let q₁' : ℤ := (k : ℤ) * q₁ + q₂
    let p₂' : ℤ := ((k - 1 : ℕ) : ℤ) * p₁ + p₂
    let q₂' : ℤ := ((k - 1 : ℕ) : ℤ) * q₁ + q₂
    have hq1'_ge : q₁ + 1 ≤ q₁' := by dsimp [q₁']; nlinarith
    have hq2'_ge : q₂ ≤ q₂' := by dsimp [q₂']; nlinarith
    have hq1'R : (0 : ℝ) < (q₁' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁')
    have hq2'R : (0 : ℝ) < (q₂' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂')
    have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hdet' : p₂' * q₁' - p₁' * q₂' = 1 := by
      dsimp [p₁', q₁', p₂', q₂']; rw [hk_cast]; linear_combination hdet
    have hlt1' : (p₁' : ℝ) / (q₁' : ℝ) < θ := by
      rw [div_lt_iff₀ hq1'R]; dsimp [p₁', q₁']; push_cast; push_cast at hk_spec; linarith
    have hlt2' : θ < (p₂' : ℝ) / (q₂' : ℝ) := by
      rw [lt_div_iff₀ hq2'R]
      have hle : θ * (q₂' : ℝ) ≤ (p₂' : ℝ) := by
        dsimp [p₂', q₂']; push_cast; push_cast at hk_prev; linarith
      refine lt_of_le_of_ne hle fun heq => ?_
      have hrat : θ = ((p₂' : ℚ) / (q₂' : ℚ) : ℚ) := by
        push_cast; rw [eq_div_iff (ne_of_gt hq2'R)]; exact heq
      exact hirr ⟨(p₂' : ℚ) / (q₂' : ℚ), hrat.symm⟩
    exact ⟨p₁', q₁', p₂', q₂', hq1'_ge, hq2'_ge, hdet', hlt1', hlt2'⟩
  -- Symmetrically, we can strictly increase `q₂` while keeping `q₁` nondecreasing!
  have hstep_right : ∀ p₁ q₁ p₂ q₂ : ℤ,
      1 ≤ q₁ → 1 ≤ q₂ → p₂ * q₁ - p₁ * q₂ = 1 →
      (p₁ : ℝ) / (q₁ : ℝ) < θ → θ < (p₂ : ℝ) / (q₂ : ℝ) →
      ∃ p₁' q₁' p₂' q₂' : ℤ,
        q₁ ≤ q₁' ∧ q₂ + 1 ≤ q₂' ∧ p₂' * q₁' - p₁' * q₂' = 1 ∧
        (p₁' : ℝ) / (q₁' : ℝ) < θ ∧ θ < (p₂' : ℝ) / (q₂' : ℝ) := by
    intro p₁ q₁ p₂ q₂ hq1 hq2 hdet hlt1 hlt2
    have hq1R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁)
    have hq2R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂)
    have hgap1 : 0 < θ * (q₁ : ℝ) - (p₁ : ℝ) := by
      have := (div_lt_iff₀ hq1R).mp hlt1; linarith
    have hgap2 : 0 < (p₂ : ℝ) - θ * (q₂ : ℝ) := by
      have := (lt_div_iff₀ hq2R).mp hlt2; linarith
    have hex : ∃ k : ℕ, θ * ((k : ℤ) * q₂ + q₁ : ℝ) < ((k : ℤ) * p₂ + p₁ : ℝ) := by
      rcases exists_nat_gt ((θ * (q₁ : ℝ) - (p₁ : ℝ)) / ((p₂ : ℝ) - θ * (q₂ : ℝ))) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : θ * (q₁ : ℝ) - (p₁ : ℝ) < (k : ℝ) * ((p₂ : ℝ) - θ * (q₂ : ℝ)) :=
        (div_lt_iff₀ hgap2).mp hk
      push_cast; linarith
    classical
    let k := Nat.find hex
    have hk_spec : θ * ((k : ℤ) * q₂ + q₁ : ℝ) < ((k : ℤ) * p₂ + p₁ : ℝ) := Nat.find_spec hex
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_spec; simp at hk_spec; linarith
    have hk_prev : ¬ θ * (((k - 1 : ℕ) : ℤ) * q₂ + q₁ : ℝ) < (((k - 1 : ℕ) : ℤ) * p₂ + p₁ : ℝ) :=
      Nat.find_min hex (by omega)
    let p₁' : ℤ := ((k - 1 : ℕ) : ℤ) * p₂ + p₁
    let q₁' : ℤ := ((k - 1 : ℕ) : ℤ) * q₂ + q₁
    let p₂' : ℤ := (k : ℤ) * p₂ + p₁
    let q₂' : ℤ := (k : ℤ) * q₂ + q₁
    have hq1'_ge : q₁ ≤ q₁' := by dsimp [q₁']; nlinarith
    have hq2'_ge : q₂ + 1 ≤ q₂' := by dsimp [q₂']; nlinarith
    have hq1'R : (0 : ℝ) < (q₁' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁')
    have hq2'R : (0 : ℝ) < (q₂' : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂')
    have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hdet' : p₂' * q₁' - p₁' * q₂' = 1 := by
      dsimp [p₁', q₁', p₂', q₂']; rw [hk_cast]; linear_combination hdet
    have hlt2' : θ < (p₂' : ℝ) / (q₂' : ℝ) := by
      rw [lt_div_iff₀ hq2'R]; dsimp [p₂', q₂']; push_cast; push_cast at hk_spec; linarith
    have hlt1' : (p₁' : ℝ) / (q₁' : ℝ) < θ := by
      rw [div_lt_iff₀ hq1'R]
      have hle : (p₁' : ℝ) ≤ θ * (q₁' : ℝ) := by
        dsimp [p₁', q₁']; push_cast; push_cast at hk_prev; linarith
      refine lt_of_le_of_ne hle fun heq => ?_
      have hrat : θ = ((p₁' : ℚ) / (q₁' : ℚ) : ℚ) := by
        push_cast; rw [eq_div_iff (ne_of_gt hq1'R)]; exact heq.symm
      exact hirr ⟨(p₁' : ℚ) / (q₁' : ℚ), hrat.symm⟩
    exact ⟨p₁', q₁', p₂', q₂', hq1'_ge, hq2'_ge, hdet', hlt1', hlt2'⟩
  -- Inductively obtain `q₁ ≥ M` and `q₂ ≥ M` for any `M : ℕ`.
  have hbig : ∀ M : ℕ, ∃ p₁ q₁ p₂ q₂ : ℤ,
      (M : ℤ) + 1 ≤ q₁ ∧ (M : ℤ) + 1 ≤ q₂ ∧ p₂ * q₁ - p₁ * q₂ = 1 ∧
      (p₁ : ℝ) / (q₁ : ℝ) < θ ∧ θ < (p₂ : ℝ) / (q₂ : ℝ) := by
    intro M
    induction M with
    | zero =>
      let n : ℤ := ⌊θ⌋
      refine ⟨n, 1, n + 1, 1, by omega, by omega, by ring, ?_, ?_⟩
      · simp only [Int.cast_one, div_one]
        refine lt_of_le_of_ne (Int.floor_le θ) fun heq => hirr ⟨n, by simpa using heq⟩
      · simp only [Int.cast_one, div_one, Int.cast_add, Int.cast_one]
        exact Int.lt_floor_add_one θ
    | succ M ih =>
      rcases ih with ⟨p₁, q₁, p₂, q₂, hq1, hq2, hdet, hlt1, hlt2⟩
      rcases hstep_left p₁ q₁ p₂ q₂ (by omega) (by omega) hdet hlt1 hlt2 with
        ⟨p₁', q₁', p₂', q₂', hq1', hq2', hdet', hlt1', hlt2'⟩
      rcases hstep_right p₁' q₁' p₂' q₂' (by omega) (by omega) hdet' hlt1' hlt2' with
        ⟨p₁'', q₁'', p₂'', q₂'', hq1'', hq2'', hdet'', hlt1'', hlt2''⟩
      exact ⟨p₁'', q₁'', p₂'', q₂'', by omega, by omega, hdet'', hlt1'', hlt2''⟩
  rcases exists_nat_gt ε⁻¹ with ⟨M, hM⟩
  rcases hbig M with ⟨p₁, q₁, p₂, q₂, hq1, hq2, hdet, hlt1, hlt2⟩
  refine ⟨p₁, q₁, p₂, q₂, by omega, by omega, hdet, hlt1, hlt2, ?_⟩
  have hq1R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁)
  have hq2R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂)
  have hdiff : (p₂ : ℝ) / (q₂ : ℝ) - (p₁ : ℝ) / (q₁ : ℝ) = 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    field_simp [ne_of_gt hq1R, ne_of_gt hq2R]
    have hdetR : (p₂ : ℝ) * (q₁ : ℝ) - (p₁ : ℝ) * (q₂ : ℝ) = 1 := by exact_mod_cast hdet
    linarith
  rw [hdiff, one_div]
  have hMlt : ε⁻¹ < (q₁ : ℝ) * (q₂ : ℝ) := by
    have h1 : (M : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast hq1
    have h2 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ q₂)
    nlinarith
  exact (inv_lt_comm₀ hε (mul_pos hq1R hq2R)).mp hMlt

set_option maxHeartbeats 800000 in
/-- **Basis reduction for irrational `2 × 2` integral matrices**:
Every `A ∈ M_2(ℤ)` with a simple positive irrational dominant eigenvalue `ρ` is `GL_2(ℤ)`-conjugate
(hence strongly shift equivalent over `ℤ`) to an integral matrix `B` with `tr B = tr A > 0`,
`det B = det A`, and EITHER `IsPrimitiveInt B` (which always holds when `det A > 0`), OR
`det A < 0` and `B = !![a + e, m; n, -e]` with `a = tr A ≥ 1`, `e, m, n ≥ 1`. -/
lemma quadratic_basis_reduction (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt A ρ) (hirr : Irrational ρ) :
    let a : ℤ := A.trace
    1 ≤ a ∧
    ((0 < A.det → ∃ B : Matrix (Fin 2) (Fin 2) ℤ, IsPrimitiveInt B ∧ StrongShiftEquivalent B A) ∧
     ∃ B : Matrix (Fin 2) (Fin 2) ℤ,
       StrongShiftEquivalent B A ∧ B.trace = A.trace ∧ B.det = A.det ∧
       (IsPrimitiveInt B ∨
         (A.det < 0 ∧ ∃ e m n : ℤ, 1 ≤ e ∧ 1 ≤ m ∧ 1 ≤ n ∧
           B = !![a + e, m; n, -e]))) := by
  have hρ_pos : 0 < ρ := hdom.1
  -- Extract the two real eigenvalues `ρ` and `λ = a - ρ` of `A` from `charpoly A`!
  let a : ℤ := A.trace
  let c : ℤ := A.det
  have hchar_A : (intToComplexMatrix A).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a : ℂ) * Polynomial.X + Polynomial.C (c : ℂ) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [a, c, Matrix.trace, Matrix.diag, Matrix.det_fin_two, intToComplexMatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.sub_apply, Matrix.scalar_apply, ↓reduceIte, Fin.zero_ne_one, h10,
      Int.coe_castRingHom, Int.cast_add, Int.cast_sub, Int.cast_mul, map_add, map_sub, map_mul]
    ring
  have hρ_root : Polynomial.IsRoot (intToComplexMatrix A).charpoly (ρ : ℂ) :=
    (Polynomial.mem_roots (intToComplexMatrix A).charpoly_monic.ne_zero).mp
      (Multiset.count_pos.mp (by rw [hdom.2.1]; exact Nat.one_pos))
  have hquad : ρ ^ 2 - (a : ℝ) * ρ + (c : ℝ) = 0 := by
    rw [Polynomial.IsRoot.def, hchar_A] at hρ_root
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hρ_root
    exact Complex.ofReal_injective (by push_cast; exact hρ_root)
  let lam : ℝ := (a : ℝ) - ρ
  have hρ_add_lam : ρ + lam = (a : ℝ) := by dsimp [lam]; ring
  have hρ_mul_lam : ρ * lam = (c : ℝ) := by dsimp [lam]; linarith
  have hchar_fac : (intToComplexMatrix A).charpoly =
      (Polynomial.X - Polynomial.C (ρ : ℂ)) * (Polynomial.X - Polynomial.C (lam : ℂ)) := by
    rw [hchar_A]
    have h1 : (a : ℂ) = (ρ : ℂ) + (lam : ℂ) := by exact_mod_cast hρ_add_lam.symm
    have h2 : (c : ℂ) = (ρ : ℂ) * (lam : ℂ) := by exact_mod_cast hρ_mul_lam.symm
    rw [h1, h2, map_add, map_mul]; ring
  have hlam_mem : (lam : ℂ) ∈ (intToComplexMatrix A).charpoly.roots := by
    rw [hchar_fac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp
  have hlam_ne : (lam : ℂ) ≠ (ρ : ℂ) := by
    intro heq
    have hlr : lam = ρ := Complex.ofReal_injective heq
    have hrat : ρ = ((a : ℚ) / 2 : ℚ) := by push_cast; linarith
    exact hirr ⟨(a : ℚ) / 2, hrat.symm⟩
  have hlam_abs_lt : |lam| < ρ := by
    have h := hdom.2.2 (lam : ℂ) hlam_mem hlam_ne
    simpa [Complex.norm_real] using h
  have hρ_sub_lam_pos : 0 < ρ - lam := by linarith [neg_abs_le lam, le_abs_self lam]
  have ha_pos_R : (0 : ℝ) < (a : ℝ) := by
    have := neg_abs_le lam; linarith
  have ha_ge1 : 1 ≤ a := by
    have : (0 : ℤ) < a := by exact_mod_cast ha_pos_R
    omega
  -- Off-diagonal entries `A 0 1` and `A 1 0` are nonzero (otherwise eigenvalues are integers, contradicting `hirr`)!
  have hA01_ne : A 0 1 ≠ 0 := by
    intro h0
    have hdet_eq : c = A 0 0 * A 1 1 := by
      simp [c, Matrix.det_fin_two, h0]
    have htr_eq : a = A 0 0 + A 1 1 := by
      dsimp [a]; rw [Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
    have hfac : (ρ - (A 0 0 : ℝ)) * (ρ - (A 1 1 : ℝ)) = 0 := by
      have haR : (a : ℝ) = (A 0 0 : ℝ) + (A 1 1 : ℝ) := by exact_mod_cast htr_eq
      have hcR : (c : ℝ) = (A 0 0 : ℝ) * (A 1 1 : ℝ) := by exact_mod_cast hdet_eq
      nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hirr ⟨A 0 0, by push_cast; linarith⟩
    · exact hirr ⟨A 1 1, by push_cast; linarith⟩
  -- Right eigenvector `v = (1, θ)` with `θ = (ρ - A 0 0) / A 0 1` irrational,
  -- and left eigenvector `φ = (1, ψ)` with `ψ = (ρ - A 0 0) / A 1 0` (wait: check `A 1 0 ≠ 0` too)!
  have hA10_ne : A 1 0 ≠ 0 := by
    intro h0
    have hdet_eq : c = A 0 0 * A 1 1 := by
      simp [c, Matrix.det_fin_two, h0]
    have htr_eq : a = A 0 0 + A 1 1 := by
      dsimp [a]; rw [Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
    have hfac : (ρ - (A 0 0 : ℝ)) * (ρ - (A 1 1 : ℝ)) = 0 := by
      have haR : (a : ℝ) = (A 0 0 : ℝ) + (A 1 1 : ℝ) := by exact_mod_cast htr_eq
      have hcR : (c : ℝ) = (A 0 0 : ℝ) * (A 1 1 : ℝ) := by exact_mod_cast hdet_eq
      nlinarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hirr ⟨A 0 0, by push_cast; linarith⟩
    · exact hirr ⟨A 1 1, by push_cast; linarith⟩
  have hA01_R : (A 0 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA01_ne
  have hA10_R : (A 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA10_ne
  let θ : ℝ := (ρ - (A 0 0 : ℝ)) / (A 0 1 : ℝ)
  let ψ : ℝ := (ρ - (A 0 0 : ℝ)) / (A 1 0 : ℝ)
  have hθ_irr : Irrational θ := by
    rintro ⟨q, hq⟩
    have hρ_rat : ρ = ((A 0 0 : ℚ) + q * (A 0 1 : ℚ) : ℚ) := by
      push_cast
      have h1 : (q : ℝ) * (A 0 1 : ℝ) = ρ - (A 0 0 : ℝ) := by
        rw [hq]; exact div_mul_cancel₀ _ hA01_R
      linarith
    exact hirr ⟨(A 0 0 : ℚ) + q * (A 0 1 : ℚ), hρ_rat.symm⟩
  -- Verify `A_R * (1, θ) = ρ (1, θ)`, `A_Rᵀ * (1, ψ) = ρ (1, ψ)`, and `1 + ψ θ > 0`!
  have hdet_A : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) = (c : ℝ) := by
    have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = c := (Matrix.det_fin_two A).symm
    exact_mod_cast this
  have htr_A : (A 0 0 : ℝ) + (A 1 1 : ℝ) = (a : ℝ) := by
    have : A 0 0 + A 1 1 = a := by dsimp [a]; rw [Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
    exact_mod_cast this
  have hA_eig_v : (A 0 0 : ℝ) + (A 0 1 : ℝ) * θ = ρ ∧ (A 1 0 : ℝ) + (A 1 1 : ℝ) * θ = ρ * θ := by
    constructor
    · dsimp [θ]; field_simp [hA01_R]; ring
    · dsimp [θ]; field_simp [hA01_R]; nlinarith [hquad, hdet_A, htr_A]
  have hA_eig_phi : (A 0 0 : ℝ) + (A 1 0 : ℝ) * ψ = ρ ∧ (A 0 1 : ℝ) + (A 1 1 : ℝ) * ψ = ρ * ψ := by
    constructor
    · dsimp [ψ]; field_simp [hA10_R]; ring
    · dsimp [ψ]; field_simp [hA10_R]; nlinarith [hquad, hdet_A, htr_A]
  have hdot_ne : 1 + ψ * θ ≠ 0 := by
    intro h0
    have hprod_eq : (A 0 1 : ℝ) * (A 1 0 : ℝ) * (1 + ψ * θ) =
        (A 0 1 : ℝ) * (A 1 0 : ℝ) + (ρ - (A 0 0 : ℝ)) ^ 2 := by
      dsimp [θ, ψ]; field_simp [hA01_R, hA10_R]
    have hfactor_A : (ρ - (A 0 0 : ℝ)) * (ρ - (A 1 1 : ℝ)) = (A 0 1 : ℝ) * (A 1 0 : ℝ) := by
      nlinarith [hquad, hdet_A, htr_A]
    have h1 : (A 0 1 : ℝ) * (A 1 0 : ℝ) + (ρ - (A 0 0 : ℝ)) ^ 2 = 0 := by
      rw [← hprod_eq, h0, mul_zero]
    have h2 : (ρ - (A 0 0 : ℝ)) * (ρ - lam) = 0 := by nlinarith [hfactor_A, htr_A, hρ_add_lam]
    rcases mul_eq_zero.mp h2 with h3 | h4
    · exact hirr ⟨A 0 0, by push_cast; linarith⟩
    · linarith
  let sgn : ℝ := if 0 < 1 + ψ * θ then 1 else -1
  let D₀ : ℝ := sgn * (1 + ψ * θ)
  have hD₀_pos : 0 < D₀ := by
    dsimp [D₀, sgn]
    split_ifs with h
    · linarith
    · have : 1 + ψ * θ < 0 := lt_of_le_of_ne (not_lt.mp h) hdot_ne
      linarith
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let ε : ℝ := D₀ / (|ψ| + 1)
  have hε_pos : 0 < ε := div_pos hD₀_pos (by positivity)
  rcases exists_unimodular_bracketing hθ_irr hε_pos with
    ⟨p₁, q₁, p₂, q₂, hq1, hq2, hdetU, hlt1, hlt2, hgap⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![q₁, q₂; p₁, p₂]
  let U_inv : Matrix (Fin 2) (Fin 2) ℤ := !![p₂, -q₂; -p₁, q₁]
  have hUU : U * U_inv = 1 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hdetU]
  have hU_invU : U_inv * U = 1 := by
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hdetU]
  let uU : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨U, U_inv, hUU, hU_invU⟩
  obtain ⟨B₀, hB₀_def⟩ : ∃ X : Matrix (Fin 2) (Fin 2) ℤ, X = U_inv * A * U := ⟨_, rfl⟩
  have hSSE₀ : StrongShiftEquivalent B₀ A := by
    rw [hB₀_def]
    have h := StrongShiftEquivalent.of_conj A uU⁻¹
    exact h.symm
  have htr₀ : B₀.trace = A.trace := by
    rw [hB₀_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hdet₀ : B₀.det = A.det := by
    rw [hB₀_def, Matrix.det_mul, Matrix.det_mul, mul_comm (U_inv.det), mul_assoc, ← Matrix.det_mul, hU_invU,
      Matrix.det_one, mul_one]
  -- Spectral coordinates `(α₁, α₂)` and `(β₁, β₂)` in the `U`-basis!
  have hq1R : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₁)
  have hq2R : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q₂)
  let α₁ : ℝ := (p₂ : ℝ) - (q₂ : ℝ) * θ
  let α₂ : ℝ := (q₁ : ℝ) * θ - (p₁ : ℝ)
  let β₁ : ℝ := sgn * ((q₁ : ℝ) + (p₁ : ℝ) * ψ)
  let β₂ : ℝ := sgn * ((q₂ : ℝ) + (p₂ : ℝ) * ψ)
  have hα₁_pos : 0 < α₁ := by
    dsimp [α₁]; have := (lt_div_iff₀ hq2R).mp hlt2; linarith
  have hα₂_pos : 0 < α₂ := by
    dsimp [α₂]; have := (div_lt_iff₀ hq1R).mp hlt1; linarith
  have hεψ : ε * |ψ| < D₀ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < |ψ| + 1)]
    have hadd : D₀ * (|ψ| + 1) = D₀ * |ψ| + D₀ := by ring
    linarith [hD₀_pos]
  have hβ₁_pos : 0 < β₁ := by
    have hdiff : θ - (p₁ : ℝ) / (q₁ : ℝ) < ε := by linarith
    have hdiff_nn : 0 ≤ θ - (p₁ : ℝ) / (q₁ : ℝ) := by linarith
    have hbound : |sgn * ((θ - (p₁ : ℝ) / (q₁ : ℝ)) * ψ)| ≤ ε * |ψ| := by
      rw [abs_mul, hsgn_abs, one_mul, abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (le_of_lt hdiff) (abs_nonneg ψ)
    have h1 : 0 < sgn * (1 + ((p₁ : ℝ) / (q₁ : ℝ)) * ψ) := by
      have hid : sgn * (1 + ((p₁ : ℝ) / (q₁ : ℝ)) * ψ) = D₀ - sgn * ((θ - (p₁ : ℝ) / (q₁ : ℝ)) * ψ) := by
        dsimp [D₀]; ring
      rw [hid]; linarith [le_abs_self (sgn * ((θ - (p₁ : ℝ) / (q₁ : ℝ)) * ψ))]
    have hmul : β₁ = (q₁ : ℝ) * (sgn * (1 + ((p₁ : ℝ) / (q₁ : ℝ)) * ψ)) := by
      dsimp [β₁]; field_simp [ne_of_gt hq1R]
    rw [hmul]; exact mul_pos hq1R h1
  have hβ₂_pos : 0 < β₂ := by
    have hdiff : (p₂ : ℝ) / (q₂ : ℝ) - θ < ε := by linarith
    have hdiff_nn : 0 ≤ (p₂ : ℝ) / (q₂ : ℝ) - θ := by linarith
    have hbound : |sgn * (((p₂ : ℝ) / (q₂ : ℝ) - θ) * ψ)| ≤ ε * |ψ| := by
      rw [abs_mul, hsgn_abs, one_mul, abs_mul, abs_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_right (le_of_lt hdiff) (abs_nonneg ψ)
    have h1 : 0 < sgn * (1 + ((p₂ : ℝ) / (q₂ : ℝ)) * ψ) := by
      have hid : sgn * (1 + ((p₂ : ℝ) / (q₂ : ℝ)) * ψ) = D₀ + sgn * (((p₂ : ℝ) / (q₂ : ℝ) - θ) * ψ) := by
        dsimp [D₀]; ring
      rw [hid]; linarith [neg_abs_le (sgn * (((p₂ : ℝ) / (q₂ : ℝ) - θ) * ψ))]
    have hmul : β₂ = (q₂ : ℝ) * (sgn * (1 + ((p₂ : ℝ) / (q₂ : ℝ)) * ψ)) := by
      dsimp [β₂]; field_simp [ne_of_gt hq2R]
    rw [hmul]; exact mul_pos hq2R h1
  have hdetUR : (p₂ : ℝ) * (q₁ : ℝ) - (p₁ : ℝ) * (q₂ : ℝ) = 1 := by exact_mod_cast hdetU
  have hβα_eq : β₁ * α₁ + β₂ * α₂ = D₀ := by
    dsimp [β₁, β₂, α₁, α₂, D₀]
    linear_combination sgn * (1 + ψ * θ) * hdetUR
  -- Verify `B₀ *ᵥ α = ρ • α` and `B₀ᵀ *ᵥ β = ρ • β` in `ℝ`!
  have hB₀_real : ∀ i j : Fin 2, (B₀ i j : ℝ) = ((U_inv.map (Int.castRingHom ℝ)) *
      (A.map (Int.castRingHom ℝ)) * (U.map (Int.castRingHom ℝ))) i j := fun i j => by
    rw [hB₀_def]
    change ((Int.castRingHom ℝ).mapMatrix (U_inv * A * U)) i j = _
    rw [map_mul, map_mul]; rfl
  have hB₀_eigR : (B₀ 0 0 : ℝ) * α₁ + (B₀ 0 1 : ℝ) * α₂ = ρ * α₁ ∧
      (B₀ 1 0 : ℝ) * α₁ + (B₀ 1 1 : ℝ) * α₂ = ρ * α₂ := by
    have hvec : (B₀.map (Int.castRingHom ℝ)) *ᵥ ![α₁, α₂] = ρ • ![α₁, α₂] := by
      have hB_eq : B₀.map (Int.castRingHom ℝ) =
          U_inv.map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) := by
        funext i j; exact hB₀_real i j
      have hUα : U.map (Int.castRingHom ℝ) *ᵥ ![α₁, α₂] = ![1, θ] := by
        funext i; fin_cases i <;>
          simp [U, α₁, α₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          first | linear_combination hdetUR | linear_combination θ * hdetUR
      have hAv : A.map (Int.castRingHom ℝ) *ᵥ ![1, θ] = ρ • ![1, θ] := by
        funext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_eig_v.1, hA_eig_v.2]
      have hUinv : U_inv.map (Int.castRingHom ℝ) *ᵥ ![1, θ] = ![α₁, α₂] := by
        funext i; fin_cases i <;>
          simp [U_inv, α₁, α₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      rw [hB_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hUα, hAv, Matrix.mulVec_smul, hUinv]
    constructor
    · have := congrFun hvec 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun hvec 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hB₀_eigL : (B₀ 0 0 : ℝ) * β₁ + (B₀ 1 0 : ℝ) * β₂ = ρ * β₁ ∧
      (B₀ 0 1 : ℝ) * β₁ + (B₀ 1 1 : ℝ) * β₂ = ρ * β₂ := by
    have hvec : (B₀.map (Int.castRingHom ℝ))ᵀ *ᵥ ![β₁, β₂] = ρ • ![β₁, β₂] := by
      have hB_eq : (B₀.map (Int.castRingHom ℝ))ᵀ =
          (U.map (Int.castRingHom ℝ))ᵀ * (A.map (Int.castRingHom ℝ))ᵀ * (U_inv.map (Int.castRingHom ℝ))ᵀ := by
        have h1 : B₀.map (Int.castRingHom ℝ) =
            U_inv.map (Int.castRingHom ℝ) * A.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) := by
          funext i j; exact hB₀_real i j
        rw [h1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      have hUinvβ : (U_inv.map (Int.castRingHom ℝ))ᵀ *ᵥ ![β₁, β₂] = sgn • ![1, ψ] := by
        funext i; fin_cases i <;>
          simp [U_inv, β₁, β₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          first | linear_combination sgn * hdetUR | linear_combination sgn * ψ * hdetUR
      have hAφ : (A.map (Int.castRingHom ℝ))ᵀ *ᵥ ![1, ψ] = ρ • ![1, ψ] := by
        funext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA_eig_phi.1, hA_eig_phi.2]
      have hUφ : (U.map (Int.castRingHom ℝ))ᵀ *ᵥ ![1, ψ] = sgn • ![β₁, β₂] := by
        have hsgn2 : sgn * sgn = 1 := by
          dsimp [sgn]; split_ifs <;> norm_num
        funext i; fin_cases i <;>
          simp [U, β₁, β₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          first | linear_combination -((q₁ : ℝ) + (p₁ : ℝ) * ψ) * hsgn2 |
                  linear_combination -((q₂ : ℝ) + (p₂ : ℝ) * ψ) * hsgn2
      have hsgn2 : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [hB_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hUinvβ, Matrix.mulVec_smul, hAφ, Matrix.mulVec_smul, Matrix.mulVec_smul, hUφ,
        smul_smul, smul_smul, show sgn * ρ * sgn = ρ by linear_combination ρ * hsgn2]
    constructor
    · have := congrFun hvec 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun hvec 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hB₀_trR : (B₀ 0 0 : ℝ) + (B₀ 1 1 : ℝ) = ρ + lam := by
    have h1 : B₀ 0 0 + B₀ 1 1 = a := by
      dsimp [a]; rw [← htr₀, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
    have h2 : (B₀ 0 0 : ℝ) + (B₀ 1 1 : ℝ) = (a : ℝ) := by exact_mod_cast h1
    linarith [hρ_add_lam]
  -- Exact spectral projection formulas for ALL 4 entries of `B₀`!
  have hB01_eq : (B₀ 0 1 : ℝ) * D₀ = (ρ - lam) * α₁ * β₂ := by
    linear_combination (B₀ 0 1 : ℝ) * hβα_eq.symm + β₂ * hB₀_eigR.1 + α₁ * hB₀_eigL.2 - α₁ * β₂ * hB₀_trR
  have hB10_eq : (B₀ 1 0 : ℝ) * D₀ = (ρ - lam) * α₂ * β₁ := by
    linear_combination (B₀ 1 0 : ℝ) * hβα_eq.symm + β₁ * hB₀_eigR.2 + α₂ * hB₀_eigL.1 - α₂ * β₁ * hB₀_trR
  have hB00_eq : (B₀ 0 0 : ℝ) * D₀ = lam * D₀ + (ρ - lam) * α₁ * β₁ := by
    have h1 : α₁ * ((B₀ 0 0 : ℝ) * D₀ - (lam * D₀ + (ρ - lam) * α₁ * β₁)) = 0 := by
      linear_combination D₀ * hB₀_eigR.1 - α₂ * hB01_eq - (ρ - lam) * α₁ * hβα_eq
    have h2 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hα₁_pos)
    linarith
  have hB11_eq : (B₀ 1 1 : ℝ) * D₀ = lam * D₀ + (ρ - lam) * α₂ * β₂ := by
    linear_combination D₀ * hB₀_trR - hB00_eq - (ρ - lam) * hβα_eq
  have hB01_pos : 1 ≤ B₀ 0 1 := by
    have hpos : (0 : ℝ) < (B₀ 0 1 : ℝ) :=
      pos_of_mul_pos_left (by rw [hB01_eq]; exact mul_pos (mul_pos hρ_sub_lam_pos hα₁_pos) hβ₂_pos) (le_of_lt hD₀_pos)
    have : (0 : ℤ) < B₀ 0 1 := by exact_mod_cast hpos
    omega
  have hB10_pos : 1 ≤ B₀ 1 0 := by
    have hpos : (0 : ℝ) < (B₀ 1 0 : ℝ) :=
      pos_of_mul_pos_left (by rw [hB10_eq]; exact mul_pos (mul_pos hρ_sub_lam_pos hα₂_pos) hβ₁_pos) (le_of_lt hD₀_pos)
    have : (0 : ℤ) < B₀ 1 0 := by exact_mod_cast hpos
    omega
  -- Helper: any `2 × 2` integer matrix with off-diagonal `≥ 1`, diagonal `≥ 0`, and trace `≥ 1` is primitive!
  have hprim_of_nonneg : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      0 ≤ M 0 0 → 0 ≤ M 1 1 → 1 ≤ M 0 1 → 1 ≤ M 1 0 → 1 ≤ M 0 0 + M 1 1 → IsPrimitiveInt M := by
    intro M h00 h11 h01 h10 htrM
    refine ⟨by omega, fun i j => by fin_cases i <;> fin_cases j <;> simp <;> omega, 2, by omega, fun i j => ?_⟩
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith
  refine ⟨ha_ge1, ?_, ?_⟩
  · -- Positive determinant case: `lam > 0` ⇒ `B₀` is strictly positive (primitive of order 2)!
    intro hdet_pos
    have hlam_pos : 0 < lam := by
      have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hdet_pos
      nlinarith [hρ_mul_lam, hρ_pos]
    have h00_nn : 0 ≤ B₀ 0 0 := by
      have hpos : (0 : ℝ) < (B₀ 0 0 : ℝ) := pos_of_mul_pos_left
        (by rw [hB00_eq]; exact add_pos (mul_pos hlam_pos hD₀_pos) (mul_pos (mul_pos hρ_sub_lam_pos hα₁_pos) hβ₁_pos))
        (le_of_lt hD₀_pos)
      have : (0 : ℤ) < B₀ 0 0 := by exact_mod_cast hpos
      omega
    have h11_nn : 0 ≤ B₀ 1 1 := by
      have hpos : (0 : ℝ) < (B₀ 1 1 : ℝ) := pos_of_mul_pos_left
        (by rw [hB11_eq]; exact add_pos (mul_pos hlam_pos hD₀_pos) (mul_pos (mul_pos hρ_sub_lam_pos hα₂_pos) hβ₂_pos))
        (le_of_lt hD₀_pos)
      have : (0 : ℤ) < B₀ 1 1 := by exact_mod_cast hpos
      omega
    have htrB₀ : 1 ≤ B₀ 0 0 + B₀ 1 1 := by
      have : B₀ 0 0 + B₀ 1 1 = a := by dsimp [a]; rw [← htr₀, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
      omega
    exact ⟨B₀, hprim_of_nonneg B₀ h00_nn h11_nn hB01_pos hB10_pos htrB₀, hSSE₀⟩
  · -- General case: either `B₀` is already primitive of order 2, or swap to `!![a + e, m; n, -e]`!
    have htrB₀_eq : B₀ 0 0 + B₀ 1 1 = a := by
      dsimp [a]; rw [← htr₀, Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_two]
    by_cases hnn_diag : 0 ≤ B₀ 0 0 ∧ 0 ≤ B₀ 1 1
    · exact ⟨B₀, hSSE₀, htr₀, hdet₀, Or.inl (hprim_of_nonneg B₀ hnn_diag.1 hnn_diag.2 hB01_pos hB10_pos (by omega))⟩
    · have hneg_case : B₀ 1 1 < 0 ∨ B₀ 0 0 < 0 := by omega
      rcases hneg_case with h11_neg | h00_neg
      · have hdet_neg : A.det < 0 := by
          rw [← hdet₀, Matrix.det_fin_two]; nlinarith
        refine ⟨B₀, hSSE₀, htr₀, hdet₀, Or.inr ⟨hdet_neg, -B₀ 1 1, B₀ 0 1, B₀ 1 0, by omega, hB01_pos, hB10_pos, ?_⟩⟩
        funext i j; fin_cases i <;> fin_cases j <;> (simp; try omega)
      · -- Conjugate `B₀` by the swap matrix `S = !![0, 1; 1, 0]`!
        let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
        have hSS : S * S = 1 := by
          funext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
        let uS : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨S, S, hSS, hSS⟩
        let B₁ : Matrix (Fin 2) (Fin 2) ℤ := S * B₀ * S
        have hSSE₁ : StrongShiftEquivalent B₁ A :=
          (StrongShiftEquivalent.of_conj B₀ uS).symm.trans hSSE₀
        have htr₁ : B₁.trace = A.trace := by
          dsimp [B₁]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul, htr₀]
        have hdet₁ : B₁.det = A.det := by
          calc B₁.det = S.det * B₀.det * S.det := by dsimp [B₁]; rw [Matrix.det_mul, Matrix.det_mul]
            _ = B₀.det * (S * S).det := by rw [Matrix.det_mul]; ring
            _ = A.det := by rw [hSS, Matrix.det_one, mul_one, hdet₀]
        have hdet_neg : A.det < 0 := by
          rw [← hdet₀, Matrix.det_fin_two]; nlinarith
        refine ⟨B₁, hSSE₁, htr₁, hdet₁, Or.inr ⟨hdet_neg, -B₀ 0 0, B₀ 1 0, B₀ 0 1, by omega, hB10_pos, hB01_pos, ?_⟩⟩
        dsimp [a] at htrB₀_eq
        funext i j; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, B₁, S, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero]; try omega)

/-! ### Part 3: Quantitative 7-Factor Truncation and `≤ 9 L + 27` Realization -/

section QuadraticBound

private lemma coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n

private lemma poly_coeff_mul_range {R : Type*} [Semiring R] (n : ℕ) (f g : R[X]) :
    (f * g).coeff n = ∑ k ∈ Finset.range (n + 1), f.coeff k * g.coeff (n - k) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => f.coeff a * g.coeff b) n

private lemma coeff_polyInvOne_linear (e : ℤ) (j : ℕ) :
    (polyInvOne ((1 : ℤ[X]) + Polynomial.C e * Polynomial.X)).coeff j = (-e) ^ j := by
  have hev : ((1 : ℤ[X]) + Polynomial.C e * Polynomial.X).eval 0 = 1 := by simp
  have hmul := poly_mul_polyInvOne hev
  induction j with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    rw [coeff_mul_range] at h0
    simpa [Polynomial.coeff_one, Polynomial.coeff_X] using h0
  | succ j ih =>
    have hs := congrArg (PowerSeries.coeff (j + 1)) hmul
    rw [coeff_mul_range] at hs
    rw [Finset.sum_range_succ'] at hs
    rw [Finset.sum_range_succ'] at hs
    have hrest : ∑ k ∈ Finset.range j,
        PowerSeries.coeff (k + 1 + 1) ((1 + Polynomial.C e * Polynomial.X : ℤ[X]) : PowerSeries ℤ) *
          PowerSeries.coeff (j + 1 - (k + 1 + 1)) (polyInvOne (1 + Polynomial.C e * Polynomial.X)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hc : PowerSeries.coeff (k + 2) ((1 + Polynomial.C e * Polynomial.X : ℤ[X]) : PowerSeries ℤ) = 0 := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
        simp
      rw [hc, zero_mul]
    rw [hrest, zero_add] at hs
    have hc0 : PowerSeries.coeff 0 ((1 + Polynomial.C e * Polynomial.X : ℤ[X]) : PowerSeries ℤ) = 1 := by
      rw [Polynomial.coeff_coe]; simp
    have hc1 : PowerSeries.coeff 1 ((1 + Polynomial.C e * Polynomial.X : ℤ[X]) : PowerSeries ℤ) = e := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]; simp
    have h1 : PowerSeries.coeff (j + 1) (1 : PowerSeries ℤ) = 0 := by simp
    simp only [Nat.zero_add] at hs
    rw [hc0, hc1, h1, one_mul, Nat.sub_zero, Nat.add_sub_cancel, ih] at hs
    rw [pow_succ']
    linarith

/-- Explicit degree-`M` truncation of `(1 + e X)⁻¹` over `ℤ[X]`: `∑_{j=0}^M (-e)^j X^j`. -/
private noncomputable def linTrunc (e : ℤ) (M : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (M + 1), Polynomial.C ((-e) ^ j) * Polynomial.X ^ j

private lemma coeff_linTrunc (e : ℤ) (M j : ℕ) :
    (linTrunc e M).coeff j = if j ≤ M then (-e) ^ j else 0 := by
  dsimp [linTrunc]
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j ≤ M
  · rw [if_pos hj, Finset.sum_eq_single j]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
    · intro k _ hkj; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hkj.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < M + 1 := Finset.mem_range.mp hk
    have hne : k ≠ j := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]

private lemma natDegree_linTrunc_le (e : ℤ) (M : ℕ) : (linTrunc e M).natDegree ≤ M := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_linTrunc, if_neg (by omega)]

/-- Recurrence and exact closed form for `g_j = [X^j] (1 - a X - (b - 1) X^2)⁻¹`. -/
private lemma quad_den_inv_recurrence {a b : ℤ} (ha : 1 ≤ a) (hb : 3 ≤ b) :
    let D : ℤ[X] := 1 - Polynomial.C a * Polynomial.X - Polynomial.C (b - 1) * Polynomial.X ^ 2
    let μ : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1))) / 2
    let s : ℝ := μ - (a : ℝ)
    let g : ℕ → ℤ := fun j => (polyInvOne D).coeff j
    (g 0 = 1) ∧ (g 1 = a) ∧ (∀ j, g (j + 2) = a * g (j + 1) + (b - 1) * g j) ∧
    (∀ j, 0 ≤ g j) ∧
    (∀ j, (g j : ℝ) = (μ ^ (j + 1) - (-s) ^ (j + 1)) / (μ + s)) ∧
    (∀ j, (g j : ℝ) ≤ μ ^ j) ∧
    (∀ j, μ ^ j / (2 * μ) ≤ (g j : ℝ)) := by
  intro D μ s g
  have hD0 : D.eval 0 = 1 := by simp [D]
  have hmul := poly_mul_polyInvOne hD0
  have hD_coeff : ∀ k : ℕ, (D : PowerSeries ℤ).coeff k =
      if k = 0 then 1 else if k = 1 then -a else if k = 2 then -(b - 1) else 0 := by
    intro k; rw [Polynomial.coeff_coe]
    dsimp [D]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases k with _ | _ | _ | k <;> simp
  have hg0 : g 0 = 1 := by
    have h0 := congrArg (PowerSeries.coeff 0) hmul
    rw [coeff_mul_range] at h0
    simpa [g, hD_coeff] using h0
  have hg1 : g 1 = a := by
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    rw [coeff_mul_range] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hD_coeff, PowerSeries.coeff_one] at h1
    dsimp [g] at hg0 ⊢; simp [hg0] at h1; linarith
  have hg_rec : ∀ j, g (j + 2) = a * g (j + 1) + (b - 1) * g j := by
    intro j
    have hs := congrArg (PowerSeries.coeff (j + 2)) hmul
    rw [coeff_mul_range] at hs
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ'] at hs
    have hrest : ∑ k ∈ Finset.range j,
        (D : PowerSeries ℤ).coeff (k + 1 + 1 + 1) * (polyInvOne D).coeff (j + 2 - (k + 1 + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => by rw [hD_coeff]; simp
    rw [hrest, zero_add] at hs
    have h1 : PowerSeries.coeff (j + 2) (1 : PowerSeries ℤ) = 0 := by simp
    rw [hD_coeff 0, hD_coeff 1, hD_coeff 2, h1] at hs
    simp only [↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      Nat.sub_zero, one_mul] at hs
    have hsub1 : j + 2 - 1 = j + 1 := by omega
    have hsub2 : j + 2 - 2 = j := by omega
    rw [hsub1, hsub2] at hs
    dsimp [g]; linarith
  have hg_nn : ∀ j, 0 ≤ g j := by
    intro j
    have hpair : ∀ k, 0 ≤ g k ∧ 0 ≤ g (k + 1) := by
      intro k; induction k with
      | zero => rw [hg0, hg1]; omega
      | succ k ih => exact ⟨ih.2, by rw [hg_rec k]; nlinarith⟩
    exact (hpair j).1
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdisc_pos : 0 < (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) := by nlinarith
  have hsq : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ^ 2 = (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  have hμ_quad : μ ^ 2 = (a : ℝ) * μ + ((b : ℝ) - 1) := by
    dsimp [μ]; nlinarith [hsq]
  have hs_quad : (-s) ^ 2 = (a : ℝ) * (-s) + ((b : ℝ) - 1) := by
    dsimp [s]; nlinarith [hμ_quad]
  have hsqrt_gt : (a : ℝ) < Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  have hμ_gt_a : (a : ℝ) < μ := by dsimp [μ]; linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_lt_μ : s < μ := by dsimp [s]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hμs_pos : 0 < μ + s := by linarith
  have hg_closed : ∀ j, (g j : ℝ) = (μ ^ (j + 1) - (-s) ^ (j + 1)) / (μ + s) := by
    have hpair : ∀ k, (g k : ℝ) = (μ ^ (k + 1) - (-s) ^ (k + 1)) / (μ + s) ∧
        (g (k + 1) : ℝ) = (μ ^ (k + 2) - (-s) ^ (k + 2)) / (μ + s) := by
      intro k; induction k with
      | zero =>
        constructor
        · rw [hg0]; simp; field_simp [ne_of_gt hμs_pos]
        · rw [hg1]; field_simp [ne_of_gt hμs_pos]; dsimp [s]; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrecR : (g (k + 2) : ℝ) = (a : ℝ) * (g (k + 1) : ℝ) + ((b : ℝ) - 1) * (g k : ℝ) := by
          exact_mod_cast hg_rec k
        rw [hrecR, ih.1, ih.2]
        field_simp [ne_of_gt hμs_pos]
        have h1 : μ ^ (k + 3) = μ ^ 2 * μ ^ (k + 1) := by ring
        have h2 : (-s) ^ (k + 3) = (-s) ^ 2 * (-s) ^ (k + 1) := by ring
        rw [h1, h2, hμ_quad, hs_quad]
        have h3 : μ ^ (k + 2) = μ * μ ^ (k + 1) := by ring
        have h4 : (-s) ^ (k + 2) = (-s) * (-s) ^ (k + 1) := by ring
        rw [h3, h4]; ring
    exact fun j => (hpair j).1
  have hg_le : ∀ j, (g j : ℝ) ≤ μ ^ j := by
    have hpair : ∀ k, (g k : ℝ) ≤ μ ^ k ∧ (g (k + 1) : ℝ) ≤ μ ^ (k + 1) := by
      intro k; induction k with
      | zero =>
        rw [hg0, hg1]; simp; linarith
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have hrecR : (g (k + 2) : ℝ) = (a : ℝ) * (g (k + 1) : ℝ) + ((b : ℝ) - 1) * (g k : ℝ) := by
          exact_mod_cast hg_rec k
        rw [hrecR]
        calc (a : ℝ) * (g (k + 1) : ℝ) + ((b : ℝ) - 1) * (g k : ℝ)
            ≤ (a : ℝ) * μ ^ (k + 1) + ((b : ℝ) - 1) * μ ^ k := by nlinarith [ih.1, ih.2]
          _ = ((a : ℝ) * μ + ((b : ℝ) - 1)) * μ ^ k := by ring
          _ = μ ^ 2 * μ ^ k := by rw [← hμ_quad]
          _ = μ ^ (k + 2) := by ring
    exact fun j => (hpair j).1
  have hg_ge : ∀ j, μ ^ j / (2 * μ) ≤ (g j : ℝ) := by
    intro j
    rw [hg_closed j, div_le_div_iff₀ (by positivity) hμs_pos]
    have hpow_le : (-s) ^ (j + 1) ≤ s * μ ^ j := by
      calc (-s) ^ (j + 1) ≤ |(-s) ^ (j + 1)| := le_abs_self _
        _ = s ^ (j + 1) := by rw [abs_pow, abs_neg, abs_of_pos hs_pos]
        _ = s * s ^ j := by rw [pow_succ']
        _ ≤ s * μ ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hs_pos) (le_of_lt hs_lt_μ) j) (le_of_lt hs_pos)
    have hnum : μ ^ j ≤ μ ^ (j + 1) - (-s) ^ (j + 1) := by
      have h1 : μ ^ (j + 1) - s * μ ^ j = (a : ℝ) * μ ^ j := by dsimp [s]; rw [pow_succ']; ring
      have h2 : μ ^ j ≤ (a : ℝ) * μ ^ j := by nlinarith [pow_pos hμ_pos j]
      linarith
    have hden : μ + s ≤ 2 * μ := by linarith
    have hnum_nn : 0 ≤ μ ^ (j + 1) - (-s) ^ (j + 1) := by linarith [pow_pos hμ_pos j]
    nlinarith [pow_pos hμ_pos j]
  exact ⟨hg0, hg1, hg_rec, hg_nn, hg_closed, hg_le, hg_ge⟩

set_option maxHeartbeats 800000 in
/-- Helper 1 for Section 7: for any `L ≥ 4`, constructs the 7-factor elementary polynomial matrix
`P_L = L_elem * (I - X B) * R_elem`, bounding its degree by `3 L + 3`, its weighted `δ`-norm error
against `diag(p, 1)` by `3^7 b^7 κ^L`, and proving that its Taylor jet agrees with `diag(p, 1)`
through degree `L`. -/
private lemma quad_PL_approx {a e m n : ℤ}
    (ha : 1 ≤ a) (he : 1 ≤ e) (hm : 1 ≤ m) (hn : 1 ≤ n) (L : ℕ) (hL_ge4 : 4 ≤ L) :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![a + e, m; n, -e]
    let b : ℤ := e * (a + e) + m * n
    let p : ℤ[X] := 1 - Polynomial.C a * Polynomial.X - Polynomial.C b * Polynomial.X ^ 2
    let μ : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1))) / 2
    let δ : ℝ := μ⁻¹
    let κ : ℝ := (e : ℝ) / μ
    let i2r : ℤ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
    let H_mat : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := Matrix.diagonal ![i2r p, 1]
    ∃ (L_elem R_elem P_L : Matrix (Fin 2) (Fin 2) ℤ[X]),
      IsElemPoly L_elem ∧ IsElemPoly R_elem ∧
      P_L = L_elem * (1 - (Polynomial.X : ℤ[X]) • B.map Polynomial.C) * R_elem ∧
      (∀ i j, (P_L i j).natDegree ≤ 3 * L + 3) ∧
      (∀ i j, HasWeightedNorm δ ((P_L.map i2r - H_mat) i j)) ∧
      matWeightedNorm δ (P_L.map i2r - H_mat) ≤ 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L ∧
      (∀ i j k, k ≤ L → PowerSeries.coeff k ((P_L.map i2r - H_mat) i j) = 0) := by
  intro B b p μ δ κ i2r H_mat
  have hb_ge3 : 3 ≤ b := by dsimp [b]; nlinarith
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge3
  -- Parameter bounds for `μ`, `δ`, `κ`!
  let h : ℤ[X] := Polynomial.C a * Polynomial.X + Polynomial.C (b - 1) * Polynomial.X ^ 2
  let D : ℤ[X] := 1 - h
  have hD_eq : D = 1 - Polynomial.C a * Polynomial.X - Polynomial.C (b - 1) * Polynomial.X ^ 2 := by
    dsimp [D, h]; ring
  have hD_eval0 : D.eval 0 = 1 := by simp [D, h]
  have hdisc_pos : 0 < (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) := by nlinarith
  have hsq : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ^ 2 = (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  have hμ_quad : μ ^ 2 = (a : ℝ) * μ + ((b : ℝ) - 1) := by dsimp [μ]; nlinarith [hsq]
  have hμ_ge_ae : (a : ℝ) + (e : ℝ) ≤ μ := by
    have h1 : (e : ℝ) * ((a : ℝ) + (e : ℝ)) ≤ (b : ℝ) - 1 := by
      have : e * (a + e) ≤ b - 1 := by dsimp [b]; nlinarith
      exact_mod_cast this
    have h2 : ((a : ℝ) + 2 * (e : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) := by nlinarith
    have h3 : (a : ℝ) + 2 * (e : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) :=
      (Real.le_sqrt (by linarith) (le_of_lt hdisc_pos)).mpr h2
    dsimp [μ]; linarith
  have hμ_ge2 : (2 : ℝ) ≤ μ := by linarith
  have hμ_pos : 0 < μ := by linarith
  have hδ_pos : 0 < δ := inv_pos.mpr hμ_pos
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [inv_le_comm₀ hμ_pos (by norm_num)]; linarith
  have ha_le_b2 : a ≤ b - 2 := by dsimp [b]; nlinarith
  have he_le_b2 : e ≤ b - 2 := by dsimp [b]; nlinarith
  have hm_le_b2 : m ≤ b - 2 := by dsimp [b]; nlinarith
  have hn_le_b2 : n ≤ b - 2 := by dsimp [b]; nlinarith
  have hμ_le_b : μ ≤ (b : ℝ) := by
    have haR_le : (a : ℝ) ≤ (b : ℝ) - 2 := by exact_mod_cast ha_le_b2
    have h1 : (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) ≤ (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by nlinarith
    have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ≤ 2 * (b : ℝ) - (a : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩
    dsimp [μ]; linarith
  have hμ_le_a_sqrtb : μ ≤ (a : ℝ) + Real.sqrt (b : ℝ) := by
    have h1 : (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) ≤ ((a : ℝ) + 2 * Real.sqrt (b : ℝ)) ^ 2 := by
      have hsb : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (by linarith)
      have hsb_nn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ≤ (a : ℝ) + 2 * Real.sqrt (b : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    dsimp [μ]; linarith
  have hκ_pos : 0 < κ := div_pos (by linarith) hμ_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hμ_pos).mpr (by linarith)

  -- Construct the 7-factor truncated polynomial matrix `P_L = L_elem * (I - X B) * R_elem`!
  let u : ℤ[X] := 1 + Polynomial.C e * Polynomial.X
  let qL : ℤ[X] := linTrunc e L
  let qLm1 : ℤ[X] := linTrunc e (L - 1)
  let W_rot : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
  have hW_rot_inv : W_rot * (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * W_rot = 1 := by
    constructor <;> (funext i j; fin_cases i <;> fin_cases j <;> simp [W_rot, Matrix.mul_apply, Fin.sum_univ_two])
  let E1 : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 0 1 u
  let E2 : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 1 0 (-qL)
  let E3 : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 0 1 u
  let E4 : Matrix (Fin 2) (Fin 2) ℤ[X] := W_rot.map Polynomial.C
  let E5 : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 0 1 (Polynomial.C m * Polynomial.X * qLm1)
  let E6 : Matrix (Fin 2) (Fin 2) ℤ[X] := 1 - (Polynomial.X : ℤ[X]) • B.map Polynomial.C
  let E7 : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.transvection 1 0 (Polynomial.C n * Polynomial.X * qLm1)
  let L_elem : Matrix (Fin 2) (Fin 2) ℤ[X] := E1 * E2 * E3 * E4 * E5
  let R_elem : Matrix (Fin 2) (Fin 2) ℤ[X] := E7
  have hL_elem : IsElemPoly L_elem :=
    IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.mul
      (IsElemPoly.transv 0 1 (by decide) u)
      (IsElemPoly.transv 1 0 (by decide) (-qL)))
      (IsElemPoly.transv 0 1 (by decide) u))
      (IsElemPoly.const ⟨W_rot, !![0, 1; -1, 0], hW_rot_inv.1, hW_rot_inv.2⟩))
      (IsElemPoly.transv 0 1 (by decide) (Polynomial.C m * Polynomial.X * qLm1))
  have hR_elem : IsElemPoly R_elem := IsElemPoly.transv 1 0 (by decide) (Polynomial.C n * Polynomial.X * qLm1)
  obtain ⟨P_L, hPL_def⟩ : ∃ X : Matrix (Fin 2) (Fin 2) ℤ[X], X = L_elem * E6 * R_elem := ⟨_, rfl⟩
  -- Degree bound `deg (P_L i j) ≤ 3 * L + 3`!
  have hmat_deg_mul : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ[X]} {d₁ d₂ : ℕ},
      (∀ i j, (M₁ i j).natDegree ≤ d₁) → (∀ i j, (M₂ i j).natDegree ≤ d₂) →
      ∀ i j, ((M₁ * M₂) i j).natDegree ≤ d₁ + d₂ := by
    intro M₁ M₂ d₁ d₂ h1 h2 i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (h1 i 0) (h2 0 j)))
      (le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (h1 i 1) (h2 1 j))))
  have hdeg_u : u.natDegree ≤ 1 := by
    dsimp [u]; exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp)
      (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hdeg_qL : (-qL).natDegree ≤ L := by rw [Polynomial.natDegree_neg]; exact natDegree_linTrunc_le e L
  have hdeg_mq : (Polynomial.C m * Polynomial.X * qLm1).natDegree ≤ L := by
    calc (Polynomial.C m * Polynomial.X * qLm1).natDegree
        ≤ (Polynomial.C m * Polynomial.X).natDegree + qLm1.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (L - 1) := Nat.add_le_add (le_trans Polynomial.natDegree_mul_le (by simp)) (natDegree_linTrunc_le e (L - 1))
      _ = L := by omega
  have hdeg_nq : (Polynomial.C n * Polynomial.X * qLm1).natDegree ≤ L := by
    calc (Polynomial.C n * Polynomial.X * qLm1).natDegree
        ≤ (Polynomial.C n * Polynomial.X).natDegree + qLm1.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (L - 1) := Nat.add_le_add (le_trans Polynomial.natDegree_mul_le (by simp)) (natDegree_linTrunc_le e (L - 1))
      _ = L := by omega
  have hdeg_transv : ∀ (r c : Fin 2) (f : ℤ[X]) (d : ℕ), f.natDegree ≤ d →
      ∀ i j, (Matrix.transvection r c f i j).natDegree ≤ d := by
    intro r c f d hf i j
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by by_cases h : i = j <;> simp [h]) ?_)
    by_cases h : r = i ∧ c = j <;> simp [h, hf]
  have hdeg_E4 : ∀ i j, (E4 i j).natDegree ≤ 0 := fun i j => by
    simp only [E4, Matrix.map_apply, Polynomial.natDegree_C, le_refl]
  have hdeg_E6 : ∀ i j, (E6 i j).natDegree ≤ 1 := fun i j => by
    simp only [E6, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by by_cases h : i = j <;> simp [h])
      (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hdeg_PL : ∀ i j, (P_L i j).natDegree ≤ 3 * L + 3 := by
    rw [hPL_def]
    have h12 := hmat_deg_mul (hdeg_transv 0 1 u 1 hdeg_u) (hdeg_transv 1 0 (-qL) L hdeg_qL)
    have h13 := hmat_deg_mul h12 (hdeg_transv 0 1 u 1 hdeg_u)
    have h14 := hmat_deg_mul h13 hdeg_E4
    have h15 := hmat_deg_mul h14 (hdeg_transv 0 1 _ L hdeg_mq)
    have h16 := hmat_deg_mul h15 hdeg_E6
    have h17 := hmat_deg_mul h16 (hdeg_transv 1 0 _ L hdeg_nq)
    intro i j; exact le_trans (h17 i j) (by omega)
  -- Exact PowerSeries comparison `P_L - diag(p, 1)` over `ℝ` with weighted norm `≤ 3^7 b^7 κ^L` and zero jet `≤ L`!
  let psI2R : PowerSeries ℤ →+* PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ)
  have hi2r_eq : ∀ f : ℤ[X], i2r f = psI2R (f : PowerSeries ℤ) := fun f => by
    ext j; simp [i2r, psI2R, Polynomial.coeff_coe]
  have hi2r_coeff : ∀ (f : ℤ[X]) (j : ℕ), PowerSeries.coeff j (i2r f) = (f.coeff j : ℝ) := fun f j => by
    simp [i2r, Polynomial.coeff_coe]
  let u_invR : PowerSeries ℝ := psI2R (polyInvOne u)
  have hu_invR_coeff : ∀ j : ℕ, PowerSeries.coeff j u_invR = (-(e : ℝ)) ^ j := fun j => by
    change ((PowerSeries.coeff j (polyInvOne u) : ℤ) : ℝ) = _
    rw [coeff_polyInvOne_linear e j]; push_cast; rfl
  have hu_mul_inv : i2r u * u_invR = 1 := by
    rw [hi2r_eq, ← map_mul, poly_mul_polyInvOne (by simp [u]), map_one]
  -- Exact factors in `M_2(PowerSeries ℝ)`!
  let F1 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E1.map i2r
  let F2 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := Matrix.transvection 1 0 (-u_invR)
  let F2' : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E2.map i2r
  let F3 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E3.map i2r
  let F4 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E4.map i2r
  let F5 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) :=
    Matrix.transvection 0 1 (PowerSeries.C (m : ℝ) * PowerSeries.X * u_invR)
  let F5' : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E5.map i2r
  let F6 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E6.map i2r
  let F7 : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) :=
    Matrix.transvection 1 0 (PowerSeries.C (n : ℝ) * PowerSeries.X * u_invR)
  let F7' : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := E7.map i2r
  have hF_exact : F1 * F2 * F3 * F4 * F5 * F6 * F7 = H_mat := by
    have hX_map : i2r Polynomial.X = PowerSeries.X := by
      ext k; rw [hi2r_coeff]; rcases k with _ | _ | k <;> simp [Polynomial.coeff_X, PowerSeries.coeff_X]
    have hC_map : ∀ z : ℤ, i2r (Polynomial.C z) = PowerSeries.C (z : ℝ) := fun z => by
      ext k; rw [hi2r_coeff, Polynomial.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp
    have hF1_m : F1 = !![1, i2r u; 0, 1] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F1, E1, Matrix.transvection, Matrix.single]
    have hF2_m : F2 = !![1, 0; -u_invR, 1] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F2, Matrix.transvection, Matrix.single]
    have hF3_m : F3 = !![1, i2r u; 0, 1] := hF1_m
    have hF4_m : F4 = !![0, -1; 1, 0] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F4, E4, W_rot]
    have hF12 : F1 * F2 = !![0, i2r u; -u_invR, 1] := by
      rw [hF1_m, hF2_m]; funext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -hu_mul_inv
    have hF123 : F1 * F2 * F3 = !![0, i2r u; -u_invR, 0] := by
      rw [hF12, hF3_m]; funext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -hu_mul_inv
    have hleft4 : F1 * F2 * F3 * F4 = !![i2r u, 0; 0, u_invR] := by
      rw [hF123, hF4_m]; funext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hF5_m : F5 = !![1, PowerSeries.C (m : ℝ) * PowerSeries.X * u_invR; 0, 1] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F5, Matrix.transvection, Matrix.single]
    have hF6_m : F6 = !![1 - PowerSeries.C ((a + e : ℤ) : ℝ) * PowerSeries.X, -(PowerSeries.C (m : ℝ) * PowerSeries.X);
        -(PowerSeries.C (n : ℝ) * PowerSeries.X), i2r u] := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [F6, E6, B, u, hX_map] <;> ring
    have hF7_m : F7 = !![1, 0; PowerSeries.C (n : ℝ) * PowerSeries.X * u_invR, 1] := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F7, Matrix.transvection, Matrix.single]
    have hp_id : i2r p = (1 - PowerSeries.C ((a + e : ℤ) : ℝ) * PowerSeries.X) * i2r u -
        PowerSeries.C (m : ℝ) * PowerSeries.X * (PowerSeries.C (n : ℝ) * PowerSeries.X) := by
      have hp_poly : p = (1 - Polynomial.C (a + e) * Polynomial.X) * u -
          (Polynomial.C m * Polynomial.X) * (Polynomial.C n * Polynomial.X) := by
        dsimp [p, u, b]; simp only [map_add, map_mul]; ring
      have hmap := congrArg i2r hp_poly
      simpa only [map_sub, map_mul, map_one, hX_map, hC_map] using hmap
    have hF56 : F5 * F6 = !![i2r p * u_invR, 0; -(PowerSeries.C (n : ℝ) * PowerSeries.X), i2r u] := by
      rw [hF5_m, hF6_m]; funext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add]
      · linear_combination -u_invR * hp_id - (1 - PowerSeries.C ((a + e : ℤ) : ℝ) * PowerSeries.X) * hu_mul_inv
      · linear_combination (PowerSeries.C (m : ℝ) * PowerSeries.X) * hu_mul_inv
    have hright3 : F5 * F6 * F7 = !![i2r p * u_invR, 0; 0, i2r u] := by
      rw [hF56, hF7_m]; funext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul,
          add_zero, zero_add]
      linear_combination (PowerSeries.C (n : ℝ) * PowerSeries.X) * hu_mul_inv
    have hreassoc : F1 * F2 * F3 * F4 * F5 * F6 * F7 = (F1 * F2 * F3 * F4) * (F5 * F6 * F7) := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hleft4, hright3]
    funext i j; fin_cases i <;> fin_cases j <;>
      simp [H_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination i2r p * hu_mul_inv
    · linear_combination hu_mul_inv
  have hPL_map : P_L.map i2r = F1 * F2' * F3 * F4 * F5' * F6 * F7' := by
    rw [hPL_def]; dsimp [L_elem, R_elem, F1, F2', F3, F4, F5', F6, F7']
    change i2r.mapMatrix (E1 * E2 * E3 * E4 * E5 * E6 * E7) = _
    simp only [map_mul]; rfl
  -- Weighted norm bounds for `u_invR`, tails `F2' - F2`, `F5' - F5`, `F7' - F7`, and all 7 factors!
  have hgeom_tail : ∀ K : ℕ, HasWeightedNorm δ (PowerSeries.mk fun j => if K ≤ j then (-(e : ℝ)) ^ j else 0) ∧
      weightedNorm δ (PowerSeries.mk fun j => if K ≤ j then (-(e : ℝ)) ^ j else 0) = κ ^ K / (1 - κ) := by
    intro K
    have hterm : ∀ j : ℕ, |(if K ≤ j then (-(e : ℝ)) ^ j else 0)| * δ ^ j =
        if K ≤ j then κ ^ j else 0 := fun j => by
      split_ifs with hKj
      · rw [abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ)), ← mul_pow]
        dsimp [κ, δ]; rw [div_eq_mul_inv]
      · simp
    have hsumm : Summable (fun j : ℕ => if K ≤ j then κ ^ j else 0) :=
      (summable_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1).of_nonneg_of_le
        (fun j => by split_ifs <;> positivity) (fun j => by split_ifs <;> [exact le_rfl; positivity])
    have htsum : ∑' j : ℕ, (if K ≤ j then κ ^ j else 0) = κ ^ K / (1 - κ) := by
      have hshift : (∑' j : ℕ, (if K ≤ j then κ ^ j else 0)) = ∑' j : ℕ, κ ^ (j + K) := by
        rw [← (hsumm.sum_add_tsum_nat_add K)]
        have hzero : ∑ j ∈ Finset.range K, (if K ≤ j then κ ^ j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (by have := Finset.mem_range.mp hj; omega)
        rw [hzero, zero_add]
        refine tsum_congr fun j => if_pos (by omega)
      rw [hshift]
      have hpow : ∀ j : ℕ, κ ^ (j + K) = κ ^ K * κ ^ j := fun j => by rw [pow_add, mul_comm]
      simp_rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1]
      ring
    refine ⟨?_, ?_⟩
    · dsimp [HasWeightedNorm]; simp_rw [PowerSeries.coeff_mk, hterm]; exact hsumm
    · dsimp [weightedNorm]; simp_rw [PowerSeries.coeff_mk, hterm]; exact htsum
  -- Bound `matWeightedNorm δ` on every factor by `3 * b`, and on the 3 differences by `b * κ^L`!
  have hwn_poly : ∀ (f : ℤ[X]), HasWeightedNorm δ (i2r f) ∧
      weightedNorm δ (i2r f) = ∑ j ∈ Finset.range (f.natDegree + 1), |(f.coeff j : ℝ)| * δ ^ j := by
    intro f
    have hsupp : ∀ j ∉ Finset.range (f.natDegree + 1), |PowerSeries.coeff j (i2r f)| * δ ^ j = 0 := by
      intro j hj
      rw [hi2r_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := Finset.mem_range.not.mp hj; omega)]
      simp
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    dsimp [weightedNorm]; rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun j _ => by rw [hi2r_coeff]
  have hwn_u_inv : HasWeightedNorm δ u_invR ∧ weightedNorm δ u_invR = (1 - κ)⁻¹ := by
    have h0 := hgeom_tail 0
    have heq : u_invR = PowerSeries.mk fun j => if 0 ≤ j then (-(e : ℝ)) ^ j else 0 := by
      ext j; simp [hu_invR_coeff]
    rw [heq]; simpa using h0
  have hwn_qL : weightedNorm δ (i2r qL) ≤ (1 - κ)⁻¹ := by
    rw [(hwn_poly qL).2]
    have hle : ∑ j ∈ Finset.range (qL.natDegree + 1), |(qL.coeff j : ℝ)| * δ ^ j ≤
        ∑ j ∈ Finset.range (L + 1), κ ^ j := by
      have hsub : Finset.range (qL.natDegree + 1) ⊆ Finset.range (L + 1) :=
        Finset.range_mono (Nat.succ_le_succ (natDegree_linTrunc_le e L))
      calc ∑ j ∈ Finset.range (qL.natDegree + 1), |(qL.coeff j : ℝ)| * δ ^ j
          ≤ ∑ j ∈ Finset.range (L + 1), |(qL.coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hδ_pos) _)
        _ = ∑ j ∈ Finset.range (L + 1), κ ^ j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjL : j ≤ L := by have := Finset.mem_range.mp hj; omega
            rw [coeff_linTrunc, if_pos hjL]; push_cast
            rw [abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ)), ← mul_pow]
            dsimp [κ, δ]; rw [div_eq_mul_inv]
    have hsum_le : ∑ j ∈ Finset.range (L + 1), κ ^ j ≤ (1 - κ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1]
      exact (summable_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1).sum_le_tsum _ fun _ _ => by positivity
    linarith
  have hwn_qLm1 : weightedNorm δ (i2r qLm1) ≤ (1 - κ)⁻¹ := by
    rw [(hwn_poly qLm1).2]
    have hsub : Finset.range (qLm1.natDegree + 1) ⊆ Finset.range L :=
      Finset.range_mono (by have : qLm1.natDegree ≤ L - 1 := natDegree_linTrunc_le e (L - 1); omega)
    have hle : ∑ j ∈ Finset.range (qLm1.natDegree + 1), |(qLm1.coeff j : ℝ)| * δ ^ j ≤
        ∑ j ∈ Finset.range L, κ ^ j := by
      calc ∑ j ∈ Finset.range (qLm1.natDegree + 1), |(qLm1.coeff j : ℝ)| * δ ^ j
          ≤ ∑ j ∈ Finset.range L, |(qLm1.coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hδ_pos) _)
        _ = ∑ j ∈ Finset.range L, κ ^ j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjL : j ≤ L - 1 := by have := Finset.mem_range.mp hj; omega
            rw [coeff_linTrunc, if_pos hjL]; push_cast
            rw [abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ)), ← mul_pow]
            dsimp [κ, δ]; rw [div_eq_mul_inv]
    have hsum_le : ∑ j ∈ Finset.range L, κ ^ j ≤ (1 - κ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1]
      exact (summable_geometric_of_lt_one (le_of_lt hκ_pos) hκ_lt1).sum_le_tsum _ fun _ _ => by positivity
    linarith
  have h1_sub_κ_le_b : (1 - κ)⁻¹ ≤ (b : ℝ) := by
    have h1 : 1 - κ = (μ - (e : ℝ)) / μ := by dsimp [κ]; field_simp [ne_of_gt hμ_pos]
    rw [h1, inv_div]
    have : μ / (μ - (e : ℝ)) ≤ μ / 1 := div_le_div_of_nonneg_left (le_of_lt hμ_pos) zero_lt_one (by linarith)
    linarith
  have h0_wn_shared : HasWeightedNorm δ (0 : PowerSeries ℝ) ∧ weightedNorm δ (0 : PowerSeries ℝ) = 0 := by
    refine ⟨?_, ?_⟩
    · unfold HasWeightedNorm; simp only [map_zero, norm_zero, zero_mul]; exact (summable_zero : Summable fun _ : ℕ => (0 : ℝ))
    · unfold weightedNorm; simp only [map_zero, norm_zero, zero_mul, tsum_zero]
  have h1_wn_shared : HasWeightedNorm δ (1 : PowerSeries ℝ) ∧ weightedNorm δ (1 : PowerSeries ℝ) = 1 := by
    have hsupp : ∀ j ∉ ({0} : Finset ℕ), ‖PowerSeries.coeff j (1 : PowerSeries ℝ)‖ * δ ^ j = 0 := by
      intro j hj; simp [Finset.mem_singleton.not.mp hj]
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    unfold weightedNorm; rw [tsum_eq_sum hsupp]; simp
  -- Helper for `matWeightedNorm δ` on a `2 × 2` transvection `transvection r c f` (`r ≠ c`)!
  have hmat_transv_wn : ∀ {r c : Fin 2} (hrc : r ≠ c) {f : PowerSeries ℝ}
      (hf : HasWeightedNorm δ f),
      (∀ i j, HasWeightedNorm δ (Matrix.transvection r c f i j)) ∧
      matWeightedNorm δ (Matrix.transvection r c f) = 2 + weightedNorm δ f := by
    intro r c hrc f hf
    constructor
    · intro i j
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_neg (fun h => hrc (h.1.trans h.2.symm)), add_zero]; exact h1_wn_shared.1
      · rw [if_neg hij, zero_add]; split_ifs
        · exact hf
        · exact h0_wn_shared.1
    · dsimp [matWeightedNorm]
      fin_cases r <;> fin_cases c
      · exact absurd rfl hrc
      · simp [Matrix.transvection, Matrix.single, Fin.sum_univ_two, h1_wn_shared.2, h0_wn_shared.2]; ring
      · simp [Matrix.transvection, Matrix.single, Fin.sum_univ_two, h1_wn_shared.2, h0_wn_shared.2]; ring
      · exact absurd rfl hrc
  -- Helper for `matWeightedNorm δ` on a single-entry matrix `Matrix.single r c f`!
  have hmat_single_wn : ∀ (r c : Fin 2) {f : PowerSeries ℝ} (hf : HasWeightedNorm δ f),
      (∀ i j, HasWeightedNorm δ (Matrix.single r c f i j)) ∧
      matWeightedNorm δ (Matrix.single r c f) = weightedNorm δ f := by
    intro r c f hf
    have h0_wn := h0_wn_shared
    constructor
    · intro i j; dsimp [Matrix.single]; split_ifs
      · exact hf
      · exact h0_wn.1
    · dsimp [matWeightedNorm]; fin_cases r <;> fin_cases c <;>
        simp [Matrix.single, Fin.sum_univ_two, h0_wn.2]
  -- Bound the 3 difference matrices `F2' - F2`, `F5' - F5`, `F7' - F7` AND verify zero jet through `L`!
  have hF2_diff : F2' - F2 = Matrix.single 1 0 (PowerSeries.mk fun j => if L + 1 ≤ j then (-(e : ℝ)) ^ j else 0) := by
    funext i j; fin_cases i <;> fin_cases j
    · simp [F2', F2, E2, Matrix.transvection, Matrix.single]
    · simp [F2', F2, E2, Matrix.transvection, Matrix.single]
    · simp [F2', F2, E2, Matrix.transvection, Matrix.single]
      ext k
      simp only [map_add, map_neg, hi2r_coeff, qL, coeff_linTrunc, hu_invR_coeff, PowerSeries.coeff_mk]
      by_cases hk : k ≤ L
      · rw [if_pos hk, if_neg (by omega)]; push_cast; ring
      · rw [if_neg hk, if_pos (by omega)]; push_cast; ring
    · simp [F2', F2, E2, Matrix.transvection, Matrix.single]
  have hF5_diff : F5' - F5 = Matrix.single 0 1 (PowerSeries.mk fun j =>
      if L + 1 ≤ j then -((m : ℝ) * (-(e : ℝ)) ^ (j - 1)) else 0) := by
    funext i j; fin_cases i <;> fin_cases j
    · simp [F5', F5, E5, Matrix.transvection, Matrix.single]
    · simp only [F5', F5, E5, Matrix.sub_apply, Matrix.map_apply, Matrix.transvection, Matrix.single,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        show (0 : Fin 2) ≠ 1 by decide, and_self, ↓reduceIte, zero_add]
      ext k
      have hL_coeff : PowerSeries.coeff k (i2r (Polynomial.C m * Polynomial.X * qLm1)) =
          if 1 ≤ k ∧ k ≤ L then (m : ℝ) * (-(e : ℝ)) ^ (k - 1) else 0 := by
        rw [hi2r_coeff]
        rcases k with _ | k
        · simp [mul_assoc]
        · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_linTrunc]
          by_cases hk : k ≤ L - 1
          · rw [if_pos hk, if_pos (by omega)]; push_cast; simp
          · rw [if_neg hk, if_neg (by omega)]; simp
      have hR_coeff : PowerSeries.coeff k (PowerSeries.C (m : ℝ) * PowerSeries.X * u_invR) =
          if 1 ≤ k then (m : ℝ) * (-(e : ℝ)) ^ (k - 1) else 0 := by
        rcases k with _ | k
        · simp [mul_assoc]
        · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hu_invR_coeff]
          simp
      rw [map_sub, hL_coeff, hR_coeff, PowerSeries.coeff_mk]
      by_cases hk1 : 1 ≤ k
      · by_cases hkL : k ≤ L
        · rw [if_pos ⟨hk1, hkL⟩, if_pos hk1, if_neg (by omega), sub_self]
        · rw [if_neg (fun h => hkL h.2), if_pos hk1, if_pos (by omega), zero_sub]
      · rw [if_neg (fun h => hk1 h.1), if_neg hk1, if_neg (by omega), sub_self]
    · simp [F5', F5, E5, Matrix.transvection, Matrix.single]
    · simp [F5', F5, E5, Matrix.transvection, Matrix.single]
  have hF7_diff : F7' - F7 = Matrix.single 1 0 (PowerSeries.mk fun j =>
      if L + 1 ≤ j then -((n : ℝ) * (-(e : ℝ)) ^ (j - 1)) else 0) := by
    funext i j; fin_cases i <;> fin_cases j
    · simp [F7', F7, E7, Matrix.transvection, Matrix.single]
    · simp [F7', F7, E7, Matrix.transvection, Matrix.single]
    · simp only [F7', F7, E7, Matrix.sub_apply, Matrix.map_apply, Matrix.transvection, Matrix.single,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        show (1 : Fin 2) ≠ 0 by decide, and_self, ↓reduceIte, zero_add]
      ext k
      have hL_coeff : PowerSeries.coeff k (i2r (Polynomial.C n * Polynomial.X * qLm1)) =
          if 1 ≤ k ∧ k ≤ L then (n : ℝ) * (-(e : ℝ)) ^ (k - 1) else 0 := by
        rw [hi2r_coeff]
        rcases k with _ | k
        · simp [mul_assoc]
        · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, coeff_linTrunc]
          by_cases hk : k ≤ L - 1
          · rw [if_pos hk, if_pos (by omega)]; push_cast; simp
          · rw [if_neg hk, if_neg (by omega)]; simp
      have hR_coeff : PowerSeries.coeff k (PowerSeries.C (n : ℝ) * PowerSeries.X * u_invR) =
          if 1 ≤ k then (n : ℝ) * (-(e : ℝ)) ^ (k - 1) else 0 := by
        rcases k with _ | k
        · simp [mul_assoc]
        · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hu_invR_coeff]
          simp
      rw [map_sub, hL_coeff, hR_coeff, PowerSeries.coeff_mk]
      by_cases hk1 : 1 ≤ k
      · by_cases hkL : k ≤ L
        · rw [if_pos ⟨hk1, hkL⟩, if_pos hk1, if_neg (by omega), sub_self]
        · rw [if_neg (fun h => hkL h.2), if_pos hk1, if_pos (by omega), zero_sub]
      · rw [if_neg (fun h => hk1 h.1), if_neg hk1, if_neg (by omega), sub_self]
    · simp [F7', F7, E7, Matrix.transvection, Matrix.single]
  -- Helper: weighted norm of `PowerSeries.mk (fun j => if L + 1 ≤ j then -(c * (-e)^(j-1)) else 0)` equals `c * δ * κ^L / (1 - κ)`!
  have hshift_tail : ∀ c : ℝ, 0 ≤ c →
      HasWeightedNorm δ (PowerSeries.mk fun j => if L + 1 ≤ j then -(c * (-(e : ℝ)) ^ (j - 1)) else 0) ∧
      weightedNorm δ (PowerSeries.mk fun j => if L + 1 ≤ j then -(c * (-(e : ℝ)) ^ (j - 1)) else 0) =
        c * δ * κ ^ L / (1 - κ) := by
    intro c hc
    have hfac : PowerSeries.mk (fun j => if L + 1 ≤ j then -(c * (-(e : ℝ)) ^ (j - 1)) else 0) =
        PowerSeries.C (-c) * PowerSeries.X * PowerSeries.mk (fun j => if L ≤ j then (-(e : ℝ)) ^ j else 0) := by
      ext j; rcases j with _ | j
      · simp [mul_assoc]
      · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hiff : L + 1 ≤ j + 1 ↔ L ≤ j := by omega
        simp [hiff]
    rw [hfac]
    have hLtail := hgeom_tail L
    have hterm : ∀ j : ℕ, |PowerSeries.coeff j (PowerSeries.C (-c) * PowerSeries.X *
        PowerSeries.mk (fun k => if L ≤ k then (-(e : ℝ)) ^ k else 0))| * δ ^ j =
        if j = 0 then 0 else c * δ * (if L ≤ j - 1 then κ ^ (j - 1) else 0) := fun j => by
      rcases j with _ | j
      · simp [mul_assoc]
      · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        split_ifs with hLj
        · rw [abs_mul, abs_neg, abs_of_nonneg hc, abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ))]
          have hκe : (e : ℝ) * δ = κ := by dsimp [κ, δ]; rw [div_eq_mul_inv]
          calc c * (e : ℝ) ^ j * δ ^ (j + 1) = c * δ * ((e : ℝ) * δ) ^ j := by rw [pow_succ, mul_pow]; ring
            _ = c * δ * κ ^ j := by rw [hκe]
        · simp
    have hsumm_shift : Summable (fun j : ℕ => if j = 0 then (0 : ℝ) else c * δ * (if L ≤ j - 1 then κ ^ (j - 1) else 0)) := by
      rw [← summable_nat_add_iff 1]
      have hsumm_L : Summable (fun j : ℕ => if L ≤ j then κ ^ j else 0) := by
        have h := hLtail.1; dsimp [HasWeightedNorm] at h
        refine h.congr fun j => ?_
        rw [PowerSeries.coeff_mk]
        split_ifs
        · rw [abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ)), ← mul_pow,
            show (e : ℝ) * δ = κ by dsimp [κ, δ]; rw [div_eq_mul_inv]]
        · simp
      simpa using hsumm_L.mul_left (c * δ)
    refine ⟨?_, ?_⟩
    · dsimp [HasWeightedNorm]; simp_rw [hterm]; exact hsumm_shift
    · dsimp [weightedNorm]; simp_rw [hterm]
      rw [← hsumm_shift.sum_add_tsum_nat_add 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel, tsum_mul_left]
      have hts := hLtail.2; dsimp [weightedNorm] at hts
      have hcongr : ∑' j : ℕ, (if L ≤ j then κ ^ j else 0) = κ ^ L / (1 - κ) := by
        rw [← hts]; refine tsum_congr fun j => ?_
        rw [PowerSeries.coeff_mk]
        split_ifs
        · rw [abs_pow, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ)), ← mul_pow,
            show (e : ℝ) * δ = κ by dsimp [κ, δ]; rw [div_eq_mul_inv]]
        · simp
      rw [hcongr]; ring
  -- Bound the 7 factors (`≤ 3 * b`) and the 3 diffs (`≤ b * κ^L`)!
  have hwn_F1 : (∀ i j, HasWeightedNorm δ (F1 i j)) ∧ matWeightedNorm δ F1 ≤ 3 * (b : ℝ) := by
    have hF1_eq : F1 = Matrix.transvection 0 1 (i2r u) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F1, E1, Matrix.transvection, Matrix.single]
    rw [hF1_eq]
    have h := hmat_transv_wn (by decide : (0 : Fin 2) ≠ 1) (hwn_poly u).1
    refine ⟨h.1, ?_⟩
    rw [h.2, (hwn_poly u).2]
    have hle : ∑ j ∈ Finset.range (u.natDegree + 1), |(u.coeff j : ℝ)| * δ ^ j ≤ 1 + κ := by
      have hsub : Finset.range (u.natDegree + 1) ⊆ Finset.range 2 := Finset.range_mono (Nat.succ_le_succ hdeg_u)
      calc ∑ j ∈ Finset.range (u.natDegree + 1), |(u.coeff j : ℝ)| * δ ^ j
          ≤ ∑ j ∈ Finset.range 2, |(u.coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 1 + κ := by
            simp [Finset.sum_range_succ, u, Polynomial.coeff_one, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ))]
            dsimp [κ, δ]; rw [div_eq_mul_inv]
    linarith
  have hwn_F3 : (∀ i j, HasWeightedNorm δ (F3 i j)) ∧ matWeightedNorm δ F3 ≤ 3 * (b : ℝ) := hwn_F1
  have hwn_F2 : (∀ i j, HasWeightedNorm δ (F2 i j)) ∧ matWeightedNorm δ F2 ≤ 3 * (b : ℝ) := by
    have hneg : HasWeightedNorm δ (-u_invR) ∧ weightedNorm δ (-u_invR) = (1 - κ)⁻¹ := by
      refine ⟨?_, ?_⟩
      · dsimp [HasWeightedNorm]; simp_rw [map_neg, abs_neg]; exact hwn_u_inv.1
      · dsimp [weightedNorm]; simp_rw [map_neg, abs_neg]; exact hwn_u_inv.2
    have h := hmat_transv_wn (by decide : (1 : Fin 2) ≠ 0) hneg.1
    exact ⟨h.1, by rw [h.2, hneg.2]; linarith⟩
  have hwn_F2' : (∀ i j, HasWeightedNorm δ (F2' i j)) ∧ matWeightedNorm δ F2' ≤ 3 * (b : ℝ) := by
    have hF2'_eq : F2' = Matrix.transvection 1 0 (-(i2r qL)) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F2', E2, Matrix.transvection, Matrix.single]
    rw [hF2'_eq]
    have hneg : HasWeightedNorm δ (-(i2r qL)) ∧ weightedNorm δ (-(i2r qL)) = weightedNorm δ (i2r qL) := by
      refine ⟨?_, ?_⟩
      · dsimp [HasWeightedNorm]; simp_rw [map_neg, abs_neg]; exact (hwn_poly qL).1
      · dsimp [weightedNorm]; simp_rw [map_neg, abs_neg]
    have h := hmat_transv_wn (by decide : (1 : Fin 2) ≠ 0) hneg.1
    exact ⟨h.1, by rw [h.2, hneg.2]; linarith⟩
  have hwn_F4 : (∀ i j, HasWeightedNorm δ (F4 i j)) ∧ matWeightedNorm δ F4 ≤ 3 * (b : ℝ) := by
    have hC_wn : ∀ z : ℤ, HasWeightedNorm δ (i2r (Polynomial.C z)) ∧
        weightedNorm δ (i2r (Polynomial.C z)) = |(z : ℝ)| := fun z => by
      refine ⟨(hwn_poly _).1, ?_⟩
      rw [(hwn_poly _).2, Polynomial.natDegree_C]; simp
    refine ⟨fun i j => (hC_wn (W_rot i j)).1, ?_⟩
    dsimp [matWeightedNorm, F4, E4]
    simp only [Fin.sum_univ_two, hC_wn]
    simp [W_rot]; linarith
  have hwn_F5 : (∀ i j, HasWeightedNorm δ (F5 i j)) ∧ matWeightedNorm δ F5 ≤ 3 * (b : ℝ) := by
    have h0 := hshift_tail (m : ℝ) (by linarith)
    -- Actually `m * X * u_invR` has norm `m * δ / (1 - κ) = m / (μ - e) ≤ m ≤ b`!
    have hCX : HasWeightedNorm δ (PowerSeries.C (m : ℝ) * PowerSeries.X) ∧
        weightedNorm δ (PowerSeries.C (m : ℝ) * PowerSeries.X) ≤ (m : ℝ) * δ := by
      have heq : PowerSeries.C (m : ℝ) * PowerSeries.X = i2r (Polynomial.C m * Polynomial.X) := by
        ext k; rw [hi2r_coeff]
        cases k with
        | zero => simp
        | succ k =>
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, Polynomial.coeff_C_mul_X]
          cases k <;> simp
      rw [heq]; refine ⟨(hwn_poly _).1, ?_⟩
      rw [(hwn_poly _).2]
      have hdeg : (Polynomial.C m * Polynomial.X).natDegree ≤ 1 :=
        le_trans Polynomial.natDegree_mul_le (by simp)
      have hsub := Finset.range_mono (Nat.succ_le_succ hdeg)
      calc ∑ j ∈ Finset.range ((Polynomial.C m * Polynomial.X).natDegree + 1), _
          ≤ ∑ j ∈ Finset.range 2, |((Polynomial.C m * Polynomial.X).coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (m : ℝ) * δ := by simp [Finset.sum_range_succ, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ))]
    have hmul_has := hasWeightedNorm_mul (le_of_lt hδ_pos) hCX.1 hwn_u_inv.1
    have hmul_le := weightedNorm_mul_le (le_of_lt hδ_pos) hCX.1 hwn_u_inv.1
    have h := hmat_transv_wn (by decide : (0 : Fin 2) ≠ 1) hmul_has
    have hm_bound : (m : ℝ) * δ * (1 - κ)⁻¹ ≤ (b : ℝ) := by
      have h1 : δ * (1 - κ)⁻¹ = (μ - (e : ℝ))⁻¹ := by
        dsimp [δ, κ]; field_simp [ne_of_gt hμ_pos, ne_of_gt (by linarith : 0 < μ - (e : ℝ))]
      rw [mul_assoc, h1, ← div_eq_mul_inv]
      have hm_le : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : m ≤ b)
      calc (m : ℝ) / (μ - (e : ℝ)) ≤ (m : ℝ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ (b : ℝ) := by linarith
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have hle : weightedNorm δ (PowerSeries.C (m : ℝ) * PowerSeries.X * u_invR) ≤ (b : ℝ) := by
      calc weightedNorm δ (PowerSeries.C (m : ℝ) * PowerSeries.X * u_invR)
          ≤ weightedNorm δ (PowerSeries.C (m : ℝ) * PowerSeries.X) * weightedNorm δ u_invR := hmul_le
        _ ≤ ((m : ℝ) * δ) * (1 - κ)⁻¹ := by
            rw [hwn_u_inv.2]; exact mul_le_mul_of_nonneg_right hCX.2 (by positivity)
        _ ≤ (b : ℝ) := hm_bound
    linarith
  have hwn_F5' : (∀ i j, HasWeightedNorm δ (F5' i j)) ∧ matWeightedNorm δ F5' ≤ 3 * (b : ℝ) := by
    have hF5'_eq : F5' = Matrix.transvection 0 1 (i2r (Polynomial.C m * Polynomial.X * qLm1)) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F5', E5, Matrix.transvection, Matrix.single]
    rw [hF5'_eq]
    have h := hmat_transv_wn (by decide : (0 : Fin 2) ≠ 1) (hwn_poly (Polynomial.C m * Polynomial.X * qLm1)).1
    have hmul_eq : i2r (Polynomial.C m * Polynomial.X * qLm1) = i2r (Polynomial.C m * Polynomial.X) * i2r qLm1 := by
      rw [map_mul]
    have hCX : weightedNorm δ (i2r (Polynomial.C m * Polynomial.X)) ≤ (m : ℝ) * δ := by
      rw [(hwn_poly _).2]
      have hsub := Finset.range_mono (Nat.succ_le_succ (le_trans Polynomial.natDegree_mul_le (by simp) :
        (Polynomial.C m * Polynomial.X).natDegree ≤ 1))
      calc ∑ j ∈ Finset.range ((Polynomial.C m * Polynomial.X).natDegree + 1), _
          ≤ ∑ j ∈ Finset.range 2, |((Polynomial.C m * Polynomial.X).coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (m : ℝ) * δ := by simp [Finset.sum_range_succ, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ))]
    have hmul_le := weightedNorm_mul_le (le_of_lt hδ_pos) (hwn_poly (Polynomial.C m * Polynomial.X)).1 (hwn_poly qLm1).1
    have hm_bound : (m : ℝ) * δ * (1 - κ)⁻¹ ≤ (b : ℝ) := by
      have h1 : δ * (1 - κ)⁻¹ = (μ - (e : ℝ))⁻¹ := by
        dsimp [δ, κ]; field_simp [ne_of_gt hμ_pos, ne_of_gt (by linarith : 0 < μ - (e : ℝ))]
      rw [mul_assoc, h1, ← div_eq_mul_inv]
      have hm_le : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : m ≤ b)
      calc (m : ℝ) / (μ - (e : ℝ)) ≤ (m : ℝ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ (b : ℝ) := by linarith
    refine ⟨h.1, ?_⟩
    rw [h.2, hmul_eq]
    calc 2 + weightedNorm δ (i2r (Polynomial.C m * Polynomial.X) * i2r qLm1)
        ≤ 2 + weightedNorm δ (i2r (Polynomial.C m * Polynomial.X)) * weightedNorm δ (i2r qLm1) := by linarith
      _ ≤ 2 + ((m : ℝ) * δ) * (1 - κ)⁻¹ := by
          have hnn2 : 0 ≤ weightedNorm δ (i2r qLm1) := tsum_nonneg fun _ => by positivity
          exact add_le_add le_rfl (mul_le_mul hCX hwn_qLm1 hnn2 (by positivity))
      _ ≤ 3 * (b : ℝ) := by linarith
  have hwn_F6 : (∀ i j, HasWeightedNorm δ (F6 i j)) ∧ matWeightedNorm δ F6 ≤ 3 * (b : ℝ) := by
    refine ⟨fun i j => (hwn_poly (E6 i j)).1, ?_⟩
    have hlin : ∀ i j : Fin 2, weightedNorm δ (F6 i j) ≤
        (if i = j then (1 : ℝ) else 0) + |(B i j : ℝ)| * δ := by
      intro i j
      dsimp [F6]; rw [(hwn_poly (E6 i j)).2]
      have hsub := Finset.range_mono (Nat.succ_le_succ (hdeg_E6 i j))
      calc ∑ k ∈ Finset.range ((E6 i j).natDegree + 1), |((E6 i j).coeff k : ℝ)| * δ ^ k
          ≤ ∑ k ∈ Finset.range 2, |((E6 i j).coeff k : ℝ)| * δ ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (if i = j then (1 : ℝ) else 0) + |(B i j : ℝ)| * δ := by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              E6, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
              Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C,
              pow_zero, mul_one, pow_one]
            split_ifs <;> simp [Polynomial.coeff_one]
    dsimp [matWeightedNorm]
    have hsum_le : ∑ i : Fin 2, ∑ j : Fin 2, weightedNorm δ (F6 i j) ≤
        2 + ((a : ℝ) + 2 * (e : ℝ) + (m : ℝ) + (n : ℝ)) * δ := by
      have h00 := hlin 0 0; have h01 := hlin 0 1; have h10 := hlin 1 0; have h11 := hlin 1 1
      simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte] at h00 h01 h10 h11
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne01, hne10, ↓reduceIte, zero_add] at h01 h10
      rw [abs_of_pos (by push_cast; linarith : (0 : ℝ) < ((a + e : ℤ) : ℝ))] at h00
      rw [abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ))] at h01
      rw [abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))] at h10
      rw [Int.cast_neg, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < (e : ℝ))] at h11
      simp only [Fin.sum_univ_two]; push_cast at h00; linarith
    have hmn_le : (m : ℝ) + (n : ℝ) ≤ (b : ℝ) := by
      have : m + n ≤ b := by dsimp [b]; nlinarith
      exact_mod_cast this
    have hae_δ : ((a : ℝ) + 2 * (e : ℝ) + (m : ℝ) + (n : ℝ)) * δ ≤ 2 + (b : ℝ) / 2 := by
      have h1 : ((a : ℝ) + (e : ℝ)) * δ ≤ 1 := by dsimp [δ]; rw [← div_eq_mul_inv, div_le_one hμ_pos]; exact hμ_ge_ae
      have h2 : (e : ℝ) * δ ≤ 1 := by dsimp [δ]; rw [← div_eq_mul_inv, div_le_one hμ_pos]; linarith
      have h3 : ((m : ℝ) + (n : ℝ)) * δ ≤ (b : ℝ) / 2 := by nlinarith [hmn_le, hδ_le_half]
      linarith
    linarith
  have hwn_F7' : (∀ i j, HasWeightedNorm δ (F7' i j)) ∧ matWeightedNorm δ F7' ≤ 3 * (b : ℝ) := by
    have hF7'_eq : F7' = Matrix.transvection 1 0 (i2r (Polynomial.C n * Polynomial.X * qLm1)) := by
      funext i j; fin_cases i <;> fin_cases j <;> simp [F7', E7, Matrix.transvection, Matrix.single]
    rw [hF7'_eq]
    have h := hmat_transv_wn (by decide : (1 : Fin 2) ≠ 0) (hwn_poly (Polynomial.C n * Polynomial.X * qLm1)).1
    have hmul_eq : i2r (Polynomial.C n * Polynomial.X * qLm1) = i2r (Polynomial.C n * Polynomial.X) * i2r qLm1 := by
      rw [map_mul]
    have hCX : weightedNorm δ (i2r (Polynomial.C n * Polynomial.X)) ≤ (n : ℝ) * δ := by
      rw [(hwn_poly _).2]
      have hsub := Finset.range_mono (Nat.succ_le_succ (le_trans Polynomial.natDegree_mul_le (by simp) :
        (Polynomial.C n * Polynomial.X).natDegree ≤ 1))
      calc ∑ j ∈ Finset.range ((Polynomial.C n * Polynomial.X).natDegree + 1), _
          ≤ ∑ j ∈ Finset.range 2, |((Polynomial.C n * Polynomial.X).coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (n : ℝ) * δ := by simp [Finset.sum_range_succ, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
    have hmul_le := weightedNorm_mul_le (le_of_lt hδ_pos) (hwn_poly (Polynomial.C n * Polynomial.X)).1 (hwn_poly qLm1).1
    have hn_bound : (n : ℝ) * δ * (1 - κ)⁻¹ ≤ (b : ℝ) := by
      have h1 : δ * (1 - κ)⁻¹ = (μ - (e : ℝ))⁻¹ := by
        dsimp [δ, κ]; field_simp [ne_of_gt hμ_pos, ne_of_gt (by linarith : 0 < μ - (e : ℝ))]
      rw [mul_assoc, h1, ← div_eq_mul_inv]
      have hn_le : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : n ≤ b)
      calc (n : ℝ) / (μ - (e : ℝ)) ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ (b : ℝ) := by linarith
    refine ⟨h.1, ?_⟩
    rw [h.2, hmul_eq]
    calc 2 + weightedNorm δ (i2r (Polynomial.C n * Polynomial.X) * i2r qLm1)
        ≤ 2 + weightedNorm δ (i2r (Polynomial.C n * Polynomial.X)) * weightedNorm δ (i2r qLm1) := by linarith
      _ ≤ 2 + ((n : ℝ) * δ) * (1 - κ)⁻¹ := by
          have hnn2 : 0 ≤ weightedNorm δ (i2r qLm1) := tsum_nonneg fun _ => by positivity
          exact add_le_add le_rfl (mul_le_mul hCX hwn_qLm1 hnn2 (by positivity))
      _ ≤ 3 * (b : ℝ) := by linarith
  -- Bound the 3 difference matrices by `b * κ^L`!
  have hwn_d2 : (∀ i j, HasWeightedNorm δ ((F2' - F2) i j)) ∧ matWeightedNorm δ (F2' - F2) ≤ (b : ℝ) * κ ^ L := by
    rw [hF2_diff]
    have htail := hgeom_tail (L + 1)
    have h := hmat_single_wn 1 0 htail.1
    refine ⟨h.1, ?_⟩
    rw [h.2, htail.2, pow_succ, mul_div_assoc]
    have hκ_div : κ / (1 - κ) ≤ (b : ℝ) := by
      rw [div_eq_mul_inv]
      have hmul := mul_le_mul (le_of_lt hκ_lt1) h1_sub_κ_le_b (inv_nonneg.mpr (by linarith)) zero_le_one
      linarith
    rw [mul_comm (κ ^ L)]
    exact mul_le_mul_of_nonneg_right hκ_div (pow_nonneg (le_of_lt hκ_pos) L)
  have hwn_d5 : (∀ i j, HasWeightedNorm δ ((F5' - F5) i j)) ∧ matWeightedNorm δ (F5' - F5) ≤ (b : ℝ) * κ ^ L := by
    rw [hF5_diff]
    have htail := hshift_tail (m : ℝ) (by linarith)
    have h := hmat_single_wn 0 1 htail.1
    refine ⟨h.1, ?_⟩
    rw [h.2, htail.2]
    have hm_bound : (m : ℝ) * δ / (1 - κ) ≤ (b : ℝ) := by
      have h1 : δ / (1 - κ) = (μ - (e : ℝ))⁻¹ := by
        dsimp [δ, κ]; field_simp [ne_of_gt hμ_pos, ne_of_gt (by linarith : 0 < μ - (e : ℝ))]
      rw [mul_div_assoc, h1, ← div_eq_mul_inv]
      have hm_le : (m : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : m ≤ b)
      calc (m : ℝ) / (μ - (e : ℝ)) ≤ (m : ℝ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ (b : ℝ) := by linarith
    have heq : (m : ℝ) * δ * κ ^ L / (1 - κ) = ((m : ℝ) * δ / (1 - κ)) * κ ^ L := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hm_bound (pow_nonneg (le_of_lt hκ_pos) L)
  have hwn_d7 : (∀ i j, HasWeightedNorm δ ((F7' - F7) i j)) ∧ matWeightedNorm δ (F7' - F7) ≤ (b : ℝ) * κ ^ L := by
    rw [hF7_diff]
    have htail := hshift_tail (n : ℝ) (by linarith)
    have h := hmat_single_wn 1 0 htail.1
    refine ⟨h.1, ?_⟩
    rw [h.2, htail.2]
    have hn_bound : (n : ℝ) * δ / (1 - κ) ≤ (b : ℝ) := by
      have h1 : δ / (1 - κ) = (μ - (e : ℝ))⁻¹ := by
        dsimp [δ, κ]; field_simp [ne_of_gt hμ_pos, ne_of_gt (by linarith : 0 < μ - (e : ℝ))]
      rw [mul_div_assoc, h1, ← div_eq_mul_inv]
      have hn_le : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : n ≤ b)
      calc (n : ℝ) / (μ - (e : ℝ)) ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by linarith)
        _ ≤ (b : ℝ) := by linarith
    have heq : (n : ℝ) * δ * κ ^ L / (1 - κ) = ((n : ℝ) * δ / (1 - κ)) * κ ^ L := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hn_bound (pow_nonneg (le_of_lt hκ_pos) L)
  -- Submultiplicativity & additivity of `matWeightedNorm δ` on `2 × 2` matrices!
  have hmwn_mul : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)} {B₁ B₂ : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ →
      (∀ i j, HasWeightedNorm δ (M₁ i j)) → matWeightedNorm δ M₁ ≤ B₁ →
      (∀ i j, HasWeightedNorm δ (M₂ i j)) → matWeightedNorm δ M₂ ≤ B₂ →
      (∀ i j, HasWeightedNorm δ ((M₁ * M₂) i j)) ∧ matWeightedNorm δ (M₁ * M₂) ≤ B₁ * B₂ := by
    intro M₁ M₂ B₁ B₂ hB₁ hB₂ h1 hle1 h2 hle2
    refine ⟨hasMatWeightedNorm_mul (le_of_lt hδ_pos) h1 h2,
      le_trans (matWeightedNorm_mul_le (le_of_lt hδ_pos) h1 h2)
        (mul_le_mul hle1 hle2 (matWeightedNorm_nonneg (le_of_lt hδ_pos) M₂) hB₁)⟩
  have hmwn_add : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)} {B₁ B₂ : ℝ},
      (∀ i j, HasWeightedNorm δ (M₁ i j)) → matWeightedNorm δ M₁ ≤ B₁ →
      (∀ i j, HasWeightedNorm δ (M₂ i j)) → matWeightedNorm δ M₂ ≤ B₂ →
      (∀ i j, HasWeightedNorm δ ((M₁ + M₂) i j)) ∧ matWeightedNorm δ (M₁ + M₂) ≤ B₁ + B₂ := by
    intro M₁ M₂ B₁ B₂ h1 hle1 h2 hle2
    exact ⟨hasMatWeightedNorm_add (le_of_lt hδ_pos) h1 h2,
      by linarith [matWeightedNorm_add_le (le_of_lt hδ_pos) h1 h2]⟩
  -- 3-term telescoping identity for `P_L.map i2r - H_mat`!
  let Δ₁ := F1 * (F2' - F2) * F3 * F4 * F5' * F6 * F7'
  let Δ₂ := F1 * F2 * F3 * F4 * (F5' - F5) * F6 * F7'
  let Δ₃ := F1 * F2 * F3 * F4 * F5 * F6 * (F7' - F7)
  have htele : P_L.map i2r - H_mat = Δ₁ + Δ₂ + Δ₃ := by
    rw [hPL_map, ← hF_exact]; dsimp [Δ₁, Δ₂, Δ₃]
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have h3b_nn : (0 : ℝ) ≤ 3 * (b : ℝ) := by linarith
  have hbκ_nn : (0 : ℝ) ≤ (b : ℝ) * κ ^ L := mul_nonneg (by linarith) (pow_nonneg (le_of_lt hκ_pos) L)
  have hwn_Δ₁ : (∀ i j, HasWeightedNorm δ (Δ₁ i j)) ∧ matWeightedNorm δ Δ₁ ≤ (3 * (b : ℝ)) ^ 6 * ((b : ℝ) * κ ^ L) := by
    have t1 := hmwn_mul h3b_nn hbκ_nn hwn_F1.1 hwn_F1.2 hwn_d2.1 hwn_d2.2
    have t2 := hmwn_mul (by positivity) h3b_nn t1.1 t1.2 hwn_F3.1 hwn_F3.2
    have t3 := hmwn_mul (by positivity) h3b_nn t2.1 t2.2 hwn_F4.1 hwn_F4.2
    have t4 := hmwn_mul (by positivity) h3b_nn t3.1 t3.2 hwn_F5'.1 hwn_F5'.2
    have t5 := hmwn_mul (by positivity) h3b_nn t4.1 t4.2 hwn_F6.1 hwn_F6.2
    have t6 := hmwn_mul (by positivity) h3b_nn t5.1 t5.2 hwn_F7'.1 hwn_F7'.2
    exact ⟨t6.1, le_trans t6.2 (by ring_nf; exact le_rfl)⟩
  have hwn_Δ₂ : (∀ i j, HasWeightedNorm δ (Δ₂ i j)) ∧ matWeightedNorm δ Δ₂ ≤ (3 * (b : ℝ)) ^ 6 * ((b : ℝ) * κ ^ L) := by
    have t1 := hmwn_mul h3b_nn h3b_nn hwn_F1.1 hwn_F1.2 hwn_F2.1 hwn_F2.2
    have t2 := hmwn_mul (by positivity) h3b_nn t1.1 t1.2 hwn_F3.1 hwn_F3.2
    have t3 := hmwn_mul (by positivity) h3b_nn t2.1 t2.2 hwn_F4.1 hwn_F4.2
    have t4 := hmwn_mul (by positivity) hbκ_nn t3.1 t3.2 hwn_d5.1 hwn_d5.2
    have t5 := hmwn_mul (by positivity) h3b_nn t4.1 t4.2 hwn_F6.1 hwn_F6.2
    have t6 := hmwn_mul (by positivity) h3b_nn t5.1 t5.2 hwn_F7'.1 hwn_F7'.2
    exact ⟨t6.1, le_trans t6.2 (by ring_nf; exact le_rfl)⟩
  have hwn_Δ₃ : (∀ i j, HasWeightedNorm δ (Δ₃ i j)) ∧ matWeightedNorm δ Δ₃ ≤ (3 * (b : ℝ)) ^ 6 * ((b : ℝ) * κ ^ L) := by
    have t1 := hmwn_mul h3b_nn h3b_nn hwn_F1.1 hwn_F1.2 hwn_F2.1 hwn_F2.2
    have t2 := hmwn_mul (by positivity) h3b_nn t1.1 t1.2 hwn_F3.1 hwn_F3.2
    have t3 := hmwn_mul (by positivity) h3b_nn t2.1 t2.2 hwn_F4.1 hwn_F4.2
    have t4 := hmwn_mul (by positivity) h3b_nn t3.1 t3.2 hwn_F5.1 hwn_F5.2
    have t5 := hmwn_mul (by positivity) h3b_nn t4.1 t4.2 hwn_F6.1 hwn_F6.2
    have t6 := hmwn_mul (by positivity) hbκ_nn t5.1 t5.2 hwn_d7.1 hwn_d7.2
    exact ⟨t6.1, le_trans t6.2 (by ring_nf; exact le_rfl)⟩
  have hwn_PL_diff : (∀ i j, HasWeightedNorm δ ((P_L.map i2r - H_mat) i j)) ∧
      matWeightedNorm δ (P_L.map i2r - H_mat) ≤ 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L := by
    rw [htele]
    have t1 := hmwn_add hwn_Δ₁.1 hwn_Δ₁.2 hwn_Δ₂.1 hwn_Δ₂.2
    have t2 := hmwn_add t1.1 t1.2 hwn_Δ₃.1 hwn_Δ₃.2
    exact ⟨t2.1, le_trans t2.2 (by ring_nf; exact le_rfl)⟩
  -- Initial jets of `P_L.map i2r - H_mat` vanish for ALL `j ≤ L`!
  have hjet_mul_left : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)},
      (∀ i j k, k ≤ L → PowerSeries.coeff k (M₂ i j) = 0) →
      ∀ i j k, k ≤ L → PowerSeries.coeff k ((M₁ * M₂) i j) = 0 := by
    intro M₁ M₂ hM₂ i j k hk
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun x _ => by rw [hM₂ r j (k - x) (by omega), mul_zero]
  have hjet_mul_right : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)},
      (∀ i j k, k ≤ L → PowerSeries.coeff k (M₁ i j) = 0) →
      ∀ i j k, k ≤ L → PowerSeries.coeff k ((M₁ * M₂) i j) = 0 := by
    intro M₁ M₂ hM₁ i j k hk
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun x hx => by
      have hxle : x ≤ L := by have := Finset.mem_range.mp hx; omega
      rw [hM₁ i r x hxle, zero_mul]
  have hjet_d2 : ∀ i j k, k ≤ L → PowerSeries.coeff k ((F2' - F2) i j) = 0 := fun i j k hk => by
    rw [hF2_diff]; dsimp [Matrix.single]; split_ifs
    · rw [PowerSeries.coeff_mk, if_neg (by omega)]
    · simp
  have hjet_d5 : ∀ i j k, k ≤ L → PowerSeries.coeff k ((F5' - F5) i j) = 0 := fun i j k hk => by
    rw [hF5_diff]; dsimp [Matrix.single]; split_ifs
    · rw [PowerSeries.coeff_mk, if_neg (by omega)]
    · simp
  have hjet_d7 : ∀ i j k, k ≤ L → PowerSeries.coeff k ((F7' - F7) i j) = 0 := fun i j k hk => by
    rw [hF7_diff]; dsimp [Matrix.single]; split_ifs
    · rw [PowerSeries.coeff_mk, if_neg (by omega)]
    · simp
  have hjet_PL : ∀ i j k, k ≤ L → PowerSeries.coeff k ((P_L.map i2r - H_mat) i j) = 0 := by
    intro i j k hk
    rw [htele, Matrix.add_apply, Matrix.add_apply, map_add, map_add]
    have h1 : PowerSeries.coeff k (Δ₁ i j) = 0 :=
      hjet_mul_right (hjet_mul_right (hjet_mul_right (hjet_mul_right (hjet_mul_right
        (hjet_mul_left hjet_d2))))) i j k hk
    have h2 : PowerSeries.coeff k (Δ₂ i j) = 0 :=
      hjet_mul_right (hjet_mul_right (hjet_mul_left hjet_d5)) i j k hk
    have h3 : PowerSeries.coeff k (Δ₃ i j) = 0 :=
      hjet_mul_left hjet_d7 i j k hk
    rw [h1, h2, h3]; ring
  exact ⟨L_elem, R_elem, P_L, hL_elem, hR_elem, hPL_def, hdeg_PL, hwn_PL_diff.1, hwn_PL_diff.2, hjet_PL⟩


private lemma strongShiftEquivalent_expandMat_of_elemPoly_pad3
    (W : Matrix (Fin 3) (Fin 3) ℤ[X]) (B : Matrix (Fin 2) (Fin 2) ℤ)
    (h0 : ∀ u v, (W u v).eval 0 = 0) (hin : ∀ u, ∃ v, W v u ≠ 0)
    {U_w V_w : Matrix (Fin 3) (Fin 3) ℤ[X]}
    (hU_w : IsElemPoly U_w) (hV_w : IsElemPoly V_w)
    (hUV_w : U_w * (1 - W) * V_w =
      padId (k := 1) ((1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - (Polynomial.X : ℤ[X]) • B.map Polynomial.C)) :
    StrongShiftEquivalent (expandMat W) B := by
  have hin_pos : ∀ u : Fin 3, 1 ≤ inDeg W u := fun u => inDeg_pos_of_incoming h0 (hin u)
  rcases expandMat_elemPoly_equiv W h0 hin_pos with ⟨U₁, V₁, hU₁, hV₁, hUV₁⟩
  let N := expandOrder W
  have h3N : 3 ≤ N := expandOrder_ge hin_pos
  have h2N : 2 ≤ N := by omega
  have hsz1 : 3 + (N - 3) = N := Nat.add_sub_of_le h3N
  let U_w_pad : Matrix (Fin N) (Fin N) ℤ[X] :=
    (padId (k := N - 3) U_w).reindex (finCongr hsz1) (finCongr hsz1)
  let V_w_pad : Matrix (Fin N) (Fin N) ℤ[X] :=
    (padId (k := N - 3) V_w).reindex (finCongr hsz1) (finCongr hsz1)
  have hU_comb : IsElemPoly (U_w_pad * U₁) := IsElemPoly.mul (isElemPoly_finCongr hsz1 (IsElemPoly.padId hU_w)) hU₁
  have hV_comb : IsElemPoly (V₁ * V_w_pad) := IsElemPoly.mul hV₁ (isElemPoly_finCongr hsz1 (IsElemPoly.padId hV_w))
  have hsz : N + 0 = 2 + (N - 2) := (Nat.add_sub_of_le h2N).symm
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
  have hassoc : (U_w_pad * U₁) * ((1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C) *
      (V₁ * V_w_pad) = U_w_pad * (U₁ * ((1 : Matrix (Fin N) (Fin N) ℤ[X]) - (Polynomial.X : ℤ[X]) • (expandMat W).map Polynomial.C) * V₁) *
      V_w_pad := by simp only [Matrix.mul_assoc]
  rw [hassoc, hUV₁]
  let e1 : Fin 3 ⊕ Fin (N - 3) ≃ Fin N := finSumFinEquiv.trans (finCongr hsz1)
  have hmul_re : ∀ A₁ A₂ : Matrix (Fin 3 ⊕ Fin (N - 3)) (Fin 3 ⊕ Fin (N - 3)) ℤ[X],
      A₁.reindex e1 e1 * A₂.reindex e1 e1 = (A₁ * A₂).reindex e1 e1 := fun A₁ A₂ => by
    funext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e1.symm fun r => A₁ (e1.symm i) r * A₂ r (e1.symm j)
  have hUw_re : U_w_pad = (Matrix.fromBlocks U_w 0 0 (1 : Matrix (Fin (N - 3)) (Fin (N - 3)) ℤ[X])).reindex e1 e1 := by
    funext i j; simp [U_w_pad, padId, e1, Matrix.reindex_apply]
  have hVw_re : V_w_pad = (Matrix.fromBlocks V_w 0 0 (1 : Matrix (Fin (N - 3)) (Fin (N - 3)) ℤ[X])).reindex e1 e1 := by
    funext i j; simp [V_w_pad, padId, e1, Matrix.reindex_apply]
  rw [hUw_re, hVw_re, hmul_re, hmul_re]
  have hblk : Matrix.fromBlocks U_w 0 0 (1 : Matrix (Fin (N - 3)) (Fin (N - 3)) ℤ[X]) *
      Matrix.fromBlocks ((1 : Matrix (Fin 3) (Fin 3) ℤ[X]) - W) 0 0 1 *
      Matrix.fromBlocks V_w 0 0 1 = Matrix.fromBlocks (U_w * (1 - W) * V_w) 0 0 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  rw [hblk, hUV_w]
  funext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  let e2 : Fin 2 ⊕ Fin (N - 2) ≃ Fin (N + 0) := finSumFinEquiv.trans (finCongr hsz.symm)
  by_cases hi : i.val < 2
  · have h1i : e1.symm i = Sum.inl ⟨i.val, by omega⟩ := by apply e1.injective; simp [e1]
    have h2i : e2.symm i = Sum.inl ⟨i.val, hi⟩ := by apply e2.injective; simp [e2]
    have h3i : (finSumFinEquiv (m := 2) (n := 1)).symm ⟨i.val, by omega⟩ = Sum.inl ⟨i.val, hi⟩ :=
      (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
    by_cases hj : j.val < 2
    · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
      have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
      have h3j : (finSumFinEquiv (m := 2) (n := 1)).symm ⟨j.val, by omega⟩ = Sum.inl ⟨j.val, hj⟩ :=
        (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
      change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
          Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
      rw [h1i, h1j, h2i, h2j]
      simp [padId, Matrix.reindex_apply, h3i, h3j]
    · have h2j : e2.symm j = Sum.inr ⟨j.val - 2, by omega⟩ := by
        apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
      by_cases hj2 : j.val = 2
      · have h1j : e1.symm j = Sum.inl ⟨2, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
        have h3j : (finSumFinEquiv (m := 2) (n := 1)).symm (⟨2, by omega⟩ : Fin 3) = Sum.inr (0 : Fin 1) :=
          (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (finSumFinEquiv_apply_right (0 : Fin 1)).symm
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, padId, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [h3i, h3j]; rfl
      · have h1j : e1.symm j = Sum.inr ⟨j.val - 3, by omega⟩ := by
          apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]; simp
  · have h2i : e2.symm i = Sum.inr ⟨i.val - 2, by omega⟩ := by
      apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
    by_cases hi2 : i.val = 2
    · have h1i : e1.symm i = Sum.inl ⟨2, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
      have h3i : (finSumFinEquiv (m := 2) (n := 1)).symm (⟨2, by omega⟩ : Fin 3) = Sum.inr (0 : Fin 1) :=
        (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (finSumFinEquiv_apply_right (0 : Fin 1)).symm
      by_cases hj : j.val < 2
      · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
        have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
        have h3j : (finSumFinEquiv (m := 2) (n := 1)).symm ⟨j.val, by omega⟩ = Sum.inl ⟨j.val, hj⟩ :=
          (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (by rw [finSumFinEquiv_apply_left]; rfl)
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, padId, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [h3i, h3j]; rfl
      · have h2j : e2.symm j = Sum.inr ⟨j.val - 2, by omega⟩ := by
          apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
        by_cases hj2 : j.val = 2
        · have h1j : e1.symm j = Sum.inl ⟨2, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have h3j : (finSumFinEquiv (m := 2) (n := 1)).symm (⟨2, by omega⟩ : Fin 3) = Sum.inr (0 : Fin 1) :=
            (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (finSumFinEquiv_apply_right (0 : Fin 1)).symm
          have hEq : (⟨i.val - 2, by omega⟩ : Fin (N - 2)) = ⟨j.val - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, padId, Matrix.reindex_apply,
            Matrix.submatrix_apply, Matrix.one_apply, hEq, ↓reduceIte]
          rw [h3i]; simp
        · have h1j : e1.symm j = Sum.inr ⟨j.val - 3, by omega⟩ := by
            apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hne : (⟨i.val - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨j.val - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [hne]
    · have h1i : e1.symm i = Sum.inr ⟨i.val - 3, by omega⟩ := by
        apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
      by_cases hj : j.val < 2
      · have h1j : e1.symm j = Sum.inl ⟨j.val, by omega⟩ := by apply e1.injective; simp [e1]
        have h2j : e2.symm j = Sum.inl ⟨j.val, hj⟩ := by apply e2.injective; simp [e2]
        change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
            Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
        rw [h1i, h1j, h2i, h2j]; simp
      · have h2j : e2.symm j = Sum.inr ⟨j.val - 2, by omega⟩ := by
          apply e2.injective; simp [e2]; exact Fin.ext (by simp; omega)
        by_cases hj2 : j.val = 2
        · have h1j : e1.symm j = Sum.inl ⟨2, by omega⟩ := by apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hne : (⟨i.val - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨j.val - 2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [hne]
        · have h1j : e1.symm j = Sum.inr ⟨j.val - 3, by omega⟩ := by
            apply e1.injective; simp [e1]; exact Fin.ext (by simp; omega)
          have hiff : (⟨i.val - 3, by omega⟩ : Fin (N - 3)) = ⟨j.val - 3, by omega⟩ ↔
              (⟨i.val - 2, by omega⟩ : Fin (N - 2)) = ⟨j.val - 2, by omega⟩ := by
            constructor <;> (intro h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by dsimp; omega))
          change Matrix.fromBlocks (padId (k := 1) _) 0 0 1 (e1.symm i) (e1.symm j) =
              Matrix.fromBlocks _ 0 0 1 (e2.symm i) (e2.symm j)
          rw [h1i, h1j, h2i, h2j]; simp [Matrix.one_apply, hiff]

set_option maxHeartbeats 1200000 in
/-- Main quantitative theorem for the nontrivial negative-determinant normal form
`B = !![a + e, m; n, -e]` (`a, e, m, n ≥ 1`): produces an explicit 3-vertex delay graph `W`
whose shared destination-suffix expansion `expandMat W` is primitive, strongly shift equivalent
over `ℤ` to `B`, and has order at most `9 L + 27`. -/
private lemma quadratic_negative_det_realization {a e m n : ℤ}
    (ha : 1 ≤ a) (he : 1 ≤ e) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![a + e, m; n, -e]
    let b : ℤ := e * (a + e) + m * n
    let L : ℕ := 4 + Nat.ceil ((1 + Real.sqrt (b : ℝ) / (a : ℝ)) * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12))
    ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ),
      N ≤ 9 * L + 27 ∧ IsPrimitiveInt A ∧ StrongShiftEquivalent A B := by
  intro B b L
  have hb_ge3 : 3 ≤ b := by dsimp [b]; nlinarith
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hbR : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_ge3
  have hL_ge4 : 4 ≤ L := by dsimp [L]; omega
  let p : ℤ[X] := 1 - Polynomial.C a * Polynomial.X - Polynomial.C b * Polynomial.X ^ 2
  let h : ℤ[X] := Polynomial.C a * Polynomial.X + Polynomial.C (b - 1) * Polynomial.X ^ 2
  let D : ℤ[X] := 1 - h
  have hD_eq : D = 1 - Polynomial.C a * Polynomial.X - Polynomial.C (b - 1) * Polynomial.X ^ 2 := by
    dsimp [D, h]; ring
  have hD_eval0 : D.eval 0 = 1 := by simp [D, h]
  let μ : ℝ := ((a : ℝ) + Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1))) / 2
  let δ : ℝ := μ⁻¹
  let κ : ℝ := (e : ℝ) / μ
  have hdisc_pos : 0 < (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) := by nlinarith
  have hμ_ge_ae : (a : ℝ) + (e : ℝ) ≤ μ := by
    have h1 : (e : ℝ) * ((a : ℝ) + (e : ℝ)) ≤ (b : ℝ) - 1 := by
      have : e * (a + e) ≤ b - 1 := by dsimp [b]; nlinarith
      exact_mod_cast this
    have h2 : ((a : ℝ) + 2 * (e : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) := by nlinarith
    have h3 : (a : ℝ) + 2 * (e : ℝ) ≤ Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) :=
      (Real.le_sqrt (by linarith) (le_of_lt hdisc_pos)).mpr h2
    dsimp [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hδ_pos : 0 < δ := inv_pos.mpr hμ_pos
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]; rw [inv_le_comm₀ hμ_pos (by norm_num)]; linarith
  have ha_le_b2 : a ≤ b - 2 := by dsimp [b]; nlinarith
  have hμ_le_b : μ ≤ (b : ℝ) := by
    have haR_le : (a : ℝ) ≤ (b : ℝ) - 2 := by exact_mod_cast ha_le_b2
    have h1 : (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) ≤ (2 * (b : ℝ) - (a : ℝ)) ^ 2 := by nlinarith
    have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ≤ 2 * (b : ℝ) - (a : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by linarith, h1⟩
    dsimp [μ]; linarith
  have hμ_le_a_sqrtb : μ ≤ (a : ℝ) + Real.sqrt (b : ℝ) := by
    have h1 : (a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1) ≤ ((a : ℝ) + 2 * Real.sqrt (b : ℝ)) ^ 2 := by
      have hsb : Real.sqrt (b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (by linarith)
      have hsb_nn : 0 ≤ Real.sqrt (b : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have h2 : Real.sqrt ((a : ℝ) ^ 2 + 4 * ((b : ℝ) - 1)) ≤ (a : ℝ) + 2 * Real.sqrt (b : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    dsimp [μ]; linarith
  have hκ_pos : 0 < κ := div_pos (by linarith) hμ_pos
  have hκ_lt1 : κ < 1 := (div_lt_one hμ_pos).mpr (by linarith)
  have h1_sub_κ_inv : (1 - κ)⁻¹ ≤ 1 + Real.sqrt (b : ℝ) / (a : ℝ) := by
    have h1 : 1 - κ = (μ - (e : ℝ)) / μ := by dsimp [κ]; field_simp [ne_of_gt hμ_pos]
    rw [h1, inv_div]
    have h2 : μ / (μ - (e : ℝ)) ≤ μ / (a : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hμ_pos) (by linarith) (by linarith)
    have h3 : μ / (a : ℝ) ≤ 1 + Real.sqrt (b : ℝ) / (a : ℝ) := by
      have : ((a : ℝ) + Real.sqrt (b : ℝ)) / (a : ℝ) = 1 + Real.sqrt (b : ℝ) / (a : ℝ) := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < (a : ℝ))]
      rw [← this]; exact div_le_div_of_nonneg_right hμ_le_a_sqrtb (by linarith)
    linarith
  have hκ_pow_lt : κ ^ L < ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ := by
    let C_exp : ℝ := 1 + Real.sqrt (b : ℝ) / (a : ℝ)
    have hC_pos : 0 < C_exp := by dsimp [C_exp]; positivity
    have hκ_le_exp : κ ≤ Real.exp (-(1 / C_exp)) := by
      have h2 : 1 / C_exp ≤ 1 - κ := by
        rw [one_div]; exact (inv_le_comm₀ (by linarith : (0 : ℝ) < 1 - κ) hC_pos).mp h1_sub_κ_inv
      calc κ = -(1 - κ) + 1 := by ring
        _ ≤ Real.exp (-(1 - κ)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-(1 / C_exp)) := Real.exp_le_exp.mpr (by linarith)
    have hpow_le : κ ^ L ≤ Real.exp (-(L : ℝ) / C_exp) := by
      calc κ ^ L ≤ (Real.exp (-(1 / C_exp))) ^ L := pow_le_pow_left₀ (le_of_lt hκ_pos) hκ_le_exp L
        _ = Real.exp ((L : ℝ) * (-(1 / C_exp))) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp (-(L : ℝ) / C_exp) := by congr 1; ring
    have hL_gt : C_exp * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12) < (L : ℝ) := by
      have hceil : C_exp * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12) ≤
          (Nat.ceil (C_exp * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)) : ℝ) := Nat.le_ceil _
      have hL_cast : (L : ℝ) = 4 + (Nat.ceil (C_exp * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)) : ℝ) := by
        dsimp [L, C_exp]; push_cast; rfl
      linarith
    have hneg_lt : -(L : ℝ) / C_exp < -Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12) := by
      rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hC_pos]; linarith
    have hexp_lt : Real.exp (-(L : ℝ) / C_exp) < ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ := by
      calc Real.exp (-(L : ℝ) / C_exp) < Real.exp (-Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)) :=
            Real.exp_lt_exp.mpr hneg_lt
        _ = (Real.exp (Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)))⁻¹ := Real.exp_neg _
        _ = ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ := by rw [Real.exp_log (by positivity)]
    linarith
  let E6 : Matrix (Fin 2) (Fin 2) ℤ[X] := 1 - (Polynomial.X : ℤ[X]) • B.map Polynomial.C
  let i2r : ℤ[X] →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom (Int.castRingHom ℝ))
  let psI2R : PowerSeries ℤ →+* PowerSeries ℝ := PowerSeries.map (Int.castRingHom ℝ)
  have hi2r_eq : ∀ f : ℤ[X], i2r f = psI2R (f : PowerSeries ℤ) := fun f => by
    ext j; simp [i2r, psI2R, Polynomial.coeff_coe]
  have hi2r_coeff : ∀ (f : ℤ[X]) (j : ℕ), PowerSeries.coeff j (i2r f) = (f.coeff j : ℝ) := fun f j => by
    simp [i2r, Polynomial.coeff_coe]
  let H_mat : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := Matrix.diagonal ![i2r p, 1]
  rcases quad_PL_approx ha he hm hn L hL_ge4 with ⟨L_elem, R_elem, P_L, hL_elem, hR_elem, hPL_def, hdeg_PL, hwn_PL_has, hwn_PL_le, hjet_PL⟩
  have hwn_PL_diff : (∀ i j, HasWeightedNorm δ ((P_L.map i2r - H_mat) i j)) ∧
      matWeightedNorm δ (P_L.map i2r - H_mat) ≤ 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L := ⟨hwn_PL_has, hwn_PL_le⟩
  have hmat_deg_mul : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ[X]} {d₁ d₂ : ℕ},
      (∀ i j, (M₁ i j).natDegree ≤ d₁) → (∀ i j, (M₂ i j).natDegree ≤ d₂) →
      ∀ i j, ((M₁ * M₂) i j).natDegree ≤ d₁ + d₂ := by
    intro M₁ M₂ d₁ d₂ h1 h2 i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (h1 i 0) (h2 0 j)))
      (le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (h1 i 1) (h2 1 j))))
  have hwn_poly : ∀ (f : ℤ[X]), HasWeightedNorm δ (i2r f) ∧
      weightedNorm δ (i2r f) = ∑ j ∈ Finset.range (f.natDegree + 1), |(f.coeff j : ℝ)| * δ ^ j := by
    intro f
    have hsupp : ∀ j ∉ Finset.range (f.natDegree + 1), |PowerSeries.coeff j (i2r f)| * δ ^ j = 0 := by
      intro j hj
      rw [hi2r_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := Finset.mem_range.not.mp hj; omega)]
      simp
    refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
    dsimp [weightedNorm]; rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun j _ => by rw [hi2r_coeff]
  have hmwn_mul : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)} {B₁ B₂ : ℝ},
      0 ≤ B₁ → 0 ≤ B₂ →
      (∀ i j, HasWeightedNorm δ (M₁ i j)) → matWeightedNorm δ M₁ ≤ B₁ →
      (∀ i j, HasWeightedNorm δ (M₂ i j)) → matWeightedNorm δ M₂ ≤ B₂ →
      (∀ i j, HasWeightedNorm δ ((M₁ * M₂) i j)) ∧ matWeightedNorm δ (M₁ * M₂) ≤ B₁ * B₂ := by
    intro M₁ M₂ B₁ B₂ hB₁ hB₂ h1 hle1 h2 hle2
    refine ⟨hasMatWeightedNorm_mul (le_of_lt hδ_pos) h1 h2,
      le_trans (matWeightedNorm_mul_le (le_of_lt hδ_pos) h1 h2)
        (mul_le_mul hle1 hle2 (matWeightedNorm_nonneg (le_of_lt hδ_pos) M₂) hB₁)⟩
  have hjet_mul_left : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)},
      (∀ i j k, k ≤ L → PowerSeries.coeff k (M₂ i j) = 0) →
      ∀ i j k, k ≤ L → PowerSeries.coeff k ((M₁ * M₂) i j) = 0 := by
    intro M₁ M₂ hM₂ i j k hk
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun x _ => by rw [hM₂ r j (k - x) (by omega), mul_zero]
  have hjet_mul_right : ∀ {M₁ M₂ : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)},
      (∀ i j k, k ≤ L → PowerSeries.coeff k (M₁ i j) = 0) →
      ∀ i j k, k ≤ L → PowerSeries.coeff k ((M₁ * M₂) i j) = 0 := by
    intro M₁ M₂ hM₁ i j k hk
    rw [Matrix.mul_apply, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_mul_range]
    refine Finset.sum_eq_zero fun x hx => by
      have hxle : x ≤ L := by have := Finset.mem_range.mp hx; omega
      rw [hM₁ i r x hxle, zero_mul]
  -- Now construct mixing matrix `T = !![1 - X, -1; X, 1]`, `K`, and verify positivity of `K`!
  let T : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1 - Polynomial.X, -1; Polynomial.X, 1]
  let T_inv : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, 1; -Polynomial.X, 1 - Polynomial.X]
  have hTT_inv : T * T_inv = 1 ∧ T_inv * T = 1 := by
    constructor <;> (funext i j; fin_cases i <;> fin_cases j <;>
      simp [T, T_inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  have hT_elem : IsElemPoly T := by
    -- `T = E₁₂(-1) * E₂₁(X)`!
    have hfac : T = Matrix.transvection 0 1 (-1) * Matrix.transvection 1 0 Polynomial.X := by
      funext i j; fin_cases i <;> fin_cases j <;>
        (simp [T, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    rw [hfac]; exact IsElemPoly.mul (IsElemPoly.transv 0 1 (by decide) (-1)) (IsElemPoly.transv 1 0 (by decide) Polynomial.X)
  have hTi_elem : IsElemPoly T_inv := by
    have hfac : T_inv = Matrix.transvection 1 0 (-Polynomial.X) * Matrix.transvection 0 1 1 := by
      funext i j; fin_cases i <;> fin_cases j <;>
        (simp [T_inv, Matrix.transvection, Matrix.single, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
    rw [hfac]; exact IsElemPoly.mul (IsElemPoly.transv 1 0 (by decide) (-Polynomial.X)) (IsElemPoly.transv 0 1 (by decide) 1)
  let coePSZ : ℤ[X] →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  let K_mat : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
    1 - T.map coePSZ * P_L.map coePSZ * Matrix.diagonal ![polyInvOne D, 1] * T_inv.map coePSZ
  -- Ideal limit `K_ideal = 1 - T * diag(p, 1) * diag(D⁻¹, 1) * T⁻¹ = v * (X² / D) * (1, 1)`.
  let K_ideal : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ) :=
    Matrix.of fun i _ =>
      if i = 0 then (PowerSeries.X : PowerSeries ℤ) ^ 2 +
        ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ) * polyInvOne D
      else (PowerSeries.X : PowerSeries ℤ) ^ 3 * polyInvOne D
  have hK_diff_R : K_mat.map psI2R - K_ideal.map psI2R =
      -(T.map i2r * (P_L.map i2r - H_mat) * Matrix.diagonal ![psI2R (polyInvOne D), 1] * T_inv.map i2r) := by
    have hideal_eq : K_ideal = 1 - T.map coePSZ * Matrix.diagonal ![(p : PowerSeries ℤ), 1] *
        Matrix.diagonal ![polyInvOne D, 1] * T_inv.map coePSZ := by
      -- Multiply by `T` on right and verify entrywise!
      have hDp : (D : PowerSeries ℤ) - (p : PowerSeries ℤ) = (PowerSeries.X : PowerSeries ℤ) ^ 2 := by
        have hpoly : D - p = Polynomial.X ^ 2 := by simp only [D, h, p, map_sub, map_one]; ring
        have := congrArg coePSZ hpoly
        simpa only [coePSZ, map_sub, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using this
      have h1_pD : 1 - (p : PowerSeries ℤ) * polyInvOne D = (PowerSeries.X : PowerSeries ℤ) ^ 2 * polyInvOne D := by
        calc 1 - (p : PowerSeries ℤ) * polyInvOne D
            = (D : PowerSeries ℤ) * polyInvOne D - (p : PowerSeries ℤ) * polyInvOne D := by
                rw [poly_mul_polyInvOne hD_eval0]
          _ = ((D : PowerSeries ℤ) - (p : PowerSeries ℤ)) * polyInvOne D := by ring
          _ = (PowerSeries.X : PowerSeries ℤ) ^ 2 * polyInvOne D := by rw [hDp]
      have h1X_U : (1 - (PowerSeries.X : PowerSeries ℤ)) * ((PowerSeries.X : PowerSeries ℤ) ^ 2 * polyInvOne D) =
          (PowerSeries.X : PowerSeries ℤ) ^ 2 +
          ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ) *
            polyInvOne D := by
        have hpoly : (1 - Polynomial.X) * Polynomial.X ^ 2 - Polynomial.X ^ 2 * D =
            Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 := by
          dsimp [D, h]; simp only [map_sub, map_one]; ring
        have hps : (1 - (PowerSeries.X : PowerSeries ℤ)) * (PowerSeries.X : PowerSeries ℤ) ^ 2 -
            (PowerSeries.X : PowerSeries ℤ) ^ 2 * (D : PowerSeries ℤ) =
            ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ) := by
          have := congrArg coePSZ hpoly
          simpa only [coePSZ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
            Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X] using this
        calc (1 - (PowerSeries.X : PowerSeries ℤ)) * ((PowerSeries.X : PowerSeries ℤ) ^ 2 * polyInvOne D)
            = ((1 - (PowerSeries.X : PowerSeries ℤ)) * (PowerSeries.X : PowerSeries ℤ) ^ 2) * polyInvOne D := by ring
          _ = ((PowerSeries.X : PowerSeries ℤ) ^ 2 * (D : PowerSeries ℤ) +
                ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ)) *
                polyInvOne D := by linear_combination polyInvOne D * hps
          _ = (PowerSeries.X : PowerSeries ℤ) ^ 2 * ((D : PowerSeries ℤ) * polyInvOne D) +
                ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ) *
                polyInvOne D := by ring
          _ = _ := by rw [poly_mul_polyInvOne hD_eval0, mul_one]
      have hTm : T.map coePSZ = !![1 - (PowerSeries.X : PowerSeries ℤ), -1; (PowerSeries.X : PowerSeries ℤ), 1] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [T, coePSZ, Polynomial.coe_X]
      have hTim : T_inv.map coePSZ = !![1, 1; -(PowerSeries.X : PowerSeries ℤ), 1 - (PowerSeries.X : PowerSeries ℤ)] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [T_inv, coePSZ, Polynomial.coe_X]
      have hdiag_prod : (Matrix.diagonal ![(p : PowerSeries ℤ), 1] : Matrix (Fin 2) (Fin 2) (PowerSeries ℤ)) *
          Matrix.diagonal ![polyInvOne D, 1] = !![(p : PowerSeries ℤ) * polyInvOne D, 0; 0, 1] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [Matrix.mul_assoc (T.map coePSZ), hdiag_prod, hTm, hTim]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      funext i j; fin_cases i <;> fin_cases j <;>
        simp only [K_ideal, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ↓reduceIte, Fin.zero_ne_one, h10, one_mul, mul_one, mul_zero, add_zero, zero_add]
      · linear_combination -(1 - (PowerSeries.X : PowerSeries ℤ)) * h1_pD - h1X_U
      · linear_combination -(1 - (PowerSeries.X : PowerSeries ℤ)) * h1_pD - h1X_U
      · linear_combination -(PowerSeries.X : PowerSeries ℤ) * h1_pD
      · linear_combination -(PowerSeries.X : PowerSeries ℤ) * h1_pD
    have hK_map : K_mat.map psI2R = 1 - T.map i2r * P_L.map i2r *
        Matrix.diagonal ![psI2R (polyInvOne D), 1] * T_inv.map i2r := by
      dsimp [K_mat]
      change psI2R.mapMatrix _ = _
      simp only [map_sub, map_one, map_mul]
      have hTi : psI2R.mapMatrix (T.map coePSZ) = T.map i2r := by funext i j; simp [hi2r_eq, coePSZ]
      have hTi2 : psI2R.mapMatrix (T_inv.map coePSZ) = T_inv.map i2r := by funext i j; simp [hi2r_eq, coePSZ]
      have hPLi : psI2R.mapMatrix (P_L.map coePSZ) = P_L.map i2r := by funext i j; simp [hi2r_eq, coePSZ]
      have hDi : psI2R.mapMatrix (Matrix.diagonal ![polyInvOne D, 1]) = Matrix.diagonal ![psI2R (polyInvOne D), 1] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hTi, hTi2, hPLi, hDi]
    have hKi_map : K_ideal.map psI2R = 1 - T.map i2r * H_mat *
        Matrix.diagonal ![psI2R (polyInvOne D), 1] * T_inv.map i2r := by
      rw [hideal_eq]
      change psI2R.mapMatrix _ = _
      simp only [map_sub, map_one, map_mul]
      have hTi : psI2R.mapMatrix (T.map coePSZ) = T.map i2r := by funext i j; simp [hi2r_eq, coePSZ]
      have hTi2 : psI2R.mapMatrix (T_inv.map coePSZ) = T_inv.map i2r := by funext i j; simp [hi2r_eq, coePSZ]
      have hHi : psI2R.mapMatrix (Matrix.diagonal ![(p : PowerSeries ℤ), 1]) = H_mat := by
        funext i j; fin_cases i <;> fin_cases j <;> simp [H_mat, hi2r_eq]
      have hDi : psI2R.mapMatrix (Matrix.diagonal ![polyInvOne D, 1]) = Matrix.diagonal ![psI2R (polyInvOne D), 1] := by
        funext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hTi, hTi2, hHi, hDi]
    rw [hK_map, hKi_map]
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  -- Exact coefficient lower bound on `K_ideal` and upper bound on `K_mat - K_ideal`!
  have hrec_all := quad_den_inv_recurrence ha hb_ge3
  dsimp only at hrec_all
  rw [← hD_eq] at hrec_all
  rcases hrec_all with ⟨hg0, hg1, hg_rec, hg_nn, _, hg_le, hg_ge⟩
  -- Weighted norm of `T.map i2r` and `T_inv.map i2r` is `≤ 4`!
  have hwn_T : (∀ i j, HasWeightedNorm δ (T.map i2r i j)) ∧ matWeightedNorm δ (T.map i2r) ≤ 4 := by
    refine ⟨fun i j => (hwn_poly (T i j)).1, ?_⟩
    have hle1 : weightedNorm δ (i2r (1 - Polynomial.X)) ≤ 1 + δ := by
      rw [(hwn_poly _).2]
      have hdeg : (1 - Polynomial.X : ℤ[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      calc ∑ j ∈ Finset.range ((1 - Polynomial.X : ℤ[X]).natDegree + 1), _
          ≤ ∑ j ∈ Finset.range 2, |((1 - Polynomial.X : ℤ[X]).coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hdeg)) fun _ _ _ => by positivity
        _ = 1 + δ := by simp [Finset.sum_range_succ, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    have hleX : weightedNorm δ (i2r Polynomial.X) = δ := by
      rw [(hwn_poly _).2, Polynomial.natDegree_X]; simp [Finset.sum_range_succ]
    have hle1c : weightedNorm δ (i2r 1) = 1 := by
      rw [(hwn_poly _).2, Polynomial.natDegree_one]; simp
    have hlen1 : weightedNorm δ (i2r (-1)) = 1 := by
      rw [(hwn_poly _).2, Polynomial.natDegree_neg, Polynomial.natDegree_one]; simp
    dsimp [matWeightedNorm, T]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hleX, hle1c, hlen1]
    linarith [hδ_le_half]
  have hwn_Ti : (∀ i j, HasWeightedNorm δ (T_inv.map i2r i j)) ∧ matWeightedNorm δ (T_inv.map i2r) ≤ 4 := by
    refine ⟨fun i j => (hwn_poly (T_inv i j)).1, ?_⟩
    have hle1 : weightedNorm δ (i2r (1 - Polynomial.X)) ≤ 1 + δ := by
      rw [(hwn_poly _).2]
      have hdeg : (1 - Polynomial.X : ℤ[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      calc ∑ j ∈ Finset.range ((1 - Polynomial.X : ℤ[X]).natDegree + 1), _
          ≤ ∑ j ∈ Finset.range 2, |((1 - Polynomial.X : ℤ[X]).coeff j : ℝ)| * δ ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hdeg)) fun _ _ _ => by positivity
        _ = 1 + δ := by simp [Finset.sum_range_succ, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]
    have hlenX : weightedNorm δ (i2r (-Polynomial.X)) = δ := by
      rw [(hwn_poly _).2, Polynomial.natDegree_neg, Polynomial.natDegree_X]; simp [Finset.sum_range_succ]
    have hle1c : weightedNorm δ (i2r 1) = 1 := by
      rw [(hwn_poly _).2, Polynomial.natDegree_one]; simp
    dsimp [matWeightedNorm, T_inv]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hlenX, hle1c]
    linarith [hδ_le_half]
  -- Pointwise error bound `|(K_mat i k).coeff j - (K_ideal i k).coeff j| < μ^j / (4 b^5)` for ALL `j`,
  -- AND exact equality `(K_mat i k).coeff j = (K_ideal i k).coeff j` for all `j ≤ L`!
  let M_err : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ) := T.map i2r * (P_L.map i2r - H_mat)
  have hwn_Merr : (∀ i j, HasWeightedNorm δ (M_err i j)) ∧ matWeightedNorm δ M_err ≤ 4 * (3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L) :=
    hmwn_mul (by norm_num) (by positivity) hwn_T.1 hwn_T.2 hwn_PL_diff.1 hwn_PL_diff.2
  have hK_jet : ∀ i k j, j ≤ L → PowerSeries.coeff j (K_mat i k) = PowerSeries.coeff j (K_ideal i k) := by
    intro i k j hj
    have hR : PowerSeries.coeff j ((K_mat.map psI2R - K_ideal.map psI2R) i k) = 0 := by
      rw [hK_diff_R, Matrix.neg_apply, map_neg, neg_eq_zero]
      exact hjet_mul_right (hjet_mul_right (hjet_mul_left hjet_PL)) i k j hj
    simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, psI2R, PowerSeries.coeff_map] at hR
    have hsub0 : ((PowerSeries.coeff j (K_mat i k) : ℤ) : ℝ) = ((PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ) :=
      sub_eq_zero.mp hR
    exact_mod_cast hsub0
  have hK_err_bound : ∀ i k j,
      |((PowerSeries.coeff j (K_mat i k) - PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ)| <
        μ ^ j / (4 * (b : ℝ) ^ 5) := by
    intro i k j
    have hR_eq : ((PowerSeries.coeff j (K_mat i k) - PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ) =
        PowerSeries.coeff j ((K_mat.map psI2R - K_ideal.map psI2R) i k) := by
      simp [psI2R]
    rw [hR_eq, hK_diff_R, Matrix.neg_apply, map_neg, abs_neg]
    -- Expand `(M_err * diag(D⁻¹, 1) * T_inv) i k = ∑ r, (M_err i r * diag_r) * T_inv r k`,
    -- and note `|(f * g).coeff j| ≤ μ^j * weightedNorm δ f` whenever `|g.coeff s| ≤ μ^s`!
    have hconv_mu : ∀ {f g : PowerSeries ℝ}, HasWeightedNorm δ f → (∀ s, |PowerSeries.coeff s g| ≤ μ ^ s) →
        |PowerSeries.coeff j (f * g)| ≤ μ ^ j * weightedNorm δ f := by
      intro f g hf hg
      rw [coeff_mul_range]
      calc |∑ x ∈ Finset.range (j + 1), PowerSeries.coeff x f * PowerSeries.coeff (j - x) g|
          ≤ ∑ x ∈ Finset.range (j + 1), |PowerSeries.coeff x f * PowerSeries.coeff (j - x) g| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ Finset.range (j + 1), |PowerSeries.coeff x f| * μ ^ (j - x) := by
            refine Finset.sum_le_sum fun x _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)
        _ = μ ^ j * ∑ x ∈ Finset.range (j + 1), |PowerSeries.coeff x f| * δ ^ x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
            have hxj : x ≤ j := by have := Finset.mem_range.mp hx; omega
            have hpow : μ ^ j * δ ^ x = μ ^ (j - x) := by
              dsimp [δ]; rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero x (ne_of_gt hμ_pos)),
                ← pow_add, Nat.sub_add_cancel hxj]
            linear_combination |PowerSeries.coeff x f| * hpow.symm
        _ ≤ μ ^ j * weightedNorm δ f :=
            mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hδ_pos) _))
              (pow_nonneg (le_of_lt hμ_pos) j)
    have hdiag_le : ∀ r : Fin 2, ∀ s : ℕ,
        |PowerSeries.coeff s ((Matrix.diagonal ![psI2R (polyInvOne D), 1] : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)) r r)| ≤ μ ^ s := by
      intro r s; fin_cases r
      · simp only [Matrix.diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, psI2R, PowerSeries.coeff_map,
          Int.coe_castRingHom]
        rw [abs_of_nonneg (by exact_mod_cast hg_nn s)]; exact hg_le s
      · simp only [Matrix.diagonal_apply_eq, Fin.mk_one, Matrix.cons_val_one]
        by_cases hs : s = 0
        · subst hs; simp
        · simp [hs]; exact pow_nonneg (le_of_lt hμ_pos) s
    -- Rewrite `(M_err * diag * T_inv) i k = ∑ r, (M_err i r * T_inv r k) * diag r r` (by commutativity of `PowerSeries ℝ`)!
    have hrearr : (M_err * Matrix.diagonal ![psI2R (polyInvOne D), 1] * T_inv.map i2r) i k =
        ∑ r : Fin 2, (M_err i r * T_inv.map i2r r k) *
          (Matrix.diagonal ![psI2R (polyInvOne D), 1] : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)) r r := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => by rw [Matrix.mul_diagonal, Matrix.diagonal_apply_eq]; ring
    rw [hrearr, map_sum]
    have hle_sum : |∑ r : Fin 2, PowerSeries.coeff j ((M_err i r * T_inv.map i2r r k) *
        (Matrix.diagonal ![psI2R (polyInvOne D), 1] : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)) r r)| ≤
        μ ^ j * (matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r)) := by
      calc |∑ r : Fin 2, _|
          ≤ ∑ r : Fin 2, |PowerSeries.coeff j ((M_err i r * T_inv.map i2r r k) *
              (Matrix.diagonal ![psI2R (polyInvOne D), 1] : Matrix (Fin 2) (Fin 2) (PowerSeries ℝ)) r r)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 2, μ ^ j * weightedNorm δ (M_err i r * T_inv.map i2r r k) := by
            refine Finset.sum_le_sum fun r _ =>
              hconv_mu (hasWeightedNorm_mul (le_of_lt hδ_pos) (hwn_Merr.1 i r) (hwn_Ti.1 r k)) (hdiag_le r)
        _ ≤ ∑ r : Fin 2, μ ^ j * (weightedNorm δ (M_err i r) * weightedNorm δ (T_inv.map i2r r k)) := by
            refine Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (weightedNorm_mul_le (le_of_lt hδ_pos) (hwn_Merr.1 i r) (hwn_Ti.1 r k))
                (pow_nonneg (le_of_lt hμ_pos) j)
        _ = μ ^ j * ∑ r : Fin 2, weightedNorm δ (M_err i r) * weightedNorm δ (T_inv.map i2r r k) := by
            rw [← Finset.mul_sum]
        _ ≤ μ ^ j * (matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hμ_pos) j)
            have hwn_nn : ∀ g : PowerSeries ℝ, 0 ≤ weightedNorm δ g := fun g =>
              tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hδ_pos) _)
            have h1 : ∀ r : Fin 2, weightedNorm δ (M_err i r) ≤ matWeightedNorm δ M_err := fun r => by
              dsimp [matWeightedNorm]
              calc weightedNorm δ (M_err i r)
                  ≤ ∑ c : Fin 2, weightedNorm δ (M_err i c) :=
                    Finset.single_le_sum (fun c _ => hwn_nn _) (Finset.mem_univ r)
                _ ≤ ∑ a : Fin 2, ∑ c : Fin 2, weightedNorm δ (M_err a c) :=
                    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun c _ => hwn_nn _) (Finset.mem_univ i)
            have h2 : ∑ r : Fin 2, weightedNorm δ (T_inv.map i2r r k) ≤ matWeightedNorm δ (T_inv.map i2r) := by
              dsimp [matWeightedNorm]
              refine Finset.sum_le_sum fun r _ =>
                Finset.single_le_sum (fun c _ => hwn_nn (T_inv.map i2r r c)) (Finset.mem_univ k)
            calc ∑ r : Fin 2, weightedNorm δ (M_err i r) * weightedNorm δ (T_inv.map i2r r k)
                ≤ ∑ r : Fin 2, matWeightedNorm δ M_err * weightedNorm δ (T_inv.map i2r r k) :=
                  Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (h1 r) (hwn_nn _)
              _ = matWeightedNorm δ M_err * ∑ r : Fin 2, weightedNorm δ (T_inv.map i2r r k) := by rw [← Finset.mul_sum]
              _ ≤ matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r) :=
                  mul_le_mul_of_nonneg_left h2 (matWeightedNorm_nonneg (le_of_lt hδ_pos) M_err)
    have hprod_bound : matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r) < 1 / (4 * (b : ℝ) ^ 5) := by
      have h1 : matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r) ≤
          16 * 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L := by
        calc matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r)
            ≤ (4 * (3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L)) * 4 :=
              mul_le_mul hwn_Merr.2 hwn_Ti.2 (matWeightedNorm_nonneg (le_of_lt hδ_pos) _) (by positivity)
          _ = 16 * 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L := by ring
      have h2 : 16 * 3 ^ 7 * (b : ℝ) ^ 7 * κ ^ L < 16 * 3 ^ 7 * (b : ℝ) ^ 7 * ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ :=
        mul_lt_mul_of_pos_left hκ_pow_lt (by positivity)
      have h3 : 16 * 3 ^ 7 * (b : ℝ) ^ 7 * ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ < 1 / (4 * (b : ℝ) ^ 5) := by
        have hbne : (b : ℝ) ≠ 0 := by linarith
        have hsimp : 16 * 3 ^ 7 * (b : ℝ) ^ 7 * ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12)⁻¹ =
            (16 * 3 ^ 7 / (2 : ℝ) ^ 18) * (1 / (b : ℝ) ^ 5) := by field_simp [hbne]
        rw [hsimp]
        have hnum : (16 * 3 ^ 7 / (2 : ℝ) ^ 18 : ℝ) < 1 / 4 := by norm_num
        have hpos5 : (0 : ℝ) < 1 / (b : ℝ) ^ 5 := by positivity
        calc (16 * 3 ^ 7 / (2 : ℝ) ^ 18 : ℝ) * (1 / (b : ℝ) ^ 5)
            < (1 / 4 : ℝ) * (1 / (b : ℝ) ^ 5) := mul_lt_mul_of_pos_right hnum hpos5
          _ = 1 / (4 * (b : ℝ) ^ 5) := by ring
      linarith
    exact lt_of_le_of_lt hle_sum (by
      calc μ ^ j * (matWeightedNorm δ M_err * matWeightedNorm δ (T_inv.map i2r))
          < μ ^ j * (1 / (4 * (b : ℝ) ^ 5)) := mul_lt_mul_of_pos_left hprod_bound (pow_pos hμ_pos j)
        _ = μ ^ j / (4 * (b : ℝ) ^ 5) := by ring)
  -- Nonnegativity of `K_ideal` for all `j`, and lower bound `≥ μ^j / (2 b^5)` for all `j ≥ 4`!
  have hK_ideal_0 : ∀ i k, PowerSeries.coeff 0 (K_ideal i k) = 0 := by
    intro i k; fin_cases i <;> simp [K_ideal]
  have hK_ideal_nn : ∀ i k j, 0 ≤ PowerSeries.coeff j (K_ideal i k) := by
    intro i k j; fin_cases i
    · dsimp [K_ideal]; rw [map_add, coeff_mul_range]
      have h1 : (0 : ℤ) ≤ PowerSeries.coeff j ((PowerSeries.X : PowerSeries ℤ) ^ 2) := by
        rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega
      have h2 : 0 ≤ ∑ x ∈ Finset.range (j + 1),
          PowerSeries.coeff x ((Polynomial.C (a - 1) * Polynomial.X ^ 3 + Polynomial.C (b - 1) * Polynomial.X ^ 4 : ℤ[X]) : PowerSeries ℤ) *
            PowerSeries.coeff (j - x) (polyInvOne D) := by
        refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (hg_nn (j - x))
        rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        split_ifs <;> omega
      omega
    · dsimp [K_ideal]; rw [coeff_mul_range]
      refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (hg_nn (j - x))
      rw [PowerSeries.coeff_X_pow]; split_ifs <;> omega
  have hK_ideal_ge : ∀ i k j, 4 ≤ j → μ ^ j / (2 * (b : ℝ) ^ 5) ≤ ((PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ) := by
    intro i k j hj4
    fin_cases i
    · have hcoeff : PowerSeries.coeff j (K_ideal 0 k) = (a - 1) * (polyInvOne D).coeff (j - 3) +
          (b - 1) * (polyInvOne D).coeff (j - 4) := by
        dsimp [K_ideal]; rw [map_add, PowerSeries.coeff_X_pow, if_neg (by omega), zero_add,
          coeff_mul_range]
        have hsub : ({3, 4} : Finset ℕ) ⊆ Finset.range (j + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by omega : (3 : ℕ) ≠ 4)]
          simp only [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ↓reduceIte, show (3 : ℕ) ≠ 4 by omega, show (4 : ℕ) ≠ 3 by omega, mul_one, mul_zero, add_zero, zero_add]
        · intro x _ hx
          have hx3 : x ≠ 3 := fun h => hx (by simp [h])
          have hx4 : x ≠ 4 := fun h => hx (by simp [h])
          rw [Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hx3, if_neg hx4]; simp
      change μ ^ j / (2 * (b : ℝ) ^ 5) ≤ ((PowerSeries.coeff j (K_ideal 0 k) : ℤ) : ℝ)
      rw [hcoeff]
      have hge1 : ((polyInvOne D).coeff (j - 4) : ℝ) ≤
          (((a - 1) * (polyInvOne D).coeff (j - 3) + (b - 1) * (polyInvOne D).coeff (j - 4) : ℤ) : ℝ) := by
        have : (polyInvOne D).coeff (j - 4) ≤ (a - 1) * (polyInvOne D).coeff (j - 3) + (b - 1) * (polyInvOne D).coeff (j - 4) := by
          nlinarith [hg_nn (j - 3), hg_nn (j - 4)]
        exact_mod_cast this
      have hμ_pow : μ ^ j / (2 * (b : ℝ) ^ 5) ≤ μ ^ (j - 4) / (2 * μ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : μ ^ j = μ ^ (j - 4) * μ ^ 4 := by rw [← pow_add, Nat.sub_add_cancel hj4]
        rw [hpow]
        have h5 : μ ^ 5 ≤ (b : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hμ_pos) hμ_le_b 5
        nlinarith [pow_pos hμ_pos (j - 4)]
      linarith [hg_ge (j - 4)]
    · have hcoeff : PowerSeries.coeff j (K_ideal 1 k) = (polyInvOne D).coeff (j - 3) := by
        dsimp [K_ideal]; rw [coeff_mul_range]
        rw [Finset.sum_eq_single 3]
        · simp [PowerSeries.coeff_X_pow]
        · intro x _ hx; simp [PowerSeries.coeff_X_pow, hx]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      change μ ^ j / (2 * (b : ℝ) ^ 5) ≤ ((PowerSeries.coeff j (K_ideal 1 k) : ℤ) : ℝ)
      rw [hcoeff]
      have hμ_pow : μ ^ j / (2 * (b : ℝ) ^ 5) ≤ μ ^ (j - 3) / (2 * μ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : μ ^ j = μ ^ (j - 3) * μ ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ j)]
        rw [hpow]
        have h4 : μ ^ 4 ≤ (b : ℝ) ^ 5 := by
          calc μ ^ 4 ≤ (b : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hμ_pos) hμ_le_b 4
            _ ≤ (b : ℝ) ^ 5 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < (b : ℝ)) 4]
        nlinarith [pow_pos hμ_pos (j - 3)]
      linarith [hg_ge (j - 3)]
  -- Conclude: `K_mat` has `coeff 0 = 0`, ALL coefficients `≥ 0`, and ALL coefficients for `j ≥ 4` STRICTLY POSITIVE!
  have hK_coeff0 : ∀ i k, PowerSeries.coeff 0 (K_mat i k) = 0 := fun i k => by
    rw [hK_jet i k 0 (by omega), hK_ideal_0 i k]
  have hK_nn : ∀ i k j, 0 ≤ PowerSeries.coeff j (K_mat i k) := fun i k j => by
    by_cases hj : j ≤ L
    · rw [hK_jet i k j hj]; exact hK_ideal_nn i k j
    · have hj4 : 4 ≤ j := by omega
      have h1 := hK_ideal_ge i k j hj4
      have h2 := hK_err_bound i k j
      have h3 := neg_abs_le ((PowerSeries.coeff j (K_mat i k) - PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ)
      have hpos : (0 : ℝ) < ((PowerSeries.coeff j (K_mat i k) : ℤ) : ℝ) := by
        have hhalf : μ ^ j / (2 * (b : ℝ) ^ 5) = 2 * (μ ^ j / (4 * (b : ℝ) ^ 5)) := by ring
        push_cast at h2 h3; linarith [div_pos (pow_pos hμ_pos j) (by positivity : (0 : ℝ) < 4 * (b : ℝ) ^ 5)]
      have : (0 : ℤ) < PowerSeries.coeff j (K_mat i k) := by exact_mod_cast hpos
      omega
  have hK_pos : ∀ i k j, 4 ≤ j → 0 < PowerSeries.coeff j (K_mat i k) := fun i k j hj4 => by
    have h1 := hK_ideal_ge i k j hj4
    have h2 := hK_err_bound i k j
    have h3 := neg_abs_le ((PowerSeries.coeff j (K_mat i k) - PowerSeries.coeff j (K_ideal i k) : ℤ) : ℝ)
    have hpos : (0 : ℝ) < ((PowerSeries.coeff j (K_mat i k) : ℤ) : ℝ) := by
      have hhalf : μ ^ j / (2 * (b : ℝ) ^ 5) = 2 * (μ ^ j / (4 * (b : ℝ) ^ 5)) := by ring
      push_cast at h2 h3; linarith [div_pos (pow_pos hμ_pos j) (by positivity : (0 : ℝ) < 4 * (b : ℝ) ^ 5)]
    exact_mod_cast hpos
  -- Build the 3-vertex delay graph `W_mat : Matrix (Fin 3) (Fin 3) ℤ[X]` with head cutoff `k = 3 * L + 8`!
  let N_poly : Matrix (Fin 2) (Fin 2) ℤ[X] :=
    D • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - T * P_L * Matrix.diagonal ![1, D] * T_inv
  have hDK_eq_N : ∀ i j : Fin 2, (D : PowerSeries ℤ) * K_mat i j = (N_poly i j : PowerSeries ℤ) := by
    have hmat : (D : PowerSeries ℤ) • K_mat = N_poly.map coePSZ := by
      have hD_diag : (D : PowerSeries ℤ) • (Matrix.diagonal ![polyInvOne D, (1 : PowerSeries ℤ)]) =
          Matrix.diagonal ![1, (D : PowerSeries ℤ)] := by
        funext i j; fin_cases i <;> fin_cases j <;>
          simp [poly_mul_polyInvOne hD_eval0]
      dsimp [K_mat, N_poly]
      have hstep : (D : PowerSeries ℤ) • (T.map coePSZ * P_L.map coePSZ *
            Matrix.diagonal ![polyInvOne D, (1 : PowerSeries ℤ)] * T_inv.map coePSZ) =
          T.map coePSZ * P_L.map coePSZ * Matrix.diagonal ![1, (D : PowerSeries ℤ)] * T_inv.map coePSZ := by
        calc (D : PowerSeries ℤ) • (T.map coePSZ * P_L.map coePSZ *
                Matrix.diagonal ![polyInvOne D, (1 : PowerSeries ℤ)] * T_inv.map coePSZ)
            = ((D : PowerSeries ℤ) • (T.map coePSZ * P_L.map coePSZ *
                Matrix.diagonal ![polyInvOne D, (1 : PowerSeries ℤ)])) * T_inv.map coePSZ := by rw [Matrix.smul_mul]
          _ = ((T.map coePSZ * P_L.map coePSZ) *
                ((D : PowerSeries ℤ) • Matrix.diagonal ![polyInvOne D, (1 : PowerSeries ℤ)])) * T_inv.map coePSZ := by rw [Matrix.mul_smul]
          _ = T.map coePSZ * P_L.map coePSZ * Matrix.diagonal ![1, (D : PowerSeries ℤ)] * T_inv.map coePSZ := by rw [hD_diag]
      rw [smul_sub, hstep]
      funext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.map_apply, map_sub, map_mul, coePSZ]
      congr 1
      · split_ifs <;> simp
      · have hprod : coePSZ.mapMatrix (T * P_L * Matrix.diagonal ![1, D] * T_inv) =
            T.map coePSZ * P_L.map coePSZ * Matrix.diagonal ![1, (D : PowerSeries ℤ)] * T_inv.map coePSZ := by
          simp only [map_mul]
          have hdm : coePSZ.mapMatrix (Matrix.diagonal ![(1 : ℤ[X]), D]) =
              Matrix.diagonal ![(1 : PowerSeries ℤ), (D : PowerSeries ℤ)] := by
            funext r c; fin_cases r <;> fin_cases c <;> simp [coePSZ]
          rw [hdm]; rfl
        exact (congrFun (congrFun hprod i) j).symm
    intro i j
    have := congrFun (congrFun hmat i) j
    simpa [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, coePSZ] using this
  -- Degree bound `deg (N_poly i j) ≤ 3 * L + 7`!
  have hdeg_D : D.natDegree ≤ 2 := by
    rw [hD_eq]; refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le
      (le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp))))
      (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])))
  have hdeg_T : ∀ i j, (T i j).natDegree ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp [T]
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    · simp
    · simp
    · simp
  have hdeg_Ti : ∀ i j, (T_inv i j).natDegree ≤ 1 := fun i j => by
    fin_cases i <;> fin_cases j <;> dsimp [T_inv]
    · simp
    · simp
    · simp
    · exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hdeg_diagD : ∀ i j, ((Matrix.diagonal ![(1 : ℤ[X]), D]) i j).natDegree ≤ 2 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [hdeg_D]
  have hdeg_N : ∀ i j, (N_poly i j).natDegree ≤ 3 * L + 7 := by
    have h1 := hmat_deg_mul hdeg_T hdeg_PL
    have h2 := hmat_deg_mul h1 hdeg_diagD
    have h3 := hmat_deg_mul h2 hdeg_Ti
    intro i j
    simp only [N_poly, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by have := h3 i j; omega))
    split_ifs
    · rw [mul_one]; omega
    · simp
  -- Row difference `K_mat i 1 - K_mat i 0` is a polynomial of degree `≤ 3 * L + 7`!
  have hrow_diff_poly : ∀ i : Fin 2, ∃ R_i : ℤ[X], R_i.natDegree ≤ 3 * L + 7 ∧
      K_mat i 1 - K_mat i 0 = (R_i : PowerSeries ℤ) := by
    intro i
    -- Because row 0 of `T_inv` is `(1, 1)`, the `polyInvOne D` column cancels in `K_mat i 1 - K_mat i 0`!
    let M_tp : Matrix (Fin 2) (Fin 2) ℤ[X] := T * P_L
    let R_i : ℤ[X] := (if i = 1 then 1 else 0) - (if i = 0 then 1 else 0) -
        M_tp i 1 * (T_inv 1 1 - T_inv 1 0)
    refine ⟨R_i, ?_, ?_⟩
    · have hMtp_deg : ∀ r c, (M_tp r c).natDegree ≤ 3 * L + 4 := fun r c => by dsimp [M_tp]; have := hmat_deg_mul hdeg_T hdeg_PL r c; omega
      have hd1 : (T_inv 1 1 - T_inv 1 0).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hdeg_Ti 1 1) (hdeg_Ti 1 0))
      have hd2 : (M_tp i 1 * (T_inv 1 1 - T_inv 1 0)).natDegree ≤ 3 * L + 5 :=
        le_trans Polynomial.natDegree_mul_le (by have := hMtp_deg i 1; omega)
      dsimp [R_i]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by split_ifs <;> simp) (by split_ifs <;> simp))
    · have hMtp_map : T.map coePSZ * P_L.map coePSZ = M_tp.map coePSZ := by
        dsimp [M_tp]; change coePSZ.mapMatrix T * coePSZ.mapMatrix P_L = coePSZ.mapMatrix (T * P_L); rw [map_mul]
      dsimp [K_mat, R_i]; rw [hMtp_map]
      simp only [Matrix.one_apply, Matrix.mul_apply,
        Matrix.map_apply, Fin.sum_univ_two,
        T_inv, coePSZ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_mul]
      fin_cases i <;> simp <;> ring
  -- Choose head cutoff `k = 3 * L + 8`!
  let k : ℕ := 3 * L + 8
  let C_mat : Matrix (Fin 2) (Fin 2) ℤ[X] := Matrix.of fun i j =>
    ∑ r ∈ Finset.range (k + 1), Polynomial.C (PowerSeries.coeff r (K_mat i j)) * Polynomial.X ^ r
  have hC_coeff : ∀ i j r, (C_mat i j).coeff r = if r ≤ k then PowerSeries.coeff r (K_mat i j) else 0 := by
    intro i j r; dsimp [C_mat, Matrix.of_apply]; rw [Polynomial.finsetSum_coeff]
    by_cases hr : r ≤ k
    · rw [if_pos hr, Finset.sum_eq_single r]
      · simp [Polynomial.coeff_X_pow]
      · intro s _ hsr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hsr), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hr]; refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ r := by have := Finset.mem_range.mp hs; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
  have hC_deg : ∀ i j, (C_mat i j).natDegree ≤ k := fun i j =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => by rw [hC_coeff, if_neg (by omega)]
  have hC_eval0 : ∀ i j, (C_mat i j).eval 0 = 0 := fun i j => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hC_coeff, if_pos (Nat.zero_le _), hK_coeff0]
  have hC_nn : ∀ i j r, 0 ≤ (C_mat i j).coeff r := fun i j r => by
    rw [hC_coeff]; split_ifs
    · exact hK_nn i j r
    · exact le_rfl
  -- Exact tail identity `N_poly i j - D * C_mat i j` is independent of `j`, divisible by `X`, with ALL coeffs `≥ 0`
  -- and strictly positive at `X^(k + 1)`!
  have htail_indep : ∀ i : Fin 2, N_poly i 1 - D * C_mat i 1 = N_poly i 0 - D * C_mat i 0 := by
    intro i
    rcases hrow_diff_poly i with ⟨R_i, hRi_deg, hRi_eq⟩
    have hC_diff : C_mat i 1 - C_mat i 0 = R_i := by
      ext r
      rw [Polynomial.coeff_sub, hC_coeff, hC_coeff]
      by_cases hr : r ≤ k
      · rw [if_pos hr, if_pos hr]
        have := congrArg (PowerSeries.coeff r) hRi_eq
        simpa [Polynomial.coeff_coe] using this
      · rw [if_neg hr, if_neg hr, sub_self, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Polynomial.coe_injective (R := ℤ)
    have h1 := hDK_eq_N i 1; have h0 := hDK_eq_N i 0
    have hsub_N : ((N_poly i 1 - N_poly i 0 : ℤ[X]) : PowerSeries ℤ) = (D : PowerSeries ℤ) * (R_i : PowerSeries ℤ) := by
      rw [Polynomial.coe_sub, ← h1, ← h0, ← mul_sub, hRi_eq]
    rw [Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul]
    have hCd : (C_mat i 1 : PowerSeries ℤ) - (C_mat i 0 : PowerSeries ℤ) = (R_i : PowerSeries ℤ) := by
      rw [← Polynomial.coe_sub, hC_diff]
    rw [Polynomial.coe_sub] at hsub_N
    linear_combination hsub_N - (D : PowerSeries ℤ) * hCd
  -- Compute exact coefficients of `rem_i := N_poly i 0 - D * C_mat i 0`:
  -- For `r ≤ k`, `rem_i.coeff r = 0`; for `r = k + 1`, `rem_i.coeff (k + 1) = K_mat i 0.coeff (k + 1) > 0`;
  -- for `r = k + 2`, `rem_i.coeff (k + 2) = (b - 1) * K_mat i 0.coeff k > 0`; for `r ≥ k + 3`, `rem_i.coeff r = 0`!
  let q_vec : Fin 2 → ℤ[X] := fun i => (N_poly i 0 - D * C_mat i 0).divX
  have hrem_coeff : ∀ i : Fin 2, ∀ r : ℕ, (N_poly i 0 - D * C_mat i 0).coeff r =
      if r = k + 1 then PowerSeries.coeff (k + 1) (K_mat i 0)
      else if r = k + 2 then (b - 1) * PowerSeries.coeff k (K_mat i 0)
      else 0 := by
    intro i r
    have hps_eq : ((N_poly i 0 - D * C_mat i 0 : ℤ[X]) : PowerSeries ℤ) =
        (D : PowerSeries ℤ) * (K_mat i 0 - (C_mat i 0 : PowerSeries ℤ)) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, ← hDK_eq_N i 0]; ring
    have hcoeff_KC : ∀ s, PowerSeries.coeff s (K_mat i 0 - (C_mat i 0 : PowerSeries ℤ)) =
        if k + 1 ≤ s then PowerSeries.coeff s (K_mat i 0) else 0 := fun s => by
      rw [map_sub, Polynomial.coeff_coe, hC_coeff]
      by_cases hs : s ≤ k
      · rw [if_pos hs, if_neg (by omega), sub_self]
      · rw [if_neg hs, if_pos (by omega), sub_zero]
    have hdeg_rem : (N_poly i 0 - D * C_mat i 0).natDegree ≤ k + 2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by have := hdeg_N i 0; omega)
        (le_trans Polynomial.natDegree_mul_le (by have := hC_deg i 0; omega)))
    by_cases hr_lt : r ≤ k
    · rw [if_neg (by omega), if_neg (by omega)]
      have h1 := congrArg (PowerSeries.coeff r) hps_eq
      rw [Polynomial.coeff_coe, coeff_mul_range] at h1
      rw [h1]; refine Finset.sum_eq_zero fun x _ => by rw [hcoeff_KC (r - x), if_neg (by omega), mul_zero]
    · by_cases hr1 : r = k + 1
      · subst hr1; rw [if_pos rfl]
        have h1 := congrArg (PowerSeries.coeff (k + 1)) hps_eq
        rw [Polynomial.coeff_coe, coeff_mul_range] at h1
        rw [h1, Finset.sum_eq_single 0]
        · rw [Nat.sub_zero, hcoeff_KC (k + 1), if_pos le_rfl, Polynomial.coeff_coe,
            Polynomial.coeff_zero_eq_eval_zero, hD_eval0, one_mul]
        · intro x _ hx0; rw [hcoeff_KC (k + 1 - x), if_neg (by omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · by_cases hr2 : r = k + 2
        · subst hr2; rw [if_neg (by omega), if_pos rfl]
          -- Directly from `N_poly i 0 - D * C_mat i 0`: `N_poly` has degree `≤ 3L + 7 < k + 2`,
          -- and `(D * C_mat i 0).coeff (k + 2) = -(b - 1) * (C_mat i 0).coeff k`!
          rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg_N i 0; omega),
            zero_sub, poly_coeff_mul_range]
          rw [Finset.sum_eq_single 2]
          · have hD2 : D.coeff 2 = -(b - 1) := by
              rw [hD_eq, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_one,
                Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp
            rw [hD2, show k + 2 - 2 = k by omega, hC_coeff, if_pos le_rfl]; ring
          · intro x hx hx2
            have hx_le : x ≤ k + 2 := by have := Finset.mem_range.mp hx; omega
            by_cases hx3 : 3 ≤ x
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < x), zero_mul]
            · rw [hC_coeff, if_neg (by omega), mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hr1, if_neg hr2]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hq_mul_X : ∀ i : Fin 2, Polynomial.X * q_vec i = N_poly i 0 - D * C_mat i 0 := fun i => by
    dsimp [q_vec]
    have h1 := Polynomial.divX_mul_X_add (N_poly i 0 - D * C_mat i 0)
    have hc0 : (N_poly i 0 - D * C_mat i 0).coeff 0 = 0 := by rw [hrem_coeff]; simp [k]
    rw [hc0, map_zero, add_zero, mul_comm] at h1
    exact h1
  have hq_coeff : ∀ i r, (q_vec i).coeff r =
      if r = k then PowerSeries.coeff (k + 1) (K_mat i 0)
      else if r = k + 1 then (b - 1) * PowerSeries.coeff k (K_mat i 0)
      else 0 := fun i r => by
    dsimp [q_vec]; rw [Polynomial.coeff_divX, hrem_coeff]
    have h1 : r + 1 = k + 1 ↔ r = k := by omega
    have h2 : r + 1 = k + 2 ↔ r = k + 1 := by omega
    simp
  have hq_deg : ∀ i, (q_vec i).natDegree ≤ k + 1 := fun i =>
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => by rw [hq_coeff, if_neg (by omega), if_neg (by omega)]
  have hq_eval0 : ∀ i, (q_vec i).eval 0 = 0 := fun i => by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hq_coeff]; simp [k]
  have hq_nn : ∀ i r, 0 ≤ (q_vec i).coeff r := fun i r => by
    rw [hq_coeff]; split_ifs
    · exact hK_nn i 0 (k + 1)
    · exact mul_nonneg (by omega) (hK_nn i 0 k)
    · exact le_rfl
  have hq_ne0 : ∀ i, q_vec i ≠ 0 := fun i hz => by
    have hc := congrArg (fun f : ℤ[X] => f.coeff k) hz
    rw [hq_coeff, if_pos rfl, Polynomial.coeff_zero] at hc
    have hpos := hK_pos i 0 (k + 1) (by omega)
    omega
  -- Assemble the `3 × 3` delay graph `W_mat`!
  let W_mat : Matrix (Fin 3) (Fin 3) ℤ[X] := Matrix.of fun u v =>
    if hu : u.val < 2 then
      if hv : v.val < 2 then C_mat ⟨u.val, hu⟩ ⟨v.val, hv⟩ else q_vec ⟨u.val, hu⟩
    else if v.val < 2 then Polynomial.X else h
  have hW_nn : ∀ u v r, 0 ≤ (W_mat u v).coeff r := fun u v r => by
    dsimp [W_mat, Matrix.of_apply]
    split_ifs
    · exact hC_nn _ _ r
    · exact hq_nn _ r
    · rw [Polynomial.coeff_X]; split_ifs <;> omega
    · dsimp [h]; rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs <;> omega
  have hW_eval0 : ∀ u v, (W_mat u v).eval 0 = 0 := fun u v => by
    dsimp [W_mat, Matrix.of_apply]; split_ifs
    · exact hC_eval0 _ _
    · exact hq_eval0 _
    · simp
    · simp [h]
  have hW_loop1 : 0 < (W_mat 2 2).coeff 1 := by
    dsimp [W_mat, Matrix.of_apply, h]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp; omega
  have hW_loop2 : 0 < (W_mat 2 2).coeff 2 := by
    dsimp [W_mat, Matrix.of_apply, h]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp; omega
  have hW_edge_2_to : ∀ v : Fin 3, v.val < 2 → W_mat 2 v ≠ 0 := fun v hv => by
    dsimp [W_mat, Matrix.of_apply]; rw [if_pos hv]; exact Polynomial.X_ne_zero
  have hW_edge_to_2 : ∀ u : Fin 3, u.val < 2 → W_mat u 2 ≠ 0 := fun u hu => by
    dsimp [W_mat, Matrix.of_apply]; rw [dif_pos hu]; exact hq_ne0 ⟨u.val, hu⟩
  have hW_in : ∀ u : Fin 3, ∃ v, W_mat v u ≠ 0 := fun u => by
    by_cases hu : u.val < 2
    · exact ⟨2, hW_edge_2_to u hu⟩
    · exact ⟨0, by have hu2 : u = 2 := Fin.ext (by dsimp; have := u.isLt; omega); rw [hu2]; exact hW_edge_to_2 0 (by decide)⟩
  have hW_reach : ∀ u v : Fin 3, ∃ path : List (Fin 3),
      path.head? = some u ∧ path.getLast? = some v ∧
      ∀ idx : ℕ, (hidx : idx + 1 < path.length) →
        W_mat (path[idx]'(by omega)) (path[idx + 1]'hidx) ≠ 0 := by
    intro u v
    by_cases hu : u.val < 2
    · by_cases hv : v.val < 2
      · refine ⟨[u, 2, v], rfl, rfl, fun idx hidx => ?_⟩
        have h01 : idx = 0 ∨ idx = 1 := by simp at hidx; omega
        rcases h01 with rfl | rfl
        · exact hW_edge_to_2 u hu
        · exact hW_edge_2_to v hv
      · have hv2 : v = 2 := Fin.ext (by dsimp; have := v.isLt; omega)
        subst hv2
        refine ⟨[u, 2], rfl, rfl, fun idx hidx => ?_⟩
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; exact hW_edge_to_2 u hu
    · have hu2 : u = 2 := Fin.ext (by dsimp; have := u.isLt; omega)
      subst hu2
      by_cases hv : v.val < 2
      · refine ⟨[2, v], rfl, rfl, fun idx hidx => ?_⟩
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; exact hW_edge_2_to v hv
      · have hv2 : v = 2 := Fin.ext (by dsimp; have := v.isLt; omega)
        subst hv2
        refine ⟨[2], rfl, rfl, fun idx hidx => by simp at hidx⟩
  -- 1. Primitivity of `expandMat W_mat`!
  have hprim_W : IsPrimitiveInt (expandMat W_mat) :=
    isPrimitiveInt_expandMat (by omega) hW_nn hW_eval0 hW_in hW_reach 2 (by omega : 1 ≤ 1) hW_loop1 hW_loop2
  -- 2. Size bound `expandOrder W_mat ≤ 9 * L + 27`!
  have hord_le : expandOrder W_mat ≤ 9 * L + 27 := by
    dsimp [expandOrder, ExpandVert]
    rw [Fintype.card_sigma]
    have hcard : ∀ u : Fin 3, Fintype.card (Fin (inDeg W_mat u)) = inDeg W_mat u := fun _ => Fintype.card_fin _
    simp_rw [hcard, Fin.sum_univ_three]
    have hdeg_h : h.natDegree ≤ 2 := by
      dsimp [h]; exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
        (le_trans Polynomial.natDegree_mul_le (by simp))
        (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow])))
    have hin0 : inDeg W_mat 0 ≤ k := Finset.sup_le fun x _ => by
      fin_cases x <;> simp [W_mat, hC_deg, k]
    have hin1 : inDeg W_mat 1 ≤ k := Finset.sup_le fun x _ => by
      fin_cases x <;> simp [W_mat, hC_deg, k]
    have hin2 : inDeg W_mat 2 ≤ k + 1 := Finset.sup_le fun x _ => by
      fin_cases x <;> simp [W_mat, hq_deg]
      exact le_trans hdeg_h (by omega)
    omega
  -- 3. Strong shift equivalence `StrongShiftEquivalent (expandMat W_mat) B` over `ℤ`!
  have hSSE_W : StrongShiftEquivalent (expandMat W_mat) B := by
    have hin_pos : ∀ u : Fin 3, 1 ≤ inDeg W_mat u := fun u =>
      inDeg_pos_of_incoming hW_eval0 (hW_in u)
    rcases expandMat_elemPoly_equiv W_mat hW_eval0 hin_pos with ⟨U₁, V₁, hU₁, hV₁, hUV₁⟩
    -- Pure-polynomial elimination of vertex 2 in `1 - W_mat`!
    let M₀ : Matrix (Fin 3) (Fin 3) ℤ[X] := 1 - W_mat
    let T_pad : Matrix (Fin 3) (Fin 3) ℤ[X] := padId (k := 1) T
    let Ti_pad : Matrix (Fin 3) (Fin 3) ℤ[X] := padId (k := 1) T_inv
    let M_T : Matrix (Fin 3) (Fin 3) ℤ[X] := M₀ * T_pad
    have hpad_entry : ∀ (A : Matrix (Fin 2) (Fin 2) ℤ[X]) (u v : Fin 3),
        padId (k := 1) A u v =
          if hu : u.val < 2 then if hv : v.val < 2 then A ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
          else if u = v then 1 else 0 := by
      intro A u v
      have hL : ∀ i : Fin 2, (finSumFinEquiv (m := 2) (n := 1)).symm ⟨i.val, by omega⟩ = Sum.inl i := fun i =>
        (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (finSumFinEquiv_apply_left i).symm
      have hR : (finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by omega⟩ = Sum.inr (0 : Fin 1) :=
        (finSumFinEquiv (m := 2) (n := 1)).symm_apply_eq.mpr (finSumFinEquiv_apply_right (0 : Fin 1)).symm
      dsimp [padId]
      by_cases hu : u.val < 2
      · rw [dif_pos hu]
        have hsu := hL ⟨u.val, hu⟩
        by_cases hv : v.val < 2
        · rw [dif_pos hv]
          have hsv := hL ⟨v.val, hv⟩
          change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨u.val, by omega⟩)
            ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨v.val, by omega⟩) = _
          rw [hsu, hsv]; rfl
        · rw [dif_neg hv]
          have hv_eq : v = ⟨2, by omega⟩ := Fin.ext (by dsimp; have := v.isLt; omega)
          rw [hv_eq]
          change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨u.val, by omega⟩)
            ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by omega⟩) = _
          rw [hsu, hR]; rfl
      · rw [dif_neg hu]
        have hu_eq : u = ⟨2, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
        by_cases hv : v.val < 2
        · have hne : u ≠ v := fun h => hu (h ▸ hv)
          rw [if_neg hne, hu_eq]
          have hsv := hL ⟨v.val, hv⟩
          change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by omega⟩)
            ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨v.val, by omega⟩) = _
          rw [hR, hsv]; rfl
        · have hv_eq : v = ⟨2, by omega⟩ := Fin.ext (by dsimp; have := v.isLt; omega)
          rw [if_pos (hu_eq.trans hv_eq.symm), hu_eq, hv_eq]
          change Matrix.fromBlocks A 0 0 1 ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by omega⟩)
            ((finSumFinEquiv (m := 2) (n := 1)).symm ⟨2, by omega⟩) = _
          rw [hR]; simp
    have hTpad_eq : ∀ u v : Fin 3, T_pad u v =
        if hu : u.val < 2 then if hv : v.val < 2 then T ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
        else if u = v then 1 else 0 := hpad_entry T
    have hrow2 : ∀ j : Fin 3, M_T 2 j = if j = 0 then -Polynomial.X else if j = 2 then D else 0 := by
      intro j; fin_cases j <;>
        (simp [M_T, M₀, W_mat, Matrix.mul_apply, Fin.sum_univ_three, hTpad_eq, T, D]; try ring)
    rcases exists_one_sub_X_mul_of_eval_zero_eq_one hD_eval0 with ⟨qD, hqD⟩
    rcases elem_elim_pivot_step M_T (by decide : (0 : Fin 3) ≠ 2) hqD hrow2 with ⟨U₂, V₂, hU₂, hV₂, hUV₂⟩
    have hmid : U₂ * M_T * V₂ = padId (k := 1) (T * P_L) := by
      -- Check `(1 - C_mat) * T * diag(D, 1) - X • q_vec * e₀ᵀ = T * P_L`!
      have hhub : ∀ i j : Fin 2,
          (if j = 0 then D * ((1 - C_mat) * T) i 0 - Polynomial.X * q_vec i else ((1 - C_mat) * T) i j) =
            (T * P_L) i j := by
        -- Multiply on right by `T_inv`? Even easier: check `((1 - C_mat) * T * diag(D, 1) - X q e₀ᵀ) * T_inv = T P_L T_inv`
        -- or directly check `(D I - D C_mat - X q (1, 1)) * T = (D I - N_poly) * T = (T P_L diag(1, D) T_inv) * T = T P_L diag(1, D)`!
        have hmat_id : ((1 - C_mat) * T * Matrix.diagonal ![D, (1 : ℤ[X])] -
            Matrix.of fun r c : Fin 2 => if c = 0 then Polynomial.X * q_vec r else 0) = T * P_L := by
          have h1 : N_poly = D • C_mat + Matrix.of fun r (_ : Fin 2) => Polynomial.X * q_vec r := by
            funext r c; fin_cases c
            · simp only [Fin.zero_eta, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hq_mul_X r]; ring
            · simp only [Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, hq_mul_X r, ← htail_indep r]; ring
          have h2 : D • (1 - C_mat) - Matrix.of (fun r (_ : Fin 2) => Polynomial.X * q_vec r) =
              T * P_L * Matrix.diagonal ![1, D] * T_inv := by
            have hNdef : N_poly = D • (1 : Matrix (Fin 2) (Fin 2) ℤ[X]) - T * P_L * Matrix.diagonal ![1, D] * T_inv := rfl
            rw [h1] at hNdef
            funext r c
            have hrc := congrFun (congrFun hNdef r) c
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
              Matrix.of_apply] at hrc ⊢
            linear_combination -hrc
          have h3 : (D • (1 - C_mat) - Matrix.of (fun r (_ : Fin 2) => Polynomial.X * q_vec r)) * T =
              T * P_L * Matrix.diagonal ![1, D] := by
            rw [h2, Matrix.mul_assoc, hTT_inv.2, Matrix.mul_one]
          have hqT : (Matrix.of fun r (_ : Fin 2) => Polynomial.X * q_vec r) * T =
              Matrix.of fun r c : Fin 2 => if c = 0 then Polynomial.X * q_vec r else 0 := by
            funext r c; fin_cases c <;>
              (simp [Matrix.mul_apply, Fin.sum_univ_two, T]; try ring)
          rw [Matrix.sub_mul, Matrix.smul_mul, hqT] at h3
          funext r c
          have hrc := congrFun (congrFun h3 r) c
          fin_cases c
          · simpa [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm D] using hrc
          · have hD_ne : D ≠ 0 := fun hz => by have := congrArg (Polynomial.eval 0) hz; simp [hD_eval0] at this
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [Fin.mk_one, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply, h10, ↓reduceIte, sub_zero, mul_one] at hrc ⊢
            exact mul_left_cancel₀ hD_ne (by rw [mul_comm _ D] at hrc; exact hrc)
        intro i j
        have hij := congrFun (congrFun hmat_id i) j
        fin_cases j <;> simpa [Matrix.sub_apply, Matrix.mul_diagonal, mul_comm D] using hij
      funext u v
      rw [hUV₂ u v, hpad_entry (T * P_L) u v]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      fin_cases u <;> fin_cases v
      · have h := hhub 0 0; simp only [↓reduceIte] at h
        simp only [Nat.ofNat_pos, ↓reduceDIte, Fin.zero_eta, ← h]
        simp [M_T, M₀, W_mat, hTpad_eq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, T]; ring
      · have h := hhub 0 1; simp only [h10, ↓reduceIte] at h
        simp only [Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceDIte, Fin.zero_eta, Fin.mk_one, ← h]
        simp [M_T, M₀, W_mat, hTpad_eq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, T]
      · simp
      · have h := hhub 1 0; simp only [↓reduceIte] at h
        simp only [Nat.one_lt_ofNat, Nat.ofNat_pos, ↓reduceDIte, Fin.mk_one, Fin.zero_eta, ← h]
        simp [M_T, M₀, W_mat, hTpad_eq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, T]; ring
      · have h := hhub 1 1; simp only [h10, ↓reduceIte] at h
        simp only [Nat.one_lt_ofNat, ↓reduceDIte, Fin.mk_one, ← h]
        simp [M_T, M₀, W_mat, hTpad_eq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, T]
      · simp
      · simp
      · simp
      · simp
    -- Peel off `padId (L_elem⁻¹ * T_inv)` on left and `padId R_elem⁻¹` on right!
    rcases hL_elem.exists_inv with ⟨Li, hLi, _, hLiL⟩
    rcases hR_elem.exists_inv with ⟨Ri, hRi, hRRi, _⟩
    have hmul_pad : ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ[X],
        padId (k := 1) A₁ * padId (k := 1) A₂ = padId (k := 1) (A₁ * A₂) := fun A₁ A₂ => by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hpad_entry]
    let U_w : Matrix (Fin 3) (Fin 3) ℤ[X] := padId (k := 1) Li * Ti_pad * U₂
    let V_w : Matrix (Fin 3) (Fin 3) ℤ[X] := T_pad * V₂ * padId (k := 1) Ri
    have hU_w : IsElemPoly U_w := IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hLi) (IsElemPoly.padId hTi_elem)) hU₂
    have hV_w : IsElemPoly V_w := IsElemPoly.mul (IsElemPoly.mul (IsElemPoly.padId hT_elem) hV₂) (IsElemPoly.padId hRi)
    have hUV_w : U_w * (1 - W_mat) * V_w = padId (k := 1) E6 := by
      have h1 : U_w * (1 - W_mat) * V_w = padId (k := 1) Li * Ti_pad * (U₂ * M_T * V₂) * padId (k := 1) Ri := by
        dsimp [U_w, V_w, M_T, M₀]; simp only [Matrix.mul_assoc]
      rw [h1, hmid]; dsimp [Ti_pad]; rw [hmul_pad, hmul_pad, hmul_pad]
      exact congrArg (padId (k := 1)) (by
        rw [hPL_def]
        calc Li * T_inv * (T * (L_elem * E6 * R_elem)) * Ri
            = (Li * ((T_inv * T) * L_elem)) * E6 * (R_elem * Ri) := by simp only [Matrix.mul_assoc]
          _ = E6 := by rw [hTT_inv.2, Matrix.one_mul, hLiL, Matrix.one_mul, hRRi, Matrix.mul_one])
    exact strongShiftEquivalent_expandMat_of_elemPoly_pad3 W_mat B hW_eval0 hW_in hU_w hV_w hUV_w
  exact ⟨expandOrder W_mat, expandMat W_mat, hord_le, hprim_W, hSSE_W⟩

end QuadraticBound

/-! ### Part 4: Propositions 7.1 and 7.2 -/

/-- **Proposition 7.2 (`proposition_7_2_quadratic_size_bound`)**:
For any `2 × 2` integral matrix `A` with an irrational simple positive dominant eigenvalue `ρ`,
with `a = tr A ≥ 1` and `b = |det A|`:
* if `det A > 0`, there is a primitive integral matrix of order `2` strongly shift equivalent
  (and shift equivalent) over `ℤ` to `A`;
* if `det A < 0`, there is a primitive integral matrix of order at most `9 L + 27`, where
  `L = 4 + ⌈(1 + √b / a) log(2^18 b^12)⌉`, strongly shift equivalent (and shift equivalent) over `ℤ` to `A`. -/
theorem proposition_7_2_quadratic_size_bound (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt A ρ) (hirr : Irrational ρ) :
    let a : ℤ := A.trace
    let b : ℤ := |A.det|
    let L : ℕ := 4 + Nat.ceil ((1 + Real.sqrt (b : ℝ) / (a : ℝ)) * Real.log ((2 : ℝ) ^ 18 * (b : ℝ) ^ 12))
    (0 < A.det → ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A) ∧
    (A.det < 0 → ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
      N ≤ 9 * L + 27 ∧ IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A) := by
  intro a b L
  rcases quadratic_basis_reduction A hdom hirr with ⟨ha1, hpos_det, B, hSSE_B, htr_B, hdet_B, hcase⟩
  refine ⟨fun hdet_pos => ?_, fun hdet_neg => ?_⟩
  · rcases hpos_det hdet_pos with ⟨C, hprimC, hSSEC⟩
    exact ⟨C, hprimC, hSSEC, hSSEC.toShiftEquivalent⟩
  · rcases hcase with hprimB | ⟨_, e, m, n, he, hm, hn, hB_eq⟩
    · exact ⟨2, B, by dsimp [L]; omega, hprimB, hSSE_B, hSSE_B.toShiftEquivalent⟩
    · have hb_eq : b = e * (a + e) + m * n := by
        dsimp [b]
        rw [abs_of_neg hdet_neg, ← hdet_B, hB_eq, Matrix.det_fin_two]
        simp; ring
      have hreal := quadratic_negative_det_realization ha1 he hm hn
      dsimp only at hreal
      rw [← hb_eq, ← hB_eq] at hreal
      rcases hreal with ⟨N, C, hNle, hprimC, hSSEC⟩
      have hSSEA : StrongShiftEquivalent C A := hSSEC.trans hSSE_B
      exact ⟨N, C, hNle, hprimC, hSSEA, hSSEA.toShiftEquivalent⟩

/-- **Proposition 7.1 (`proposition_7_1_quadratic_direct`)**:
Every `2 × 2` integral matrix `A` with an irrational simple positive eigenvalue `ρ` strictly
dominating its other eigenvalue is strongly shift equivalent and shift equivalent over `ℤ` to a
primitive integral matrix (proved directly without the general scalar renewal or integer unit
interpolation machinery). -/
theorem proposition_7_1_quadratic_direct (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ}
    (hdom : HasDominantSimplePositiveEigenvalueInt A ρ) (hirr : Irrational ρ) :
    ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
      IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A := by
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    -- If `det A = 0`, `charpoly A = X * (X - tr A)`, whose roots are integers, contradicting `hirr`!
    have hchar : (intToComplexMatrix A).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (A.trace : ℂ)) := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      have hd0 : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 0 := by
        have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rw [← Matrix.det_fin_two, h0]
        exact_mod_cast this
      have hd0_poly : Polynomial.C ((A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ)) = 0 := by
        rw [hd0, map_zero]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.trace, Matrix.diag, intToComplexMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.scalar_apply, ↓reduceIte,
        Fin.zero_ne_one, h10, Int.coe_castRingHom, Int.cast_add, map_add, map_sub, map_mul] at hd0_poly ⊢
      linear_combination hd0_poly
    have hroot : Polynomial.IsRoot (intToComplexMatrix A).charpoly (ρ : ℂ) :=
      (Polynomial.mem_roots (intToComplexMatrix A).charpoly_monic.ne_zero).mp
        (Multiset.count_pos.mp (by rw [hdom.2.1]; exact Nat.one_pos))
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    rcases mul_eq_zero.mp hroot with h1 | h2
    · have hρ0 : ρ = 0 := Complex.ofReal_injective h1
      linarith [hdom.1]
    · have hρ_int : ρ = (A.trace : ℝ) := Complex.ofReal_injective (sub_eq_zero.mp h2)
      exact hirr ⟨A.trace, by simpa using hρ_int.symm⟩
  rcases proposition_7_2_quadratic_size_bound A hdom hirr with ⟨hpos, hneg⟩
  rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
  · rcases hneg hlt with ⟨N, C, _, hprim, hsse, hse⟩
    exact ⟨N, C, hprim, hsse, hse⟩
  · rcases hpos hgt with ⟨C, hprim, hsse, hse⟩
    exact ⟨2, C, hprim, hsse, hse⟩


/-- **Proposition 7.2 (Explicit asymptotic `O(√b log(2b))` size bound corollary)**:
There exists a universal positive constant `K` (specifically `K = 468`) such that every `2 × 2`
integral matrix `A` with an irrational simple positive dominant eigenvalue `ρ` is strongly shift
equivalent and shift equivalent over `ℤ` to a primitive integral matrix of order
`N ≤ K * √|det A| * log(2 |det A|)`. -/
theorem proposition_7_2_quadratic_asymptotic_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℤ) {ρ : ℝ},
        HasDominantSimplePositiveEigenvalueInt A ρ → Irrational ρ →
        ∃ (N : ℕ) (C : Matrix (Fin N) (Fin N) ℤ),
          (N : ℝ) ≤ K * Real.sqrt (|A.det| : ℝ) * Real.log (2 * (|A.det| : ℝ)) ∧
          IsPrimitiveInt C ∧ StrongShiftEquivalent C A ∧ ShiftEquivalent C A := by
  refine ⟨468, by norm_num, fun A ρ hdom hirr => ?_⟩
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hchar : (intToComplexMatrix A).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (A.trace : ℂ)) := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      have hd0 : (A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ) = 0 := by
        have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rw [← Matrix.det_fin_two, h0]
        exact_mod_cast this
      have hd0_poly : Polynomial.C ((A 0 0 : ℂ) * (A 1 1 : ℂ) - (A 0 1 : ℂ) * (A 1 0 : ℂ)) = 0 := by
        rw [hd0, map_zero]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.trace, Matrix.diag, intToComplexMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
        Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.scalar_apply, ↓reduceIte,
        Fin.zero_ne_one, h10, Int.coe_castRingHom, Int.cast_add, map_add, map_sub, map_mul] at hd0_poly ⊢
      linear_combination hd0_poly
    have hroot : Polynomial.IsRoot (intToComplexMatrix A).charpoly (ρ : ℂ) :=
      (Polynomial.mem_roots (intToComplexMatrix A).charpoly_monic.ne_zero).mp
        (Multiset.count_pos.mp (by rw [hdom.2.1]; exact Nat.one_pos))
    rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    rcases mul_eq_zero.mp hroot with h1 | h2
    · have hρ0 : ρ = 0 := Complex.ofReal_injective h1
      linarith [hdom.1]
    · have hρ_int : ρ = (A.trace : ℝ) := Complex.ofReal_injective (sub_eq_zero.mp h2)
      exact hirr ⟨A.trace, by simpa using hρ_int.symm⟩
  have hb_int : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hdet_ne
  have hb_real : (1 : ℝ) ≤ (|A.det| : ℝ) := by exact_mod_cast hb_int
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (|A.det| : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb_real
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h1 := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_lt
    rw [Real.log_exp] at h1
    linarith
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * (|A.det| : ℝ)) := by
    have hle : (2 : ℝ) ≤ 2 * (|A.det| : ℝ) := by linarith
    exact le_trans hlog2_ge_half (Real.log_le_log (by norm_num) hle)
  have hprod_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (|A.det| : ℝ) * Real.log (2 * (|A.det| : ℝ)) := by
    nlinarith
  rcases quadratic_basis_reduction A hdom hirr with ⟨ha1, _, _, _, _, _, _⟩
  have ha_real : (1 : ℝ) ≤ (A.trace : ℝ) := by exact_mod_cast ha1
  rcases proposition_7_2_quadratic_size_bound A hdom hirr with ⟨hpos, hneg⟩
  rcases lt_or_gt_of_ne hdet_ne with hlt | hgt
  · rcases hneg hlt with ⟨N, C, hNle, hprim, hsse, hse⟩
    refine ⟨N, C, ?_, hprim, hsse, hse⟩
    set bR : ℝ := (|A.det| : ℝ)
    set aR : ℝ := (A.trace : ℝ)
    set X : ℝ := (1 + Real.sqrt bR / aR) * Real.log ((2 : ℝ) ^ 18 * bR ^ 12)
    have hX_nn : 0 ≤ X := by
      apply mul_nonneg
      · positivity
      · apply Real.log_nonneg
        have hb12 : (1 : ℝ) ≤ bR ^ 12 := one_le_pow₀ hb_real
        nlinarith
    have hceil_lt : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
    have h1 : 1 + Real.sqrt bR / aR ≤ 2 * Real.sqrt bR := by
      have hdiv : Real.sqrt bR / aR ≤ Real.sqrt bR :=
        div_le_self (Real.sqrt_nonneg bR) ha_real
      linarith
    have h2 : Real.log ((2 : ℝ) ^ 18 * bR ^ 12) ≤ 18 * Real.log (2 * bR) := by
      have hpow : (2 : ℝ) ^ 18 * bR ^ 12 ≤ (2 * bR) ^ 18 := by
        rw [mul_pow]
        have hbpow : bR ^ 12 ≤ bR ^ 18 := pow_le_pow_right₀ hb_real (by omega)
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) 18]
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_le
      simpa using hlog_le
    have hX_le : X ≤ 36 * Real.sqrt bR * Real.log (2 * bR) := by
      have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ 18 * bR ^ 12) := by
        apply Real.log_nonneg
        have hb12 : (1 : ℝ) ≤ bR ^ 12 := one_le_pow₀ hb_real
        nlinarith
      calc X = (1 + Real.sqrt bR / aR) * Real.log ((2 : ℝ) ^ 18 * bR ^ 12) := rfl
        _ ≤ (2 * Real.sqrt bR) * Real.log ((2 : ℝ) ^ 18 * bR ^ 12) :=
            mul_le_mul_of_nonneg_right h1 hlog_nn
        _ ≤ (2 * Real.sqrt bR) * (18 * Real.log (2 * bR)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 36 * Real.sqrt bR * Real.log (2 * bR) := by ring
    have hN_real : (N : ℝ) ≤ 9 * (4 + (Nat.ceil X : ℝ)) + 27 := by
      have hN_nat : N ≤ 9 * (4 + Nat.ceil X) + 27 := by simpa only [X, bR, aR, Int.cast_abs] using hNle
      exact_mod_cast hN_nat
    linarith
  · rcases hpos hgt with ⟨C, hprim, hsse, hse⟩
    exact ⟨2, C, by norm_num; linarith, hprim, hsse, hse⟩

end GeneralizedSpectralConjecture
