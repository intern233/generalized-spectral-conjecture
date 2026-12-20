import GeneralizedSpectralConjecture.IntegerInterpolation

/-!
# Section 3.2 (Part 2) & Unified Proposition 3.1: Integer Pencil Normalization

This module completes Section 3 of the paper:
* **Lemma 3.3 (`lemma_3_3_integer_two_entry`)**: elementary row additions and signed swaps on a
  coprime pair `(f, g)` in `DiskRing r ⊥` with `f(0) = ±1` produce a unit of `DiskRing r ⊥`.
* **Integral disk normalization (`integer_disk_normalization`)**: any integral pencil `I - t B`
  whose dominant simple eigenvalue `ρ > 0` strictly exceeds all other eigenvalues (bounded by `σ`)
  with `0 < r < 1` and `r * σ < 1` is `IsElemDisk`-equivalent over `DiskRing r ⊥` to
  `diag(revCharPoly B, 1, ..., 1)`.
* **Proposition 3.1 (`proposition_3_1_polynomial_normalization`)**: unified polynomial normalization
  over EVERY unital subring `S : Subring ℝ` (dense or `⊥ ≅ ℤ`), combining `dense_disk_normalization`,
  `integer_disk_normalization`, `subring_eq_bot_or_dense`, and `truncation_approx_of_elem_disk_equiv`.
-/

open scoped BigOperators Topology Polynomial Matrix ENNReal NNReal

namespace GeneralizedSpectralConjecture

/-! ### Part 1: Odd-degree sign-change polynomials and Lemma 3.3 -/

/-- Helper: evaluation of a `⊥`-polynomial mapped to `DiskRing r ⊥`. -/
private lemma evalDisk_polyToDisk_bot {r : ℝ} (q : (⊥ : Subring ℝ)[X]) (w : ℂ) :
    evalDisk (polyToDisk r (⊥ : Subring ℝ) q) w =
      (q.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval w := by
  exact evalDisk_polyToDisk q w

private lemma poly_analyticAt_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ (fun w => p.eval w) z := by
  have h := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr p.differentiable.differentiableOn
  exact h z (Set.mem_univ z)

private lemma evalDiskR_polyToDisk_bot {r : ℝ} (q : (⊥ : Subring ℝ)[X]) (x : ℝ) :
    evalDiskR (polyToDisk r (⊥ : Subring ℝ) q) x =
      (q.map (⊥ : Subring ℝ).subtype).eval x := by
  apply Complex.ofReal_injective
  rw [evalDiskR_coe, evalDisk_polyToDisk_bot]
  have h1 : (q.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)) =
      (q.map (⊥ : Subring ℝ).subtype).map Complex.ofRealHom := by
    rw [Polynomial.map_map]
  rw [h1, Polynomial.eval_map]
  simpa [Polynomial.eval₂_id] using
    (Polynomial.hom_eval₂ (q.map (⊥ : Subring ℝ).subtype) (RingHom.id ℝ) Complex.ofRealHom x).symm

/-- For `0 < a < b < 1` and a finite forbidden set `Z : Finset ℂ`, there exist an odd positive
integer `M` and a positive integer `c` such that `q(t) = 1 - c t^M` avoids `Z`, is positive on
`(-∞, a]`, negative on `[b, ∞)`, and has a unique real root in `(a, b)`. -/
private lemma exists_odd_sign_change_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (Z : Finset ℂ) :
    ∃ (M : ℕ) (c : ℤ), Odd M ∧ 1 ≤ M ∧ 0 < c ∧
      (∀ z ∈ Z, (1 : ℂ) - (c : ℂ) * z ^ M ≠ 0) ∧
      (∀ x : ℝ, x ≤ a → 0 < 1 - (c : ℝ) * x ^ M) ∧
      (∀ x : ℝ, b ≤ x → 1 - (c : ℝ) * x ^ M < 0) ∧
      (∃ x₀ ∈ Set.Ioo a b, ∀ x : ℝ, 1 - (c : ℝ) * x ^ M = 0 ↔ x = x₀) := by
  have hb0 : 0 < b := lt_trans ha hab
  -- As `k → ∞`, `(a⁻¹)^(2k+1) - (b⁻¹)^(2k+1) = (a⁻¹)^(2k+1) * (1 - (a/b)^(2k+1)) → ∞`.
  have ha_inv_gt1 : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr (lt_trans hab hb)
  have hab_lt1 : a / b < 1 := (div_lt_one hb0).mpr hab
  have hlim_ratio : Filter.Tendsto (fun k : ℕ => (a / b) ^ (2 * k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (le_of_lt ha) (le_of_lt hb0)) hab_lt1).comp
      (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
  rcases (Metric.tendsto_atTop.mp hlim_ratio) (1 / 2) (by norm_num) with ⟨K₁, hK₁⟩
  have hlim_big : Filter.Tendsto (fun k : ℕ => (a⁻¹) ^ (2 * k + 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ha_inv_gt1).comp
      (Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩)
  rcases (Filter.tendsto_atTop_atTop.mp hlim_big) (2 * ((Z.card : ℝ) + 4)) with ⟨K₂, hK₂⟩
  let k : ℕ := max K₁ K₂
  let M : ℕ := 2 * k + 1
  have hM_odd : Odd M := ⟨k, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hratio_le : (a / b) ^ M ≤ 1 / 2 := by
    have h1 := hK₁ k (le_max_left K₁ K₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (div_nonneg (le_of_lt ha) (le_of_lt hb0)) M)] at h1
    exact le_of_lt h1
  have hbig : 2 * ((Z.card : ℝ) + 4) ≤ (a⁻¹) ^ M := hK₂ k (le_max_right K₁ K₂)
  have hgap : (Z.card : ℝ) + 4 ≤ (a⁻¹) ^ M - (b⁻¹) ^ M := by
    have hmul : (b⁻¹) ^ M = (a⁻¹) ^ M * (a / b) ^ M := by
      rw [← mul_pow]; congr 1; field_simp
    have hpos_a : 0 < (a⁻¹) ^ M := pow_pos (inv_pos.mpr ha) M
    rw [hmul]
    nlinarith
  -- Choose `c₀ = ⌊(b⁻¹)^M⌋₊ + 1`; then for `j ∈ Finset.range (Z.card + 1)`, `c = c₀ + j` lies in `((b⁻¹)^M, (a⁻¹)^M)`.
  let c₀ : ℕ := Nat.floor ((b⁻¹) ^ M) + 1
  have hc₀_gt : (b⁻¹) ^ M < (c₀ : ℝ) := by
    dsimp [c₀]; push_cast; exact Nat.lt_floor_add_one _
  have hc₀_le : (c₀ : ℝ) ≤ (b⁻¹) ^ M + 1 := by
    dsimp [c₀]; push_cast
    linarith [Nat.floor_le (pow_nonneg (inv_nonneg.mpr (le_of_lt hb0)) M)]
  let cand : Finset ℕ := (Finset.range (Z.card + 1)).image (fun j => c₀ + j)
  have hcand_card : cand.card = Z.card + 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  -- Bad candidates: each `z ∈ Z` forbids at most one `n ∈ cand`.
  let bad : Finset ℕ := cand.filter fun n => ∃ z ∈ Z, (1 : ℂ) - (n : ℂ) * z ^ M = 0
  have hbad_le : bad.card ≤ Z.card := by
    -- Inject `bad` into `Z` by picking a witnessing `z ∈ Z`.
    have hex : ∀ n ∈ bad, ∃ z ∈ Z, (1 : ℂ) - (n : ℂ) * z ^ M = 0 :=
      fun n hn => (Finset.mem_filter.mp hn).2
    let f_wit : ℕ → ℂ := fun n => if hn : n ∈ bad then Classical.choose (hex n hn) else 0
    have hf_maps : Set.MapsTo f_wit (bad : Set ℕ) (Z : Set ℂ) := by
      intro n hn
      have hn' : n ∈ bad := Finset.mem_coe.mp hn
      dsimp [f_wit]; rw [dif_pos hn']; exact (Classical.choose_spec (hex n hn')).1
    have hf_inj : Set.InjOn f_wit (bad : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hfeq
      have hn₁' : n₁ ∈ bad := Finset.mem_coe.mp hn₁
      have hn₂' : n₂ ∈ bad := Finset.mem_coe.mp hn₂
      have h1 : (1 : ℂ) - (n₁ : ℂ) * (f_wit n₁) ^ M = 0 := by
        dsimp [f_wit]; rw [dif_pos hn₁']; exact (Classical.choose_spec (hex n₁ hn₁')).2
      have h2 : (1 : ℂ) - (n₂ : ℂ) * (f_wit n₂) ^ M = 0 := by
        dsimp [f_wit]; rw [dif_pos hn₂']; exact (Classical.choose_spec (hex n₂ hn₂')).2
      rw [hfeq] at h1
      have hne : (f_wit n₂) ^ M ≠ 0 := by
        intro h0; rw [h0, mul_zero, sub_zero] at h2; exact one_ne_zero h2
      have hmul1 : (n₁ : ℂ) * (f_wit n₂) ^ M = 1 := (sub_eq_zero.mp h1).symm
      have hmul2 : (n₂ : ℂ) * (f_wit n₂) ^ M = 1 := (sub_eq_zero.mp h2).symm
      have hceq : (n₁ : ℂ) = (n₂ : ℂ) := mul_right_cancel₀ hne (hmul1.trans hmul2.symm)
      exact Nat.cast_injective hceq
    exact Finset.card_le_card_of_injOn f_wit hf_maps hf_inj
  have hdiff_ne : (cand \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have hsub : cand ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp h0
    have := Finset.card_le_card hsub
    omega
  rcases hdiff_ne with ⟨n, hn⟩
  have hn_cand : n ∈ cand := (Finset.mem_sdiff.mp hn).1
  have hn_nbad : n ∉ bad := (Finset.mem_sdiff.mp hn).2
  rcases Finset.mem_image.mp hn_cand with ⟨j, hj, rfl⟩
  have hj_lt : j < Z.card + 1 := Finset.mem_range.mp hj
  let c : ℤ := ((c₀ + j : ℕ) : ℤ)
  have hc_pos : 0 < c := by dsimp [c, c₀]; omega
  have hc_real : (c : ℝ) = (c₀ : ℝ) + (j : ℝ) := by dsimp [c]; push_cast; rfl
  have hc_gt : (b⁻¹) ^ M < (c : ℝ) := by rw [hc_real]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hc_lt : (c : ℝ) < (a⁻¹) ^ M := by
    rw [hc_real]
    have hjR : (j : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast (by omega : j ≤ Z.card)
    linarith
  have hc_posR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  refine ⟨M, c, hM_odd, hM1, hc_pos, ?_, ?_, ?_, ?_⟩
  · intro z hz h0
    apply hn_nbad
    refine Finset.mem_filter.mpr ⟨hn_cand, ⟨z, hz, ?_⟩⟩
    simpa [c] using h0
  · intro x hx
    have hpow : x ^ M ≤ a ^ M := hM_odd.strictMono_pow.monotone hx
    have hca : (c : ℝ) * a ^ M < 1 := by
      have h1 : (c : ℝ) < (a ^ M)⁻¹ := by simpa [inv_pow] using hc_lt
      calc (c : ℝ) * a ^ M < (a ^ M)⁻¹ * a ^ M := mul_lt_mul_of_pos_right h1 (pow_pos ha M)
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero M (ne_of_gt ha))
    nlinarith
  · intro x hx
    have hpow : b ^ M ≤ x ^ M := hM_odd.strictMono_pow.monotone hx
    have hcb : 1 < (c : ℝ) * b ^ M := by
      have h1 : (b ^ M)⁻¹ < (c : ℝ) := by simpa [inv_pow] using hc_gt
      calc 1 = (b ^ M)⁻¹ * b ^ M := (inv_mul_cancel₀ (pow_ne_zero M (ne_of_gt hb0))).symm
        _ < (c : ℝ) * b ^ M := mul_lt_mul_of_pos_right h1 (pow_pos hb0 M)
    nlinarith
  · -- Explicit unique real root `x₀ = ((c : ℝ)⁻¹) ^ ((M : ℝ)⁻¹) ∈ (a, b)`.
    let x₀ : ℝ := ((c : ℝ)⁻¹) ^ ((M : ℝ)⁻¹)
    have hM_neR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx₀_pow : x₀ ^ M = (c : ℝ)⁻¹ := by
      dsimp [x₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hc_posR)),
        inv_mul_cancel₀ hM_neR, Real.rpow_one]
    have hx₀_gt : a < x₀ := by
      have hlt : a ^ M < x₀ ^ M := by
        rw [hx₀_pow]
        have h1 : (c : ℝ) < (a ^ M)⁻¹ := by simpa [inv_pow] using hc_lt
        rw [lt_inv_comm₀ (pow_pos ha M) hc_posR]
        exact h1
      exact hM_odd.strictMono_pow.lt_iff_lt.mp hlt
    have hx₀_lt : x₀ < b := by
      have hlt : x₀ ^ M < b ^ M := by
        rw [hx₀_pow]
        have h1 : (b ^ M)⁻¹ < (c : ℝ) := by simpa [inv_pow] using hc_gt
        rw [inv_lt_comm₀ hc_posR (pow_pos hb0 M)]
        exact h1
      exact hM_odd.strictMono_pow.lt_iff_lt.mp hlt
    refine ⟨x₀, ⟨hx₀_gt, hx₀_lt⟩, fun x => ?_⟩
    constructor
    · intro h0
      have hxm : x ^ M = x₀ ^ M := by
        rw [hx₀_pow]
        have h1 : (c : ℝ) * x ^ M = 1 := (sub_eq_zero.mp h0).symm
        exact eq_inv_of_mul_eq_one_right h1
      exact hM_odd.strictMono_pow.injective hxm
    · intro hx; subst hx
      rw [hx₀_pow, mul_inv_cancel₀ (ne_of_gt hc_posR), sub_self]

/-- Unified odd-degree sign-change factor on ANY interval `[a, b] ⊂ (-1, 1) \ {0}` avoiding a
finite set `Z : Finset ℂ`: returns `q : (⊥ : Subring ℝ)[X]` with `q(0) = ±1`, negative on
`(-∞, a]`, positive on `[b, ∞)`, nonzero on `Z`, and with a unique real root in `(a, b)`. -/
private lemma exists_odd_sign_change_interval {a b : ℝ} (hab : a < b) (ha1 : -1 < a) (hb1 : b < 1)
    (h0 : (0 : ℝ) ∉ Set.Icc a b) (Z : Finset ℂ) :
    ∃ q : (⊥ : Subring ℝ)[X],
      IsUnit (q.coeff 0) ∧
      (∀ z ∈ Z, (q.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval z ≠ 0) ∧
      (∀ x : ℝ, x ≤ a → (q.map (⊥ : Subring ℝ).subtype).eval x < 0) ∧
      (∀ x : ℝ, b ≤ x → 0 < (q.map (⊥ : Subring ℝ).subtype).eval x) ∧
      (∃ x₀ ∈ Set.Ioo a b, ∀ x : ℝ, (q.map (⊥ : Subring ℝ).subtype).eval x = 0 ↔ x = x₀) := by
  have hsign : 0 < a ∨ b < 0 := by
    by_contra h
    push Not at h
    exact h0 ⟨h.1, h.2⟩
  rcases hsign with ha0 | hb0
  · rcases exists_odd_sign_change_pos ha0 hab hb1 Z with
      ⟨M, c, _hM_odd, hM1, _hc_pos, hZ, hle_a, hge_b, ⟨x₀, hx₀_mem, hx₀_uniq⟩⟩
    let q : (⊥ : Subring ℝ)[X] := -(1 - Polynomial.C (c : (⊥ : Subring ℝ)) * Polynomial.X ^ M)
    have hq_evalC : ∀ z : ℂ, (q.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval z =
        -((1 : ℂ) - (c : ℂ) * z ^ M) := by
      intro z
      simp [q]
    have hq_evalR : ∀ x : ℝ, (q.map (⊥ : Subring ℝ).subtype).eval x = -(1 - (c : ℝ) * x ^ M) := by
      intro x
      simp [q]
    refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
    · have hc0 : q.coeff 0 = -1 := by
        simp [q, Polynomial.coeff_X_pow, show 0 ≠ M by omega]
      rw [hc0]; exact isUnit_one.neg
    · intro z hz; rw [hq_evalC z, neg_ne_zero]; exact hZ z hz
    · intro x hx; rw [hq_evalR x]; linarith [hle_a x hx]
    · intro x hx; rw [hq_evalR x]; linarith [hge_b x hx]
    · refine ⟨x₀, hx₀_mem, fun x => ?_⟩
      rw [hq_evalR x, neg_eq_zero]
      exact hx₀_uniq x
  · -- Negative interval `-1 < a < b < 0`: reflect to `0 < -b < -a < 1` and use `1 + c t^M`!
    let Zneg : Finset ℂ := Z.image (fun z => -z)
    rcases exists_odd_sign_change_pos (by linarith : 0 < -b) (by linarith : -b < -a) (by linarith : -a < 1) Zneg with
      ⟨M, c, hM_odd, hM1, _hc_pos, hZ, hle_nb, hge_na, ⟨y₀, hy₀_mem, hy₀_uniq⟩⟩
    let q : (⊥ : Subring ℝ)[X] := 1 + Polynomial.C (c : (⊥ : Subring ℝ)) * Polynomial.X ^ M
    have hneg_powC : ∀ z : ℂ, (-z) ^ M = -(z ^ M) := fun z => hM_odd.neg_pow z
    have hneg_powR : ∀ x : ℝ, (-x) ^ M = -(x ^ M) := fun x => hM_odd.neg_pow x
    have hq_evalC : ∀ z : ℂ, (q.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval z =
        (1 : ℂ) - (c : ℂ) * (-z) ^ M := by
      intro z
      simp [q, hneg_powC z]
    have hq_evalR : ∀ x : ℝ, (q.map (⊥ : Subring ℝ).subtype).eval x = 1 - (c : ℝ) * (-x) ^ M := by
      intro x
      simp [q, hneg_powR x]
    refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
    · have hc0 : q.coeff 0 = 1 := by
        simp [q, Polynomial.coeff_X_pow, show 0 ≠ M by omega]
      rw [hc0]; exact isUnit_one
    · intro z hz
      rw [hq_evalC z]
      exact hZ (-z) (Finset.mem_image_of_mem _ hz)
    · intro x hx
      rw [hq_evalR x]
      exact hge_na (-x) (by linarith)
    · intro x hx
      rw [hq_evalR x]
      exact hle_nb (-x) (by linarith)
    · refine ⟨-y₀, ⟨by linarith [hy₀_mem.2], by linarith [hy₀_mem.1]⟩, fun x => ?_⟩
      rw [hq_evalR x, hy₀_uniq (-x)]
      constructor <;> intro h <;> linarith

/-- Inductive construction of the sign-change polynomial `q₀` along a sorted list `xs` of distinct
nonzero points in `[-r, r]` where `g` is nonzero. -/
private lemma exists_sign_change_poly_list {r : ℝ} (_hr0 : 0 < r) (hr1 : r < 1)
    (g_val : ℝ → ℝ) (Z : Finset ℂ) :
    ∀ (xs : List ℝ), xs.Pairwise (· < ·) →
      (∀ x ∈ xs, x ∈ Set.Icc (-r) r ∧ x ≠ 0 ∧ g_val x ≠ 0 ∧ (x : ℂ) ∈ Z) →
      ∃ (q₀ : (⊥ : Subring ℝ)[X]) (R_roots : Finset ℝ),
        IsUnit (q₀.coeff 0) ∧
        (∀ z ∈ Z, (q₀.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval z ≠ 0) ∧
        (∀ x ∈ xs, 0 < g_val x * (q₀.map (⊥ : Subring ℝ).subtype).eval x) ∧
        (∀ x : ℝ, (q₀.map (⊥ : Subring ℝ).subtype).eval x = 0 → x ∈ R_roots) ∧
        (xs = [] → q₀ = 1) ∧
        (xs ≠ [] → R_roots.card < xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _
    refine ⟨1, ∅, by simp, fun _ _ => by simp, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ => rfl, fun h => absurd rfl h⟩
  | cons x₀ tail ih =>
    cases tail with
    | nil =>
      intro _ hxs
      have hx₀ := hxs x₀ (by simp)
      by_cases hpos : 0 < g_val x₀
      · refine ⟨1, ∅, by simp, fun _ _ => by simp, fun x hx => ?_, fun _ h => by simp at h,
          fun h => by simp at h, fun _ => by simp⟩
        have : x = x₀ := by simpa using hx
        subst this; simpa using hpos
      · have hneg : g_val x₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx₀.2.2.1
        refine ⟨-1, ∅, by simp [isUnit_one.neg], fun _ _ => by simp, fun x hx => ?_, fun _ h => by simp at h,
          fun h => by simp at h, fun _ => by simp⟩
        have : x = x₀ := by simpa using hx
        subst this; simp; linarith
    | cons x₁ rest =>
      intro hpair hxs
      have hpair_tail : (x₁ :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hx₀_lt_all : ∀ x ∈ x₁ :: rest, x₀ < x := (List.pairwise_cons.mp hpair).1
      have hx₀_lt_x₁ : x₀ < x₁ := hx₀_lt_all x₁ (by simp)
      have hxs_tail : ∀ x ∈ x₁ :: rest, x ∈ Set.Icc (-r) r ∧ x ≠ 0 ∧ g_val x ≠ 0 ∧ (x : ℂ) ∈ Z :=
        fun x hx => hxs x (List.mem_cons_of_mem x₀ hx)
      rcases ih hpair_tail hxs_tail with
        ⟨q_tail, R_tail, hq_u, hq_Z, hq_pos, hq_roots, _, hR_card⟩
      have hx₀ := hxs x₀ (by simp)
      have hx₁ := hxs x₁ (by simp)
      have hq_x₀_ne : (q_tail.map (⊥ : Subring ℝ).subtype).eval x₀ ≠ 0 := by
        intro h0
        apply hq_Z (x₀ : ℂ) hx₀.2.2.2
        have h1 : (q_tail.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)).eval (x₀ : ℂ) =
            (((q_tail.map (⊥ : Subring ℝ).subtype).eval x₀ : ℝ) : ℂ) := by
          rw [← Polynomial.map_map, Polynomial.eval_map]
          simpa [Polynomial.eval₂_id] using
            (Polynomial.hom_eval₂ (q_tail.map (⊥ : Subring ℝ).subtype) (RingHom.id ℝ) Complex.ofRealHom x₀).symm
        rw [h1, h0, Complex.ofReal_zero]
      by_cases hgood : 0 < g_val x₀ * (q_tail.map (⊥ : Subring ℝ).subtype).eval x₀
      · refine ⟨q_tail, R_tail, hq_u, hq_Z, fun x hx => ?_, hq_roots, fun h => by simp at h, fun _ => by
          have : R_tail.card < (x₁ :: rest).length := hR_card (by simp)
          simp only [List.length_cons] at this ⊢; omega⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hgood
        · exact hq_pos x hxt
      · have hbad : g_val x₀ * (q_tail.map (⊥ : Subring ℝ).subtype).eval x₀ < 0 :=
          lt_of_le_of_ne (not_lt.mp hgood) (mul_ne_zero hx₀.2.2.1 hq_x₀_ne)
        -- Pick a subinterval `[a, b] ⊂ (x₀, x₁) ⊂ (-r, r)` avoiding `0`.
        have hab_ex : ∃ a b : ℝ, x₀ < a ∧ a < b ∧ b < x₁ ∧ -1 < a ∧ b < 1 ∧ (0 : ℝ) ∉ Set.Icc a b := by
          by_cases hx₀0 : 0 ≤ x₀
          · refine ⟨x₀ + (x₁ - x₀) / 3, x₀ + 2 * (x₁ - x₀) / 3, by linarith, by linarith, by linarith,
              by linarith, by linarith [hx₁.1.2], fun h => by linarith [h.1]⟩
          · by_cases hx₁0 : x₁ ≤ 0
            · refine ⟨x₀ + (x₁ - x₀) / 3, x₀ + 2 * (x₁ - x₀) / 3, by linarith, by linarith, by linarith,
                by linarith [hx₀.1.1], by linarith, fun h => by linarith [h.2]⟩
            · refine ⟨x₁ / 3, 2 * x₁ / 3, by linarith, by linarith, by linarith,
                by linarith, by linarith [hx₁.1.2], fun h => by linarith [h.1]⟩
        rcases hab_ex with ⟨a, b, hx₀a, hab, hbx₁, ha1, hb1, h0_not⟩
        rcases exists_odd_sign_change_interval hab ha1 hb1 h0_not Z with
          ⟨q_fac, hf_u, hf_Z, hf_neg, hf_pos, ⟨x_star, _hx_star_mem, hx_star_uniq⟩⟩
        refine ⟨q_fac * q_tail, insert x_star R_tail, ?_, ?_, ?_, ?_, fun h => by simp at h, fun _ => ?_⟩
        · rw [Polynomial.mul_coeff_zero]; exact hf_u.mul hq_u
        · intro z hz
          rw [Polynomial.map_mul, Polynomial.eval_mul]
          exact mul_ne_zero (hf_Z z hz) (hq_Z z hz)
        · intro x hx
          rw [Polynomial.map_mul, Polynomial.eval_mul]
          rcases List.mem_cons.mp hx with rfl | hxt
          · have h1 : (q_fac.map (⊥ : Subring ℝ).subtype).eval x < 0 := hf_neg x (le_of_lt hx₀a)
            have h2 : g_val x * ((q_fac.map (⊥ : Subring ℝ).subtype).eval x *
                (q_tail.map (⊥ : Subring ℝ).subtype).eval x) =
                (q_fac.map (⊥ : Subring ℝ).subtype).eval x *
                (g_val x * (q_tail.map (⊥ : Subring ℝ).subtype).eval x) := by ring
            rw [h2]; exact mul_pos_of_neg_of_neg h1 hbad
          · have hx_ge : b ≤ x := by
              rcases List.mem_cons.mp hxt with rfl | hxr
              · exact le_of_lt hbx₁
              · have hx₁x : x₁ < x := (List.pairwise_cons.mp hpair_tail).1 x hxr
                linarith
            have h1 : 0 < (q_fac.map (⊥ : Subring ℝ).subtype).eval x := hf_pos x hx_ge
            have h2 : g_val x * ((q_fac.map (⊥ : Subring ℝ).subtype).eval x *
                (q_tail.map (⊥ : Subring ℝ).subtype).eval x) =
                (q_fac.map (⊥ : Subring ℝ).subtype).eval x *
                (g_val x * (q_tail.map (⊥ : Subring ℝ).subtype).eval x) := by ring
            rw [h2]; exact mul_pos h1 (hq_pos x hxt)
        · intro x hx
          rw [Polynomial.map_mul, Polynomial.eval_mul] at hx
          rcases mul_eq_zero.mp hx with h1 | h2
          · rw [(hx_star_uniq x).mp h1]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hq_roots x h2)
        · have h1 : R_tail.card < (x₁ :: rest).length := hR_card (by simp)
          have h2 : (insert x_star R_tail).card ≤ R_tail.card + 1 := Finset.card_insert_le _ _
          simp only [List.length_cons] at h1 ⊢; omega

/-- Helper: conjugation symmetry of `analyticOrderAt (evalDisk f)` on `Metric.closedBall 0 r`. -/
private lemma analyticOrderAt_evalDisk_conj {r : ℝ} {S : Subring ℝ} (_hr0 : 0 < r)
    (f : DiskRing r S) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    analyticOrderAt (evalDisk f) (starRingEnd ℂ z) = analyticOrderAt (evalDisk f) z := by
  rcases f.property with ⟨R, hR, hfR⟩
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right r 0) hR
  have hrR : r < R := lt_of_le_of_lt (le_max_left r 0) hR
  have hzR : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hrR hz
  have hdiff : DifferentiableOn ℂ (evalDisk f) (Metric.ball 0 R) :=
    (evalDisk_analyticOnNhd_ball f hR0 hfR).differentiableOn
  have hball_conj : ∀ w ∈ Metric.ball (0 : ℂ) R, starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) R := by
    intro w hw; simpa [Metric.mem_ball] using hw
  have hle : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) R →
      analyticOrderAt (evalDisk f) w ≤ analyticOrderAt (evalDisk f) (starRingEnd ℂ w) := by
    intro w hw
    by_cases htop : analyticOrderAt (evalDisk f) w = ⊤
    · rw [htop]
      have h1 : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt (evalDisk f) (starRingEnd ℂ w) := fun n =>
        analyticOrderAt_conj_ge Metric.isOpen_ball hball_conj hdiff (fun u _ => evalDisk_conj f u) hw
          (by rw [htop]; exact le_top)
      by_contra hne
      have hlt : analyticOrderAt (evalDisk f) (starRingEnd ℂ w) < ⊤ :=
        lt_top_iff_ne_top.mpr (fun h => hne (le_of_eq h.symm))
      rcases ENat.ne_top_iff_exists.mp (ne_of_lt hlt) with ⟨m, hm⟩
      have := h1 (m + 1)
      rw [← hm] at this
      exact absurd (Nat.cast_le.mp this) (by omega)
    · rcases ENat.ne_top_iff_exists.mp htop with ⟨m, hm⟩
      rw [← hm]
      exact analyticOrderAt_conj_ge Metric.isOpen_ball hball_conj hdiff (fun u _ => evalDisk_conj f u) hw
        (le_of_eq hm)
  exact le_antisymm
    (by simpa [starRingEnd_self_apply] using hle (hball_conj z hzR))
    (hle hzR)

/-- **Lemma 3.3 (`lem:integer-two-entry`)**:
Suppose `f, g ∈ DiskRing r ⊥` (`0 < r < 1`) have no common zero on `closedBall 0 r` and
`IsUnit f.val.constantCoeff` (`f(0) = ±1`). Then there exists an elementary disk matrix
`E ∈ M_2(DiskRing r ⊥)` (`IsElemDisk r ⊥ E`, `E.det = 1`) such that `(E *ᵥ ![f, g]) 0` is a unit
of `DiskRing r ⊥`. -/
lemma lemma_3_3_integer_two_entry {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (k : ℕ) (f g : DiskRing r ⊥),
      IsUnit f.val.constantCoeff →
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z = 0 → evalDisk g z ≠ 0) →
      ({x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR f x = 0}).ncard ≤ k →
      ∃ E : Matrix (Fin 2) (Fin 2) (DiskRing r ⊥),
        IsElemDisk r ⊥ E ∧ E.det = 1 ∧ IsUnit ((E *ᵥ ![f, g]) 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro f g hf0 hcop hk_card
    rcases hf0 with ⟨uf, huf⟩
    have hf0_ne : PowerSeries.constantCoeff f.val ≠ 0 := by
      rw [← huf]; exact uf.ne_zero
    let Zf_set : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) r | evalDisk f z = 0}
    have hZf_fin : Zf_set.Finite := finite_zeros_closedBall hr0 f hf0_ne
    let Zf : Finset ℂ := hZf_fin.toFinset
    have hZf_mem : ∀ z : ℂ, z ∈ Zf ↔ z ∈ Metric.closedBall (0 : ℂ) r ∧ evalDisk f z = 0 := by
      intro z; simp [Zf, Zf_set]
    by_cases hZf_empty : Zf = ∅
    · -- `f` has no zeros on `closedBall 0 r`, hence is already a unit!
      have hf_unit : IsUnit f := isUnit_iff_exists_inv.mpr
        (disk_inv_of_ne_zero hr0 f uf huf.symm fun z hz hf0z => by
          have : z ∈ Zf := (hZf_mem z).mpr ⟨hz, hf0z⟩
          rw [hZf_empty] at this; exact Finset.notMem_empty z this)
      exact ⟨1, IsElemDisk.one r ⊥, Matrix.det_one, by simpa [Matrix.one_mulVec] using hf_unit⟩
    · -- `Zf` is nonempty. Extract the finite set `SR` of real zeros of `f` in `[-r, r]`.
      let SR_set : Set ℝ := {x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR f x = 0}
      have hSR_fin : SR_set.Finite := by
        refine (hZf_fin.preimage (Complex.ofReal_injective.injOn)).subset ?_
        intro x hx
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr hx.1
        · rw [← evalDiskR_coe, hx.2, Complex.ofReal_zero]
      let SR : Finset ℝ := hSR_fin.toFinset
      have hSR_mem : ∀ x : ℝ, x ∈ SR ↔ x ∈ Set.Icc (-r) r ∧ evalDiskR f x = 0 := by
        intro x; simp [SR, SR_set]
      have hSR_card : SR.card ≤ k := by
        rw [← Set.ncard_eq_toFinset_card SR_set hSR_fin]
        exact hk_card
      let xs : List ℝ := SR.sort (· ≤ ·)
      have hxs_pair : xs.Pairwise (· < ·) := by
        have hle := SR.pairwise_sort (· ≤ ·)
        have hnd := SR.sort_nodup (· ≤ ·)
        have hne : xs.Pairwise (· ≠ ·) := hnd
        exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2
      have hxs_props : ∀ x ∈ xs, x ∈ Set.Icc (-r) r ∧ x ≠ 0 ∧ evalDiskR g x ≠ 0 ∧ (x : ℂ) ∈ Zf := by
        intro x hx
        have hxSR : x ∈ SR := (Finset.mem_sort (· ≤ ·)).mp hx
        rcases (hSR_mem x).mp hxSR with ⟨hxI, hfx⟩
        have hx_cb : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) r := by
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr hxI
        have hfxC : evalDisk f (x : ℂ) = 0 := by rw [← evalDiskR_coe, hfx, Complex.ofReal_zero]
        have hx0 : x ≠ 0 := by
          intro h0; subst h0
          rw [Complex.ofReal_zero, evalDisk_at_zero] at hfxC
          have : PowerSeries.constantCoeff f.val = 0 := by
            have h1 : ((PowerSeries.constantCoeff f.val : (⊥ : Subring ℝ)) : ℝ) = 0 :=
              Complex.ofReal_eq_zero.mp hfxC
            exact Subtype.ext h1
          exact hf0_ne this
        have hgx : evalDiskR g x ≠ 0 := by
          intro h0
          apply hcop (x : ℂ) hx_cb hfxC
          rw [← evalDiskR_coe, h0, Complex.ofReal_zero]
        exact ⟨hxI, hx0, hgx, (hZf_mem (x : ℂ)).mpr ⟨hx_cb, hfxC⟩⟩
      rcases exists_sign_change_poly_list hr0 hr1 (evalDiskR g) Zf xs hxs_pair hxs_props with
        ⟨q₀, R_roots, hq₀_u, hq₀_Z, hq₀_pos, hq₀_roots, hq₀_nil, hR_lt⟩
      -- Build the monic real polynomial `g_zeros` encoding `Zf` with exact multiplicities `analyticOrderNatAt (evalDisk f) z`.
      have hord_ne_top : ∀ z ∈ Zf, analyticOrderAt (evalDisk f) z ≠ ⊤ := by
        intro z hz
        rcases f.property with ⟨Rf, hRf, hfRf⟩
        have hRf0 : 0 < Rf := lt_of_le_of_lt (le_max_right r 0) hRf
        have hrRf : r < Rf := lt_of_le_of_lt (le_max_left r 0) hRf
        have han : AnalyticOnNhd ℂ (evalDisk f) (Metric.ball 0 Rf) := evalDisk_analyticOnNhd_ball f hRf0 hfRf
        have h0ne : analyticOrderAt (evalDisk f) 0 ≠ ⊤ := by
          have hf0C : evalDisk f 0 ≠ 0 := by
            rw [evalDisk_at_zero]
            intro h0
            exact hf0_ne (Subtype.ext (Complex.ofReal_eq_zero.mp h0))
          rw [(han 0 (Metric.mem_ball_self hRf0)).analyticOrderAt_eq_zero.mpr hf0C]
          exact ENat.zero_ne_top
        exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) Rf).isPreconnected
          (Metric.mem_ball_self hRf0) (Metric.closedBall_subset_ball hrRf ((hZf_mem z).mp hz).1) h0ne
      let gC : ℂ[X] := ∏ z ∈ Zf, (Polynomial.X - Polynomial.C z) ^ analyticOrderNatAt (evalDisk f) z
      have hgC_mon : gC.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun z _ => (Polynomial.monic_X_sub_C z).pow _
      have hZf_conj : ∀ z ∈ Zf, starRingEnd ℂ z ∈ Zf := by
        intro z hz
        rcases (hZf_mem z).mp hz with ⟨hz_cb, hfz⟩
        refine (hZf_mem _).mpr ⟨by simpa [Metric.mem_closedBall] using hz_cb, ?_⟩
        rw [evalDisk_conj, hfz, map_zero]
      have hordNat_conj : ∀ z ∈ Zf, analyticOrderNatAt (evalDisk f) (starRingEnd ℂ z) =
          analyticOrderNatAt (evalDisk f) z := by
        intro z hz
        have heq := analyticOrderAt_evalDisk_conj hr0 f ((hZf_mem z).mp hz).1
        have h1 : (analyticOrderNatAt (evalDisk f) (starRingEnd ℂ z) : ℕ∞) =
            (analyticOrderNatAt (evalDisk f) z : ℕ∞) := by
          rw [Nat.cast_analyticOrderNatAt (hord_ne_top _ (hZf_conj z hz)),
            Nat.cast_analyticOrderNatAt (hord_ne_top z hz), heq]
        exact Nat.cast_injective h1
      have hgC_conj : gC.map (starRingEnd ℂ) = gC := by
        dsimp [gC]
        rw [Polynomial.map_prod]
        refine Finset.prod_bij (fun z _ => starRingEnd ℂ z) ?_ ?_ ?_ ?_
        · intro z hz; exact hZf_conj z hz
        · intro z₁ _ z₂ _ h; exact (starRingEnd ℂ).injective h
        · intro w hw
          refine ⟨starRingEnd ℂ w, hZf_conj w hw, starRingEnd_self_apply w⟩
        · intro z hz
          simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            hordNat_conj z hz]
      rcases exists_real_poly_of_map_conj_eq gC hgC_conj with ⟨g_zeros, hg_zeros_map⟩
      have hg_zeros_mon : g_zeros.Monic := by
        have hlc : (g_zeros.map Complex.ofRealHom).leadingCoeff = 1 := by
          rw [hg_zeros_map]; exact hgC_mon.leadingCoeff
        rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at hlc
        exact Complex.ofReal_injective (by simpa using hlc)
      have hordNat_pos : ∀ z ∈ Zf, 1 ≤ analyticOrderNatAt (evalDisk f) z := by
        intro z hz
        rcases f.property with ⟨Rf, hRf, hfRf⟩
        have hRf0 : 0 < Rf := lt_of_le_of_lt (le_max_right r 0) hRf
        have hrRf : r < Rf := lt_of_le_of_lt (le_max_left r 0) hRf
        have han : AnalyticAt ℂ (evalDisk f) z :=
          evalDisk_analyticOnNhd_ball f hRf0 hfRf z (Metric.closedBall_subset_ball hrRf ((hZf_mem z).mp hz).1)
        have hne0 : analyticOrderAt (evalDisk f) z ≠ 0 :=
          han.analyticOrderAt_ne_zero.mpr ((hZf_mem z).mp hz).2
        rw [← Nat.cast_analyticOrderNatAt (hord_ne_top z hz)] at hne0
        have hnat : analyticOrderNatAt (evalDisk f) z ≠ 0 := by exact_mod_cast hne0
        omega
      have hgC_root_iff : ∀ z : ℂ, gC.IsRoot z ↔ z ∈ Zf := by
        intro z
        rw [Polynomial.IsRoot.def]
        dsimp [gC]
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        constructor
        · rintro ⟨w, hw, hev⟩
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
          have hzw : z - w = 0 := eq_zero_of_pow_eq_zero hev
          rwa [sub_eq_zero.mp hzw]
        · intro hz
          refine ⟨z, hz, ?_⟩
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
          exact zero_pow (by have := hordNat_pos z hz; omega)
      have hgC_mult : ∀ z ∈ Zf, gC.rootMultiplicity z = analyticOrderNatAt (evalDisk f) z := by
        intro z hz
        dsimp [gC]
        rw [← Finset.mul_prod_erase _ _ hz]
        have hne_p : (Polynomial.X - Polynomial.C z) ^ analyticOrderNatAt (evalDisk f) z *
            ∏ w ∈ Zf.erase z, (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt (evalDisk f) w ≠ 0 := by
          rw [Finset.mul_prod_erase Zf (fun w => (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt (evalDisk f) w) hz]
          exact hgC_mon.ne_zero
        rw [Polynomial.rootMultiplicity_mul hne_p, Polynomial.rootMultiplicity_X_sub_C_pow]
        have h0 : (∏ w ∈ Zf.erase z, (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt (evalDisk f) w).rootMultiplicity z = 0 := by
          rw [Polynomial.rootMultiplicity_eq_zero_iff]
          intro hroot
          exfalso
          change (∏ w ∈ Zf.erase z, (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt (evalDisk f) w).eval z = 0 at hroot
          rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
          rcases hroot with ⟨w, hw, hev⟩
          have hwne : w ≠ z := (Finset.mem_erase.mp hw).1
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
          exact hwne (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hev)).symm
        rw [h0, add_zero]
      -- Match jets of `F(w) = evalDisk g w / q₀_C(w)` at `Zf` via `exists_real_poly_matching_jets`.
      rcases g.property with ⟨Rg, hRg, hgRg⟩
      have hRg0 : 0 < Rg := lt_of_le_of_lt (le_max_right r 0) hRg
      have hrRg : r < Rg := lt_of_le_of_lt (le_max_left r 0) hRg
      let q₀C : ℂ[X] := q₀.map (Complex.ofRealHom.comp (⊥ : Subring ℝ).subtype)
      let U_open : Set ℂ := Metric.ball (0 : ℂ) Rg \ {w : ℂ | q₀C.eval w = 0}
      have hU_open : IsOpen U_open :=
        Metric.isOpen_ball.sdiff (isClosed_eq q₀C.continuous continuous_const)
      have hq₀C_conj : ∀ w : ℂ, q₀C.eval (starRingEnd ℂ w) = starRingEnd ℂ (q₀C.eval w) := by
        intro w
        have h1 : q₀C = (q₀.map (⊥ : Subring ℝ).subtype).map Complex.ofRealHom := by
          dsimp [q₀C]; rw [Polynomial.map_map]
        rw [h1, Polynomial.eval_map, Polynomial.eval_map]
        have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by ext x; simp
        have h2 := (Polynomial.hom_eval₂ (q₀.map (⊥ : Subring ℝ).subtype) Complex.ofRealHom (starRingEnd ℂ) w).symm
        rwa [hcomp] at h2
      have hU_conj : ∀ w ∈ U_open, starRingEnd ℂ w ∈ U_open := by
        intro w ⟨hw1, hw2⟩
        refine ⟨by simpa [Metric.mem_ball] using hw1, ?_⟩
        simp only [Set.mem_ofPred_eq] at hw2 ⊢
        rw [hq₀C_conj w]; exact fun h => hw2 ((map_eq_zero (starRingEnd ℂ)).mp h)
      let F : ℂ → ℂ := fun w => evalDisk g w / q₀C.eval w
      have hF_diff : DifferentiableOn ℂ F U_open := by
        refine ((evalDisk_analyticOnNhd_ball g hRg0 hgRg).differentiableOn.mono Set.sdiff_subset).fun_div
          (q₀C.differentiable.differentiableOn.mono (Set.subset_univ _)) fun w hw => hw.2
      have hF_conj : ∀ w ∈ U_open, F (starRingEnd ℂ w) = starRingEnd ℂ (F w) := by
        intro w _; dsimp [F]; rw [evalDisk_conj, hq₀C_conj, map_div₀]
      have hg_roots_U : ∀ z : ℂ, (g_zeros.map Complex.ofRealHom).IsRoot z → z ∈ U_open := by
        intro z hz
        rw [hg_zeros_map, hgC_root_iff] at hz
        exact ⟨Metric.closedBall_subset_ball hrRg ((hZf_mem z).mp hz).1, hq₀_Z z hz⟩
      rcases exists_real_poly_matching_jets hU_open hU_conj hF_diff hF_conj
          g_zeros.natDegree g_zeros le_rfl hg_zeros_mon hg_roots_U with ⟨h_poly, hh_match⟩
      -- Check hypotheses of Lemma 3.2 on `(g_zeros, h_poly)`.
      have hg_lt1 : ∀ z : ℂ, (g_zeros.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1 := by
        intro z hz
        rw [hg_zeros_map, hgC_root_iff] at hz
        exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using ((hZf_mem z).mp hz).1) hr1
      have hg_ne0 : ∀ z : ℂ, (g_zeros.map Complex.ofRealHom).IsRoot z → z ≠ 0 := by
        intro z hz h0; subst h0
        rw [hg_zeros_map, hgC_root_iff] at hz
        have hfz := ((hZf_mem 0).mp hz).2
        rw [evalDisk_at_zero] at hfz
        exact hf0_ne (Subtype.ext (Complex.ofReal_eq_zero.mp hfz))
      have hh_eq_F : ∀ z ∈ Zf, (h_poly.map Complex.ofRealHom).eval z = F z := by
        intro z hz
        have hz_r : (g_zeros.map Complex.ofRealHom).IsRoot z := by
          rw [hg_zeros_map, hgC_root_iff]; exact hz
        have hord := hh_match z hz_r
        rw [hg_zeros_map, hgC_mult z hz] at hord
        have hpos : (1 : ℕ∞) ≤ analyticOrderAt (fun w => (h_poly.map Complex.ofRealHom).eval w - F w) z :=
          le_trans (by exact_mod_cast hordNat_pos z hz) hord
        have hne0 : analyticOrderAt (fun w => (h_poly.map Complex.ofRealHom).eval w - F w) z ≠ 0 := by
          intro h0; rw [h0] at hpos; exact absurd hpos (by decide)
        exact sub_eq_zero.mp (apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w => (h_poly.map Complex.ofRealHom).eval w - F w) hne0)
      have hh_ne : ∀ z : ℂ, (g_zeros.map Complex.ofRealHom).IsRoot z →
          (h_poly.map Complex.ofRealHom).eval z ≠ 0 := by
        intro z hz
        rw [hg_zeros_map, hgC_root_iff] at hz
        rw [hh_eq_F z hz]
        exact div_ne_zero (hcop z ((hZf_mem z).mp hz).1 ((hZf_mem z).mp hz).2) (hq₀_Z z hz)
      have hh_pos : ∀ x : ℝ, g_zeros.IsRoot x → 0 < h_poly.eval x := by
        intro x hx
        have hxC_r : (g_zeros.map Complex.ofRealHom).IsRoot (x : ℂ) := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_map]
          have h1 := (Polynomial.hom_eval₂ g_zeros (RingHom.id ℝ) Complex.ofRealHom x).symm
          rw [Polynomial.eval₂_id] at h1
          have h2 : ((g_zeros.eval x : ℝ) : ℂ) = 0 := by rw [hx, Complex.ofReal_zero]
          simpa using h1.trans h2
        have hxZf : (x : ℂ) ∈ Zf := by rwa [hg_zeros_map, hgC_root_iff] at hxC_r
        have hxSR : x ∈ SR := by
          refine (hSR_mem x).mpr ⟨?_, ?_⟩
          · have hnorm : |x| ≤ r := by
              simpa [Metric.mem_closedBall, Complex.norm_real] using ((hZf_mem _).mp hxZf).1
            exact abs_le.mp hnorm
          · have h1 := ((hZf_mem _).mp hxZf).2
            rw [← evalDiskR_coe] at h1
            exact Complex.ofReal_eq_zero.mp h1
        have hx_xs : x ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hxSR
        have hprod_pos : 0 < evalDiskR g x * (q₀.map (⊥ : Subring ℝ).subtype).eval x := hq₀_pos x hx_xs
        have hdiv_pos : 0 < evalDiskR g x / (q₀.map (⊥ : Subring ℝ).subtype).eval x := by
          have hqne : (q₀.map (⊥ : Subring ℝ).subtype).eval x ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
          have hsq : 0 < ((q₀.map (⊥ : Subring ℝ).subtype).eval x) ^ 2 := sq_pos_of_ne_zero hqne
          have heq : evalDiskR g x / (q₀.map (⊥ : Subring ℝ).subtype).eval x =
              (evalDiskR g x * (q₀.map (⊥ : Subring ℝ).subtype).eval x) /
                ((q₀.map (⊥ : Subring ℝ).subtype).eval x) ^ 2 := by field_simp
          rw [heq]; exact div_pos hprod_pos hsq
        have hval : ((h_poly.eval x : ℝ) : ℂ) =
            ((evalDiskR g x / (q₀.map (⊥ : Subring ℝ).subtype).eval x : ℝ) : ℂ) := by
          have h1 : (h_poly.map Complex.ofRealHom).eval (x : ℂ) = ((h_poly.eval x : ℝ) : ℂ) := by
            rw [Polynomial.eval_map]
            simpa [Polynomial.eval₂_id] using (Polynomial.hom_eval₂ h_poly (RingHom.id ℝ) Complex.ofRealHom x).symm
          rw [← h1, hh_eq_F (x : ℂ) hxZf]
          dsimp [F]
          rw [Complex.ofReal_div, evalDiskR_coe]
          congr 1
          rw [← evalDisk_polyToDisk_bot (r := r) q₀ (x : ℂ), ← evalDiskR_coe, evalDiskR_polyToDisk_bot]
        exact (Complex.ofReal_injective hval).symm ▸ hdiv_pos
      -- Apply Lemma 3.2!
      rcases lemma_3_2_integer_unit_interpolation hr0 hr1 hg_zeros_mon hg_lt1 hg_ne0 hh_ne hh_pos
          (N := 1) le_rfl with ⟨U_disk, hU_unit, _hU_const, _hU_vanish, hU_match⟩
      -- Divide `polyToDisk r ⊥ q₀ * U_disk - g` by `f` in `DiskRing r ⊥` via `disk_div_of_analyticOrder_le`!
      let target : DiskRing r ⊥ := polyToDisk r (⊥ : Subring ℝ) q₀ * U_disk - g
      have hdiv_ord : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z = 0 →
          analyticOrderAt (evalDisk f) z ≤ analyticOrderAt (evalDisk target) z := by
        intro z hz hfz
        have hzZf : z ∈ Zf := (hZf_mem z).mpr ⟨hz, hfz⟩
        have hz_r : (g_zeros.map Complex.ofRealHom).IsRoot z := by
          rw [hg_zeros_map, hgC_root_iff]; exact hzZf
        have hz_U : z ∈ U_open := hg_roots_U z hz_r
        have hord_f : analyticOrderAt (evalDisk f) z = (gC.rootMultiplicity z : ℕ∞) := by
          rw [hgC_mult z hzZf, Nat.cast_analyticOrderNatAt (hord_ne_top z hzZf)]
        rw [hord_f]
        have h1 : (gC.rootMultiplicity z : ℕ∞) ≤
            analyticOrderAt (fun w => evalDisk U_disk w - (h_poly.map Complex.ofRealHom).eval w) z := by
          simpa [hg_zeros_map] using hU_match z hz_r
        have h2 : (gC.rootMultiplicity z : ℕ∞) ≤
            analyticOrderAt (fun w => (h_poly.map Complex.ofRealHom).eval w - F w) z := by
          simpa [hg_zeros_map] using hh_match z hz_r
        have hUF : (gC.rootMultiplicity z : ℕ∞) ≤ analyticOrderAt (fun w => evalDisk U_disk w - F w) z := by
          have hsplit : (fun w => evalDisk U_disk w - F w) =
              fun w => (evalDisk U_disk w - (h_poly.map Complex.ofRealHom).eval w) +
                ((h_poly.map Complex.ofRealHom).eval w - F w) := by ext w; ring
          rw [hsplit]; exact le_trans (le_min h1 h2) le_analyticOrderAt_add
        -- Near `z`, `evalDisk target w = q₀C.eval w * (evalDisk U_disk w - F w)`!
        rcases U_disk.property with ⟨RU, hRU, hU_wn⟩
        have hrRU : r < RU := lt_of_le_of_lt (le_max_left r 0) hRU
        rcases (polyToDisk r (⊥ : Subring ℝ) q₀).property with ⟨Rq, hRq, hq_wn⟩
        have hrRq : r < Rq := lt_of_le_of_lt (le_max_left r 0) hRq
        rcases (polyToDisk r (⊥ : Subring ℝ) q₀ * U_disk).property with ⟨Rprod, hRprod, hprod_wn⟩
        have hrRprod : r < Rprod := lt_of_le_of_lt (le_max_left r 0) hRprod
        let R_all : ℝ := min Rq (min Rprod RU)
        have hrRall : r < R_all := lt_min hrRq (lt_min hrRprod hrRU)
        have hev : evalDisk target =ᶠ[𝓝 z] (fun w => q₀C.eval w * (evalDisk U_disk w - F w)) := by
          have hmem : Metric.ball (0 : ℂ) R_all ∩ U_open ∈ 𝓝 z :=
            (Metric.isOpen_ball.inter hU_open).mem_nhds ⟨Metric.closedBall_subset_ball hrRall hz, hz_U⟩
          filter_upwards [hmem] with w ⟨hwA, hwO⟩
          have hw_lt : ‖w‖ < R_all := by simpa [Metric.mem_ball] using hwA
          have hw_le_Rq : ‖w‖ ≤ Rq := le_of_lt (lt_of_lt_of_le hw_lt (min_le_left _ _))
          have hw_le_Rprod : ‖w‖ ≤ Rprod :=
            le_of_lt (lt_of_lt_of_le hw_lt ((min_le_right _ _).trans (min_le_left _ _)))
          have hw_le_RU : ‖w‖ ≤ RU :=
            le_of_lt (lt_of_lt_of_le hw_lt ((min_le_right _ _).trans (min_le_right _ _)))
          have hw_le_Rg : ‖w‖ ≤ Rg := le_of_lt (by simpa [Metric.mem_ball] using hwO.1)
          have hqne : q₀C.eval w ≠ 0 := hwO.2
          have hsum_q : Summable (fun n => ‖((PowerSeries.coeff n (polyToDisk r (⊥ : Subring ℝ) q₀).val : (⊥ : Subring ℝ)) : ℂ) * w ^ n‖) := by
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hq_wn
            rw [norm_mul, norm_pow, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_Rq n) (abs_nonneg _)
          have hsum_U : Summable (fun n => ‖((PowerSeries.coeff n U_disk.val : (⊥ : Subring ℝ)) : ℂ) * w ^ n‖) := by
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hU_wn
            rw [norm_mul, norm_pow, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_RU n) (abs_nonneg _)
          have hsum_g : Summable (fun n => ((PowerSeries.coeff n g.val : (⊥ : Subring ℝ)) : ℂ) * w ^ n) := by
            refine Summable.of_norm_bounded hgRg fun n => ?_
            rw [norm_mul, norm_pow, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_Rg n) (abs_nonneg _)
          have hsum_prod : Summable (fun n => ((PowerSeries.coeff n (polyToDisk r (⊥ : Subring ℝ) q₀ * U_disk).val : (⊥ : Subring ℝ)) : ℂ) * w ^ n) := by
            refine Summable.of_norm_bounded hprod_wn fun n => ?_
            rw [norm_mul, norm_pow, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le_Rprod n) (abs_nonneg _)
          dsimp [target]
          rw [evalDisk_sub _ _ hsum_prod hsum_g, evalDisk_mul_of_norm_summable _ _ hsum_q hsum_U,
            evalDisk_polyToDisk_bot]
          dsimp [q₀C, F]
          rw [mul_sub, mul_div_cancel₀ _ hqne]
        rw [analyticOrderAt_congr hev]
        have hmul_eq : (fun w => q₀C.eval w * (evalDisk U_disk w - F w)) =
            (fun w => q₀C.eval w) * (fun w => evalDisk U_disk w - F w) := rfl
        have hUF_an : AnalyticAt ℂ (fun w => evalDisk U_disk w - F w) z :=
          (evalDisk_analyticOnNhd_closedBall U_disk z hz).sub
            ((Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hF_diff z hz_U)
        rw [hmul_eq, analyticOrderAt_mul (poly_analyticAt_eval q₀C z) hUF_an]
        exact hUF.trans le_add_self
      rcases disk_div_of_analyticOrder_le hr0 f target uf huf.symm hdiv_ord with ⟨q_disk, hfq⟩
      -- Apply transvection `g' = g + q_disk * f = polyToDisk q₀ * U_disk`, then signed swap `(f, g') ↦ (g', -f)`.
      let g' : DiskRing r ⊥ := polyToDisk r (⊥ : Subring ℝ) q₀ * U_disk
      let E₁ : Matrix (Fin 2) (Fin 2) (DiskRing r ⊥) := Matrix.transvection 1 0 q_disk
      let S_swap : Matrix (Fin 2) (Fin 2) (DiskRing r ⊥) := signedSwapElem (0 : Fin 2) 1 1 1
      have hE₁ : IsElemDisk r ⊥ E₁ := IsElemDisk.transvection 1 0 (by decide) q_disk
      have hE₁_det : E₁.det = 1 := Matrix.det_transvection_of_ne 1 0 (by decide) q_disk
      have hS_elem : IsElemDisk r ⊥ S_swap := isElemDisk_signedSwap (by decide : (0 : Fin 2) ≠ 1) 1 1
      have hS_det : S_swap.det = 1 := by
        simp only [S_swap, signedSwapElem, Matrix.det_mul,
          Matrix.det_transvection_of_ne (0 : Fin 2) 1 (by decide),
          Matrix.det_transvection_of_ne (1 : Fin 2) 0 (by decide), mul_one]
      have hstep_vec : (S_swap * E₁) *ᵥ ![f, g] = ![g', -f] := by
        have h1 : E₁ *ᵥ ![f, g] = ![f, g'] := by
          funext i; fin_cases i
          · change (E₁ *ᵥ ![f, g]) 0 = f
            simp [E₁, Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · change (E₁ *ᵥ ![f, g]) 1 = g'
            have hrow : (E₁ *ᵥ ![f, g]) 1 = q_disk * f + g := by
              simp [E₁, Matrix.transvection, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [hrow, mul_comm, hfq]
            dsimp [target, g']; ring
        rw [← Matrix.mulVec_mulVec, h1]
        ext i; fin_cases i
        · simp [S_swap, signedSwapElem_apply (by decide : (0 : Fin 2) ≠ 1) (mul_one (1 : DiskRing r ⊥)),
            Matrix.mulVec, dotProduct]
        · simp [S_swap, signedSwapElem_apply (by decide : (0 : Fin 2) ≠ 1) (mul_one (1 : DiskRing r ⊥)),
            Matrix.mulVec, dotProduct]
      by_cases hxs_nil : xs = []
      · -- `q₀ = 1`, so `g' = U_disk` is ALREADY a unit!
        have hq₀1 : q₀ = 1 := hq₀_nil hxs_nil
        have hg'_unit : IsUnit g' := by
          have : g' = U_disk := by
            dsimp [g']; rw [hq₀1, map_one, one_mul]
          rwa [this]
        refine ⟨S_swap * E₁, IsElemDisk.mul hS_elem hE₁,
          by rw [Matrix.det_mul, hS_det, hE₁_det, mul_one], ?_⟩
        rw [hstep_vec]; simpa using hg'_unit
      · -- `xs` is nonempty (`1 ≤ xs.length = SR.card ≤ k`), and `g'` has strictly `< xs.length ≤ k` real zeros in `[-r, r]`!
        have hg'_const : IsUnit g'.val.constantCoeff := by
          dsimp [g']
          rw [map_mul]
          have hq_c : (polyToDisk r (⊥ : Subring ℝ) q₀).val.constantCoeff = q₀.coeff 0 := by
            rw [show (polyToDisk r (⊥ : Subring ℝ) q₀).val = (q₀ : PowerSeries (⊥ : Subring ℝ)) from rfl,
              Polynomial.constantCoeff_coe]
          have hU_c : IsUnit U_disk.val.constantCoeff := by
            rcases hU_unit with ⟨uU, huU⟩
            have h1 : U_disk.val.constantCoeff * uU.inv.val.constantCoeff = 1 := by
              rw [← map_mul PowerSeries.constantCoeff]
              have : (U_disk * uU.inv).val = 1 := by rw [← huU, uU.val_inv]; rfl
              change PowerSeries.constantCoeff (U_disk * uU.inv).val = 1
              rw [this, map_one]
            exact isUnit_iff_exists_inv.mpr ⟨uU.inv.val.constantCoeff, h1⟩
          rw [hq_c]; exact hq₀_u.mul hU_c
        have hg'_cop : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk g' z = 0 → evalDisk (-f) z ≠ 0 := by
          intro z hz hg'z hf_neg
          have hfz : evalDisk f z = 0 := by
            have : evalDisk (-f) z = -evalDisk f z := evalDisk_neg f z
            rw [this, neg_eq_zero] at hf_neg; exact hf_neg
          have hzZf : z ∈ Zf := (hZf_mem z).mpr ⟨hz, hfz⟩
          have hwr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
          have hg'_mul : evalDisk g' z = evalDisk (polyToDisk r (⊥ : Subring ℝ) q₀) z * evalDisk U_disk z :=
            (evalDiskHom z hwr).map_mul _ _
          rw [hg'_mul] at hg'z
          rcases mul_eq_zero.mp hg'z with hq0 | hU0
          · rw [evalDisk_polyToDisk_bot] at hq0; exact hq₀_Z z hzZf hq0
          · rcases hU_unit with ⟨uU, huU⟩
            have h1 : evalDisk U_disk z * evalDisk uU.inv z = 1 := by
              change (evalDiskHom z hwr) U_disk * (evalDiskHom z hwr) uU.inv = 1
              rw [← map_mul, ← huU, uU.val_inv, map_one]
            rw [hU0, zero_mul] at h1; exact zero_ne_one h1
        have hg'_real_card : ({x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR g' x = 0}).ncard ≤ R_roots.card := by
          have hsub : {x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR g' x = 0} ⊆ (R_roots : Set ℝ) := by
            intro x ⟨hxI, hgx⟩
            have hx_cb : ‖(x : ℂ)‖ ≤ r := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr hxI
            have hgC : evalDisk g' (x : ℂ) = 0 := by rw [← evalDiskR_coe, hgx, Complex.ofReal_zero]
            have hmul : evalDisk g' (x : ℂ) =
                evalDisk (polyToDisk r (⊥ : Subring ℝ) q₀) (x : ℂ) * evalDisk U_disk (x : ℂ) :=
              (evalDiskHom (x : ℂ) hx_cb).map_mul _ _
            rw [hmul] at hgC
            have hUne : evalDisk U_disk (x : ℂ) ≠ 0 := by
              intro h0
              rcases hU_unit with ⟨uU, huU⟩
              have h1 : evalDisk U_disk (x : ℂ) * evalDisk uU.inv (x : ℂ) = 1 := by
                change (evalDiskHom (x : ℂ) hx_cb) U_disk * (evalDiskHom (x : ℂ) hx_cb) uU.inv = 1
                rw [← map_mul, ← huU, uU.val_inv, map_one]
              rw [h0, zero_mul] at h1; exact zero_ne_one h1
            have hqC : evalDisk (polyToDisk r (⊥ : Subring ℝ) q₀) (x : ℂ) = 0 :=
              (mul_eq_zero.mp hgC).resolve_right hUne
            have hqR : (q₀.map (⊥ : Subring ℝ).subtype).eval x = 0 := by
              rw [← evalDiskR_polyToDisk_bot (r := r) q₀ x]
              rw [← evalDiskR_coe] at hqC
              exact Complex.ofReal_eq_zero.mp hqC
            exact hq₀_roots x hqR
          calc ({x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR g' x = 0}).ncard
              ≤ (R_roots : Set ℝ).ncard := Set.ncard_le_ncard hsub R_roots.finite_toSet
            _ = R_roots.card := Set.ncard_coe_finset R_roots
        have hR_lt_k : R_roots.card < k := by
          have h1 : R_roots.card < xs.length := hR_lt hxs_nil
          have h2 : xs.length = SR.card := Finset.length_sort (· ≤ ·)
          omega
        rcases ih R_roots.card hR_lt_k g' (-f) hg'_const hg'_cop hg'_real_card with
          ⟨E₂, hE₂, hE₂_det, hE₂_unit⟩
        refine ⟨E₂ * (S_swap * E₁), IsElemDisk.mul hE₂ (IsElemDisk.mul hS_elem hE₁),
          by rw [Matrix.det_mul, Matrix.det_mul, hE₂_det, hS_det, hE₁_det, mul_one, mul_one], ?_⟩
        rw [← Matrix.mulVec_mulVec, hstep_vec]
        exact hE₂_unit

/-! ### Part 2: Integral disk normalization (`integer_disk_normalization`) -/

/-- Embed a `2 × 2` matrix `E` onto two distinct coordinates `a ≠ b` of `Fin l`, acting as the
identity on all other coordinates. -/
def embedTwoMatrix {R : Type*} [CommRing R] {l : ℕ} (a b : Fin l) (_hab : a ≠ b)
    (E : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j =>
    if i = a then (if j = a then E 0 0 else if j = b then E 0 1 else 0)
    else if i = b then (if j = a then E 1 0 else if j = b then E 1 1 else 0)
    else if i = j then 1 else 0

lemma embedTwoMatrix_one {R : Type*} [CommRing R] {l : ℕ} {a b : Fin l} (hab : a ≠ b) :
    embedTwoMatrix a b hab (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  simp only [embedTwoMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i
    · subst hja; simp
    · by_cases hjb : j = b
      · subst hjb; simp [hab, Ne.symm hab]
      · simp [hja, hjb, Ne.symm hja]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja; simp [Ne.symm hab]
      · by_cases hjb : j = i
        · subst hjb; simp [Ne.symm hab]
        · simp [hja, hjb, Ne.symm hjb, Ne.symm hab]
    · simp [hia, hib]

lemma embedTwoMatrix_mul {R : Type*} [CommRing R] {l : ℕ} {a b : Fin l} (hab : a ≠ b)
    (E₁ E₂ : Matrix (Fin 2) (Fin 2) R) :
    embedTwoMatrix a b hab (E₁ * E₂) = embedTwoMatrix a b hab E₁ * embedTwoMatrix a b hab E₂ := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hia : i = a
  · subst hia
    have hsum : ∑ k : Fin l, embedTwoMatrix i b hab E₁ i k * embedTwoMatrix i b hab E₂ k j =
        embedTwoMatrix i b hab E₁ i i * embedTwoMatrix i b hab E₂ i j +
        embedTwoMatrix i b hab E₁ i b * embedTwoMatrix i b hab E₂ b j := by
      have hpair : ({i, b} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hab]
      · intro k _ hk
        have hki : k ≠ i := fun h => hk (by simp [h])
        have hkb : k ≠ b := fun h => hk (by simp [h])
        simp [embedTwoMatrix, hki, hkb]
    rw [hsum]
    by_cases hji : j = i
    · subst hji; simp [embedTwoMatrix, Ne.symm hab, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hjb : j = b
      · subst hjb; simp [embedTwoMatrix, Ne.symm hab, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [embedTwoMatrix, Ne.symm hab, hji, hjb]
  · by_cases hib : i = b
    · subst hib
      have hsum : ∑ k : Fin l, embedTwoMatrix a i hab E₁ i k * embedTwoMatrix a i hab E₂ k j =
          embedTwoMatrix a i hab E₁ i a * embedTwoMatrix a i hab E₂ a j +
          embedTwoMatrix a i hab E₁ i i * embedTwoMatrix a i hab E₂ i j := by
        have hpair : ({a, i} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hab]
        · intro k _ hk
          have hka : k ≠ a := fun h => hk (by simp [h])
          have hki : k ≠ i := fun h => hk (by simp [h])
          simp [embedTwoMatrix, hka, hki, Ne.symm hab]
      rw [hsum]
      by_cases hja : j = a
      · subst hja; simp [embedTwoMatrix, Ne.symm hab, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hji : j = i
        · subst hji; simp [embedTwoMatrix, Ne.symm hab, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [embedTwoMatrix, Ne.symm hab, hja, hji]
    · rw [Finset.sum_eq_single i]
      · simp [embedTwoMatrix, hia, hib]
      · intro k _ hki; simp [embedTwoMatrix, hia, hib, Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h

lemma embedTwoMatrix_transvection {R : Type*} [CommRing R] {l : ℕ} {a b : Fin l} (hab : a ≠ b)
    (i j : Fin 2) (hij : i ≠ j) (c : R) :
    embedTwoMatrix a b hab (Matrix.transvection i j c) =
      Matrix.transvection (if i = 0 then a else b) (if j = 0 then a else b) c := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · ext r s
    simp only [embedTwoMatrix, Matrix.of_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    by_cases hra : r = a
    · subst hra
      by_cases hsa : s = r
      · subst hsa; simp [Ne.symm hab]
      · by_cases hsb : s = b
        · subst hsb; simp [hab, Ne.symm hab]
        · simp [hsa, hsb, Ne.symm hsa, Ne.symm hsb]
    · by_cases hrb : r = b
      · subst hrb
        by_cases hsa : s = a
        · subst hsa; simp [Ne.symm hab]
        · by_cases hsb : s = r
          · subst hsb; simp [hsa, hab]
          · simp [hsa, hsb, Ne.symm hsb, Ne.symm hab]
      · simp [hra, hrb, Ne.symm hra]
  · ext r s
    simp only [embedTwoMatrix, Matrix.of_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    by_cases hra : r = a
    · subst hra
      by_cases hsa : s = r
      · subst hsa; simp [Ne.symm hab]
      · by_cases hsb : s = b
        · subst hsb; simp [hab, Ne.symm hab]
        · simp [hsa, hsb, Ne.symm hsa]
    · by_cases hrb : r = b
      · subst hrb
        by_cases hsa : s = a
        · subst hsa; simp [Ne.symm hab]
        · by_cases hsb : s = r
          · subst hsb; simp [hsa, hab]
          · simp [hsa, hsb, Ne.symm hsa, Ne.symm hsb, Ne.symm hab]
      · simp [hra, hrb, Ne.symm hrb]
  · exact absurd rfl hij

lemma isElemDisk_embedTwoMatrix {r : ℝ} {S : Subring ℝ} {l : ℕ} {a b : Fin l} (hab : a ≠ b)
    {E : Matrix (Fin 2) (Fin 2) (DiskRing r S)} (hE : IsElemDisk r S E) :
    IsElemDisk r S (embedTwoMatrix a b hab E) := by
  induction hE with
  | constUnit A =>
    let embA : (Matrix (Fin l) (Fin l) S)ˣ :=
      ⟨embedTwoMatrix a b hab A.val, embedTwoMatrix a b hab A.inv,
        by rw [← embedTwoMatrix_mul, A.val_inv, embedTwoMatrix_one],
        by rw [← embedTwoMatrix_mul, A.inv_val, embedTwoMatrix_one]⟩
    have hmap : embedTwoMatrix a b hab (A.val.map (constToDisk r S)) =
        embA.val.map (constToDisk r S) := by
      ext i j
      simp only [embA, embedTwoMatrix, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [hmap]
    exact IsElemDisk.constUnit embA
  | transvection i j hij c =>
    rw [embedTwoMatrix_transvection hab i j hij c]
    have hne : (if i = 0 then a else b) ≠ (if j = 0 then a else b) := by
      fin_cases i <;> fin_cases j <;> simp [hab, Ne.symm hab] at hij ⊢
    exact IsElemDisk.transvection _ _ hne c
  | mul _ _ ih₁ ih₂ =>
    rw [embedTwoMatrix_mul]
    exact IsElemDisk.mul ih₁ ih₂

lemma embedTwoMatrix_mul_apply_left {R : Type*} [CommRing R] {l : ℕ} {a b : Fin l} (hab : a ≠ b)
    (E : Matrix (Fin 2) (Fin 2) R) (M : Matrix (Fin l) (Fin l) R) (c : Fin l) :
    (embedTwoMatrix a b hab E * M) a c = (E *ᵥ ![M a c, M b c]) 0 := by
  rw [Matrix.mul_apply]
  have hpair : ({a, b} : Finset (Fin l)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair hab]
    simp [embedTwoMatrix, Ne.symm hab, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro k _ hk
    have hka : k ≠ a := fun h => hk (by simp [h])
    have hkb : k ≠ b := fun h => hk (by simp [h])
    simp [embedTwoMatrix, hka, hkb]

/-- Embed an `(s - 1) × (s - 1)` matrix in the top-left block of an `s × s` matrix (identity at
the last coordinate `s - 1`). -/
def embedTopLeft {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
  Matrix.of fun i j =>
    if hi : i.val < s then
      if hj : j.val < s then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

lemma embedTopLeft_one {R : Type*} [CommRing R] {s : ℕ} :
    embedTopLeft (1 : Matrix (Fin s) (Fin s) R) = 1 := by
  ext i j
  simp only [embedTopLeft, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.val < s
  · by_cases hj : j.val < s
    · rw [dif_pos hi, dif_pos hj]
      by_cases hij : i = j
      · subst hij; simp
      · have : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin s → ℕ) h))
        simp [hij, this]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [dif_pos hi, dif_neg hj, if_neg hij]
  · rw [dif_neg hi]

lemma embedTopLeft_mul {R : Type*} [CommRing R] {s : ℕ} (A B : Matrix (Fin s) (Fin s) R) :
    embedTopLeft (A * B) = embedTopLeft A * embedTopLeft B := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < s
  · by_cases hj : j.val < s
    · rw [embedTopLeft, Matrix.of_apply, dif_pos hi, dif_pos hj, Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hlast : embedTopLeft A i (Fin.last s) * embedTopLeft B (Fin.last s) j = 0 := by
        simp [embedTopLeft, hi]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [embedTopLeft, hi, hj, k.isLt]
    · rw [embedTopLeft, Matrix.of_apply, dif_pos hi, dif_neg hj]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < s
      · simp [embedTopLeft, hi, hj, hk]
      · simp [embedTopLeft, hi, hk]
  · rw [Finset.sum_eq_single i]
    · simp [embedTopLeft, hi]
    · intro k _ hki; simp [embedTopLeft, hi, Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma isElemDisk_embedTopLeft {r : ℝ} {S : Subring ℝ} {s : ℕ}
    {E : Matrix (Fin s) (Fin s) (DiskRing r S)} (hE : IsElemDisk r S E) :
    IsElemDisk r S (embedTopLeft E) := by
  induction hE with
  | constUnit A =>
    let embA : (Matrix (Fin (s + 1)) (Fin (s + 1)) S)ˣ :=
      ⟨embedTopLeft A.val, embedTopLeft A.inv,
        by rw [← embedTopLeft_mul, A.val_inv, embedTopLeft_one],
        by rw [← embedTopLeft_mul, A.inv_val, embedTopLeft_one]⟩
    have hmap : embedTopLeft (A.val.map (constToDisk r S)) = embA.val.map (constToDisk r S) := by
      ext i j; simp only [embA, embedTopLeft, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [hmap]; exact IsElemDisk.constUnit embA
  | transvection i j hij c =>
    have htr : embedTopLeft (Matrix.transvection i j c) =
        Matrix.transvection (Fin.castSucc i) (Fin.castSucc j) c := by
      ext a b
      simp only [embedTopLeft, Matrix.of_apply, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      by_cases ha : a.val < s
      · by_cases hb : b.val < s
        · rw [dif_pos ha, dif_pos hb]
          have h1 : (⟨a.val, ha⟩ : Fin s) = ⟨b.val, hb⟩ ↔ a = b := by simp [Fin.ext_iff]
          have h2 : (i = ⟨a.val, ha⟩ ∧ j = ⟨b.val, hb⟩) ↔ (Fin.castSucc i = a ∧ Fin.castSucc j = b) := by
            simp [Fin.ext_iff]
          simp [h1, h2]
        · have hab : a ≠ b := fun h => hb (h ▸ ha)
          have hjb : Fin.castSucc j ≠ b := fun h => hb (by rw [← h]; exact j.isLt)
          simp [ha, hb, hab, hjb]
      · have hia : Fin.castSucc i ≠ a := fun h => ha (by rw [← h]; exact i.isLt)
        simp [ha, hia]
    rw [htr]
    exact IsElemDisk.transvection (Fin.castSucc i) (Fin.castSucc j)
      (fun h => hij (Fin.castSucc_injective s h)) c
  | mul _ _ ih₁ ih₂ =>
    rw [embedTopLeft_mul]
    exact IsElemDisk.mul ih₁ ih₂

/-- Every `IsElemDisk` matrix has unit determinant of the form `constToDisk r S u`. -/
lemma isElemDisk_det_constUnit {r : ℝ} {S : Subring ℝ} {l : ℕ}
    {U : Matrix (Fin l) (Fin l) (DiskRing r S)} (hU : IsElemDisk r S U) :
    ∃ u : Sˣ, U.det = constToDisk r S (u : S) := by
  induction hU with
  | constUnit A =>
    have hdet_u : IsUnit A.val.det := isUnit_iff_exists_inv.mpr
      ⟨A.inv.det, by rw [← Matrix.det_mul, A.val_inv, Matrix.det_one]⟩
    rcases hdet_u with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    change ((constToDisk r S).mapMatrix A.val).det = constToDisk r S (u : S)
    rw [← RingHom.map_det, ← hu]
  | transvection i j hij c =>
    exact ⟨1, by rw [Matrix.det_transvection_of_ne i j hij c]; exact (map_one (constToDisk r S)).symm⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨u₁, hu₁⟩; rcases ih₂ with ⟨u₂, hu₂⟩
    exact ⟨u₁ * u₂, by rw [Matrix.det_mul, hu₁, hu₂, Units.val_mul, map_mul]⟩

/-- If `s ≥ 2` and `evalDisk M.det` has `analyticOrderAt ≤ 1` at `z₀ ∈ closedBall 0 r`, then
some entry of `M` is nonzero at `z₀` (so `M(z₀)` has a nonzero column!). -/
private lemma exists_entry_ne_zero_of_simple_det {r : ℝ} {S : Subring ℝ} {s : ℕ} (hs : 2 ≤ s)
    (M : Matrix (Fin s) (Fin s) (DiskRing r S)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) r)
    (hsimple : analyticOrderAt (evalDisk M.det) z₀ ≤ 1) :
    ∃ i j : Fin s, evalDisk (M i j) z₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Every entry vanishes at `z₀`, so by Leibniz expansion `analyticOrderAt (evalDisk M.det) z₀ ≥ s ≥ 2`!
  have hdet_eq : evalDisk M.det =ᶠ[𝓝 z₀]
      fun w => ∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w := by
    -- Find a common convergence radius `R > r` for all entries of `M`.
    have hex : ∀ p : Fin s × Fin s, ∃ R > max r 0, HasWeightedNorm R ((M p.1 p.2).val.map S.subtype) :=
      fun p => (M p.1 p.2).property
    choose R_mat hR_gt hR_wn using hex
    let R₀ : ℝ := Finset.univ.inf' (⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩) R_mat
    have hrR₀ : max r 0 < R₀ := by
      rcases Finset.exists_mem_eq_inf' (s := Finset.univ)
        (⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩) R_mat with ⟨p, _, hp⟩
      change max r 0 < Finset.univ.inf' _ R_mat
      rw [hp]; exact hR_gt p
    have hR₀0 : 0 < R₀ := lt_of_le_of_lt (le_max_right r 0) hrR₀
    have hr_lt : r < R₀ := lt_of_le_of_lt (le_max_left r 0) hrR₀
    -- Also get radius for `M.det`.
    rcases M.det.property with ⟨Rd, hRd, _⟩
    have hrRd : r < Rd := lt_of_le_of_lt (le_max_left r 0) hRd
    -- Evaluate via `evalDiskHom` on `closedBall 0 r`? Even better: both sides are analytic on
    -- `ball 0 (min R₀ Rd)` and agree on `ball 0 r`... wait: `z₀` could be on the boundary `‖z₀‖ = r`!
    -- Instead, `evalDisk (M.det)` and `∑ σ, sign σ * ∏ i, evalDisk (M (σ i) i)` agree on ALL of `ball 0 (min R₀ Rd)`!
    let R₁ : ℝ := min R₀ Rd
    have hrR₁ : r < R₁ := lt_min hr_lt hrRd
    have hR₁0 : 0 < R₁ := lt_of_le_of_lt (le_max_right r 0) (lt_min hrR₀ hRd)
    -- Every entry of `M` is in `DiskRing R' S` for `R' = (r + R₁) / 2`!
    let R' : ℝ := (r + R₁) / 2
    have hrR' : r < R' := by dsimp [R']; linarith
    have hR'R₁ : R' < R₁ := by dsimp [R']; linarith
    have hmem_nhds : Metric.ball (0 : ℂ) R' ∈ 𝓝 z₀ :=
      Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hrR' hz₀)
    -- Map `M` into `DiskRing R' S` via inclusion (same power series, since `R' < R₀`).
    let lift : ∀ f : DiskRing r S, (∃ R > max R' 0, HasWeightedNorm R (f.val.map S.subtype)) → DiskRing R' S :=
      fun f hf => ⟨f.val, hf⟩
    have hM_lift : ∀ i j : Fin s, ∃ R > max R' 0, HasWeightedNorm R ((M i j).val.map S.subtype) := by
      intro i j
      refine ⟨R_mat (i, j), ?_, hR_wn (i, j)⟩
      have hle : R₀ ≤ R_mat (i, j) := Finset.inf'_le R_mat (Finset.mem_univ (i, j))
      have h1 : R₁ ≤ R₀ := min_le_left _ _
      exact max_lt (by linarith) (lt_of_le_of_lt (le_max_right r 0) (hR_gt (i, j)))
    let M' : Matrix (Fin s) (Fin s) (DiskRing R' S) := Matrix.of fun i j => ⟨(M i j).val, hM_lift i j⟩
    have hdet_val : M'.det.val = M.det.val := by
      have h1 := (RingHom.map_det (diskSubring R' S).subtype M').symm
      have h2 := (RingHom.map_det (diskSubring r S).subtype M).symm
      change (diskSubring R' S).subtype M'.det = (diskSubring r S).subtype M.det
      rw [← h1, ← h2]
      congr 1
    filter_upwards [hmem_nhds] with w hw
    have hwR' : ‖w‖ ≤ R' := le_of_lt (by simpa [Metric.mem_ball] using hw)
    have hev1 : evalDisk M.det w = evalDisk M'.det w := by
      unfold evalDisk; rw [hdet_val]
    rw [hev1]
    have hhom := RingHom.map_det (evalDiskHom (r := R') (S := S) w hwR') M'
    change (evalDiskHom (r := R') (S := S) w hwR') M'.det = _
    rw [hhom, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    rfl
  rw [analyticOrderAt_congr hdet_eq] at hsimple
  -- Bound `analyticOrderAt` of each summand by `≥ s`.
  have hterm_ge : ∀ σ : Equiv.Perm (Fin s),
      (s : ℕ∞) ≤ analyticOrderAt (fun w => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w) z₀ := by
    intro σ
    have han_sub : ∀ (t : Finset (Fin s)), AnalyticAt ℂ (fun w => ∏ i ∈ t, evalDisk (M (σ i) i) w) z₀ := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)))
      | cons b u hbu ihu =>
        have h1 : (fun w => ∏ i ∈ Finset.cons b u hbu, evalDisk (M (σ i) i) w) =
            (fun w => evalDisk (M (σ b) b) w) * (fun w => ∏ i ∈ u, evalDisk (M (σ i) i) w) := by
          ext w; exact Finset.prod_cons hbu
        rw [h1]; exact (evalDisk_analyticOnNhd_closedBall _ z₀ hz₀).mul ihu
    have hprod_ge : ∀ (t : Finset (Fin s)),
        (t.card : ℕ∞) ≤ analyticOrderAt (fun w => ∏ i ∈ t, evalDisk (M (σ i) i) w) z₀ := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.card_cons]
        have hsplit : (fun w => ∏ i ∈ Finset.cons a t hat, evalDisk (M (σ i) i) w) =
            (fun w => evalDisk (M (σ a) a) w) * (fun w => ∏ i ∈ t, evalDisk (M (σ i) i) w) := by
          ext w; exact Finset.prod_cons hat
        have han_a : AnalyticAt ℂ (evalDisk (M (σ a) a)) z₀ :=
          evalDisk_analyticOnNhd_closedBall _ z₀ hz₀
        rw [hsplit, analyticOrderAt_mul han_a (han_sub t)]
        have ha1 : (1 : ℕ∞) ≤ analyticOrderAt (evalDisk (M (σ a) a)) z₀ :=
          Order.one_le_iff_ne_zero.mpr (han_a.analyticOrderAt_ne_zero.mpr (hall (σ a) a))
        calc ((t.card + 1 : ℕ) : ℕ∞) = 1 + (t.card : ℕ∞) := by push_cast; rw [add_comm]
          _ ≤ analyticOrderAt (evalDisk (M (σ a) a)) z₀ +
              analyticOrderAt (fun w => ∏ i ∈ t, evalDisk (M (σ i) i) w) z₀ := add_le_add ha1 ih
    have han_prod : AnalyticAt ℂ (fun w => ∏ i : Fin s, evalDisk (M (σ i) i) w) z₀ := han_sub Finset.univ
    have hmul : (fun w => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w) =
        (fun _ => (Equiv.Perm.sign σ : ℂ)) * (fun w => ∏ i : Fin s, evalDisk (M (σ i) i) w) := rfl
    rw [hmul, analyticOrderAt_mul analyticAt_const han_prod]
    have hcard : (Finset.univ : Finset (Fin s)).card = s := Finset.card_fin s
    exact (hcard ▸ hprod_ge Finset.univ).trans le_add_self
  have hsum_ge : ∀ (T : Finset (Equiv.Perm (Fin s))),
      (s : ℕ∞) ≤ analyticOrderAt (fun w => ∑ σ ∈ T, (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w) z₀ := by
    intro T
    induction T using Finset.cons_induction with
    | empty =>
      have : (fun w : ℂ => ∑ σ ∈ (∅ : Finset (Equiv.Perm (Fin s))), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w) = fun _ => 0 := by
        ext w; simp
      rw [this, analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall fun _ => rfl)]
      exact le_top
    | cons σ U hσU ih =>
      have hsplit : (fun w => ∑ τ ∈ Finset.cons σ U hσU, (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin s, evalDisk (M (τ i) i) w) =
          (fun w => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin s, evalDisk (M (σ i) i) w) +
          (fun w => ∑ τ ∈ U, (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin s, evalDisk (M (τ i) i) w) := by
        ext w; exact Finset.sum_cons hσU
      rw [hsplit]
      exact le_trans (le_min (hterm_ge σ) ih) le_analyticOrderAt_add
  have hge2 : (2 : ℕ∞) ≤ (1 : ℕ∞) :=
    le_trans (by exact_mod_cast hs) (le_trans (hsum_ge Finset.univ) hsimple)
  exact absurd hge2 (by decide)

/-- Integer avoidance via `c_k = n^k`: given `m ≥ 1` functions `v : Fin m → ℂ → ℂ` and a finite set
`Z : Finset ℂ` such that at each `z ∈ Z` at least one `v k z ≠ 0`, there exists `n : ℕ` such that
`v 0 z + ∑_{1 ≤ k < m} (n : ℂ)^k * v k z ≠ 0` for all `z ∈ Z`. -/
private lemma exists_nat_pow_combo_ne_zero {m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → ℂ → ℂ) (Z : Finset ℂ)
    (hne : ∀ z ∈ Z, ∃ k : Fin m, v k z ≠ 0) :
    ∃ n : ℕ, ∀ z ∈ Z, ∑ k : Fin m, ((n : ℂ) ^ k.val) * v k z ≠ 0 := by
  let Q : ℂ → ℂ[X] := fun z => ∑ k : Fin m, Polynomial.C (v k z) * Polynomial.X ^ k.val
  have hQ_ne : ∀ z ∈ Z, Q z ≠ 0 := by
    intro z hz h0
    rcases hne z hz with ⟨k, hk⟩
    have hc := congrArg (fun p : ℂ[X] => p.coeff k.val) h0
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [if_pos rfl] at hc; exact hk hc
    · intro j _ hjk; rw [if_neg (fun h => hjk (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hQ_deg : ∀ z : ℂ, (Q z).natDegree ≤ m - 1 := by
    intro z
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let N : ℕ := Z.card * m + 1
  let bad : Finset ℕ := (Finset.range N).filter fun n : ℕ => ∃ z ∈ Z, (Q z).eval (n : ℂ) = 0
  have hbad_le : bad.card ≤ Z.card * (m - 1) := by
    have hsub : bad ⊆ Z.biUnion (fun z => (Finset.range N).filter fun n : ℕ => (Q z).eval (n : ℂ) = 0) := by
      intro n hn
      rcases (Finset.mem_filter.mp hn) with ⟨hnR, z, hz, h0⟩
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hnR, h0⟩⟩
    calc bad.card
        ≤ (Z.biUnion (fun z => (Finset.range N).filter fun n : ℕ => (Q z).eval (n : ℂ) = 0)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ z ∈ Z, ((Finset.range N).filter fun n : ℕ => (Q z).eval (n : ℂ) = 0).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z, (m - 1) := by
          refine Finset.sum_le_sum fun z hz => ?_
          let S_z : Finset ℕ := (Finset.range N).filter fun n : ℕ => (Q z).eval (n : ℂ) = 0
          have hinj : S_z.card ≤ (Q z).roots.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun n : ℕ => (n : ℂ)) (fun n hn => ?_)
              (fun a _ b _ h => Nat.cast_injective h)
            exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hQ_ne z hz)).mpr (Finset.mem_filter.mp hn).2)
          exact hinj.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (Q z)).trans (hQ_deg z)))
      _ = Z.card * (m - 1) := by simp
  have hlt : bad.card < (Finset.range N).card := by
    rw [Finset.card_range]
    have : Z.card * (m - 1) ≤ Z.card * m := Nat.mul_le_mul_left Z.card (by omega)
    omega
  have hdiff : (Finset.range N \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
    omega
  rcases hdiff with ⟨n, hn⟩
  refine ⟨n, fun z hz hsum => ?_⟩
  apply (Finset.mem_sdiff.mp hn).2
  refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hn).1, z, hz, ?_⟩
  simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  simpa [mul_comm] using hsum

/-- Helper: given `M₄ : M_{s'+2}(DiskRing r ⊥)` whose bottom-right entry `M₄ last last` is a unit,
there exist `IsElemDisk` matrices `L_clr, R_clr, D_sc` such that `D_sc * L_clr * M₄ * R_clr` has
bottom-right entry `1` and all other entries in row `last` and column `last` equal to `0`. -/
private lemma clear_last_col_and_row {r : ℝ} {s' : ℕ}
    (M₄ : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥))
    (hM₄_unit : IsUnit (M₄ (Fin.last (s' + 1)) (Fin.last (s' + 1)))) :
    ∃ (L_clr R_clr D_sc : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥)),
      IsElemDisk r ⊥ L_clr ∧ IsElemDisk r ⊥ R_clr ∧ IsElemDisk r ⊥ D_sc ∧
      (∀ i : Fin (s' + 2), i.val < s' + 1 → (D_sc * (L_clr * M₄ * R_clr)) i (Fin.last (s' + 1)) = 0) ∧
      (∀ j : Fin (s' + 2), j.val < s' + 1 → (D_sc * (L_clr * M₄ * R_clr)) (Fin.last (s' + 1)) j = 0) ∧
      (D_sc * (L_clr * M₄ * R_clr)) (Fin.last (s' + 1)) (Fin.last (s' + 1)) = 1 := by
  let last : Fin (s' + 2) := Fin.last (s' + 1)
  rcases hM₄_unit with ⟨u_piv, hu_piv⟩
  let inv_piv : DiskRing r ⊥ := u_piv.inv
  have hinv_mul : inv_piv * M₄ last last = 1 := by rw [← hu_piv]; exact u_piv.inv_val
  have hclear_col : ∀ t ≤ s' + 1, ∃ L : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥),
      IsElemDisk r ⊥ L ∧
      (∀ j : Fin (s' + 2), (L * M₄) last j = M₄ last j) ∧
      (∀ i : Fin (s' + 2), i.val < t → (L * M₄) i last = 0) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨1, IsElemDisk.one r ⊥, fun _ => by simp, fun _ h => by omega⟩
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨L, hL, hL_last, hL_col⟩
      let i_t : Fin (s' + 2) := ⟨t, by omega⟩
      have hine : i_t ≠ last := fun h => by have := congrArg Fin.val h; dsimp [i_t, last] at this; omega
      let c_t : DiskRing r ⊥ := -((L * M₄) i_t last * inv_piv)
      let E_t := Matrix.transvection i_t last c_t
      refine ⟨E_t * L, IsElemDisk.mul (IsElemDisk.transvection i_t last hine c_t) hL, ?_, ?_⟩
      · intro j
        rw [Matrix.mul_assoc]; dsimp only [E_t]
        rw [Matrix.transvection_mul_apply_of_ne i_t last last j hine.symm, hL_last j]
      · intro i hi
        rw [Matrix.mul_assoc]; dsimp only [E_t]
        by_cases hit : i = i_t
        · subst hit
          rw [Matrix.transvection_mul_apply_same, hL_last last]
          dsimp only [c_t]
          calc (L * M₄) i_t last + -((L * M₄) i_t last * inv_piv) * M₄ last last
              = (L * M₄) i_t last - (L * M₄) i_t last * (inv_piv * M₄ last last) := by ring
            _ = 0 := by rw [hinv_mul, mul_one, sub_self]
        · rw [Matrix.transvection_mul_apply_of_ne i_t last i last hit]
          have hilt : i.val < t := by have : i.val ≠ t := fun h => hit (Fin.ext h); omega
          exact hL_col i hilt
  rcases hclear_col (s' + 1) le_rfl with ⟨L_clr, hL_clr, hL_clr_last, hL_clr_col⟩
  obtain ⟨M₄', hM₄'_def⟩ : ∃ M : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), M = L_clr * M₄ := ⟨_, rfl⟩
  have hM₄'_last : M₄' last last = M₄ last last := by rw [hM₄'_def]; exact hL_clr_last last
  have hM₄'_col : ∀ i : Fin (s' + 2), i.val < s' + 1 → M₄' i last = 0 := by
    intro i hi; rw [hM₄'_def]; exact hL_clr_col i hi
  have hclear_row : ∀ t ≤ s' + 1, ∃ R : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥),
      IsElemDisk r ⊥ R ∧
      (∀ i : Fin (s' + 2), (M₄' * R) i last = M₄' i last) ∧
      (∀ j : Fin (s' + 2), j.val < t → (M₄' * R) last j = 0) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨1, IsElemDisk.one r ⊥, fun _ => by simp, fun _ h => by omega⟩
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨R, hR, hR_col, hR_row⟩
      let j_t : Fin (s' + 2) := ⟨t, by omega⟩
      have hjne : last ≠ j_t := fun h => by have := congrArg Fin.val h; dsimp [j_t, last] at this; omega
      let c_t : DiskRing r ⊥ := -(inv_piv * (M₄' * R) last j_t)
      let E_t := Matrix.transvection last j_t c_t
      refine ⟨R * E_t, IsElemDisk.mul hR (IsElemDisk.transvection last j_t hjne c_t), ?_, ?_⟩
      · intro i
        rw [← Matrix.mul_assoc]; dsimp only [E_t]
        rw [Matrix.mul_transvection_apply_of_ne last j_t i last hjne, hR_col i]
      · intro j hj
        rw [← Matrix.mul_assoc]; dsimp only [E_t]
        by_cases hjt : j = j_t
        · subst hjt
          rw [Matrix.mul_transvection_apply_same, hR_col last, hM₄'_last]
          dsimp only [c_t]
          calc (M₄' * R) last j_t + -(inv_piv * (M₄' * R) last j_t) * M₄ last last
              = (M₄' * R) last j_t - (M₄' * R) last j_t * (inv_piv * M₄ last last) := by ring
            _ = 0 := by rw [hinv_mul, mul_one, sub_self]
        · rw [Matrix.mul_transvection_apply_of_ne last j_t last j hjt]
          have hjlt : j.val < t := by have : j.val ≠ t := fun h => hjt (Fin.ext h); omega
          exact hR_row j hjlt
  rcases hclear_row (s' + 1) le_rfl with ⟨R_clr, hR_clr, hR_clr_col, hR_clr_row⟩
  have h0_ne_last : (0 : Fin (s' + 2)) ≠ last := fun h => by
    have := congrArg Fin.val h; dsimp [last] at this; omega
  let D_sc : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥) :=
    Matrix.diagonal fun k : Fin (s' + 2) => if k = 0 then (u_piv : DiskRing r ⊥) else if k = last then inv_piv else 1
  have hD_sc : IsElemDisk r ⊥ D_sc := isElemDisk_diagPair h0_ne_last u_piv.val_inv
  refine ⟨L_clr, R_clr, D_sc, hL_clr, hR_clr, hD_sc, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hM₄'_def, Matrix.diagonal_mul, hR_clr_col i, hM₄'_col i hi, mul_zero]
  · intro j hj
    rw [← hM₄'_def, Matrix.diagonal_mul, hR_clr_row j hj, mul_zero]
  · rw [← hM₄'_def, Matrix.diagonal_mul, hR_clr_col last, hM₄'_last]
    change (if last = 0 then (u_piv : DiskRing r ⊥) else if last = last then inv_piv else 1) * M₄ last last = 1
    rw [if_neg h0_ne_last.symm, if_pos rfl]
    exact hinv_mul

/-- Steps 1–3 of integral disk reduction: conjugate `M` by `IsElemDisk` matrices so that the
bottom-right entry has constant term `1` and column `last` is nowhere zero on `closedBall 0 r`. -/
private lemma integer_disk_prepare_last_col {r : ℝ} {s' : ℕ}
    (M : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥))
    (hM0 : IsUnit (M.map (fun f => f.val.constantCoeff)).det)
    {z₀ : ℂ} (hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r)
    (hdet_uniq : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk M.det z = 0 → z = z₀)
    (hdet_simple : analyticOrderAt (evalDisk M.det) z₀ ≤ 1) :
    ∃ (L₁ R₁ : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥)),
      IsElemDisk r ⊥ L₁ ∧ IsElemDisk r ⊥ R₁ ∧
      ((L₁ * M * R₁) (Fin.last (s' + 1)) (Fin.last (s' + 1))).val.constantCoeff = 1 ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) r, ∃ i : Fin (s' + 2), evalDisk ((L₁ * M * R₁) i (Fin.last (s' + 1))) w ≠ 0 := by
  let n : ℕ := s' + 2
  have hn2 : 2 ≤ n := by omega
  -- Step 1: Multiply on left by `constUnit M(0)⁻¹` so `M₁(0) = I`.
  let M0 : Matrix (Fin n) (Fin n) (⊥ : Subring ℝ) := M.map (fun f => f.val.constantCoeff)
  rcases hM0 with ⟨ud0, hud0⟩
  let M0_inv : Matrix (Fin n) (Fin n) (⊥ : Subring ℝ) := (ud0.inv : (⊥ : Subring ℝ)) • M0.adjugate
  let uM0 : (Matrix (Fin n) (Fin n) (⊥ : Subring ℝ))ˣ :=
    ⟨M0, M0_inv,
      by
        dsimp [M0_inv]
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hud0, Units.inv_mul, one_smul],
      by
        dsimp [M0_inv]
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hud0, Units.inv_mul, one_smul]⟩
  have huM0 : uM0.val = M0 := rfl
  let L₀ : Matrix (Fin n) (Fin n) (DiskRing r ⊥) := uM0.inv.map (constToDisk r ⊥)
  have hL₀ : IsElemDisk r ⊥ L₀ := IsElemDisk.constUnit uM0⁻¹
  obtain ⟨M₁, hM₁_def⟩ : ∃ X : Matrix (Fin n) (Fin n) (DiskRing r ⊥), X = L₀ * M := ⟨_, rfl⟩
  have hM₁_zero : M₁.map (fun f => f.val.constantCoeff) = 1 := by
    have hhom : ∀ A : Matrix (Fin n) (Fin n) (DiskRing r ⊥),
        A.map (fun f => f.val.constantCoeff) =
          (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype).mapMatrix A :=
      fun _ => rfl
    rw [hhom, hM₁_def, map_mul]
    have hL0_map : (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype).mapMatrix L₀ = uM0.inv := by
      ext i j
      simp only [L₀, RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.comp_apply,
        Subring.coe_subtype]
      rw [show (constToDisk r ⊥ (uM0.inv i j)).val = (Polynomial.C (uM0.inv i j) : PowerSeries _) from rfl,
        Polynomial.constantCoeff_coe, Polynomial.coeff_C_zero]
    rw [hL0_map]
    change uM0.inv * M0 = 1
    rw [← huM0, uM0.inv_val]
  rcases isElemDisk_det_constUnit hL₀ with ⟨uL0, huL0⟩
  have hM₁_det : M₁.det = constToDisk r ⊥ (uL0 : (⊥ : Subring ℝ)) * M.det := by
    rw [hM₁_def, Matrix.det_mul, huL0]
  have hM₁_eval_det : ∀ w : ℂ, evalDisk M₁.det w = ((uL0 : (⊥ : Subring ℝ)) : ℂ) * evalDisk M.det w := by
    intro w
    rw [hM₁_det]
    unfold evalDisk
    rw [← tsum_mul_left]
    congr 1; ext k
    have hc : PowerSeries.coeff k (constToDisk r ⊥ (uL0 : (⊥ : Subring ℝ)) * M.det).val =
        (uL0 : (⊥ : Subring ℝ)) * PowerSeries.coeff k M.det.val := by
      rw [MulMemClass.coe_mul,
        show (constToDisk r ⊥ (uL0 : (⊥ : Subring ℝ))).val = PowerSeries.C (uL0 : (⊥ : Subring ℝ)) from
          Polynomial.coe_C _,
        PowerSeries.coeff_C_mul]
    rw [hc]; simp [mul_assoc]
  have huL0_neC : ((uL0 : (⊥ : Subring ℝ)) : ℂ) ≠ 0 := by
    intro h0
    exact uL0.ne_zero (Subtype.ext (Complex.ofReal_eq_zero.mp h0))
  have hM₁_simple : analyticOrderAt (evalDisk M₁.det) z₀ ≤ 1 := by
    have heq : evalDisk M₁.det = (fun _ => ((uL0 : (⊥ : Subring ℝ)) : ℂ)) * evalDisk M.det := by
      ext w; exact hM₁_eval_det w
    rw [heq, analyticOrderAt_mul analyticAt_const (evalDisk_analyticOnNhd_closedBall M.det z₀ hz₀_cb),
      analyticAt_const.analyticOrderAt_eq_zero.mpr huL0_neC, zero_add]
    exact hdet_simple
  -- Step 2: Find a column `j_col` of `M₁` that is nonzero at `z₀`, hence nowhere zero on `closedBall 0 r`.
  rcases exists_entry_ne_zero_of_simple_det hn2 M₁ hz₀_cb hM₁_simple with ⟨i_nz, j_col, hnz_z0⟩
  have hcol_nowhere_zero : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ∃ i : Fin n, evalDisk (M₁ i j_col) w ≠ 0 := by
    intro w hw
    by_cases hwz : w = z₀
    · subst hwz; exact ⟨i_nz, hnz_z0⟩
    · have hdet_ne : evalDisk M₁.det w ≠ 0 := by
        rw [hM₁_eval_det w]
        exact mul_ne_zero huL0_neC (fun h0 => hwz (hdet_uniq w hw h0))
      by_contra hcol0
      push Not at hcol0
      have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw
      have hM1w_det : ((evalDiskHom w hwr).mapMatrix M₁).det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero j_col fun i => ?_
        exact hcol0 i
      have hdet_eq : evalDisk M₁.det w = ((evalDiskHom w hwr).mapMatrix M₁).det :=
        RingHom.map_det (evalDiskHom w hwr) M₁
      exact hdet_ne (hdet_eq.trans hM1w_det)
  -- Step 3: Conjugate by signed swap (if `j_col ≠ last`) so the nowhere-zero column is `last` and `M₂(0) = I`.
  let last : Fin n := Fin.last (s' + 1)
  let P_sw : Matrix (Fin n) (Fin n) (DiskRing r ⊥) :=
    if hj : j_col = last then 1 else signedSwapElem j_col last 1 1
  let P_sw_inv : Matrix (Fin n) (Fin n) (DiskRing r ⊥) :=
    if hj : j_col = last then 1 else signedSwapElem last j_col 1 1
  have hP_sw : IsElemDisk r ⊥ P_sw := by
    dsimp [P_sw]; split_ifs with hj
    · exact IsElemDisk.one r ⊥
    · exact isElemDisk_signedSwap hj 1 1
  have hP_sw_inv : IsElemDisk r ⊥ P_sw_inv := by
    dsimp [P_sw_inv]; split_ifs with hj
    · exact IsElemDisk.one r ⊥
    · exact isElemDisk_signedSwap (Ne.symm hj) 1 1
  have hP_inv_mul : P_sw_inv * P_sw = 1 := by
    dsimp [P_sw, P_sw_inv]; split_ifs with hj
    · simp
    · ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : ∀ k, signedSwapElem last j_col (1 : DiskRing r ⊥) 1 a k =
          if a = last ∧ k = j_col then 1
          else if a = j_col ∧ k = last then -1
          else if a = k ∧ a ≠ last ∧ a ≠ j_col then 1 else 0 :=
        fun k => signedSwapElem_apply (Ne.symm hj) (mul_one 1) a k
      have h2 : ∀ k, signedSwapElem j_col last (1 : DiskRing r ⊥) 1 k b =
          if k = j_col ∧ b = last then 1
          else if k = last ∧ b = j_col then -1
          else if k = b ∧ k ≠ j_col ∧ k ≠ last then 1 else 0 :=
        fun k => signedSwapElem_apply hj (mul_one 1) k b
      simp_rw [h1, h2]
      by_cases ha1 : a = last
      · subst ha1
        rw [Finset.sum_eq_single j_col]
        · by_cases hb : b = last
          · subst hb; simp
          · simp [hj, hb, Ne.symm hb]
        · intro k _ hkj; simp [Ne.symm hj, hkj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases ha2 : a = j_col
        · subst ha2
          rw [Finset.sum_eq_single last]
          · by_cases hb : b = a
            · subst hb; simp [hj, Ne.symm hj]
            · simp [hj, Ne.symm hj, hb, Ne.symm hb]
          · intro k _ hkl; simp [hj, hkl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single a]
          · by_cases hb : a = b
            · subst hb; simp [ha1, ha2]
            · simp [ha1, ha2, hb]
          · intro k _ hka; simp [ha1, ha2, Ne.symm hka]
          · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨M₂, hM₂_def⟩ : ∃ X : Matrix (Fin n) (Fin n) (DiskRing r ⊥), X = P_sw_inv * M₁ * P_sw := ⟨_, rfl⟩
  have hM₂_last_zero : (M₂ last last).val.constantCoeff = 1 := by
    have hM2_0 : M₂.map (fun f => f.val.constantCoeff) = 1 := by
      have hhom : ∀ A : Matrix (Fin n) (Fin n) (DiskRing r ⊥),
          A.map (fun f => f.val.constantCoeff) =
            (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype).mapMatrix A :=
        fun _ => rfl
      rw [hhom, hM₂_def, map_mul, map_mul, ← hhom M₁, hM₁_zero, mul_one, ← map_mul, hP_inv_mul, map_one]
    have := congrArg (fun A : Matrix (Fin n) (Fin n) (⊥ : Subring ℝ) => A last last) hM2_0
    simpa using this
  have hM₂_last_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ∃ i : Fin n, evalDisk (M₂ i last) w ≠ 0 := by
    intro w hw
    have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw
    -- Column `last` of `M₂` is `P_sw_inv *ᵥ (M₁ *ᵥ (P_sw *ᵥ e_last))`, and `P_sw *ᵥ e_last = ± e_{j_col}`!
    have hPe : P_sw *ᵥ Pi.single last (1 : DiskRing r ⊥) = Pi.single j_col (1 : DiskRing r ⊥) := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single last]
      · rw [if_pos rfl, mul_one]
        by_cases hj : j_col = last
        · subst hj; simp [P_sw, Matrix.one_apply]
        · dsimp only [P_sw]; rw [dif_neg hj, signedSwapElem_apply hj (mul_one 1) a last]
          by_cases ha : a = j_col
          · simp [ha]
          · simp [ha, Ne.symm hj]
      · intro k _ hkl; simp [hkl]
      · intro h; exact absurd (Finset.mem_univ _) h
    by_contra h0
    push Not at h0
    -- Then `M₂ *ᵥ e_last = 0` at `w`, so multiplying by `P_sw` at `w` gives `M₁ *ᵥ e_{j_col} = 0` at `w`!
    let ev := evalDiskHom (S := (⊥ : Subring ℝ)) w hwr
    have hcol_ev0 : (ev.mapMatrix M₂) *ᵥ Pi.single last (1 : ℂ) = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single last]
      · simp only [↓reduceIte, mul_one, RingHom.mapMatrix_apply, Matrix.map_apply]
        exact h0 a
      · intro k _ hkl; simp [hkl]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_mul_inv : P_sw * P_sw_inv = 1 := by
      rcases isElemDisk_det_constUnit hP_sw with ⟨u, hu⟩
      let inv_d : DiskRing r ⊥ := constToDisk r ⊥ (u.inv : (⊥ : Subring ℝ))
      let R_sw : Matrix (Fin n) (Fin n) (DiskRing r ⊥) := inv_d • P_sw.adjugate
      have hPR : P_sw * R_sw = 1 := by
        dsimp [R_sw, inv_d]
        rw [Matrix.mul_smul, Matrix.mul_adjugate, hu, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul]
      have hR_eq : P_sw_inv = R_sw := by
        calc P_sw_inv = P_sw_inv * (P_sw * R_sw) := by rw [hPR, Matrix.mul_one]
          _ = (P_sw_inv * P_sw) * R_sw := by rw [Matrix.mul_assoc]
          _ = R_sw := by rw [hP_inv_mul, Matrix.one_mul]
      rw [hR_eq]; exact hPR
    have hM1_col0 : (ev.mapMatrix M₁) *ᵥ Pi.single j_col (1 : ℂ) = 0 := by
      have hmap_e : (ev.mapMatrix P_sw) *ᵥ Pi.single last (1 : ℂ) = Pi.single j_col 1 := by
        ext a
        have h1 := congrArg ev (congrFun hPe a)
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, Pi.single_apply] at h1 ⊢
        convert h1 using 1
        · refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp
        · split_ifs <;> simp
      calc (ev.mapMatrix M₁) *ᵥ Pi.single j_col (1 : ℂ)
          = (ev.mapMatrix (P_sw * M₂)) *ᵥ Pi.single last 1 := by
            have hPM : P_sw * M₂ = M₁ * P_sw := by
              rw [hM₂_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_mul_inv, Matrix.one_mul]
            rw [hPM, map_mul, ← Matrix.mulVec_mulVec, hmap_e]
        _ = (ev.mapMatrix P_sw) *ᵥ ((ev.mapMatrix M₂) *ᵥ Pi.single last 1) := by
            rw [map_mul, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hcol_ev0, Matrix.mulVec_zero]
    rcases hcol_nowhere_zero w hw with ⟨i, hi⟩
    have hzero_i := congrFun hM1_col0 i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hzero_i
    rw [Finset.sum_eq_single j_col] at hzero_i
    · simp only [↓reduceIte, mul_one, RingHom.mapMatrix_apply, Matrix.map_apply] at hzero_i
      exact hi hzero_i
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨P_sw_inv * L₀, P_sw, IsElemDisk.mul hP_sw_inv hL₀, hP_sw, ?_, ?_⟩
  · have hEq : P_sw_inv * L₀ * M * P_sw = M₂ := by
      rw [hM₂_def, hM₁_def]; simp only [Matrix.mul_assoc]
    rw [hEq]; exact hM₂_last_zero
  · have hEq : P_sw_inv * L₀ * M * P_sw = M₂ := by
      rw [hM₂_def, hM₁_def]; simp only [Matrix.mul_assoc]
    rw [hEq]; exact hM₂_last_nz

/-- Step 4 of integral disk reduction: integer row transvections adding powers of `m_nat` times
rows `1, ..., s'` to row `0`, preserving row `last` and making entry `(0, last)` coprime to
`(last, last)` on `closedBall 0 r`. -/
private lemma integer_disk_make_coprime_row0 {r : ℝ} (hr0 : 0 < r) {s' : ℕ}
    (M₂ : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥))
    (hM₂_last_zero : (M₂ (Fin.last (s' + 1)) (Fin.last (s' + 1))).val.constantCoeff = 1)
    (hM₂_last_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ∃ i : Fin (s' + 2), evalDisk (M₂ i (Fin.last (s' + 1))) w ≠ 0) :
    ∃ L_row : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥),
      IsElemDisk r ⊥ L_row ∧
      (L_row * M₂) (Fin.last (s' + 1)) (Fin.last (s' + 1)) = M₂ (Fin.last (s' + 1)) (Fin.last (s' + 1)) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        evalDisk ((L_row * M₂) (Fin.last (s' + 1)) (Fin.last (s' + 1))) z = 0 →
        evalDisk ((L_row * M₂) ⟨0, by omega⟩ (Fin.last (s' + 1))) z ≠ 0 := by
  let n : ℕ := s' + 2
  let last : Fin n := Fin.last (s' + 1)
  -- Step 4: Integer row combinations on row `0` so `g := M₃ 0 last` is nonzero at all zeros of `f := M₂ last last`!
  let f_bot : DiskRing r ⊥ := M₂ last last
  have hf_bot0 : f_bot.val.constantCoeff = 1 := hM₂_last_zero
  have hZf_fin : {z ∈ Metric.closedBall (0 : ℂ) r | evalDisk f_bot z = 0}.Finite :=
    finite_zeros_closedBall hr0 f_bot (by rw [hf_bot0]; exact one_ne_zero)
  let Zf : Finset ℂ := hZf_fin.toFinset
  have hZf_ne : ∀ z ∈ Zf, ∃ k : Fin (s' + 1), evalDisk (M₂ (Fin.castSucc k) last) z ≠ 0 := by
    intro z hz
    have hz' : z ∈ Metric.closedBall (0 : ℂ) r ∧ evalDisk f_bot z = 0 := by simpa [Zf] using hz
    rcases hM₂_last_nz z hz'.1 with ⟨i, hi⟩
    have hine : i ≠ last := fun h => by subst h; exact hi hz'.2
    have hilt : i.val < s' + 1 := by
      have := i.isLt; have : i.val ≠ s' + 1 := fun h => hine (Fin.ext h); omega
    exact ⟨⟨i.val, hilt⟩, by simpa using hi⟩
  rcases exists_nat_pow_combo_ne_zero (m := s' + 1) (by omega)
      (fun k z => evalDisk (M₂ (Fin.castSucc k) last) z) Zf hZf_ne with ⟨m_nat, hm_nat⟩
  -- Clean recursion for `t` with `0 ≤ t ≤ s'` adding `k = 1, ..., t` to row `0`:
  have hrow_ops : ∀ t ≤ s', ∃ L : Matrix (Fin n) (Fin n) (DiskRing r ⊥),
      IsElemDisk r ⊥ L ∧
      (∀ i j : Fin n, i.val ≠ 0 → (L * M₂) i j = M₂ i j) ∧
      (∀ j : Fin n, (L * M₂) ⟨0, by omega⟩ j =
        M₂ ⟨0, by omega⟩ j + ∑ k : Fin s', if k.val < t then
          constToDisk r ⊥ ((m_nat ^ (k.val + 1) : ℕ) : (⊥ : Subring ℝ)) *
            M₂ ⟨k.val + 1, by omega⟩ j else 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨1, IsElemDisk.one r ⊥, fun _ _ _ => by simp, fun j => by simp⟩
    | succ t iht =>
      intro ht
      rcases iht (by omega) with ⟨L, hL, hL_other, hL_row0⟩
      let row_k : Fin n := ⟨t + 1, by omega⟩
      have h0ne : (⟨0, by omega⟩ : Fin n) ≠ row_k := fun h => by
        have := congrArg Fin.val h; dsimp [row_k] at this; omega
      let coeff_t : DiskRing r ⊥ := constToDisk r ⊥ ((m_nat ^ (t + 1) : ℕ) : (⊥ : Subring ℝ))
      let E_t : Matrix (Fin n) (Fin n) (DiskRing r ⊥) := Matrix.transvection ⟨0, by omega⟩ row_k coeff_t
      refine ⟨E_t * L, IsElemDisk.mul (IsElemDisk.transvection _ _ h0ne coeff_t) hL, ?_, ?_⟩
      · intro i j hi0
        rw [Matrix.mul_assoc]
        have hine0 : i ≠ ⟨0, by omega⟩ := fun h => hi0 (congrArg Fin.val h)
        dsimp only [E_t]
        rw [Matrix.transvection_mul_apply_of_ne _ _ i j hine0, hL_other i j hi0]
      · intro j
        rw [Matrix.mul_assoc]
        dsimp only [E_t]
        rw [Matrix.transvection_mul_apply_same, hL_row0 j,
          hL_other row_k j (by dsimp [row_k]; omega)]
        have hsum_step : (∑ k : Fin s', if k.val < t then
            constToDisk r ⊥ ((m_nat ^ (k.val + 1) : ℕ) : (⊥ : Subring ℝ)) *
              M₂ ⟨k.val + 1, by omega⟩ j else 0) + coeff_t * M₂ row_k j =
            ∑ k : Fin s', if k.val < t + 1 then
              constToDisk r ⊥ ((m_nat ^ (k.val + 1) : ℕ) : (⊥ : Subring ℝ)) *
                M₂ ⟨k.val + 1, by omega⟩ j else 0 := by
          let t_fin : Fin s' := ⟨t, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t_fin),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ t_fin)]
          have h1 : (if t_fin.val < t then
              constToDisk r ⊥ ((m_nat ^ (t_fin.val + 1) : ℕ) : (⊥ : Subring ℝ)) *
                M₂ ⟨t_fin.val + 1, by omega⟩ j else 0) = 0 := by
            simp [t_fin]
          have h2 : (if t_fin.val < t + 1 then
              constToDisk r ⊥ ((m_nat ^ (t_fin.val + 1) : ℕ) : (⊥ : Subring ℝ)) *
                M₂ ⟨t_fin.val + 1, by omega⟩ j else 0) = coeff_t * M₂ row_k j := by
            simp [t_fin, coeff_t, row_k]
          rw [h1, zero_add, h2, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkne : k.val ≠ t := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          have hiff : k.val < t ↔ k.val < t + 1 := by omega
          simp [hiff]
        rw [add_assoc, hsum_step]
  rcases hrow_ops s' le_rfl with ⟨L_row, hL_row, hL_row_other, hL_row_0⟩
  obtain ⟨M₃, hM₃_def⟩ : ∃ X : Matrix (Fin n) (Fin n) (DiskRing r ⊥), X = L_row * M₂ := ⟨_, rfl⟩
  have hM₃_last : M₃ last last = f_bot := by
    rw [hM₃_def]; exact hL_row_other last last (by dsimp [last]; omega)
  have hM₃_cop : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk (M₃ last last) z = 0 →
      evalDisk (M₃ ⟨0, by omega⟩ last) z ≠ 0 := by
    intro z hz hfz
    rw [hM₃_last] at hfz
    have hzZf : z ∈ Zf := hZf_fin.mem_toFinset.mpr ⟨hz, hfz⟩
    have hwr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
    have hev0 : evalDisk (M₃ ⟨0, by omega⟩ last) z =
        ∑ k : Fin (s' + 1), ((m_nat : ℂ) ^ k.val) * evalDisk (M₂ (Fin.castSucc k) last) z := by
      rw [hM₃_def]
      have h1 := hL_row_0 last
      have hhom := congrArg (evalDiskHom z hwr) h1
      simp only [map_add, map_sum] at hhom
      change evalDisk ((L_row * M₂) ⟨0, by omega⟩ last) z = _ at hhom
      rw [hhom, Fin.sum_univ_succ]
      congr 1
      · have h0idx : (⟨0, by omega⟩ : Fin n) = Fin.castSucc (0 : Fin (s' + 1)) := Fin.ext rfl
        rw [h0idx]; simp [evalDiskHom]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos k.isLt]
        have hc : evalDiskHom z hwr (constToDisk r ⊥ ((m_nat ^ (k.val + 1) : ℕ) : (⊥ : Subring ℝ))) =
            ((m_nat : ℂ) ^ (k.val + 1)) := by
          change evalDisk (constToDisk r ⊥ ((m_nat ^ (k.val + 1) : ℕ) : (⊥ : Subring ℝ))) z = _
          rw [evalDisk_constToDisk]
          simp
        have hidx : (⟨k.val + 1, by omega⟩ : Fin n) = Fin.castSucc k.succ := Fin.ext rfl
        rw [map_mul, hc, hidx, Fin.val_succ]; rfl
    rw [hev0]
    exact hm_nat z hzZf
  refine ⟨L_row, hL_row, ?_, ?_⟩
  · rw [← hM₃_def]; exact hM₃_last
  · intro z hz hfz; rw [← hM₃_def] at hfz ⊢; exact hM₃_cop z hz hfz

/-- Inductive reduction of an integral disk matrix `M ∈ M_s(DiskRing r ⊥)` (`s ≥ 1`, `0 < r < 1`)
with unimodular constant term `M(0) ∈ GL_s(ℤ)` and whose determinant has at most one zero on
`closedBall 0 r`, necessarily simple: yields `IsElemDisk` matrices `U, V` with
`U * M * V = diag(d, 1, ..., 1)`. -/
private lemma integer_disk_reduction {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ (s : ℕ), 1 ≤ s →
      ∀ (M : Matrix (Fin s) (Fin s) (DiskRing r ⊥)),
        IsUnit (M.map (fun f => f.val.constantCoeff)).det →
        (∃ z₀ : ℂ, z₀ ∈ Metric.closedBall (0 : ℂ) r ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk M.det z = 0 → z = z₀) ∧
          analyticOrderAt (evalDisk M.det) z₀ ≤ 1) →
        ∃ (U V : Matrix (Fin s) (Fin s) (DiskRing r ⊥)) (d : DiskRing r ⊥),
          IsElemDisk r ⊥ U ∧ IsElemDisk r ⊥ V ∧
          U * M * V = Matrix.diagonal (fun i : Fin s => if i.val = 0 then d else 1) := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    cases s with
    | zero =>
      intro _ M _ _
      refine ⟨1, 1, M 0 0, IsElemDisk.one r ⊥, IsElemDisk.one r ⊥, ?_⟩
      ext i j; fin_cases i; fin_cases j; simp
    | succ s' =>
      intro _ M hM0 ⟨z₀, hz₀_cb, hdet_uniq, hdet_simple⟩
      let n : ℕ := s' + 2
      let last : Fin n := Fin.last (s' + 1)
      rcases integer_disk_prepare_last_col M hM0 hz₀_cb hdet_uniq hdet_simple with
        ⟨L₁, R₁, hL₁, hR₁, hM₂_last_zero, hM₂_last_nz⟩
      obtain ⟨M₂, hM₂_def⟩ : ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), X = L₁ * M * R₁ := ⟨_, rfl⟩
      rw [← hM₂_def] at hM₂_last_zero hM₂_last_nz
      rcases integer_disk_make_coprime_row0 hr0 M₂ hM₂_last_zero hM₂_last_nz with
        ⟨L_row, hL_row, hM₃_last, hM₃_cop⟩
      obtain ⟨M₃, hM₃_def⟩ : ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), X = L_row * M₂ := ⟨_, rfl⟩
      rw [← hM₃_def] at hM₃_last hM₃_cop
      -- Step 5: Apply Lemma 3.3 to `(M₃ last last, M₃ 0 last)` embedded on rows `{last, 0}`!
      have hlast_ne0 : last ≠ (⟨0, by omega⟩ : Fin n) := fun h => by
        have := congrArg Fin.val h; dsimp [last] at this; omega
      have hM₃_last_const : IsUnit (M₃ last last).val.constantCoeff := by
        rw [hM₃_last, hM₂_last_zero]; exact isUnit_one
      let SR_M3 := {x : ℝ | x ∈ Set.Icc (-r) r ∧ evalDiskR (M₃ last last) x = 0}
      rcases lemma_3_3_integer_two_entry hr0 hr1 SR_M3.ncard (M₃ last last) (M₃ ⟨0, by omega⟩ last)
          hM₃_last_const hM₃_cop le_rfl with ⟨E₂, hE₂, _hE₂_det, hE₂_unit⟩
      let L_lem33 : Matrix (Fin n) (Fin n) (DiskRing r ⊥) := embedTwoMatrix last ⟨0, by omega⟩ hlast_ne0 E₂
      have hL_lem33 : IsElemDisk r ⊥ L_lem33 := isElemDisk_embedTwoMatrix hlast_ne0 hE₂
      obtain ⟨M₄, hM₄_def⟩ : ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), X = L_lem33 * M₃ := ⟨_, rfl⟩
      have hM₄_unit : IsUnit (M₄ (Fin.last (s' + 1)) (Fin.last (s' + 1))) := by
        rw [hM₄_def]; dsimp only [L_lem33]
        change IsUnit ((embedTwoMatrix last ⟨0, by omega⟩ hlast_ne0 E₂ * M₃) last last)
        rw [embedTwoMatrix_mul_apply_left hlast_ne0 E₂ M₃ last]
        exact hE₂_unit
      rcases clear_last_col_and_row M₄ hM₄_unit with
        ⟨L_clr, R_clr, D_sc, hL_clr, hR_clr, hD_sc, hclr_col, hclr_row, hclr_one⟩
      obtain ⟨U_step, hU_step_def⟩ :
          ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥),
            X = D_sc * L_clr * L_lem33 * L_row * L₁ := ⟨_, rfl⟩
      obtain ⟨V_step, hV_step_def⟩ :
          ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), X = R₁ * R_clr := ⟨_, rfl⟩
      have hU_step : IsElemDisk r ⊥ U_step := by
        rw [hU_step_def]
        exact IsElemDisk.mul (IsElemDisk.mul (IsElemDisk.mul (IsElemDisk.mul hD_sc hL_clr) hL_lem33) hL_row) hL₁
      have hV_step : IsElemDisk r ⊥ V_step := by
        rw [hV_step_def]; exact IsElemDisk.mul hR₁ hR_clr
      obtain ⟨M₆, hM₆_def⟩ :
          ∃ X : Matrix (Fin (s' + 2)) (Fin (s' + 2)) (DiskRing r ⊥), X = U_step * M * V_step := ⟨_, rfl⟩
      have hM₆_eq : M₆ = D_sc * (L_clr * M₄ * R_clr) := by
        rw [hM₆_def, hU_step_def, hV_step_def, hM₄_def, hM₃_def, hM₂_def]
        simp only [Matrix.mul_assoc]
      let M_sub : Matrix (Fin (s' + 1)) (Fin (s' + 1)) (DiskRing r ⊥) :=
        Matrix.of fun i j => M₆ (Fin.castSucc i) (Fin.castSucc j)
      have hM₆_block : M₆ = embedTopLeft M_sub := by
        funext i j
        by_cases hi : i.val < s' + 1
        · by_cases hj : j.val < s' + 1
          · simp only [embedTopLeft, Matrix.of_apply, dif_pos hi, dif_pos hj, M_sub]; rfl
          · have hjeq : j = last := Fin.ext (by dsimp [last]; omega)
            subst hjeq
            simp only [embedTopLeft, Matrix.of_apply, dif_pos hi, dif_neg hj]
            rw [hM₆_eq]; exact hclr_col i hi
        · have hieq : i = last := Fin.ext (by dsimp [last]; omega)
          subst hieq
          by_cases hj : j.val < s' + 1
          · have hne : last ≠ j := fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega
            simp only [embedTopLeft, Matrix.of_apply, dif_neg hi, if_neg hne]
            rw [hM₆_eq]; exact hclr_row j hj
          · have hjeq : j = last := Fin.ext (by dsimp [last]; omega)
            subst hjeq
            simp only [embedTopLeft, Matrix.of_apply, dif_neg hi, ↓reduceIte]
            rw [hM₆_eq]; exact hclr_one
      -- Compute `M_sub.det = M₆.det` via block-triangular determinant!
      have hM_sub_det : M_sub.det = M₆.det := by
        rw [hM₆_block]
        let e : Fin (s' + 1) ⊕ Fin 1 ≃ Fin (s' + 2) := finSumFinEquiv
        have hre : Matrix.reindex e.symm e.symm (embedTopLeft M_sub) =
            Matrix.fromBlocks M_sub 0 0 (1 : Matrix (Fin 1) (Fin 1) (DiskRing r ⊥)) := by
          funext x y
          cases x with
          | inl a =>
            cases y with
            | inl b =>
              simp only [embedTopLeft, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                finSumFinEquiv_apply_left, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
                Fin.val_castAdd, a.isLt, b.isLt, ↓reduceDIte]
            | inr b =>
              have hb : b = 0 := Fin.eq_zero b; subst hb
              simp [embedTopLeft, e]; intro h; have := a.isLt; omega
          | inr a =>
            have ha : a = 0 := Fin.eq_zero a; subst ha
            cases y with
            | inl b =>
              simp only [embedTopLeft, e, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
                Matrix.zero_apply]
              rw [dif_neg (by simp), if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega)]
            | inr b =>
              have hb : b = 0 := Fin.eq_zero b; subst hb
              simp [embedTopLeft, e]
        rw [← Matrix.det_reindex_self e.symm (embedTopLeft M_sub), hre, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, mul_one]
      -- Verify hypotheses of IH for `M_sub` (size `s' + 1`).
      rcases isElemDisk_det_constUnit hU_step with ⟨uUs, huUs⟩
      rcases isElemDisk_det_constUnit hV_step with ⟨uVs, huVs⟩
      have hM_sub_det_eq : M_sub.det = constToDisk r ⊥ ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) * M.det := by
        rw [hM_sub_det, hM₆_def, Matrix.det_mul, Matrix.det_mul, huUs, huVs, Units.val_mul, map_mul]
        ring
      have hM_sub_zero : IsUnit (M_sub.map (fun f => f.val.constantCoeff)).det := by
        have hhom : (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype) M_sub.det =
            (M_sub.map (fun f => f.val.constantCoeff)).det :=
          RingHom.map_det (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype) M_sub
        rw [← hhom, hM_sub_det_eq, map_mul]
        have hc_u : (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype)
            (constToDisk r ⊥ ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ))) = (uUs * uVs : (⊥ : Subring ℝ)ˣ) := by
          simp only [RingHom.comp_apply, Subring.coe_subtype]
          rw [show (constToDisk r ⊥ ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ))).val =
              (Polynomial.C ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) : PowerSeries _) from rfl,
            Polynomial.constantCoeff_coe, Polynomial.coeff_C_zero]
        have hc_M : (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype) M.det =
            (M.map (fun f => f.val.constantCoeff)).det :=
          RingHom.map_det (PowerSeries.constantCoeff.comp (diskSubring r (⊥ : Subring ℝ)).subtype) M
        rw [hc_u, hc_M]
        exact (uUs * uVs).isUnit.mul hM0
      have hM_sub_eval_det : ∀ w : ℂ, evalDisk M_sub.det w =
          (((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) : ℂ) * evalDisk M.det w := by
        intro w
        rw [hM_sub_det_eq]
        unfold evalDisk
        rw [← tsum_mul_left]
        congr 1; ext k
        have hc : PowerSeries.coeff k (constToDisk r ⊥ ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) * M.det).val =
            ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) * PowerSeries.coeff k M.det.val := by
          rw [MulMemClass.coe_mul,
            show (constToDisk r ⊥ ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ))).val =
              PowerSeries.C ((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) from Polynomial.coe_C _,
            PowerSeries.coeff_C_mul]
        rw [hc]; simp [mul_assoc]
      have huUV_neC : (((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) : ℂ) ≠ 0 := fun h0 =>
        (uUs * uVs).ne_zero (Subtype.ext (Complex.ofReal_eq_zero.mp h0))
      have hM_sub_zeros : ∃ z₀' : ℂ, z₀' ∈ Metric.closedBall (0 : ℂ) r ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk M_sub.det z = 0 → z = z₀') ∧
          analyticOrderAt (evalDisk M_sub.det) z₀' ≤ 1 := by
        refine ⟨z₀, hz₀_cb, fun z hz h0 => ?_, ?_⟩
        · rw [hM_sub_eval_det z] at h0
          exact hdet_uniq z hz ((mul_eq_zero.mp h0).resolve_left huUV_neC)
        · have heq : evalDisk M_sub.det =
              (fun _ => (((uUs * uVs : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) : ℂ)) * evalDisk M.det := by
            ext w; exact hM_sub_eval_det w
          rw [heq, analyticOrderAt_mul analyticAt_const (evalDisk_analyticOnNhd_closedBall M.det z₀ hz₀_cb),
            analyticAt_const.analyticOrderAt_eq_zero.mpr huUV_neC, zero_add]
          exact hdet_simple
      -- Step 8: Apply IH to `M_sub` and lift via `embedTopLeft`!
      rcases ih (by omega) M_sub hM_sub_zero hM_sub_zeros with ⟨U_sub, V_sub, d, hU_sub, hV_sub, hUV_sub⟩
      refine ⟨embedTopLeft U_sub * U_step, V_step * embedTopLeft V_sub, d,
        IsElemDisk.mul (isElemDisk_embedTopLeft hU_sub) hU_step,
        IsElemDisk.mul hV_step (isElemDisk_embedTopLeft hV_sub), ?_⟩
      have hprod : (embedTopLeft U_sub * U_step) * M * (V_step * embedTopLeft V_sub) =
          embedTopLeft (U_sub * M_sub * V_sub) := by
        calc (embedTopLeft U_sub * U_step) * M * (V_step * embedTopLeft V_sub)
            = embedTopLeft U_sub * M₆ * embedTopLeft V_sub := by
                rw [hM₆_def]; simp only [Matrix.mul_assoc]
          _ = embedTopLeft U_sub * embedTopLeft M_sub * embedTopLeft V_sub := by rw [hM₆_block]
          _ = embedTopLeft (U_sub * M_sub * V_sub) := by rw [← embedTopLeft_mul, ← embedTopLeft_mul]
      rw [hprod, hUV_sub]
      ext i j
      simp only [embedTopLeft, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hi : i.val < s' + 1
      · by_cases hj : j.val < s' + 1
        · rw [dif_pos hi, dif_pos hj]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val, hi⟩ : Fin (s' + 1)) ≠ ⟨j.val, hj⟩ :=
              fun h => hij (Fin.ext (congrArg (Fin.val : Fin (s' + 1) → ℕ) h))
            simp [hij, hne]
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [dif_pos hi, dif_neg hj, if_neg hij]
      · rw [dif_neg hi]
        by_cases hij : i = j
        · subst hij; simp [show i.val ≠ 0 by omega]
        · simp [hij]

/-- **Integral Disk Normalization (§3.2)**:
For `B ∈ M_l(⊥)` (`l ≥ 1`) with dominant simple positive eigenvalue `ρ > 0` and all other
eigenvalues bounded by `σ ≥ 0`, and any `0 < r < 1` with `r * σ < 1`, there exist `IsElemDisk`
matrices `U, V ∈ M_l(DiskRing r ⊥)` such that
`U * (I - t B) * V = diag(revCharPoly B, 1, ..., 1)`. -/
theorem integer_disk_normalization {l : ℕ} (hl : 1 ≤ l) (B : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ))
    {ρ σ r : ℝ} (hσ0 : 0 ≤ σ) (hr_pos : 0 < r) (hr_lt1 : r < 1) (hr_lt : r * σ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ U V : Matrix (Fin l) (Fin l) (DiskRing r ⊥),
      IsElemDisk r ⊥ U ∧ IsElemDisk r ⊥ V ∧
      U * (((1 : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ)[X]) -
        (Polynomial.X : (⊥ : Subring ℝ)[X]) • B.map Polynomial.C).map (polyToDisk r ⊥)) * V =
        (diagTargetPoly (revCharPoly B)).map (polyToDisk r ⊥) := by
  let M_poly : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ)[X] :=
    (1 : Matrix (Fin l) (Fin l) (⊥ : Subring ℝ)[X]) -
      (Polynomial.X : (⊥ : Subring ℝ)[X]) • B.map Polynomial.C
  let M : Matrix (Fin l) (Fin l) (DiskRing r ⊥) := M_poly.map (polyToDisk r ⊥)
  have hM_det : M.det = polyToDisk r ⊥ (revCharPoly B) := by
    change ((polyToDisk r ⊥).mapMatrix M_poly).det = polyToDisk r ⊥ (revCharPoly B)
    rw [← RingHom.map_det]; rfl
  have hM_zero : IsUnit (M.map (fun f => f.val.constantCoeff)).det := by
    have h1 : M.map (fun f => f.val.constantCoeff) = 1 := by
      ext i j
      simp only [M, M_poly, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [show (polyToDisk r ⊥ _).val = ((_ : (⊥ : Subring ℝ)[X]) : PowerSeries _) from rfl,
        Polynomial.constantCoeff_coe]
      by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.det_one]; exact isUnit_one
  -- Analyze the zeros of `evalDisk M.det` on `closedBall 0 r` via `revCharPoly_eq_prod_roots_complex`.
  have hM_eval_det : ∀ w : ℂ, evalDisk M.det w = (revCharPoly (toComplexMatrix B)).eval w := by
    intro w
    rw [hM_det, evalDisk_polyToDisk_bot, revCharPoly_map]
    rfl
  let BC : Matrix (Fin l) (Fin l) ℂ := toComplexMatrix B
  have hρ_pos : 0 < ρ := hdom.1
  have hρ_cnt : BC.charpoly.roots.count (ρ : ℂ) = 1 := hdom.2.1
  have hρ_mem : (ρ : ℂ) ∈ BC.charpoly.roots := Multiset.count_pos.mp (by omega)
  let rest_roots : Multiset ℂ := BC.charpoly.roots.erase (ρ : ℂ)
  let Q_rest : ℂ[X] := (rest_roots.map fun μ => (1 : ℂ[X]) - Polynomial.C μ * Polynomial.X).prod
  have hrev_fac : revCharPoly BC = (1 - Polynomial.C (ρ : ℂ) * Polynomial.X) * Q_rest := by
    rw [revCharPoly_eq_prod_roots_complex BC, ← Multiset.cons_erase hρ_mem, Multiset.map_cons,
      Multiset.prod_cons]
  have hQ_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) r, Q_rest.eval w ≠ 0 := by
    intro w hw h0
    have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw
    dsimp [Q_rest] at h0
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at h0
    rcases Multiset.mem_map.mp h0 with ⟨μ, hμ_mem, hμ_eq⟩
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hμ_eq
    have hμ_ne_ρ : μ ≠ (ρ : ℂ) := by
      intro heq; subst heq
      have hcnt : BC.charpoly.roots.count (ρ : ℂ) ≥ 2 := by
        rw [← Multiset.cons_erase hρ_mem, Multiset.count_cons_self]
        have hpos : 0 < (BC.charpoly.roots.erase (ρ : ℂ)).count (ρ : ℂ) := Multiset.count_pos.mpr hμ_mem
        omega
      have h1 : BC.charpoly.roots.count (ρ : ℂ) = 1 := hdom.2.1
      omega
    have hμ_le : ‖μ‖ ≤ σ := hsub μ (Multiset.mem_of_mem_erase hμ_mem) hμ_ne_ρ
    have hmul1 : μ * w = 1 := (sub_eq_zero.mp hμ_eq).symm
    have hnorm1 : (1 : ℝ) = ‖μ‖ * ‖w‖ := by rw [← norm_mul, hmul1, norm_one]
    have hle : ‖μ‖ * ‖w‖ ≤ σ * r := mul_le_mul hμ_le hwr (norm_nonneg w) hσ0
    linarith
  have hM_zeros : ∃ z₀ : ℂ, z₀ ∈ Metric.closedBall (0 : ℂ) r ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk M.det z = 0 → z = z₀) ∧
      analyticOrderAt (evalDisk M.det) z₀ ≤ 1 := by
    by_cases hinv_in : ρ⁻¹ ≤ r
    · let z₀ : ℂ := ((ρ⁻¹ : ℝ) : ℂ)
      have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hρ_pos)]
        exact hinv_in
      refine ⟨z₀, hz₀_cb, fun z hz h0 => ?_, ?_⟩
      · rw [hM_eval_det z, hrev_fac, Polynomial.eval_mul] at h0
        have hlin : (1 - Polynomial.C (ρ : ℂ) * Polynomial.X).eval z = 0 :=
          (mul_eq_zero.mp h0).resolve_right (hQ_ne z hz)
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X] at hlin
        have hmul1 : (ρ : ℂ) * z = 1 := (sub_eq_zero.mp hlin).symm
        have hρC_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
        calc z = (ρ : ℂ)⁻¹ * ((ρ : ℂ) * z) := by rw [← mul_assoc, inv_mul_cancel₀ hρC_ne, one_mul]
          _ = (ρ : ℂ)⁻¹ := by rw [hmul1, mul_one]
          _ = z₀ := by simp [z₀]
      · have heq : evalDisk M.det = (fun w => 1 - (ρ : ℂ) * w) * (fun w => Q_rest.eval w) := by
          ext w; rw [hM_eval_det w, hrev_fac]; simp
        have hlin_an : AnalyticAt ℂ (fun w : ℂ => 1 - (ρ : ℂ) * w) z₀ :=
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
        have hlin_ord : analyticOrderAt (fun w : ℂ => 1 - (ρ : ℂ) * w) z₀ = 1 := by
          have hd : HasDerivAt (fun w : ℂ => 1 - (ρ : ℂ) * w) (-(ρ : ℂ)) z₀ := by
            have h1 := (hasDerivAt_id z₀).const_mul (ρ : ℂ)
            simpa using h1.const_sub 1
          refine hlin_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ ?_
          · simp only [z₀, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)), sub_self]
          · rw [hd.deriv, neg_ne_zero]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
        rw [heq, analyticOrderAt_mul hlin_an (poly_analyticAt_eval Q_rest z₀), hlin_ord,
          (poly_analyticAt_eval Q_rest z₀).analyticOrderAt_eq_zero.mpr (hQ_ne z₀ hz₀_cb), add_zero]
    · -- No zeros on `closedBall 0 r`! Take `z₀ = 0`.
      have hno_zero : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk M.det z ≠ 0 := by
        intro z hz h0
        rw [hM_eval_det z, hrev_fac, Polynomial.eval_mul] at h0
        have hlin : (1 - Polynomial.C (ρ : ℂ) * Polynomial.X).eval z = 0 :=
          (mul_eq_zero.mp h0).resolve_right (hQ_ne z hz)
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X] at hlin
        have hmul1 : (ρ : ℂ) * z = 1 := (sub_eq_zero.mp hlin).symm
        have hwr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
        have hnorm1 : (1 : ℝ) = ρ * ‖z‖ := by
          have := congrArg norm hmul1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, norm_one] at this
          exact this.symm
        have hlt : ρ * ‖z‖ < 1 := by
          have hr_lt_inv : r < ρ⁻¹ := not_le.mp hinv_in
          calc ρ * ‖z‖ ≤ ρ * r := mul_le_mul_of_nonneg_left hwr (le_of_lt hρ_pos)
            _ < ρ * ρ⁻¹ := mul_lt_mul_of_pos_left hr_lt_inv hρ_pos
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hρ_pos)
        linarith
      refine ⟨0, Metric.mem_closedBall_self (le_of_lt hr_pos),
        fun z hz h0 => absurd h0 (hno_zero z hz), ?_⟩
      have h0 : analyticOrderAt (evalDisk M.det) 0 = 0 :=
        (evalDisk_analyticOnNhd_closedBall M.det 0 (Metric.mem_closedBall_self (le_of_lt hr_pos))).analyticOrderAt_eq_zero.mpr
          (hno_zero 0 (Metric.mem_closedBall_self (le_of_lt hr_pos)))
      rw [h0]; exact bot_le
  -- Run `integer_disk_reduction`!
  rcases integer_disk_reduction hr_pos hr_lt1 l hl M hM_zero hM_zeros with ⟨U, V, d, hU, hV, hUV⟩
  -- Adjust row `0` by the constant unit `(uU * uV)⁻¹` so the `(0, 0)` entry becomes exactly `revCharPoly B`!
  rcases isElemDisk_det_constUnit hU with ⟨uU, huU⟩
  rcases isElemDisk_det_constUnit hV with ⟨uV, huV⟩
  have hd_eq : d = constToDisk r ⊥ ((uU * uV : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) *
      polyToDisk r ⊥ (revCharPoly B) := by
    have hdet := congrArg Matrix.det hUV
    rw [Matrix.det_mul, Matrix.det_mul, huU, huV, hM_det, Matrix.det_diagonal] at hdet
    have hprod_diag : (∏ i : Fin l, if i.val = 0 then d else 1) = d := by
      rw [Finset.prod_eq_single (⟨0, hl⟩ : Fin l)]
      · simp
      · intro i _ hi; rw [if_neg (fun h => hi (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod_diag] at hdet
    rw [← hdet, Units.val_mul, map_mul]; ring
  let u_fix : (⊥ : Subring ℝ)ˣ := (uU * uV)⁻¹
  let D_fix_S : (Matrix (Fin l) (Fin l) (⊥ : Subring ℝ))ˣ :=
    ⟨Matrix.diagonal (fun i : Fin l => if i.val = 0 then (u_fix : (⊥ : Subring ℝ)) else 1),
     Matrix.diagonal (fun i : Fin l => if i.val = 0 then ((u_fix⁻¹ : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) else 1),
     by ext a b; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; by_cases ha0 : a.val = 0 <;> simp [ha0]
        · simp [hab],
     by ext a b; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; by_cases ha0 : a.val = 0 <;> simp [ha0]
        · simp [hab]⟩
  let D_fix : Matrix (Fin l) (Fin l) (DiskRing r ⊥) := D_fix_S.val.map (constToDisk r ⊥)
  have hD_fix : IsElemDisk r ⊥ D_fix := IsElemDisk.constUnit D_fix_S
  refine ⟨D_fix * U, V, IsElemDisk.mul hD_fix hU, hV, ?_⟩
  have hassoc : (D_fix * U) * M * V = D_fix * (U * M * V) := by simp only [Matrix.mul_assoc]
  change (D_fix * U) * M * V = (diagTargetPoly (revCharPoly B)).map (polyToDisk r ⊥)
  rw [hassoc, hUV]
  ext i j
  have hD_diag : D_fix = Matrix.diagonal (fun k : Fin l =>
      if k.val = 0 then constToDisk r ⊥ (u_fix : (⊥ : Subring ℝ)) else 1) := by
    ext a b
    simp only [D_fix, D_fix_S, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; by_cases ha0 : a.val = 0 <;> simp [ha0]
    · simp [hab]
  rw [hD_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.map_apply,
    diagTargetPoly, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      rw [hd_eq, ← mul_assoc, ← map_mul]
      have hcancel : (u_fix : (⊥ : Subring ℝ)) * ((uU * uV : (⊥ : Subring ℝ)ˣ) : (⊥ : Subring ℝ)) = 1 := by
        dsimp [u_fix]; exact Units.inv_mul (uU * uV)
      rw [hcancel, map_one, one_mul]
    · simp [hi0]
  · simp [hij]

/-! ### Part 3: Unified Proposition 3.1 (`proposition_3_1_polynomial_normalization`) -/

/-- **Proposition 3.1 (`prop:polynomial-normalization`, exact literal sequence form)**:
There exist sequences `U_seq, V_seq : ℕ → M_l(S[t])` of elementary polynomial matrices (hence in
`GL_l(S[t])`) such that, setting `P_L = U_seq L * (I - t B) * V_seq L`, for every `L : ℕ`:
1. `P_L.det = revCharPoly B`,
2. `P_L ≡ diag(revCharPoly B, 1, ..., 1) (mod t^{L+1})`,
3. `lim_{L → ∞} ‖P_L - diag(revCharPoly B, 1, ..., 1)‖_δ = 0`. -/
theorem proposition_3_1_polynomial_normalization_seq {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ δ : ℝ}
    (hσ0 : 0 ≤ σ) (hδ0 : 0 < δ) (hδσ : δ * σ < 1)
    (hδ_int : S = ⊥ → δ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ) :
    ∃ U_seq V_seq : ℕ → Matrix (Fin l) (Fin l) S[X],
      (∀ L, IsElemPoly (U_seq L) ∧ IsElemPoly (V_seq L)) ∧
      (∀ L, (U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L).det =
        revCharPoly B) ∧
      (∀ L i j, ∀ n ≤ L,
        ((U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L) i j).coeff n =
          (diagTargetPoly (revCharPoly B) i j).coeff n) ∧
      Filter.Tendsto (fun L =>
        matWeightedNorm δ
          (polyMatToRealPS (U_seq L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_seq L) -
            polyMatToRealPS (diagTargetPoly (revCharPoly B))))
        Filter.atTop (nhds 0) := by
  rcases subring_eq_bot_or_dense S with hbot | hdense
  · subst hbot
    have hδ1 : δ < 1 := hδ_int rfl
    have hr_ex : ∃ r : ℝ, δ < r ∧ r < 1 ∧ r * σ < 1 := by
      by_cases hσ_eq0 : σ = 0
      · refine ⟨(δ + 1) / 2, by linarith, by linarith, by rw [hσ_eq0, mul_zero]; exact zero_lt_one⟩
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_eq0)
        have hδ_lt_inv : δ < σ⁻¹ := by
          calc δ = δ * σ * σ⁻¹ := by field_simp
            _ < 1 * σ⁻¹ := mul_lt_mul_of_pos_right hδσ (inv_pos.mpr hσ_pos)
            _ = σ⁻¹ := one_mul _
        let u : ℝ := min 1 σ⁻¹
        have hδu : δ < u := lt_min hδ1 hδ_lt_inv
        refine ⟨(δ + u) / 2, by linarith, by linarith [min_le_left 1 σ⁻¹], ?_⟩
        have hr_lt_inv : (δ + u) / 2 < σ⁻¹ := by linarith [min_le_right 1 σ⁻¹]
        calc (δ + u) / 2 * σ < σ⁻¹ * σ := mul_lt_mul_of_pos_right hr_lt_inv hσ_pos
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hσ_pos)
    rcases hr_ex with ⟨r, hδr, hr1, hrσ⟩
    have hr0 : 0 < r := lt_trans hδ0 hδr
    rcases integer_disk_normalization hl B hσ0 hr0 hr1 hrσ hdom hsub with ⟨U, V, hU, hV, hUV⟩
    exact truncation_seq_of_elem_disk_equiv hl B hU hV hUV (le_of_lt hδ0) (le_of_lt hδr)
  · have hr_ex : ∃ r : ℝ, δ < r ∧ r * σ < 1 := by
      by_cases hσ_eq0 : σ = 0
      · exact ⟨δ + 1, by linarith, by rw [hσ_eq0, mul_zero]; exact zero_lt_one⟩
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ_eq0)
        have hδ_lt_inv : δ < σ⁻¹ := by
          calc δ = δ * σ * σ⁻¹ := by field_simp
            _ < 1 * σ⁻¹ := mul_lt_mul_of_pos_right hδσ (inv_pos.mpr hσ_pos)
            _ = σ⁻¹ := one_mul _
        refine ⟨(δ + σ⁻¹) / 2, by linarith, ?_⟩
        have hr_lt_inv : (δ + σ⁻¹) / 2 < σ⁻¹ := by linarith
        calc (δ + σ⁻¹) / 2 * σ < σ⁻¹ * σ := mul_lt_mul_of_pos_right hr_lt_inv hσ_pos
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hσ_pos)
    rcases hr_ex with ⟨r, hδr, hrσ⟩
    have hr0 : 0 < r := lt_trans hδ0 hδr
    rcases dense_disk_normalization hdense hl B hσ0 hr0 hrσ hdom hsub with ⟨U, V, hU, hV, hUV⟩
    exact truncation_seq_of_elem_disk_equiv hl B hU hV hUV (le_of_lt hδ0) (le_of_lt hδr)

theorem proposition_3_1_polynomial_normalization {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S) {ρ σ δ : ℝ}
    (hσ0 : 0 ≤ σ) (hδ0 : 0 < δ) (hδσ : δ * σ < 1)
    (hδ_int : S = ⊥ → δ < 1)
    (hdom : HasDominantSimplePositiveEigenvalue B ρ)
    (hsub : ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ ≤ σ)
    {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ L ≥ L₀, ∃ U_L V_L : Matrix (Fin l) (Fin l) S[X],
      IsElemPoly U_L ∧ IsElemPoly V_L ∧
      let P : Matrix (Fin l) (Fin l) S[X] :=
        U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_L
      P.det = revCharPoly B ∧
      (∀ i j : Fin l, ∀ n ≤ L, (P i j).coeff n = (diagTargetPoly (revCharPoly B) i j).coeff n) ∧
      matWeightedNorm δ (polyMatToRealPS P - polyMatToRealPS (diagTargetPoly (revCharPoly B))) < ε := by
  rcases proposition_3_1_polynomial_normalization_seq hl B hσ0 hδ0 hδσ hδ_int hdom hsub with
    ⟨U_seq, V_seq, hUV_el, hdet, hmod, hlim⟩
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨L₁, hL₁⟩
  let L := max L₀ L₁
  refine ⟨L, le_max_left _ _, U_seq L, V_seq L, (hUV_el L).1, (hUV_el L).2, hdet L, hmod L, ?_⟩
  have hlt := hL₁ L (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (matWeightedNorm_nonneg (le_of_lt hδ0) _)] at hlt
  exact hlt

end GeneralizedSpectralConjecture
