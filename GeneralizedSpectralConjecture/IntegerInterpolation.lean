import GeneralizedSpectralConjecture.DenseNormalization
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Order.Round

/-!
# Section 3.2 (Part 1): Integer Unit Interpolation (Lemma 3.2)

This module proves Lemma 3.2 (`lemma_3_2_integer_unit_interpolation`) of the paper:
given a real monic polynomial `g` whose complex roots lie in `0 < ‖z‖ < 1`, a real polynomial `h`
that is nonzero at every complex root of `g` and strictly positive at every real root of `g`,
and an integer `N ≥ 1`, there is a unit `u ∈ DiskRing r ⊥` (`0 < r < 1`) with `u = 1 + O(t^N)`
whose evaluation agrees with `h` to order `g_ℂ.rootMultiplicity z` at every complex root `z` of `g`.

We also export the general real-polynomial jet-matching theorem `exists_real_poly_matching_jets`
used in `IntegerNormalization.lean` for Lemma 3.3.
-/

open scoped BigOperators Topology Polynomial Matrix ENNReal NNReal

namespace GeneralizedSpectralConjecture

private lemma diff_analyticAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    AnalyticAt ℂ f z :=
  (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hf.differentiableOn z trivial

private lemma poly_analyticAt_eval (p : ℂ[X]) (z : ℂ) :
    AnalyticAt ℂ (fun w => p.eval w) z :=
  diff_analyticAt p.differentiable z

private lemma eval_map_ofReal_conj (r : ℝ[X]) (w : ℂ) :
    (r.map Complex.ofRealHom).eval (starRingEnd ℂ w) =
      starRingEnd ℂ ((r.map Complex.ofRealHom).eval w) := by
  rw [Polynomial.eval_map, Polynomial.eval_map]
  have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x; simp
  have h := (Polynomial.hom_eval₂ r Complex.ofRealHom (starRingEnd ℂ) w).symm
  rwa [hcomp] at h

/-! ### Part 1: Analytic logarithm `logOneSubC` and iterated derivative helpers -/

/-- Analytic principal branch of `log(1 - w) = - ∑_{m ≥ 0} w^(m+1) / (m+1)` on `‖w‖ < 1`. -/
noncomputable def logOneSubC (w : ℂ) : ℂ :=
  - ∑' m : ℕ, w ^ (m + 1) / (m + 1 : ℂ)

lemma summable_logOneSubC_terms {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ => w ^ (m + 1) / (m + 1 : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖w‖ ^ (m + 1)) ?_ fun m => ?_
  · have h := (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖
    simpa [pow_succ'] using h
  · rw [norm_div, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
      have : ((m + 1 : ℕ) : ℂ) = (m + 1 : ℂ) := by push_cast; rfl
      rw [← this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    exact div_le_self (pow_nonneg (norm_nonneg w) _) h1

lemma norm_logOneSubC_le {w : ℂ} (hw : ‖w‖ < 1) :
    ‖logOneSubC w‖ ≤ ‖w‖ / (1 - ‖w‖) := by
  rw [logOneSubC, norm_neg]
  have hgeom : Summable (fun m : ℕ => ‖w‖ ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left ‖w‖
    simpa [pow_succ'] using h
  have hle : ‖∑' m : ℕ, w ^ (m + 1) / (m + 1 : ℂ)‖ ≤ ∑' m : ℕ, ‖w‖ ^ (m + 1) := by
    calc ‖∑' m : ℕ, w ^ (m + 1) / (m + 1 : ℂ)‖
        ≤ ∑' m : ℕ, ‖w ^ (m + 1) / (m + 1 : ℂ)‖ := norm_tsum_le_tsum_norm (summable_logOneSubC_terms hw).norm
      _ ≤ ∑' m : ℕ, ‖w‖ ^ (m + 1) := by
          refine Summable.tsum_le_tsum (fun m => ?_) (summable_logOneSubC_terms hw).norm hgeom
          rw [norm_div, norm_pow]
          have h1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
            have : ((m + 1 : ℕ) : ℂ) = (m + 1 : ℂ) := by push_cast; rfl
            rw [← this, Complex.norm_natCast]
            exact_mod_cast Nat.succ_pos m
          exact div_le_self (pow_nonneg (norm_nonneg w) _) h1
  have htsum : ∑' m : ℕ, ‖w‖ ^ (m + 1) = ‖w‖ / (1 - ‖w‖) := by
    have h1 : (fun m : ℕ => ‖w‖ ^ (m + 1)) = fun m => ‖w‖ * ‖w‖ ^ m := by
      ext m; rw [pow_succ']
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw, div_eq_mul_inv]
  exact hle.trans_eq htsum

lemma logOneSubC_zero : logOneSubC 0 = 0 := by
  simp [logOneSubC]

lemma logOneSubC_conj {w : ℂ} (hw : ‖w‖ < 1) :
    logOneSubC (starRingEnd ℂ w) = starRingEnd ℂ (logOneSubC w) := by
  simp only [logOneSubC, map_neg]
  congr 1
  have h1 : (fun m : ℕ => (starRingEnd ℂ w) ^ (m + 1) / (m + 1 : ℂ)) =
      fun m : ℕ => starRingEnd ℂ (w ^ (m + 1) / (m + 1 : ℂ)) := by
    ext m; simp [map_div₀, map_pow]
  rw [h1]
  exact ((summable_logOneSubC_terms hw).hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq

lemma differentiableOn_logOneSubC :
    DifferentiableOn ℂ logOneSubC (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  let ρ : ℝ := (‖z‖ + 1) / 2
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
  have hsum : Summable (fun m : ℕ => ρ ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
    simpa [pow_succ'] using h
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' m : ℕ, w ^ (m + 1) / (m + 1 : ℂ)) (Metric.ball 0 ρ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun m => ((differentiable_pow (m + 1)).div_const _).differentiableOn) Metric.isOpen_ball ?_
    intro m w hw
    have hwρ : ‖w‖ ≤ ρ := le_of_lt (by simpa [Metric.mem_ball] using hw)
    rw [norm_div, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
      have : ((m + 1 : ℕ) : ℂ) = (m + 1 : ℂ) := by push_cast; rfl
      rw [← this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    exact (div_le_self (pow_nonneg (norm_nonneg w) _) h1).trans
      (pow_le_pow_left₀ (norm_nonneg w) hwρ _)
  have hd : DifferentiableAt ℂ logOneSubC z :=
    (hdiff.neg.differentiableAt (Metric.isOpen_ball.mem_nhds hzρ))
  exact hd.differentiableWithinAt

lemma hasDerivAt_logOneSubC {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt logOneSubC (-(1 - w)⁻¹) w := by
  let ρ : ℝ := (‖w‖ + 1) / 2
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hwρ : w ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
  have hsum : Summable (fun m : ℕ => ρ ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ρ
    simpa [pow_succ'] using h
  have hderiv := Complex.hasSum_deriv_of_summable_norm hsum
    (F := fun (m : ℕ) (z : ℂ) => z ^ (m + 1) / (m + 1 : ℂ))
    (fun m => ((differentiable_pow (m + 1)).div_const _).differentiableOn)
    Metric.isOpen_ball (fun m z hz => by
      have hzρ : ‖z‖ ≤ ρ := le_of_lt (by simpa [Metric.mem_ball] using hz)
      rw [norm_div, norm_pow]
      have h1 : (1 : ℝ) ≤ ‖(m + 1 : ℂ)‖ := by
        have : ((m + 1 : ℕ) : ℂ) = (m + 1 : ℂ) := by push_cast; rfl
        rw [← this, Complex.norm_natCast]
        exact_mod_cast Nat.succ_pos m
      exact (div_le_self (pow_nonneg (norm_nonneg z) _) h1).trans
        (pow_le_pow_left₀ (norm_nonneg z) hzρ _)) hwρ
  have hterm : ∀ m : ℕ, deriv (fun z : ℂ => z ^ (m + 1) / (m + 1 : ℂ)) w = w ^ m := by
    intro m
    have hd : HasDerivAt (fun z : ℂ => z ^ (m + 1) / (m + 1 : ℂ))
        (((m + 1 : ℕ) : ℂ) * w ^ m / (m + 1 : ℂ)) w :=
      (hasDerivAt_pow (m + 1) w).div_const (m + 1 : ℂ)
    rw [hd.deriv]
    have hne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hcast : ((m + 1 : ℕ) : ℂ) = (m + 1 : ℂ) := by push_cast; rfl
    rw [hcast, mul_div_cancel_left₀ _ hne]
  have hgeom : HasSum (fun m : ℕ => w ^ m) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw
  have hderiv_val : deriv (fun z : ℂ => ∑' m : ℕ, z ^ (m + 1) / (m + 1 : ℂ)) w = (1 - w)⁻¹ := by
    have h1 : HasSum (fun m : ℕ => w ^ m) (deriv (fun z : ℂ => ∑' m : ℕ, z ^ (m + 1) / (m + 1 : ℂ)) w) := by
      simpa [hterm] using hderiv
    exact h1.unique hgeom
  have hda : DifferentiableAt ℂ logOneSubC w :=
    differentiableOn_logOneSubC.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hw))
  have hda' : DifferentiableAt ℂ (fun z : ℂ => ∑' m : ℕ, z ^ (m + 1) / (m + 1 : ℂ)) w := by
    have heq : (fun z : ℂ => ∑' m : ℕ, z ^ (m + 1) / (m + 1 : ℂ)) = -logOneSubC := by
      ext z; simp [logOneSubC]
    rw [heq]; exact hda.neg
  have hneg : HasDerivAt logOneSubC (-(1 - w)⁻¹) w := by
    have h := hda'.hasDerivAt.neg
    rw [hderiv_val] at h
    exact h
  exact hneg

lemma exp_logOneSubC {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (logOneSubC w) = 1 - w := by
  let F : ℂ → ℂ := fun z => (1 - z) * Complex.exp (-logOneSubC z)
  have hF_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z = 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have h1 : HasDerivAt (fun u : ℂ => 1 - u) (-1) z := (hasDerivAt_id z).const_sub 1
    have h2 : HasDerivAt (fun u : ℂ => Complex.exp (-logOneSubC u))
        (Complex.exp (-logOneSubC z) * (1 - z)⁻¹) z := by
      have hl := (hasDerivAt_logOneSubC hz1).neg
      rw [neg_neg] at hl
      exact hl.cexp
    have hprod := h1.mul h2
    change deriv ((fun u : ℂ => 1 - u) * (fun u : ℂ => Complex.exp (-logOneSubC u))) z = 0
    rw [hprod.deriv]
    have hne : (1 - z : ℂ) ≠ 0 := by
      intro h0
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz1; exact lt_irrefl 1 hz1
    have hcalc : (-1 : ℂ) * Complex.exp (-logOneSubC z) +
        (1 - z) * (Complex.exp (-logOneSubC z) * (1 - z)⁻¹) = 0 := by
      have : (1 - z) * (Complex.exp (-logOneSubC z) * (1 - z)⁻¹) =
          Complex.exp (-logOneSubC z) * ((1 - z) * (1 - z)⁻¹) := by ring
      rw [this, mul_inv_cancel₀ hne, mul_one]; ring
    exact hcalc
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    ((differentiable_const 1).sub differentiable_id).differentiableOn.mul
      (differentiableOn_logOneSubC.neg.cexp)
  have hconst : F w = F 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected hF_diff hF_deriv
      (by simpa [Metric.mem_ball] using hw) (Metric.mem_ball_self zero_lt_one)
  have hF0 : F 0 = 1 := by simp [F, logOneSubC_zero]
  rw [hF0] at hconst
  have hmul : (1 - w) * Complex.exp (-logOneSubC w) = 1 := hconst
  calc Complex.exp (logOneSubC w)
      = 1 * Complex.exp (logOneSubC w) := (one_mul _).symm
    _ = ((1 - w) * Complex.exp (-logOneSubC w)) * Complex.exp (logOneSubC w) := by rw [hmul]
    _ = (1 - w) * (Complex.exp (-logOneSubC w) * Complex.exp (logOneSubC w)) := by ring
    _ = 1 - w := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma analyticAt_logOneSubC {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ logOneSubC w :=
  (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr differentiableOn_logOneSubC
    w (by simpa [Metric.mem_ball] using hw)

/-- Locally uniform convergence of holomorphic functions on an open set implies locally uniform
convergence of all iterated derivatives. -/
lemma tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι} [φ.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : TendstoLocallyUniformlyOn F f φ U)
    (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (F n) U) :
    ∀ j : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (F n)) (iteratedDeriv j f) φ U := by
  intro j
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ j ih =>
    have hFj : ∀ᶠ n in φ, DifferentiableOn ℂ (iteratedDeriv j (F n)) U := by
      filter_upwards [hF] with n hn
      clear hf hF ih
      induction j with
      | zero => simpa [iteratedDeriv_zero] using hn
      | succ k ihk =>
        simpa [iteratedDeriv_succ] using ihk.deriv hU
    simpa [iteratedDeriv_succ, Function.comp_def] using ih.deriv hFj hU

/-- Conjugation symmetry of iterated derivatives for holomorphic functions on a conjugation-invariant
open set. -/
lemma iteratedDeriv_conj {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU_conj : ∀ w ∈ U, starRingEnd ℂ w ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (hconj : ∀ w ∈ U, f (starRingEnd ℂ w) = starRingEnd ℂ (f w)) :
    ∀ (j : ℕ) {z : ℂ}, z ∈ U → iteratedDeriv j f (starRingEnd ℂ z) = starRingEnd ℂ (iteratedDeriv j f z) := by
  intro j
  induction j with
  | zero =>
    intro z hz
    simp only [iteratedDeriv_zero]
    exact hconj z hz
  | succ j ih =>
    have hdj : DifferentiableOn ℂ (iteratedDeriv j f) U := by
      clear ih
      induction j with
      | zero => simpa [iteratedDeriv_zero] using hf
      | succ k ihk => simpa [iteratedDeriv_succ] using ihk.deriv hU
    intro z hz
    rw [iteratedDeriv_succ]
    -- Use the limit definition of derivative at `conj z` via `w ↦ conj w`.
    have hz_c : starRingEnd ℂ z ∈ U := hU_conj z hz
    have hd1 : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) z) z :=
      (hdj.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hd2 : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
      (hdj.differentiableAt (hU.mem_nhds hz_c)).hasDerivAt
    -- For `t : ℝ` near `0`, `t ≠ 0`, evaluate the real-directional difference quotient.
    have hlim1 : Filter.Tendsto (fun t : ℝ =>
        ((iteratedDeriv j f (z + (t : ℂ)) - iteratedDeriv j f z) / (t : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv (iteratedDeriv j f) z)) := by
      have hslope := hd1.tendsto_slope_zero
      have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
          exact Complex.ofReal_ne_zero.mpr ht
      have h := hslope.comp hcomp
      refine h.congr fun t => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hlim2 : Filter.Tendsto (fun t : ℝ =>
        ((iteratedDeriv j f (starRingEnd ℂ z + (t : ℂ)) - iteratedDeriv j f (starRingEnd ℂ z)) / (t : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (deriv (iteratedDeriv j f) (starRingEnd ℂ z))) := by
      have hslope := hd2.tendsto_slope_zero
      have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
          exact Complex.ofReal_ne_zero.mpr ht
      have h := hslope.comp hcomp
      refine h.congr fun t => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hlim1_conj : Filter.Tendsto (fun t : ℝ =>
        starRingEnd ℂ ((iteratedDeriv j f (z + (t : ℂ)) - iteratedDeriv j f z) / (t : ℂ)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (starRingEnd ℂ (deriv (iteratedDeriv j f) z))) :=
      (Complex.continuous_conj.tendsto _).comp hlim1
    have hev : (fun t : ℝ => (iteratedDeriv j f (starRingEnd ℂ z + (t : ℂ)) - iteratedDeriv j f (starRingEnd ℂ z)) / (t : ℂ)) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ]
        (fun t : ℝ => starRingEnd ℂ ((iteratedDeriv j f (z + (t : ℂ)) - iteratedDeriv j f z) / (t : ℂ))) := by
      have hmem : ∀ᶠ t : ℝ in nhds (0 : ℝ), z + (t : ℂ) ∈ U := by
        have hcont : Continuous (fun t : ℝ => z + (t : ℂ)) :=
          continuous_const.add Complex.continuous_ofReal
        have h0 : z + ((0 : ℝ) : ℂ) ∈ U := by simpa using hz
        exact hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
      filter_upwards [nhdsWithin_le_nhds hmem] with t ht
      have hzt : starRingEnd ℂ z + (t : ℂ) = starRingEnd ℂ (z + (t : ℂ)) := by
        simp [map_add, Complex.conj_ofReal]
      rw [hzt, ih ht, ih hz]
      simp [map_div₀, map_sub, Complex.conj_ofReal]
    exact tendsto_nhds_unique hlim2 (hlim1_conj.congr' hev.symm)

lemma analyticOrderAt_conj_ge {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU_conj : ∀ w ∈ U, starRingEnd ℂ w ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (hconj : ∀ w ∈ U, f (starRingEnd ℂ w) = starRingEnd ℂ (f w))
    {z : ℂ} (hz : z ∈ U) {n : ℕ}
    (hord : (n : ℕ∞) ≤ analyticOrderAt f z) :
    (n : ℕ∞) ≤ analyticOrderAt f (starRingEnd ℂ z) := by
  have han_z : AnalyticAt ℂ f z :=
    (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf z hz
  have han_zc : AnalyticAt ℂ f (starRingEnd ℂ z) :=
    (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf (starRingEnd ℂ z) (hU_conj z hz)
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han_zc]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han_z] at hord
  intro j hj
  rw [iteratedDeriv_conj hU hU_conj hf hconj j hz, hord j hj, map_zero]

lemma analyticOrderAt_exp_sub_one_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hf0 : f z = 0) :
    analyticOrderAt (fun w => Complex.exp (f w) - 1) z = analyticOrderAt f z := by
  have han0 : AnalyticAt ℂ (fun u : ℂ => Complex.exp u - 1) 0 :=
    (diff_analyticAt Complex.differentiable_exp 0).sub analyticAt_const
  have hcomp := AnalyticAt.analyticOrderAt_comp (f := fun u : ℂ => Complex.exp u - 1)
    (by rw [hf0]; exact han0) hf
  have h1 : analyticOrderAt (fun u : ℂ => Complex.exp u - 1) 0 = 1 := by
    have hd : HasDerivAt (fun u : ℂ => Complex.exp u - 1) 1 0 := by
      simpa using (Complex.hasDerivAt_exp 0).sub_const 1
    exact han0.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp) (by rw [hd.deriv]; exact one_ne_zero)
  change analyticOrderAt ((fun u : ℂ => Complex.exp u - 1) ∘ f) z = _
  rw [hcomp, hf0, h1, one_mul]
  simp

lemma analyticOrderAt_exp_sub_exp_ge {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    analyticOrderAt (fun w => f w - g w) z ≤
      analyticOrderAt (fun w => Complex.exp (f w) - Complex.exp (g w)) z := by
  have hsub_an : AnalyticAt ℂ (fun w => f w - g w) z := hf.sub hg
  by_cases hfg : f z = g z
  · have heq : (fun w => Complex.exp (f w) - Complex.exp (g w)) =
        (fun w => Complex.exp (g w)) * (fun w => Complex.exp (f w - g w) - 1) := by
      ext w; simp only [Pi.mul_apply]; rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hge : AnalyticAt ℂ (fun w => Complex.exp (g w)) z :=
      (diff_analyticAt Complex.differentiable_exp (g z)).comp hg
    have hde : AnalyticAt ℂ (fun w => Complex.exp (f w - g w) - 1) z :=
      (AnalyticAt.comp (g := Complex.exp) (f := fun w => f w - g w)
        (diff_analyticAt Complex.differentiable_exp (f z - g z)) hsub_an).sub analyticAt_const
    rw [heq, analyticOrderAt_mul hge hde, analyticOrderAt_exp_sub_one_eq hsub_an (sub_eq_zero.mpr hfg)]
    exact le_add_self
  · have h0 : analyticOrderAt (fun w => f w - g w) z = 0 :=
      hsub_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hfg)
    rw [h0]; exact bot_le

/-! ### Part 2: Real polynomial jet matching and real polynomial logarithm -/

/-- A complex polynomial invariant under coefficientwise complex conjugation comes from a real
polynomial. -/
lemma exists_real_poly_of_map_conj_eq (p : ℂ[X]) (hp : p.map (starRingEnd ℂ) = p) :
    ∃ q : ℝ[X], q.map Complex.ofRealHom = p := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have him : (p.coeff k).im = 0 := by
    have hk := congrArg (fun r => r.coeff k) hp
    rw [Polynomial.coeff_map] at hk
    have h2 := congrArg Complex.im hk
    simp only [Complex.conj_im] at h2
    linarith
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Complex.ofRealHom_eq_coe]
      exact Complex.ext (by simp) (by simp [him])
    · intro b _ hbk; rw [if_neg (Ne.symm hbk)]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero (fun b hb => by
      have hblt : b < p.natDegree + 1 := Finset.mem_range.mp hb
      rw [if_neg (by omega)])]
    simp only [map_zero]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- For a nonreal `z₀ : ℂ`, any complex polynomial `pC` can be matched modulo `(X - C z₀)^m` by
a real polynomial `q : ℝ[X]`. -/
lemma exists_real_poly_mod_linear_pow {z₀ : ℂ} (him : z₀.im ≠ 0) (m : ℕ) (pC : ℂ[X]) :
    ∃ q : ℝ[X], (Polynomial.X - Polynomial.C z₀) ^ m ∣ (q.map Complex.ofRealHom - pC) := by
  have hne : z₀ ≠ starRingEnd ℂ z₀ := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    exact him (by linarith)
  have hcop1 : IsCoprime (Polynomial.X - Polynomial.C z₀)
      (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) := by
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C z₀) ^ m)
      ((Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m) :=
    hcop1.pow
  rcases hcop with ⟨u, v, huv⟩
  let B : ℂ[X] := pC * v * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m +
    (pC * v).map (starRingEnd ℂ) * (Polynomial.X - Polynomial.C z₀) ^ m
  have hB_conj : B.map (starRingEnd ℂ) = B := by
    dsimp [B]
    have hcc : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext z; simp
    have hpv : ((pC * v).map (starRingEnd ℂ)).map (starRingEnd ℂ) = pC * v := by
      rw [Polynomial.map_map, hcc, Polynomial.map_id]
    rw [Polynomial.map_add, Polynomial.map_mul (p := pC * v),
      Polynomial.map_mul (p := (pC * v).map (starRingEnd ℂ)), hpv, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C, starRingEnd_self_apply, add_comm]
  rcases exists_real_poly_of_map_conj_eq B hB_conj with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq]
  refine ⟨-pC * u + (pC * v).map (starRingEnd ℂ), ?_⟩
  have hsub : v * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m - 1 =
      -(u * (Polynomial.X - Polynomial.C z₀) ^ m) := by
    have := congrArg (fun x => x - u * (Polynomial.X - Polynomial.C z₀) ^ m - 1) huv
    ring_nf at this ⊢
    linear_combination huv
  dsimp [B]
  calc pC * v * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m +
        (pC * v).map (starRingEnd ℂ) * (Polynomial.X - Polynomial.C z₀) ^ m - pC
      = pC * (v * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m - 1) +
        (pC * v).map (starRingEnd ℂ) * (Polynomial.X - Polynomial.C z₀) ^ m := by ring
    _ = (Polynomial.X - Polynomial.C z₀) ^ m * (-pC * u + (pC * v).map (starRingEnd ℂ)) := by
        rw [hsub]; ring

/-- If `(X - C z₀)^m ∣ p` in `ℂ[X]`, then `m ≤ analyticOrderAt (fun w => p.eval w) z₀`. -/
lemma natCast_le_analyticOrderAt_eval_of_pow_dvd {p : ℂ[X]} {z₀ : ℂ} {m : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C z₀) ^ m ∣ p) :
    (m : ℕ∞) ≤ analyticOrderAt (fun w => p.eval w) z₀ := by
  rcases hdvd with ⟨q, rfl⟩
  have heq : (fun w => ((Polynomial.X - Polynomial.C z₀) ^ m * q).eval w) =
      ((fun w => w - z₀) ^ m) * (fun w => q.eval w) := by
    ext w; simp
  have hlin : AnalyticAt ℂ (fun w : ℂ => w - z₀) z₀ := analyticAt_id.sub analyticAt_const
  rw [heq, analyticOrderAt_mul (hlin.pow m) (poly_analyticAt_eval q z₀),
    analyticOrderAt_pow hlin m, nsmul_eq_mul]
  have h1 : analyticOrderAt (fun w : ℂ => w - z₀) z₀ = 1 :=
    analyticOrderAt_id_sub_const_self
  rw [h1, mul_one]
  exact le_self_add

/-- Helper: Taylor polynomial of an analytic function `F` at `z₀` of order `< m` matches `F` to
order `m` at `z₀`. -/
lemma analyticOrderAt_taylorPoly_sub_ge {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀) (m : ℕ) :
    let pC : ℂ[X] := ∑ k ∈ Finset.range m,
      Polynomial.C (iteratedDeriv k F z₀ / (k.factorial : ℂ)) * (Polynomial.X - Polynomial.C z₀) ^ k
    (m : ℕ∞) ≤ analyticOrderAt (fun w => pC.eval w - F w) z₀ := by
  intro pC
  have han : AnalyticAt ℂ (fun w => pC.eval w - F w) z₀ := (poly_analyticAt_eval pC z₀).sub hF
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
  intro j hj
  -- Differentiate termwise using `iteratedDeriv_fun_sub` and `iteratedDeriv_fun_sum`.
  have hp_sm : ContDiffAt ℂ (j : ℕ∞) (fun w => pC.eval w) z₀ :=
    (poly_analyticAt_eval pC z₀).contDiffAt.of_le (by exact_mod_cast le_top)
  have hF_sm : ContDiffAt ℂ (j : ℕ∞) F z₀ :=
    hF.contDiffAt.of_le (by exact_mod_cast le_top)
  rw [iteratedDeriv_fun_sub hp_sm hF_sm]
  have hp_eval : (fun w => pC.eval w) = fun w =>
      ∑ k ∈ Finset.range m, (iteratedDeriv k F z₀ / (k.factorial : ℂ)) * (w - z₀) ^ k := by
    ext w; simp [pC, Polynomial.eval_finsetSum]
  rw [hp_eval]
  have hsum_d : iteratedDeriv j (fun w : ℂ =>
      ∑ k ∈ Finset.range m, (iteratedDeriv k F z₀ / (k.factorial : ℂ)) * (w - z₀) ^ k) z₀ =
      ∑ k ∈ Finset.range m, iteratedDeriv j (fun w : ℂ =>
        (iteratedDeriv k F z₀ / (k.factorial : ℂ)) * (w - z₀) ^ k) z₀ := by
    clear hp_sm hF_sm hp_eval han
    induction Finset.range m using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      simp only [Finset.sum_cons]
      have h1 : ContDiffAt ℂ (j : ℕ∞) (fun w : ℂ => (iteratedDeriv a F z₀ / (a.factorial : ℂ)) * (w - z₀) ^ a) z₀ :=
        (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow a)).contDiffAt.of_le le_top
      have h2 : ContDiffAt ℂ (j : ℕ∞) (fun w : ℂ =>
          ∑ x ∈ s, (iteratedDeriv x F z₀ / (x.factorial : ℂ)) * (w - z₀) ^ x) z₀ := by
        refine (ContDiff.sum fun x _ => contDiff_const.mul ((contDiff_id.sub contDiff_const).pow x)).contDiffAt.of_le le_top
      rw [iteratedDeriv_fun_add h1 h2, ih]
  rw [hsum_d, Finset.sum_eq_single j]
  · rw [iteratedDeriv_const_mul_field]
    have hpow : iteratedDeriv j (fun w : ℂ => (w - z₀) ^ j) z₀ = (j.factorial : ℂ) := by
      have h1 := congrFun (iteratedDeriv_comp_sub_const (f := fun u : ℂ => u ^ j) (n := j) (s := z₀)) z₀
      rw [h1, sub_self, iteratedDeriv_fun_pow_zero, if_pos rfl]
    rw [hpow, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), sub_self]
  · intro k hk hkj
    rw [iteratedDeriv_const_mul_field]
    have hpow : iteratedDeriv j (fun w : ℂ => (w - z₀) ^ k) z₀ = 0 := by
      have h1 := congrFun (iteratedDeriv_comp_sub_const (f := fun u : ℂ => u ^ k) (n := j) (s := z₀)) z₀
      rw [h1, sub_self, iteratedDeriv_fun_pow_zero, if_neg (Ne.symm hkj)]; simp
    rw [hpow, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- Factor out a real root `(X - C x₀)^m` or a conjugate pair `((X - C a)^2 + C b^2)^m` from a
monic real polynomial `g` of degree `≥ 1`, yielding a strictly smaller monic coprime factor. -/
private lemma factor_monic_real_poly {g : ℝ[X]} (hg_mon : g.Monic) (hdeg : 1 ≤ g.natDegree) :
    let gC := g.map Complex.ofRealHom
    ∃ z₀ : ℂ, gC.IsRoot z₀ ∧
      let m := gC.rootMultiplicity z₀
      1 ≤ m ∧
      (z₀.im = 0 →
        ∃ g₂ : ℝ[X], g₂.Monic ∧ g₂.natDegree < g.natDegree ∧
          g = (Polynomial.X - Polynomial.C z₀.re) ^ m * g₂ ∧
          IsCoprime ((Polynomial.X - Polynomial.C z₀.re) ^ m) g₂) ∧
      (z₀.im ≠ 0 →
        let Q : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ 2 + Polynomial.C (z₀.im ^ 2)
        ∃ g₂ : ℝ[X], g₂.Monic ∧ g₂.natDegree < g.natDegree ∧
          g = Q ^ m * g₂ ∧ IsCoprime (Q ^ m) g₂ ∧
          Q.map Complex.ofRealHom = (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀))) := by
  intro gC
  have hgC_mon : gC.Monic := hg_mon.map Complex.ofRealHom
  have hgC_deg : 0 < gC.degree := by
    rw [Polynomial.degree_eq_natDegree hgC_mon.ne_zero, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact_mod_cast hdeg
  rcases Complex.exists_root hgC_deg with ⟨z₀, hz₀⟩
  let m := gC.rootMultiplicity z₀
  have hm1 : 1 ≤ m := by
    have hpos : 0 < gC.rootMultiplicity z₀ :=
      (Polynomial.rootMultiplicity_pos hgC_mon.ne_zero).mpr hz₀
    exact hpos
  refine ⟨z₀, hz₀, hm1, ?_, ?_⟩
  · intro him
    have hz₀_eq : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
    let f₁ : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ m
    have hf₁_mon : f₁.Monic := (Polynomial.monic_X_sub_C z₀.re).pow m
    have hf₁_map : f₁.map Complex.ofRealHom = (Polynomial.X - Polynomial.C z₀) ^ m := by
      simp only [f₁, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Complex.ofRealHom_eq_coe, ← hz₀_eq]
    have hdvdC : (Polynomial.X - Polynomial.C z₀) ^ m ∣ gC := Polynomial.pow_rootMultiplicity_dvd gC z₀
    have hdvdR : f₁ ∣ g := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hf₁_mon]
      have hmap0 : (g %ₘ f₁).map Complex.ofRealHom = 0 := by
        rw [Polynomial.map_modByMonic Complex.ofRealHom hf₁_mon, hf₁_map]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd ((Polynomial.monic_X_sub_C z₀).pow m)).mpr hdvdC
      exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using hmap0)
    let g₂ := g /ₘ f₁
    have hg_eq : g = f₁ * g₂ := by
      have h := Polynomial.modByMonic_add_div g f₁
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hf₁_mon).mpr hdvdR, zero_add] at h
      exact h.symm
    have hg₂_mon : g₂.Monic := by
      have hlc : g.leadingCoeff = f₁.leadingCoeff * g₂.leadingCoeff := by
        rw [hg_eq, Polynomial.leadingCoeff_mul]
      rw [hg_mon.leadingCoeff, hf₁_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hg₂_deg : g₂.natDegree < g.natDegree := by
      have hsum : g.natDegree = f₁.natDegree + g₂.natDegree := by
        rw [hg_eq, Polynomial.natDegree_mul hf₁_mon.ne_zero hg₂_mon.ne_zero]
      have hf1d : f₁.natDegree = m := by
        simp [f₁, Polynomial.natDegree_pow]
      omega
    have hcop : IsCoprime f₁ g₂ := by
      rw [← Polynomial.isCoprime_map (f := Complex.ofRealHom), hf₁_map]
      have hg₂_nroot : ¬ (g₂.map Complex.ofRealHom).IsRoot z₀ := by
        have hq := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z₀ hgC_mon.ne_zero
        have hg₂_map : g₂.map Complex.ofRealHom = gC /ₘ (Polynomial.X - Polynomial.C z₀) ^ m := by
          dsimp [g₂]
          rw [Polynomial.map_divByMonic Complex.ofRealHom hf₁_mon, hf₁_map]
        rw [Polynomial.IsRoot, hg₂_map]; exact hq
      have hcop1 : IsCoprime (Polynomial.X - Polynomial.C z₀) (g₂.map Complex.ofRealHom) := by
        have hirr : Irreducible (Polynomial.X - Polynomial.C z₀) := Polynomial.irreducible_X_sub_C z₀
        have hndvd : ¬ (Polynomial.X - Polynomial.C z₀) ∣ g₂.map Complex.ofRealHom := by
          rwa [Polynomial.dvd_iff_isRoot]
        exact hirr.coprime_iff_not_dvd.mpr hndvd
      exact hcop1.pow_left
    exact ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop⟩
  · intro him
    let Q : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ 2 + Polynomial.C (z₀.im ^ 2)
    have hQ_map : Q.map Complex.ofRealHom =
        (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) := by
      have hz_sum : z₀ + starRingEnd ℂ z₀ = ((2 * z₀.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring
        · simp
      have hz_mul : z₀ * starRingEnd ℂ z₀ = ((z₀.re ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
      simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Complex.ofRealHom_eq_coe]
      have h1 : (Polynomial.X - Polynomial.C (z₀.re : ℂ)) ^ 2 + Polynomial.C ((z₀.im ^ 2 : ℝ) : ℂ) =
          Polynomial.X ^ 2 - Polynomial.C ((2 * z₀.re : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((z₀.re ^ 2 + z₀.im ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
          Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
        ring
      have h2 : (Polynomial.X - Polynomial.C z₀) * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) =
          Polynomial.X ^ 2 - Polynomial.C (z₀ + starRingEnd ℂ z₀) * Polynomial.X +
          Polynomial.C (z₀ * starRingEnd ℂ z₀) := by
        simp only [Polynomial.C_add, Polynomial.C_mul]; ring
      rw [h1, h2, hz_sum, hz_mul]
    have hQ_mon : Q.Monic := by
      have hmonC : (Q.map Complex.ofRealHom).Monic := by
        rw [hQ_map]; exact (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
      have hlc : (Q.map Complex.ofRealHom).leadingCoeff = 1 := hmonC.leadingCoeff
      rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective] at hlc
      exact Complex.ofReal_injective (by simpa using hlc)
    have hne : z₀ ≠ starRingEnd ℂ z₀ := by
      intro h; have := congrArg Complex.im h; simp at this; exact him (by linarith)
    have hcop_zz : IsCoprime ((Polynomial.X - Polynomial.C z₀) ^ m)
        ((Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m) :=
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
    have hmult_conj : gC.rootMultiplicity (starRingEnd ℂ z₀) = m := by
      have hmap_gC : gC.map (starRingEnd ℂ) = gC := by
        dsimp [gC]
        rw [Polynomial.map_map]
        have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
          ext r; simp
        rw [hcomp]
      have heq := (Polynomial.eq_rootMultiplicity_map (f := starRingEnd ℂ) (starRingEnd ℂ).injective (p := gC) z₀).symm
      rw [hmap_gC] at heq
      exact heq
    have hdvdC : (Q ^ m).map Complex.ofRealHom ∣ gC := by
      rw [Polynomial.map_pow, hQ_map, mul_pow]
      refine hcop_zz.mul_dvd (Polynomial.pow_rootMultiplicity_dvd gC z₀) ?_
      rw [← hmult_conj]
      exact Polynomial.pow_rootMultiplicity_dvd gC (starRingEnd ℂ z₀)
    have hQm_mon : (Q ^ m).Monic := hQ_mon.pow m
    have hdvdR : Q ^ m ∣ g := by
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQm_mon]
      have hmap0 : (g %ₘ Q ^ m).map Complex.ofRealHom = 0 := by
        rw [Polynomial.map_modByMonic Complex.ofRealHom hQm_mon]
        exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQm_mon.map Complex.ofRealHom)).mpr hdvdC
      exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using hmap0)
    let g₂ := g /ₘ (Q ^ m)
    have hg_eq : g = Q ^ m * g₂ := by
      have h := Polynomial.modByMonic_add_div g (Q ^ m)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hQm_mon).mpr hdvdR, zero_add] at h
      exact h.symm
    have hg₂_mon : g₂.Monic := by
      have hlc : g.leadingCoeff = (Q ^ m).leadingCoeff * g₂.leadingCoeff := by
        rw [hg_eq, Polynomial.leadingCoeff_mul]
      rw [hg_mon.leadingCoeff, hQm_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hQ_deg : Q.natDegree = 2 := by
      have h1 : (Q.map Complex.ofRealHom).natDegree = Q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective (p := Q)
      rw [← h1, hQ_map, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
        (Polynomial.monic_X_sub_C _).ne_zero, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    have hg₂_deg : g₂.natDegree < g.natDegree := by
      have hsum : g.natDegree = (Q ^ m).natDegree + g₂.natDegree := by
        rw [hg_eq, Polynomial.natDegree_mul hQm_mon.ne_zero hg₂_mon.ne_zero]
      have hqmd : (Q ^ m).natDegree = 2 * m := by
        rw [Polynomial.natDegree_pow, hQ_deg]; ring
      omega
    have hcop : IsCoprime (Q ^ m) g₂ := by
      rw [← Polynomial.isCoprime_map (f := Complex.ofRealHom), Polynomial.map_pow, hQ_map, mul_pow]
      have hmap_eq : gC = (Polynomial.X - Polynomial.C z₀) ^ m *
          (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m * (g₂.map Complex.ofRealHom) := by
        have h := congrArg (Polynomial.map Complex.ofRealHom) hg_eq
        simpa [gC, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow] using h
      have hcop_z : IsCoprime (Polynomial.X - Polynomial.C z₀) (g₂.map Complex.ofRealHom) := by
        have hndvd : ¬ (Polynomial.X - Polynomial.C z₀) ∣ g₂.map Complex.ofRealHom := by
          intro hdv
          have hpow_dvd : (Polynomial.X - Polynomial.C z₀) ^ (m + 1) ∣ gC := by
            rcases hdv with ⟨k, hk⟩
            refine ⟨(Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m * k, ?_⟩
            rw [hmap_eq, hk, pow_succ]; ring
          have hle := (Polynomial.le_rootMultiplicity_iff hgC_mon.ne_zero).mpr hpow_dvd
          omega
        exact (Polynomial.irreducible_X_sub_C z₀).coprime_iff_not_dvd.mpr hndvd
      have hcop_zc : IsCoprime (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) (g₂.map Complex.ofRealHom) := by
        have hndvd : ¬ (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ∣ g₂.map Complex.ofRealHom := by
          intro hdv
          have hpow_dvd : (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ (m + 1) ∣ gC := by
            rcases hdv with ⟨k, hk⟩
            refine ⟨(Polynomial.X - Polynomial.C z₀) ^ m * k, ?_⟩
            rw [hmap_eq, hk, pow_succ]; ring
          have hle := (Polynomial.le_rootMultiplicity_iff hgC_mon.ne_zero).mpr hpow_dvd
          omega
        exact (Polynomial.irreducible_X_sub_C (starRingEnd ℂ z₀)).coprime_iff_not_dvd.mpr hndvd
      exact hcop_z.pow_left.mul_left hcop_zc.pow_left
    exact ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop, hQ_map⟩

/-- General real-polynomial jet matching: given a monic real polynomial `g` whose complex roots
all lie in an open conjugation-invariant set `U`, and a holomorphic conjugation-symmetric function
`F : ℂ → ℂ` on `U`, there is a real polynomial `h : ℝ[X]` agreeing with `F` to order
`g_ℂ.rootMultiplicity z` at every complex root `z` of `g`. -/
lemma exists_real_poly_matching_jets {U : Set ℂ} (hU : IsOpen U)
    (hU_conj : ∀ w ∈ U, starRingEnd ℂ w ∈ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hF_conj : ∀ w ∈ U, F (starRingEnd ℂ w) = starRingEnd ℂ (F w)) :
    ∀ (d : ℕ) (g : ℝ[X]), g.natDegree ≤ d → g.Monic →
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ∈ U) →
      ∃ h : ℝ[X], ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => (h.map Complex.ofRealHom).eval w - F w) z := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro g hdeg hg_mon hroots_U
    by_cases hg0 : g.natDegree = 0
    · refine ⟨0, fun z hz => ?_⟩
      have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hg0
      rw [hg1, Polynomial.map_one] at hz
      simp [Polynomial.IsRoot] at hz
    · have hg1 : 1 ≤ g.natDegree := by omega
      rcases factor_monic_real_poly hg_mon hg1 with ⟨z₀, hz₀, hm1, hreal_case, hnonreal_case⟩
      let gC := g.map Complex.ofRealHom
      let m := gC.rootMultiplicity z₀
      have hz₀_U : z₀ ∈ U := hroots_U z₀ hz₀
      have hF_an : AnalyticAt ℂ F z₀ :=
        (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hF z₀ hz₀_U
      let pC : ℂ[X] := ∑ k ∈ Finset.range m,
        Polynomial.C (iteratedDeriv k F z₀ / (k.factorial : ℂ)) * (Polynomial.X - Polynomial.C z₀) ^ k
      have hpC_ord : (m : ℕ∞) ≤ analyticOrderAt (fun w => pC.eval w - F w) z₀ :=
        analyticOrderAt_taylorPoly_sub_ge hF_an m
      by_cases him : z₀.im = 0
      · rcases hreal_case him with ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop⟩
        have hz₀_re : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
        have hpC_conj : pC.map (starRingEnd ℂ) = pC := by
          dsimp [pC]
          rw [Polynomial.map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
            Polynomial.map_X, map_div₀]
          have hzc : starRingEnd ℂ z₀ = z₀ := by rw [hz₀_re]; exact Complex.conj_ofReal _
          have hdk : starRingEnd ℂ (iteratedDeriv k F z₀) = iteratedDeriv k F z₀ := by
            rw [← iteratedDeriv_conj hU hU_conj hF hF_conj k hz₀_U, hzc]
          rw [hdk, hzc]; simp
        rcases exists_real_poly_of_map_conj_eq pC hpC_conj with ⟨h₁, hh₁⟩
        have hg₂_roots_U : ∀ z : ℂ, (g₂.map Complex.ofRealHom).IsRoot z → z ∈ U := by
          intro z hz
          apply hroots_U z
          rw [hg_eq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hz, mul_zero]
        rcases ih g₂.natDegree (by omega) g₂ le_rfl hg₂_mon hg₂_roots_U with ⟨h₂, hh₂⟩
        rcases hcop with ⟨u, v, huv⟩
        let f₁ : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ m
        let h : ℝ[X] := h₁ * (v * g₂) + h₂ * (u * f₁)
        refine ⟨h, fun z hz => ?_⟩
        have hmap_g : gC = (Polynomial.X - Polynomial.C z₀) ^ m * (g₂.map Complex.ofRealHom) := by
          dsimp [gC]; rw [hg_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
            Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, ← hz₀_re]
        by_cases hzz0 : z = z₀
        · subst hzz0
          have hdiff_eq : h - h₁ = (h₂ - h₁) * u * f₁ := by
            dsimp [h]
            calc h₁ * (v * g₂) + h₂ * (u * f₁) - h₁
                = h₁ * (v * g₂ - 1) + h₂ * (u * f₁) := by ring
              _ = h₁ * (-(u * f₁)) + h₂ * (u * f₁) := by
                  have : v * g₂ - 1 = -(u * f₁) := by linear_combination huv
                  rw [this]
              _ = (h₂ - h₁) * u * f₁ := by ring
          have hdvd : (Polynomial.X - Polynomial.C z) ^ m ∣ (h.map Complex.ofRealHom - pC) := by
            rw [← hh₁, ← Polynomial.map_sub, hdiff_eq, Polynomial.map_mul]
            refine ⟨((h₂ - h₁) * u).map Complex.ofRealHom, ?_⟩
            rw [mul_comm]
            congr 1
            simp only [f₁, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, ← hz₀_re]
          have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
          have hsplit : (fun w => (h.map Complex.ofRealHom).eval w - F w) =
              fun w => ((h.map Complex.ofRealHom - pC).eval w) + (pC.eval w - F w) := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsplit]
          exact le_trans (le_min h1 hpC_ord) le_analyticOrderAt_add
        · have hz_g₂ : (g₂.map Complex.ofRealHom).IsRoot z := by
            rw [Polynomial.IsRoot] at hz ⊢
            change gC.eval z = 0 at hz
            rw [hmap_g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hz
            exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hzz0))
          have hmult_eq : gC.rootMultiplicity z = (g₂.map Complex.ofRealHom).rootMultiplicity z := by
            rw [hmap_g, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
              (hg₂_mon.map Complex.ofRealHom).ne_zero)]
            have h0 : ((Polynomial.X - Polynomial.C z₀) ^ m).rootMultiplicity z = 0 := by
              rw [Polynomial.rootMultiplicity_eq_zero_iff]
              intro hroot; exact absurd hroot (by change ((Polynomial.X - Polynomial.C z₀) ^ m).eval z ≠ 0; simp [sub_ne_zero.mpr hzz0])
            rw [h0, zero_add]
          rw [hmult_eq]
          have hdiff_eq : h - h₂ = (h₁ - h₂) * v * g₂ := by
            dsimp [h]
            have : u * f₁ - 1 = -(v * g₂) := by linear_combination huv
            calc h₁ * (v * g₂) + h₂ * (u * f₁) - h₂
                = h₁ * (v * g₂) + h₂ * (u * f₁ - 1) := by ring
              _ = (h₁ - h₂) * v * g₂ := by rw [this]; ring
          have hdvd : (Polynomial.X - Polynomial.C z) ^ (g₂.map Complex.ofRealHom).rootMultiplicity z ∣
              (h.map Complex.ofRealHom - h₂.map Complex.ofRealHom) := by
            rw [← Polynomial.map_sub, hdiff_eq, Polynomial.map_mul]
            exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd _ z) _
          have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
          have h2 := hh₂ z hz_g₂
          have hsplit : (fun w => (h.map Complex.ofRealHom).eval w - F w) =
              fun w => ((h.map Complex.ofRealHom - h₂.map Complex.ofRealHom).eval w) +
                ((h₂.map Complex.ofRealHom).eval w - F w) := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsplit]
          exact le_trans (le_min h1 h2) le_analyticOrderAt_add
      · rcases hnonreal_case him with ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop, hQ_map⟩
        let Q : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ 2 + Polynomial.C (z₀.im ^ 2)
        rcases exists_real_poly_mod_linear_pow him m pC with ⟨h₁, hh₁_dvd⟩
        have hh₁_z0 : (m : ℕ∞) ≤ analyticOrderAt (fun w => (h₁.map Complex.ofRealHom).eval w - F w) z₀ := by
          have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hh₁_dvd
          have hsplit : (fun w => (h₁.map Complex.ofRealHom).eval w - F w) =
              fun w => ((h₁.map Complex.ofRealHom - pC).eval w) + (pC.eval w - F w) := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsplit]
          exact le_trans (le_min h1 hpC_ord) le_analyticOrderAt_add
        have hh₁_zc : (m : ℕ∞) ≤ analyticOrderAt (fun w => (h₁.map Complex.ofRealHom).eval w - F w) (starRingEnd ℂ z₀) := by
          refine analyticOrderAt_conj_ge hU hU_conj
            ((h₁.map Complex.ofRealHom).differentiable.differentiableOn.fun_sub hF)
            (fun w hw => ?_) hz₀_U hh₁_z0
          rw [hF_conj w hw, map_sub]
          congr 1
          exact eval_map_ofReal_conj h₁ w
        have hg₂_roots_U : ∀ z : ℂ, (g₂.map Complex.ofRealHom).IsRoot z → z ∈ U := by
          intro z hz
          apply hroots_U z
          rw [hg_eq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hz, mul_zero]
        rcases ih g₂.natDegree (by omega) g₂ le_rfl hg₂_mon hg₂_roots_U with ⟨h₂, hh₂⟩
        rcases hcop with ⟨u, v, huv⟩
        let h : ℝ[X] := h₁ * (v * g₂) + h₂ * (u * Q ^ m)
        have hmap_g : gC = (Polynomial.X - Polynomial.C z₀) ^ m *
            (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m * (g₂.map Complex.ofRealHom) := by
          dsimp [gC]; rw [hg_eq, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
        have hdiff1 : h - h₁ = (h₂ - h₁) * u * Q ^ m := by
          dsimp [h]
          have : v * g₂ - 1 = -(u * Q ^ m) := by linear_combination huv
          calc h₁ * (v * g₂) + h₂ * (u * Q ^ m) - h₁
              = h₁ * (v * g₂ - 1) + h₂ * (u * Q ^ m) := by ring
            _ = (h₂ - h₁) * u * Q ^ m := by rw [this]; ring
        have hdiff2 : h - h₂ = (h₁ - h₂) * v * g₂ := by
          dsimp [h]
          have : u * Q ^ m - 1 = -(v * g₂) := by linear_combination huv
          calc h₁ * (v * g₂) + h₂ * (u * Q ^ m) - h₂
              = h₁ * (v * g₂) + h₂ * (u * Q ^ m - 1) := by ring
            _ = (h₁ - h₂) * v * g₂ := by rw [this]; ring
        refine ⟨h, fun z hz => ?_⟩
        by_cases hzz0 : z = z₀
        · subst hzz0
          have hdvd : (Polynomial.X - Polynomial.C z) ^ m ∣ (h.map Complex.ofRealHom - h₁.map Complex.ofRealHom) := by
            rw [← Polynomial.map_sub, hdiff1, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
            refine ⟨((h₂ - h₁) * u).map Complex.ofRealHom * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ m, ?_⟩
            ring
          have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
          have hsplit : (fun w => (h.map Complex.ofRealHom).eval w - F w) =
              fun w => ((h.map Complex.ofRealHom - h₁.map Complex.ofRealHom).eval w) +
                ((h₁.map Complex.ofRealHom).eval w - F w) := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsplit]
          exact le_trans (le_min h1 hh₁_z0) le_analyticOrderAt_add
        · by_cases hzzc : z = starRingEnd ℂ z₀
          · subst hzzc
            have hmult_c : gC.rootMultiplicity (starRingEnd ℂ z₀) = m := by
              have hmap_gC : gC.map (starRingEnd ℂ) = gC := by
                dsimp [gC]; rw [Polynomial.map_map]; congr 1; ext r; simp
              have heq := (Polynomial.eq_rootMultiplicity_map (f := starRingEnd ℂ) (starRingEnd ℂ).injective (p := gC) z₀).symm
              rw [hmap_gC] at heq; exact heq
            rw [hmult_c]
            have hdvd : (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m ∣
                (h.map Complex.ofRealHom - h₁.map Complex.ofRealHom) := by
              rw [← Polynomial.map_sub, hdiff1, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
              refine ⟨((h₂ - h₁) * u).map Complex.ofRealHom * (Polynomial.X - Polynomial.C z₀) ^ m, ?_⟩
              ring
            have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have hsplit : (fun w => (h.map Complex.ofRealHom).eval w - F w) =
                fun w => ((h.map Complex.ofRealHom - h₁.map Complex.ofRealHom).eval w) +
                  ((h₁.map Complex.ofRealHom).eval w - F w) := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsplit]
            exact le_trans (le_min h1 hh₁_zc) le_analyticOrderAt_add
          · have hz_g₂ : (g₂.map Complex.ofRealHom).IsRoot z := by
              rw [Polynomial.IsRoot] at hz ⊢
              change gC.eval z = 0 at hz
              rw [hmap_g, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
                Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hz
              have hne1 : (z - z₀) ^ m * (z - starRingEnd ℂ z₀) ^ m ≠ 0 :=
                mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hzz0)) (pow_ne_zero m (sub_ne_zero.mpr hzzc))
              exact (mul_eq_zero.mp hz).resolve_left hne1
            have hmult_eq : gC.rootMultiplicity z = (g₂.map Complex.ofRealHom).rootMultiplicity z := by
              have hne1 : ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m) ≠ 0 :=
                mul_ne_zero (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
                  (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
              rw [hmap_g, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 (hg₂_mon.map Complex.ofRealHom).ne_zero)]
              have h0 : ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m).rootMultiplicity z = 0 := by
                rw [Polynomial.rootMultiplicity_eq_zero_iff]
                intro hroot
                exact absurd hroot (by
                  change ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m).eval z ≠ 0
                  simp [sub_ne_zero.mpr hzz0, sub_ne_zero.mpr hzzc])
              rw [h0, zero_add]
            rw [hmult_eq]
            have hdvd : (Polynomial.X - Polynomial.C z) ^ (g₂.map Complex.ofRealHom).rootMultiplicity z ∣
                (h.map Complex.ofRealHom - h₂.map Complex.ofRealHom) := by
              rw [← Polynomial.map_sub, hdiff2, Polynomial.map_mul]
              exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd _ z) _
            have h1 := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have h2 := hh₂ z hz_g₂
            have hsplit : (fun w => (h.map Complex.ofRealHom).eval w - F w) =
                fun w => ((h.map Complex.ofRealHom - h₂.map Complex.ofRealHom).eval w) +
                  ((h₂.map Complex.ofRealHom).eval w - F w) := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsplit]
            exact le_trans (le_min h1 h2) le_analyticOrderAt_add

/-- Local logarithm polynomial: given `hC : ℂ[X]`, `z₀ : ℂ`, `L₀ : ℂ` with `exp L₀ = hC.eval z₀`,
the truncated series `L₀ - ∑_{k=1}^m (1 - (hC.eval z₀)⁻¹ * hC)^k / k` has exponential agreeing with
`hC` to order `m` at `z₀`. -/
private lemma local_poly_log_matches {hC : ℂ[X]} {z₀ L₀ : ℂ} (hL₀ : Complex.exp L₀ = hC.eval z₀) (m : ℕ) :
    let u₀ : ℂ := (hC.eval z₀)⁻¹
    let q : ℂ[X] := 1 - Polynomial.C u₀ * hC
    let p : ℂ[X] := Polynomial.C L₀ - ∑ k ∈ Finset.Icc 1 m, Polynomial.C ((k : ℂ)⁻¹) * q ^ k
    (m : ℕ∞) ≤ analyticOrderAt (fun w => Complex.exp (p.eval w) - hC.eval w) z₀ := by
  intro u₀ q p
  have hne : hC.eval z₀ ≠ 0 := by rw [← hL₀]; exact Complex.exp_ne_zero L₀
  have hq0 : q.eval z₀ = 0 := by
    simp [q, u₀, inv_mul_cancel₀ hne]
  have hq_cont : Continuous (fun w => q.eval w) := q.continuous
  have hball : ∀ᶠ w in 𝓝 z₀, ‖q.eval w‖ < 1 := by
    have h0 : ‖q.eval z₀‖ < 1 := by rw [hq0, norm_zero]; exact zero_lt_one
    exact (hq_cont.norm.continuousAt).eventually (gt_mem_nhds h0)
  -- Local analytic logarithm `F(w) = L₀ + logOneSubC (q.eval w)` satisfies `exp(F w) = hC.eval w` near `z₀`.
  let F : ℂ → ℂ := fun w => L₀ + logOneSubC (q.eval w)
  have hF_an : AnalyticAt ℂ F z₀ :=
    analyticAt_const.add ((analyticAt_logOneSubC (by rw [hq0, norm_zero]; exact zero_lt_one)).comp (poly_analyticAt_eval q z₀))
  have hexpF : (fun w => Complex.exp (F w)) =ᶠ[𝓝 z₀] (fun w => hC.eval w) := by
    filter_upwards [hball] with w hw
    dsimp [F]
    rw [Complex.exp_add, hL₀, exp_logOneSubC hw]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, u₀]
    have : 1 - (1 - (hC.eval z₀)⁻¹ * hC.eval w) = (hC.eval z₀)⁻¹ * hC.eval w := by ring
    rw [this, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  -- Remainder `p.eval w - F w = ∑' j, (q.eval w)^(m + 1 + j) / (m + 1 + j)` vanishes to order `≥ m + 1` at `z₀`.
  let R : ℂ → ℂ := fun w => ∑' j : ℕ, (q.eval w) ^ j / ((m + 1 + j : ℕ) : ℂ)
  have hR_an : AnalyticAt ℂ R z₀ := by
    let gR : ℂ → ℂ := fun u => ∑' j : ℕ, u ^ j / ((m + 1 + j : ℕ) : ℂ)
    have hgR_diff : DifferentiableOn ℂ gR (Metric.ball 0 (1 / 2)) := by
      have hsum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine Complex.differentiableOn_tsum_of_summable_norm hsum
        (fun j => ((differentiable_pow j).div_const _).differentiableOn) Metric.isOpen_ball ?_
      intro j u hu
      have hu' : ‖u‖ ≤ 1 / 2 := le_of_lt (by simpa [Metric.mem_ball] using hu)
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have h1 : (1 : ℝ) ≤ (m + 1 + j : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + 1 + j)
      exact (div_le_self (pow_nonneg (norm_nonneg u) _) h1).trans (pow_le_pow_left₀ (norm_nonneg u) hu' _)
    have hgR_an : AnalyticAt ℂ gR 0 :=
      (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hgR_diff 0 (Metric.mem_ball_self (by norm_num))
    have hgR_an' : AnalyticAt ℂ gR (q.eval z₀) := by rwa [hq0]
    exact hgR_an'.comp (g := gR) (f := fun w => q.eval w) (poly_analyticAt_eval q z₀)
  have hrem_eq : (fun w => p.eval w - F w) =ᶠ[𝓝 z₀] (fun w => (q.eval w) ^ (m + 1) * R w) := by
    filter_upwards [hball] with w hw
    dsimp [p, F, R, logOneSubC]
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum]
    have hsplit := (summable_logOneSubC_terms hw).sum_add_tsum_nat_add m
    have hsum_eq : ∑ k ∈ Finset.range m, (q.eval w) ^ (k + 1) / (k + 1 : ℂ) =
        ∑ k ∈ Finset.Icc 1 m, (Polynomial.C ((k : ℂ)⁻¹) * q ^ k).eval w := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
      · intro a _ b _ h; omega
      · intro b hb
        rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_eq_inv_mul]
        push_cast; rfl
    have htail : ∑' j : ℕ, (q.eval w) ^ (j + m + 1) / ((j + m : ℕ) + 1 : ℂ) =
        (q.eval w) ^ (m + 1) * ∑' j : ℕ, (q.eval w) ^ j / ((m + 1 + j : ℕ) : ℂ) := by
      rw [← tsum_mul_left]
      congr 1; ext j
      have hexp : j + m + 1 = (m + 1) + j := by omega
      have hden : ((j + m : ℕ) + 1 : ℂ) = ((m + 1 + j : ℕ) : ℂ) := by push_cast; ring
      rw [hexp, pow_add, hden, mul_div_assoc]
    have htsum_eq : ∑' k : ℕ, (q.eval w) ^ (k + 1) / (k + 1 : ℂ) =
        (∑ k ∈ Finset.Icc 1 m, (Polynomial.C ((k : ℂ)⁻¹) * q ^ k).eval w) +
        (q.eval w) ^ (m + 1) * ∑' j : ℕ, (q.eval w) ^ j / ((m + 1 + j : ℕ) : ℂ) := by
      rw [← hsplit, hsum_eq, htail]
    rw [htsum_eq]
    ring
  have hord_pF : (m : ℕ∞) ≤ analyticOrderAt (fun w => p.eval w - F w) z₀ := by
    have hmul_eq : (fun w => (q.eval w) ^ (m + 1) * R w) =
        ((fun w => q.eval w) ^ (m + 1)) * R := rfl
    rw [analyticOrderAt_congr hrem_eq, hmul_eq,
      analyticOrderAt_mul ((poly_analyticAt_eval q z₀).pow (m + 1)) hR_an,
      analyticOrderAt_pow (poly_analyticAt_eval q z₀) (m + 1), nsmul_eq_mul]
    have hq_pos : (1 : ℕ∞) ≤ analyticOrderAt (fun w => q.eval w) z₀ := by
      have hne0 : analyticOrderAt (fun w => q.eval w) z₀ ≠ 0 :=
        (poly_analyticAt_eval q z₀).analyticOrderAt_ne_zero.mpr hq0
      exact Order.one_le_iff_ne_zero.mpr hne0
    have h1 : (m : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) * analyticOrderAt (fun w => q.eval w) z₀ := by
      calc (m : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ m
        _ = ((m + 1 : ℕ) : ℕ∞) * 1 := (mul_one _).symm
        _ ≤ ((m + 1 : ℕ) : ℕ∞) * analyticOrderAt (fun w => q.eval w) z₀ := by gcongr
    exact h1.trans le_self_add
  have hord_exp : (m : ℕ∞) ≤ analyticOrderAt (fun w => Complex.exp (p.eval w) - Complex.exp (F w)) z₀ :=
    hord_pF.trans (analyticOrderAt_exp_sub_exp_ge (poly_analyticAt_eval p z₀) hF_an)
  refine hord_exp.trans_eq (analyticOrderAt_congr ?_)
  filter_upwards [hexpF] with w hw
  rw [hw]

/-- Real polynomial logarithm: given monic `g : ℝ[X]` and `h : ℝ[X]` that is nonzero at every
complex root of `g` and strictly positive at every real root of `g`, there exists `b : ℝ[X]` such
that `exp(b_ℂ(w))` agrees with `h_ℂ(w)` to order `g_ℂ.rootMultiplicity z` at every complex root
`z` of `g`. -/
lemma exists_real_poly_log :
    ∀ (d : ℕ) (g h : ℝ[X]), g.natDegree ≤ d → g.Monic →
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → (h.map Complex.ofRealHom).eval z ≠ 0) →
      (∀ x : ℝ, g.IsRoot x → 0 < h.eval x) →
      ∃ b : ℝ[X], ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w =>
            Complex.exp ((b.map Complex.ofRealHom).eval w) - (h.map Complex.ofRealHom).eval w) z := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro g h hdeg hg_mon hh_ne hh_pos
    by_cases hg0 : g.natDegree = 0
    · refine ⟨0, fun z hz => ?_⟩
      have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hg0
      rw [hg1, Polynomial.map_one] at hz; simp [Polynomial.IsRoot] at hz
    · have hg1 : 1 ≤ g.natDegree := by omega
      rcases factor_monic_real_poly hg_mon hg1 with ⟨z₀, hz₀, hm1, hreal_case, hnonreal_case⟩
      let gC := g.map Complex.ofRealHom
      let hC := h.map Complex.ofRealHom
      let m := gC.rootMultiplicity z₀
      by_cases him : z₀.im = 0
      · rcases hreal_case him with ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop⟩
        have hz₀_re : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simp [him])
        have hx₀_root : g.IsRoot z₀.re := by
          have h1 : ((g.eval z₀.re : ℝ) : ℂ) = 0 := by
            have h2 : (g.map Complex.ofRealHom).eval (z₀.re : ℂ) = ((g.eval z₀.re : ℝ) : ℂ) := by
              rw [Polynomial.eval_map]
              have h3 := (Polynomial.hom_eval₂ g (RingHom.id ℝ) Complex.ofRealHom z₀.re).symm
              simpa [Polynomial.eval₂_id] using h3
            rw [← hz₀_re] at h2
            exact h2.symm.trans hz₀
          exact Complex.ofReal_eq_zero.mp h1
        have hhx₀ : 0 < h.eval z₀.re := hh_pos z₀.re hx₀_root
        let qR : ℝ[X] := 1 - Polynomial.C (h.eval z₀.re)⁻¹ * h
        let b₁ : ℝ[X] := Polynomial.C (Real.log (h.eval z₀.re)) -
          ∑ k ∈ Finset.Icc 1 m, Polynomial.C ((k : ℝ)⁻¹) * qR ^ k
        have hb₁_z0 : (m : ℕ∞) ≤ analyticOrderAt
            (fun w => Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) z₀ := by
          have hhc : hC.eval z₀ = ((h.eval z₀.re : ℝ) : ℂ) := by
            have h2 : (h.map Complex.ofRealHom).eval (z₀.re : ℂ) = ((h.eval z₀.re : ℝ) : ℂ) := by
              rw [Polynomial.eval_map]
              have h3 := (Polynomial.hom_eval₂ h (RingHom.id ℝ) Complex.ofRealHom z₀.re).symm
              simpa [Polynomial.eval₂_id] using h3
            dsimp only [hC]; rw [hz₀_re]; exact h2
          have hL₀ : Complex.exp ((Real.log (h.eval z₀.re) : ℝ) : ℂ) = hC.eval z₀ := by
            rw [hhc, ← Complex.ofReal_exp, Real.exp_log hhx₀]
          have hmap_b1 : b₁.map Complex.ofRealHom =
              Polynomial.C ((Real.log (h.eval z₀.re) : ℝ) : ℂ) -
              ∑ k ∈ Finset.Icc 1 m, Polynomial.C ((k : ℂ)⁻¹) *
                (1 - Polynomial.C (hC.eval z₀)⁻¹ * hC) ^ k := by
            rw [hhc]
            dsimp only [b₁, qR, hC]
            rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_sub,
              Polynomial.map_one, Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_natCast]
          rw [hmap_b1]
          exact local_poly_log_matches hL₀ m
        have hg₂_ne : ∀ z : ℂ, (g₂.map Complex.ofRealHom).IsRoot z → hC.eval z ≠ 0 := by
          intro z hz; apply hh_ne z
          rw [hg_eq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hz, mul_zero]
        have hg₂_pos : ∀ x : ℝ, g₂.IsRoot x → 0 < h.eval x := by
          intro x hx; apply hh_pos x
          rw [hg_eq, Polynomial.IsRoot, Polynomial.eval_mul, hx, mul_zero]
        rcases ih g₂.natDegree (by omega) g₂ h le_rfl hg₂_mon hg₂_ne hg₂_pos with ⟨b₂, hb₂⟩
        rcases hcop with ⟨u, v, huv⟩
        let f₁ : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ m
        let b : ℝ[X] := b₁ * (v * g₂) + b₂ * (u * f₁)
        have hmap_g : gC = (Polynomial.X - Polynomial.C z₀) ^ m * (g₂.map Complex.ofRealHom) := by
          dsimp [gC]; rw [hg_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
            Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, ← hz₀_re]
        refine ⟨b, fun z hz => ?_⟩
        by_cases hzz0 : z = z₀
        · subst hzz0
          have hdiff : b - b₁ = (b₂ - b₁) * u * f₁ := by
            dsimp [b]
            have : v * g₂ - 1 = -(u * f₁) := by linear_combination huv
            calc b₁ * (v * g₂) + b₂ * (u * f₁) - b₁
                = b₁ * (v * g₂ - 1) + b₂ * (u * f₁) := by ring
              _ = (b₂ - b₁) * u * f₁ := by rw [this]; ring
          have hdvd : (Polynomial.X - Polynomial.C z) ^ m ∣ (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom) := by
            rw [← Polynomial.map_sub, hdiff, Polynomial.map_mul]
            refine ⟨((b₂ - b₁) * u).map Complex.ofRealHom, ?_⟩
            rw [mul_comm]; congr 1; simp only [f₁, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, ← hz₀_re]
          have h1 : (m : ℕ∞) ≤ analyticOrderAt
              (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) -
                Complex.exp ((b₁.map Complex.ofRealHom).eval w)) z := by
            have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have hsub_eq : (fun w => (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom).eval w) =
                fun w => (b.map Complex.ofRealHom).eval w - (b₁.map Complex.ofRealHom).eval w := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsub_eq] at hpoly
            exact hpoly.trans (analyticOrderAt_exp_sub_exp_ge
              ((poly_analyticAt_eval (b.map Complex.ofRealHom) z)) (poly_analyticAt_eval (b₁.map Complex.ofRealHom) z))
          have hsplit : (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) - hC.eval w) =
              fun w => (Complex.exp ((b.map Complex.ofRealHom).eval w) -
                  Complex.exp ((b₁.map Complex.ofRealHom).eval w)) +
                (Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) := by
            ext w; ring
          rw [hsplit]
          exact le_trans (le_min h1 hb₁_z0) le_analyticOrderAt_add
        · have hz_g₂ : (g₂.map Complex.ofRealHom).IsRoot z := by
            rw [Polynomial.IsRoot] at hz ⊢
            change gC.eval z = 0 at hz
            rw [hmap_g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at hz
            exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hzz0))
          have hmult_eq : gC.rootMultiplicity z = (g₂.map Complex.ofRealHom).rootMultiplicity z := by
            rw [hmap_g, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
              (hg₂_mon.map Complex.ofRealHom).ne_zero)]
            have h0 : ((Polynomial.X - Polynomial.C z₀) ^ m).rootMultiplicity z = 0 := by
              rw [Polynomial.rootMultiplicity_eq_zero_iff]
              intro hroot; exact absurd hroot (by change ((Polynomial.X - Polynomial.C z₀) ^ m).eval z ≠ 0; simp [sub_ne_zero.mpr hzz0])
            rw [h0, zero_add]
          rw [hmult_eq]
          have hdiff : b - b₂ = (b₁ - b₂) * v * g₂ := by
            dsimp [b]
            have : u * f₁ - 1 = -(v * g₂) := by linear_combination huv
            calc b₁ * (v * g₂) + b₂ * (u * f₁) - b₂
                = b₁ * (v * g₂) + b₂ * (u * f₁ - 1) := by ring
              _ = (b₁ - b₂) * v * g₂ := by rw [this]; ring
          have hdvd : (Polynomial.X - Polynomial.C z) ^ (g₂.map Complex.ofRealHom).rootMultiplicity z ∣
              (b.map Complex.ofRealHom - b₂.map Complex.ofRealHom) := by
            rw [← Polynomial.map_sub, hdiff, Polynomial.map_mul]
            exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd _ z) _
          have h1 : ((g₂.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤ analyticOrderAt
              (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) -
                Complex.exp ((b₂.map Complex.ofRealHom).eval w)) z := by
            have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have hsub_eq : (fun w => (b.map Complex.ofRealHom - b₂.map Complex.ofRealHom).eval w) =
                fun w => (b.map Complex.ofRealHom).eval w - (b₂.map Complex.ofRealHom).eval w := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsub_eq] at hpoly
            exact hpoly.trans (analyticOrderAt_exp_sub_exp_ge
              ((poly_analyticAt_eval (b.map Complex.ofRealHom) z)) (poly_analyticAt_eval (b₂.map Complex.ofRealHom) z))
          have h2 := hb₂ z hz_g₂
          have hsplit : (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) - hC.eval w) =
              fun w => (Complex.exp ((b.map Complex.ofRealHom).eval w) -
                  Complex.exp ((b₂.map Complex.ofRealHom).eval w)) +
                (Complex.exp ((b₂.map Complex.ofRealHom).eval w) - hC.eval w) := by
            ext w; ring
          rw [hsplit]
          exact le_trans (le_min h1 h2) le_analyticOrderAt_add
      · rcases hnonreal_case him with ⟨g₂, hg₂_mon, hg₂_deg, hg_eq, hcop, hQ_map⟩
        let Q : ℝ[X] := (Polynomial.X - Polynomial.C z₀.re) ^ 2 + Polynomial.C (z₀.im ^ 2)
        have hhz0_ne : hC.eval z₀ ≠ 0 := hh_ne z₀ hz₀
        let L₀ : ℂ := Complex.log (hC.eval z₀)
        have hL₀ : Complex.exp L₀ = hC.eval z₀ := Complex.exp_log hhz0_ne
        let qC : ℂ[X] := 1 - Polynomial.C (hC.eval z₀)⁻¹ * hC
        let pC : ℂ[X] := Polynomial.C L₀ - ∑ k ∈ Finset.Icc 1 m, Polynomial.C ((k : ℂ)⁻¹) * qC ^ k
        have hpC_z0 : (m : ℕ∞) ≤ analyticOrderAt (fun w => Complex.exp (pC.eval w) - hC.eval w) z₀ :=
          local_poly_log_matches hL₀ m
        rcases exists_real_poly_mod_linear_pow him m pC with ⟨b₁, hb₁_dvd⟩
        have hb₁_z0 : (m : ℕ∞) ≤ analyticOrderAt
            (fun w => Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) z₀ := by
          have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hb₁_dvd
          have hsub_eq : (fun w => (b₁.map Complex.ofRealHom - pC).eval w) =
              fun w => (b₁.map Complex.ofRealHom).eval w - pC.eval w := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsub_eq] at hpoly
          have h1 := hpoly.trans (analyticOrderAt_exp_sub_exp_ge
            (poly_analyticAt_eval (b₁.map Complex.ofRealHom) z₀) (poly_analyticAt_eval pC z₀))
          have hsplit : (fun w => Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) =
              fun w => (Complex.exp ((b₁.map Complex.ofRealHom).eval w) - Complex.exp (pC.eval w)) +
                (Complex.exp (pC.eval w) - hC.eval w) := by
            ext w; ring
          rw [hsplit]
          exact le_trans (le_min h1 hpC_z0) le_analyticOrderAt_add
        have hb₁_zc : (m : ℕ∞) ≤ analyticOrderAt
            (fun w => Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) (starRingEnd ℂ z₀) := by
          refine analyticOrderAt_conj_ge isOpen_univ (fun _ _ => trivial)
            (((b₁.map Complex.ofRealHom).differentiable.cexp).fun_sub hC.differentiable).differentiableOn
            (fun w _ => ?_) trivial hb₁_z0
          rw [map_sub, ← Complex.exp_conj]
          rw [eval_map_ofReal_conj b₁ w, eval_map_ofReal_conj h w]
        have hg₂_ne : ∀ z : ℂ, (g₂.map Complex.ofRealHom).IsRoot z → hC.eval z ≠ 0 := by
          intro z hz; apply hh_ne z
          rw [hg_eq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hz, mul_zero]
        have hg₂_pos : ∀ x : ℝ, g₂.IsRoot x → 0 < h.eval x := by
          intro x hx; apply hh_pos x
          rw [hg_eq, Polynomial.IsRoot, Polynomial.eval_mul, hx, mul_zero]
        rcases ih g₂.natDegree (by omega) g₂ h le_rfl hg₂_mon hg₂_ne hg₂_pos with ⟨b₂, hb₂⟩
        rcases hcop with ⟨u, v, huv⟩
        let b : ℝ[X] := b₁ * (v * g₂) + b₂ * (u * Q ^ m)
        have hmap_g : gC = (Polynomial.X - Polynomial.C z₀) ^ m *
            (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m * (g₂.map Complex.ofRealHom) := by
          dsimp [gC]; rw [hg_eq, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
        have hdiff1 : b - b₁ = (b₂ - b₁) * u * Q ^ m := by
          dsimp [b]
          have : v * g₂ - 1 = -(u * Q ^ m) := by linear_combination huv
          calc b₁ * (v * g₂) + b₂ * (u * Q ^ m) - b₁
              = b₁ * (v * g₂ - 1) + b₂ * (u * Q ^ m) := by ring
            _ = (b₂ - b₁) * u * Q ^ m := by rw [this]; ring
        have hdiff2 : b - b₂ = (b₁ - b₂) * v * g₂ := by
          dsimp [b]
          have : u * Q ^ m - 1 = -(v * g₂) := by linear_combination huv
          calc b₁ * (v * g₂) + b₂ * (u * Q ^ m) - b₂
              = b₁ * (v * g₂) + b₂ * (u * Q ^ m - 1) := by ring
            _ = (b₁ - b₂) * v * g₂ := by rw [this]; ring
        refine ⟨b, fun z hz => ?_⟩
        by_cases hzz0 : z = z₀
        · subst hzz0
          have hdvd : (Polynomial.X - Polynomial.C z) ^ m ∣ (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom) := by
            rw [← Polynomial.map_sub, hdiff1, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
            refine ⟨((b₂ - b₁) * u).map Complex.ofRealHom * (Polynomial.X - Polynomial.C (starRingEnd ℂ z)) ^ m, ?_⟩
            ring
          have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
          have hsub_eq : (fun w => (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom).eval w) =
              fun w => (b.map Complex.ofRealHom).eval w - (b₁.map Complex.ofRealHom).eval w := by
            ext w; simp [Polynomial.eval_sub]
          rw [hsub_eq] at hpoly
          have h1 := hpoly.trans (analyticOrderAt_exp_sub_exp_ge
            ((poly_analyticAt_eval (b.map Complex.ofRealHom) z)) (poly_analyticAt_eval (b₁.map Complex.ofRealHom) z))
          have hsplit : (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) - hC.eval w) =
              fun w => (Complex.exp ((b.map Complex.ofRealHom).eval w) -
                  Complex.exp ((b₁.map Complex.ofRealHom).eval w)) +
                (Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) := by
            ext w; ring
          rw [hsplit]
          exact le_trans (le_min h1 hb₁_z0) le_analyticOrderAt_add
        · by_cases hzzc : z = starRingEnd ℂ z₀
          · subst hzzc
            have hmult_c : gC.rootMultiplicity (starRingEnd ℂ z₀) = m := by
              have hmap_gC : gC.map (starRingEnd ℂ) = gC := by
                dsimp [gC]; rw [Polynomial.map_map]; congr 1; ext r; simp
              have heq := (Polynomial.eq_rootMultiplicity_map (f := starRingEnd ℂ) (starRingEnd ℂ).injective (p := gC) z₀).symm
              rw [hmap_gC] at heq; exact heq
            rw [hmult_c]
            have hdvd : (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m ∣
                (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom) := by
              rw [← Polynomial.map_sub, hdiff1, Polynomial.map_mul, Polynomial.map_pow, hQ_map, mul_pow]
              refine ⟨((b₂ - b₁) * u).map Complex.ofRealHom * (Polynomial.X - Polynomial.C z₀) ^ m, ?_⟩
              ring
            have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have hsub_eq : (fun w => (b.map Complex.ofRealHom - b₁.map Complex.ofRealHom).eval w) =
                fun w => (b.map Complex.ofRealHom).eval w - (b₁.map Complex.ofRealHom).eval w := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsub_eq] at hpoly
            have h1 := hpoly.trans (analyticOrderAt_exp_sub_exp_ge
              ((poly_analyticAt_eval (b.map Complex.ofRealHom) _)) (poly_analyticAt_eval (b₁.map Complex.ofRealHom) _))
            have hsplit : (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) - hC.eval w) =
                fun w => (Complex.exp ((b.map Complex.ofRealHom).eval w) -
                    Complex.exp ((b₁.map Complex.ofRealHom).eval w)) +
                  (Complex.exp ((b₁.map Complex.ofRealHom).eval w) - hC.eval w) := by
              ext w; ring
            rw [hsplit]
            exact le_trans (le_min h1 hb₁_zc) le_analyticOrderAt_add
          · have hz_g₂ : (g₂.map Complex.ofRealHom).IsRoot z := by
              rw [Polynomial.IsRoot] at hz ⊢
              change gC.eval z = 0 at hz
              rw [hmap_g, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
                Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hz
              have hne1 : (z - z₀) ^ m * (z - starRingEnd ℂ z₀) ^ m ≠ 0 :=
                mul_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hzz0)) (pow_ne_zero m (sub_ne_zero.mpr hzzc))
              exact (mul_eq_zero.mp hz).resolve_left hne1
            have hmult_eq : gC.rootMultiplicity z = (g₂.map Complex.ofRealHom).rootMultiplicity z := by
              have hne1 : ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m) ≠ 0 :=
                mul_ne_zero (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
                  (pow_ne_zero m (Polynomial.monic_X_sub_C _).ne_zero)
              rw [hmap_g, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 (hg₂_mon.map Complex.ofRealHom).ne_zero)]
              have h0 : ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m).rootMultiplicity z = 0 := by
                rw [Polynomial.rootMultiplicity_eq_zero_iff]
                intro hroot
                exact absurd hroot (by
                  change ((Polynomial.X - Polynomial.C z₀) ^ m * (Polynomial.X - Polynomial.C (starRingEnd ℂ z₀)) ^ m).eval z ≠ 0
                  simp [sub_ne_zero.mpr hzz0, sub_ne_zero.mpr hzzc])
              rw [h0, zero_add]
            rw [hmult_eq]
            have hdvd : (Polynomial.X - Polynomial.C z) ^ (g₂.map Complex.ofRealHom).rootMultiplicity z ∣
                (b.map Complex.ofRealHom - b₂.map Complex.ofRealHom) := by
              rw [← Polynomial.map_sub, hdiff2, Polynomial.map_mul]
              exact dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd _ z) _
            have hpoly := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
            have hsub_eq : (fun w => (b.map Complex.ofRealHom - b₂.map Complex.ofRealHom).eval w) =
                fun w => (b.map Complex.ofRealHom).eval w - (b₂.map Complex.ofRealHom).eval w := by
              ext w; simp [Polynomial.eval_sub]
            rw [hsub_eq] at hpoly
            have h1 := hpoly.trans (analyticOrderAt_exp_sub_exp_ge
              ((poly_analyticAt_eval (b.map Complex.ofRealHom) z)) (poly_analyticAt_eval (b₂.map Complex.ofRealHom) z))
            have h2 := hb₂ z hz_g₂
            have hsplit : (fun w => Complex.exp ((b.map Complex.ofRealHom).eval w) - hC.eval w) =
                fun w => (Complex.exp ((b.map Complex.ofRealHom).eval w) -
                    Complex.exp ((b₂.map Complex.ofRealHom).eval w)) +
                  (Complex.exp ((b₂.map Complex.ofRealHom).eval w) - hC.eval w) := by
              ext w; ring
            rw [hsplit]
            exact le_trans (le_min h1 h2) le_analyticOrderAt_add

/-! ### Part 3: Companion matrix algebra `ℝ[C] ≅ ℝ[t]/(g)` and geometric decay -/

/-- Entrywise `ℓ¹` norm on real `d × d` matrices (submultiplicative). -/
noncomputable def matL1Norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |M i j|

lemma matL1Norm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matL1Norm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_entry_le_matL1Norm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |M i j| ≤ matL1Norm M := by
  have h1 : |M i j| ≤ ∑ c : Fin d, |M i c| :=
    Finset.single_le_sum (fun c _ => abs_nonneg (M i c)) (Finset.mem_univ j)
  have h2 : ∑ c : Fin d, |M i c| ≤ ∑ r : Fin d, ∑ c : Fin d, |M r c| :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => abs_nonneg (M r c)) (Finset.mem_univ i)
  exact h1.trans h2

lemma matL1Norm_zero {d : ℕ} : matL1Norm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [matL1Norm]

lemma matL1Norm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : matL1Norm (-M) = matL1Norm M := by
  simp [matL1Norm]

lemma matL1Norm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (A + B) ≤ matL1Norm A + matL1Norm B := by
  simp only [matL1Norm, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_add_le _ _

lemma matL1Norm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (A - B) ≤ matL1Norm A + matL1Norm B := by
  rw [sub_eq_add_neg]; exact (matL1Norm_add_le A (-B)).trans_eq (by rw [matL1Norm_neg])

lemma matL1Norm_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (c • M) = |c| * matL1Norm M := by
  simp only [matL1Norm, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

lemma matL1Norm_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, matL1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matL1Norm_zero]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (matL1Norm_add_le _ _).trans (add_le_add_right ih _)

lemma matL1Norm_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matL1Norm (A * B) ≤ matL1Norm A * matL1Norm B := by
  simp only [matL1Norm, Matrix.mul_apply]
  calc ∑ i : Fin d, ∑ j : Fin d, |∑ k : Fin d, A i k * B k j|
      ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, |A i k| * |B k j| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => abs_mul _ _)
    _ = ∑ i : Fin d, ∑ k : Fin d, |A i k| * ∑ j : Fin d, |B k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin d, ∑ k : Fin d, |A i k| * (∑ r : Fin d, ∑ j : Fin d, |B r j|) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun j _ => abs_nonneg (B r j)) (Finset.mem_univ k))
            (abs_nonneg _)
    _ = (∑ i : Fin d, ∑ k : Fin d, |A i k|) * (∑ r : Fin d, ∑ j : Fin d, |B r j|) := by
        simp only [← Finset.sum_mul]

lemma matL1Norm_pow_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∀ n : ℕ, 1 ≤ n → matL1Norm (M ^ n) ≤ matL1Norm M ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [pow_succ, pow_succ]
      exact (matL1Norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (matL1Norm_nonneg M))

/-- Companion matrix of a monic real polynomial `g` of degree `d ≥ 1`. -/
def companionMat {d : ℕ} (g : ℝ[X]) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if j.val + 1 = d then -g.coeff i.val
    else if i.val = j.val + 1 then 1 else 0

lemma companionMat_mulVec_single_lt {d : ℕ} (g : ℝ[X]) (j : Fin d) (hj : j.val + 1 < d) :
    companionMat (d := d) g *ᵥ Pi.single j (1 : ℝ) = Pi.single ⟨j.val + 1, hj⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one, companionMat, Matrix.of_apply, show j.val + 1 ≠ d by omega]
    by_cases hi : i = ⟨j.val + 1, hj⟩
    · subst hi; simp
    · have hne : i.val ≠ j.val + 1 := fun h => hi (Fin.ext h)
      simp [hi, hne]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma companionMat_mulVec_single_last {d : ℕ} (hd : 1 ≤ d) (g : ℝ[X]) :
    companionMat (d := d) g *ᵥ Pi.single ⟨d - 1, by omega⟩ (1 : ℝ) =
      fun i : Fin d => -g.coeff i.val := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
  · simp only [↓reduceIte, mul_one, companionMat, Matrix.of_apply]
    rw [if_pos (by omega)]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma companionMat_pow_mulVec_e0 {d : ℕ} (hd : 1 ≤ d) (g : ℝ[X]) :
    ∀ k : ℕ, (hk : k < d) →
      (companionMat (d := d) g ^ k) *ᵥ Pi.single ⟨0, hd⟩ (1 : ℝ) = Pi.single ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero => intro hk; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
    exact companionMat_mulVec_single_lt g ⟨k, by omega⟩ hk

lemma companionMat_pow_col0 {d : ℕ} (hd : 1 ≤ d) (g : ℝ[X]) (k : ℕ) (hk : k < d) (i : Fin d) :
    (companionMat (d := d) g ^ k) i ⟨0, hd⟩ = if i.val = k then 1 else 0 := by
  have h := congrFun (companionMat_pow_mulVec_e0 hd g k hk) i
  have hlhs : ((companionMat (d := d) g ^ k) *ᵥ Pi.single ⟨0, hd⟩ (1 : ℝ)) i =
      (companionMat (d := d) g ^ k) i ⟨0, hd⟩ := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hlhs] at h
  rw [h, Pi.single_apply]
  by_cases hi : i.val = k
  · have : i = ⟨k, hk⟩ := Fin.ext hi; rw [this]; simp
  · have : i ≠ ⟨k, hk⟩ := fun h' => hi (congrArg Fin.val h')
    simp [hi, this]

lemma aeval_companionMat_eq_zero {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d) :
    Polynomial.aeval (companionMat (d := d) g) g = 0 := by
  let C := companionMat (d := d) g
  have he0 : (Polynomial.aeval C g) *ᵥ Pi.single ⟨0, hd⟩ (1 : ℝ) = 0 := by
    have hsplit : g = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k := by
      rw [← hdeg]
      ext n
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hnd : n = g.natDegree
      · subst hnd
        rw [if_pos rfl, Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega)), add_zero]
        exact hg_mon.leadingCoeff
      · rw [if_neg hnd, zero_add]
        by_cases hlt : n < g.natDegree
        · rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn; rw [if_neg (Ne.symm hkn)]
          · intro h; exact absurd (Finset.mem_range.mpr hlt) h
        · rw [Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hsplit, map_add, map_pow, Polynomial.aeval_X, map_sum, Matrix.add_mulVec]
    have hCd : C ^ d *ᵥ Pi.single ⟨0, hd⟩ (1 : ℝ) = fun i : Fin d => -g.coeff i.val := by
      have hCd_pow : C ^ d = C * C ^ (d - 1) := by
        have hstep : ∀ k : ℕ, 1 ≤ k → C ^ k = C * C ^ (k - 1) := by
          intro k hk; cases k with | zero => omega | succ k => simp [pow_succ']
        exact hstep d hd
      rw [hCd_pow, ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_e0 hd g (d - 1) (by omega)]
      exact companionMat_mulVec_single_last hd g
    ext i
    simp only [Pi.add_apply, Pi.zero_apply, hCd]
    have hsum : (∑ x ∈ Finset.range d, (Polynomial.aeval C) (Polynomial.C (g.coeff x) * Polynomial.X ^ x)) *ᵥ
        Pi.single ⟨0, hd⟩ (1 : ℝ) = fun r : Fin d => g.coeff r.val := by
      ext r
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      rw [Finset.sum_eq_single r.val]
      · simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        rw [companionMat_pow_mulVec_e0 hd g r.val r.isLt, Pi.single_eq_same, mul_one]
      · intro k hk hkr
        have hklt : k < d := Finset.mem_range.mp hk
        simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        rw [companionMat_pow_mulVec_e0 hd g k hklt, Pi.single_eq_of_ne (fun h => hkr (congrArg Fin.val h).symm), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr r.isLt) h
    rw [hsum]; ring
  ext i j
  have hcol : ((Polynomial.aeval C g) *ᵥ Pi.single j (1 : ℝ)) i = (Polynomial.aeval C g) i j := by
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hcol, ← companionMat_pow_mulVec_e0 hd g j.val j.isLt, Matrix.mulVec_mulVec]
  have hcomm : Polynomial.aeval C g * C ^ j.val = C ^ j.val * Polynomial.aeval C g := by
    calc Polynomial.aeval C g * C ^ j.val
        = Polynomial.aeval C g * Polynomial.aeval C (Polynomial.X ^ j.val) := by simp
      _ = Polynomial.aeval C (g * Polynomial.X ^ j.val) := (map_mul _ _ _).symm
      _ = Polynomial.aeval C (Polynomial.X ^ j.val * g) := by rw [mul_comm]
      _ = C ^ j.val * Polynomial.aeval C g := by simp
  rw [hcomm, ← Matrix.mulVec_mulVec, he0, Matrix.mulVec_zero]; rfl

/-- Remainder polynomial extracted from column `0` of a matrix `M`. -/
noncomputable def remPoly {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ[X] :=
  ∑ j : Fin d, Polynomial.C (M j ⟨0, hd⟩) * Polynomial.X ^ j.val

lemma remPoly_aeval_companionMat {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d) (P : ℝ[X]) :
    remPoly hd (Polynomial.aeval (companionMat (d := d) g) P) = P %ₘ g := by
  let C := companionMat (d := d) g
  have haev : Polynomial.aeval C P = Polynomial.aeval C (P %ₘ g) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div P g]
    rw [map_add, map_mul, aeval_companionMat_eq_zero hd hg_mon hdeg, zero_mul, add_zero]
  rw [haev]
  have hrem_lt : (P %ₘ g).natDegree < d := by
    have hgne : g ≠ 1 := by
      intro h1; rw [h1, Polynomial.natDegree_one] at hdeg; omega
    rw [← hdeg]; exact Polynomial.natDegree_modByMonic_lt P hg_mon hgne
  have hrem_eq : P %ₘ g = ∑ k : Fin d, Polynomial.C ((P %ₘ g).coeff k.val) * Polynomial.X ^ k.val := by
    ext n
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hn : n < d
    · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin d)]
      · simp
      · intro k _ hkn; rw [if_neg (fun h => hkn (Fin.ext h.symm))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun k _ => if_neg (by omega))]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcol0 : ∀ j : Fin d, (Polynomial.aeval C (P %ₘ g)) j ⟨0, hd⟩ = (P %ₘ g).coeff j.val := by
    intro j
    conv_lhs => rw [hrem_eq]
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single j]
    · simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [companionMat_pow_col0 hd g j.val j.isLt j, if_pos rfl, mul_one]
    · intro k _ hkj
      simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [companionMat_pow_col0 hd g k.val k.isLt j, if_neg (fun h => hkj (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  dsimp [remPoly]
  conv_rhs => rw [hrem_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcol0 j]

/-- Any two polynomials in `C` with the same column `0` are equal. -/
lemma aeval_companionMat_eq_of_col0_eq {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d) {P Q : ℝ[X]}
    (hcol : ∀ i : Fin d, (Polynomial.aeval (companionMat (d := d) g) P) i ⟨0, hd⟩ =
      (Polynomial.aeval (companionMat (d := d) g) Q) i ⟨0, hd⟩) :
    Polynomial.aeval (companionMat (d := d) g) P = Polynomial.aeval (companionMat (d := d) g) Q := by
  have hrem : P %ₘ g = Q %ₘ g := by
    rw [← remPoly_aeval_companionMat hd hg_mon hdeg P, ← remPoly_aeval_companionMat hd hg_mon hdeg Q]
    dsimp [remPoly]
    exact Finset.sum_congr rfl fun j _ => by rw [hcol j]
  have ha : ∀ R : ℝ[X], Polynomial.aeval (companionMat (d := d) g) R =
      Polynomial.aeval (companionMat (d := d) g) (R %ₘ g) := by
    intro R
    conv_lhs => rw [← Polynomial.modByMonic_add_div R g]
    rw [map_add, map_mul, aeval_companionMat_eq_zero hd hg_mon hdeg, zero_mul, add_zero]
  rw [ha P, ha Q, hrem]

/-- Explicit inverse of `companionMat g` in `ℝ[C]` when `g.coeff 0 ≠ 0`. -/
lemma companionMat_inv_in_alg {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d) (hg0 : g.coeff 0 ≠ 0) :
    ∃ p_inv : ℝ[X],
      companionMat (d := d) g * Polynomial.aeval (companionMat (d := d) g) p_inv = 1 ∧
      Polynomial.aeval (companionMat (d := d) g) p_inv * companionMat (d := d) g = 1 := by
  let q : ℝ[X] := g /ₘ Polynomial.X
  have hdiv : g = Polynomial.C (g.coeff 0) + Polynomial.X * q := by
    have h := Polynomial.modByMonic_add_div g Polynomial.X
    rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h.symm
  let p_inv : ℝ[X] := Polynomial.C (-(g.coeff 0)⁻¹) * q
  let C := companionMat (d := d) g
  have h0 : g.coeff 0 • (1 : Matrix (Fin d) (Fin d) ℝ) + C * Polynomial.aeval C q = 0 := by
    have h := aeval_companionMat_eq_zero hd hg_mon hdeg
    change Polynomial.aeval C g = 0 at h
    rwa [hdiv, map_add, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_mul, Polynomial.aeval_X] at h
  have h1 : C * Polynomial.aeval C q = -(g.coeff 0 • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    eq_neg_of_add_eq_zero_right h0
  have hcomm : Polynomial.aeval C q * C = C * Polynomial.aeval C q := by
    calc Polynomial.aeval C q * C
        = Polynomial.aeval C q * Polynomial.aeval C Polynomial.X := by simp
      _ = Polynomial.aeval C (q * Polynomial.X) := (map_mul _ _ _).symm
      _ = Polynomial.aeval C (Polynomial.X * q) := by rw [mul_comm]
      _ = C * Polynomial.aeval C q := by simp
  refine ⟨p_inv, ?_, ?_⟩
  · change C * Polynomial.aeval C p_inv = 1
    dsimp only [p_inv]
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, h1, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ hg0, one_smul]
  · change Polynomial.aeval C p_inv * C = 1
    dsimp only [p_inv]
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mul_assoc, hcomm, h1, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, inv_mul_cancel₀ hg0, one_smul]

/-- Geometric decay of powers of `companionMat g`: if every complex root `z` of monic `g`
satisfies `‖z‖ < 1`, then there exist `K ≥ 0` and `ρ₁ ∈ (0, 1)` such that
`matL1Norm ((companionMat g) ^ n) ≤ K * ρ₁ ^ n` for all `n`. -/
lemma companionMat_pow_geometric_decay {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d)
    (hroots : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1) :
    ∃ (K ρ₁ : ℝ), 0 ≤ K ∧ 0 < ρ₁ ∧ ρ₁ < 1 ∧
      ∀ n : ℕ, matL1Norm (companionMat (d := d) g ^ n) ≤ K * ρ₁ ^ n := by
  let gC := g.map Complex.ofRealHom
  have hgC_mon : gC.Monic := hg_mon.map Complex.ofRealHom
  -- Find `ρ₀ < 1` bounding all roots of `gC`.
  have hmax : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ z : ℂ, gC.IsRoot z → ‖z‖ ≤ ρ₀ := by
    let S : Finset ℂ := gC.roots.toFinset
    by_cases hS : S.Nonempty
    · let m := S.sup' hS (fun z => ‖z‖)
      have hm1 : m < 1 := by
        rw [Finset.sup'_lt_iff]
        intro z hz
        exact hroots z ((Polynomial.mem_roots hgC_mon.ne_zero).mp (Multiset.mem_toFinset.mp hz))
      refine ⟨max m (1 / 2), lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt hm1 (by norm_num), fun z hz => ?_⟩
      have hmem : z ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgC_mon.ne_zero).mpr hz)
      exact (Finset.le_sup' (f := fun z => ‖z‖) hmem).trans (le_max_left _ _)
    · refine ⟨1 / 2, by norm_num, by norm_num, fun z hz => ?_⟩
      exfalso; exact hS ⟨z, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgC_mon.ne_zero).mpr hz)⟩
  rcases hmax with ⟨ρ₀, hρ₀_pos, hρ₀_lt1, hρ₀_bd⟩
  -- Define reverse polynomial `g_rev(t) = ∑_{j=0}^d g.coeff (d - j) t^j`.
  let g_rev : ℝ[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.C (g.coeff (d - j)) * Polynomial.X ^ j
  have hrev_coeff : ∀ j : ℕ, g_rev.coeff j = if j ≤ d then g.coeff (d - j) else 0 := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ d
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; rw [if_neg (Ne.symm hkj)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg hj, Finset.sum_eq_zero]
      intro k hk; rw [if_neg (by have := Finset.mem_range.mp hk; omega)]
  have hrev0 : g_rev.coeff 0 = 1 := by
    rw [hrev_coeff 0, if_pos (Nat.zero_le d), Nat.sub_zero, ← hdeg]
    exact hg_mon.leadingCoeff
  let R : ℝ := (1 + ρ₀⁻¹) / 2
  have hρ₀_inv_gt1 : 1 < ρ₀⁻¹ := (one_lt_inv₀ hρ₀_pos).mpr hρ₀_lt1
  have hR_gt1 : 1 < R := by dsimp [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hR_lt : R < ρ₀⁻¹ := by dsimp [R]; linarith
  let g_revC : ℂ[X] := g_rev.map Complex.ofRealHom
  have hrevC0 : g_revC.eval 0 = 1 := by
    simp [g_revC, ← Polynomial.coeff_zero_eq_eval_zero, hrev0]
  have hrev_roots : ∀ z : ℂ, g_revC.eval z = 0 → R < ‖z‖ := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0; subst h0; rw [hrevC0] at hz; exact one_ne_zero hz
    have hzd : z ^ d * gC.eval z⁻¹ = g_revC.eval z := by
      have hg_sum : gC = ∑ k ∈ Finset.range (d + 1), Polynomial.C (g.coeff k : ℂ) * Polynomial.X ^ k := by
        ext k
        rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Complex.ofRealHom_eq_coe]
        by_cases hk : k ≤ d
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; rw [if_neg (Ne.symm hbk)]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega))]
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < k)]
      rw [hg_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
      simp only [g_revC, g_rev, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_finsetSum, Complex.ofRealHom_eq_coe]
      refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      · intro a ha b hb h
        have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Nat.sub_sub_self (by omega : k ≤ d)]
        have hpow : z ^ d * (z⁻¹) ^ k = z ^ (d - k) := by
          rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero k hz0), ← pow_add, Nat.sub_add_cancel (by omega)]
        calc z ^ d * ((g.coeff k : ℂ) * (z⁻¹) ^ k)
            = (g.coeff k : ℂ) * (z ^ d * (z⁻¹) ^ k) := by ring
          _ = (g.coeff k : ℂ) * z ^ (d - k) := by rw [hpow]
    rw [hz] at hzd
    have hroot : gC.IsRoot z⁻¹ := (mul_eq_zero.mp hzd).resolve_left (pow_ne_zero d hz0)
    have hnorm_inv : ‖z⁻¹‖ ≤ ρ₀ := hρ₀_bd z⁻¹ hroot
    rw [norm_inv] at hnorm_inv
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hge : ρ₀⁻¹ ≤ ‖z‖ := by
      rw [inv_le_comm₀ hρ₀_pos hz_pos]; exact hnorm_inv
    exact lt_of_lt_of_le hR_lt hge
  have hinv_wnC : HasWeightedNorm R (polyInvOne g_revC) :=
    hasWeightedNorm_polyInvOne_of_roots_gt hrevC0 (le_of_lt hR_pos) hrev_roots
  have hrev_eval0 : g_rev.eval 0 = 1 := by rw [← Polynomial.coeff_zero_eq_eval_zero, hrev0]
  have hinv_map : (polyInvOne g_rev).map Complex.ofRealHom = polyInvOne g_revC :=
    polyInvOne_map Complex.ofRealHom hrev_eval0
  have hinv_wn : HasWeightedNorm R (polyInvOne g_rev) := by
    refine hinv_wnC.congr fun n => ?_
    rw [← hinv_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.norm_real]
  let C := companionMat (d := d) g
  -- For every `(a, b)`, `F_{a,b}(t) = ∑_n (C^n a b) t^n` satisfies `g_rev * F_{a,b}` has degree `< d`.
  have hentry : ∀ a b : Fin d, HasWeightedNorm R (PowerSeries.mk fun n => (C ^ n) a b) := by
    intro a b
    let F : PowerSeries ℝ := PowerSeries.mk fun n => (C ^ n) a b
    let prod_s : PowerSeries ℝ := (g_rev : PowerSeries ℝ) * F
    have hdeg_prod : ∀ n : ℕ, d ≤ n → PowerSeries.coeff n prod_s = 0 := by
      intro n hn
      dsimp [prod_s]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (g_rev : PowerSeries ℝ) * PowerSeries.coeff j F)]
      have htrunc : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (g_rev : PowerSeries ℝ) * PowerSeries.coeff (n - k) F =
          ∑ k ∈ Finset.range (d + 1), g.coeff (d - k) * (C ^ (n - k)) a b := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + 1))]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
          simp [F, Polynomial.coeff_coe, hrev_coeff k, hk']
        · intro k _ hkd
          have hgt : ¬ k ≤ d := by simp only [Finset.mem_range] at hkd; omega
          simp [Polynomial.coeff_coe, hrev_coeff k, hgt]
      rw [htrunc]
      -- `∑_{k=0}^d g.coeff (d - k) * C^(n - k) = C^(n - d) * aeval C g = 0`.
      have hmat0 : (∑ k ∈ Finset.range (d + 1), g.coeff (d - k) • C ^ (n - k)) = 0 := by
        have hsum_g : g = ∑ j ∈ Finset.range (d + 1), Polynomial.C (g.coeff j) * Polynomial.X ^ j := by
          ext j
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hj : j ≤ d
          · rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; rw [if_neg (Ne.symm hkj)]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have h0 : C ^ (n - d) * Polynomial.aeval C g = 0 := by
          rw [aeval_companionMat_eq_zero hd hg_mon hdeg, mul_zero]
        rw [hsum_g, map_sum, Finset.mul_sum] at h0
        rw [← h0]
        refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
        · intro k₁ hk₁ k₂ hk₂ h
          have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
          simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← pow_add]
          congr 2; omega
      have := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M a b) hmat0
      simpa [Matrix.sum_apply, Matrix.smul_apply] using this
    let P_poly : ℝ[X] := ∑ n ∈ Finset.range d, Polynomial.C (PowerSeries.coeff n prod_s) * Polynomial.X ^ n
    have hprod_eq : prod_s = (P_poly : PowerSeries ℝ) := by
      ext n
      rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hn : n < d
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; rw [if_neg (Ne.symm hkn)]
        · intro h; exact absurd (Finset.mem_range.mpr hn) h
      · rw [Finset.sum_eq_zero (fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega))]
        exact hdeg_prod n (by omega)
    have hF_eq : F = (P_poly : PowerSeries ℝ) * polyInvOne g_rev := by
      calc F = 1 * F := (one_mul F).symm
        _ = (polyInvOne g_rev * (g_rev : PowerSeries ℝ)) * F := by
            rw [polyInvOne_mul_poly hrev_eval0]
        _ = polyInvOne g_rev * prod_s := by rw [mul_assoc]
        _ = (P_poly : PowerSeries ℝ) * polyInvOne g_rev := by rw [hprod_eq, mul_comm]
    change HasWeightedNorm R F
    rw [hF_eq]
    exact hasWeightedNorm_mul (le_of_lt hR_pos) (hasWeightedNorm_of_poly R P_poly) hinv_wn
  let K : ℝ := ∑ a : Fin d, ∑ b : Fin d, weightedNorm R (PowerSeries.mk fun n => (C ^ n) a b)
  refine ⟨K, R⁻¹, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      weightedNorm_nonneg (le_of_lt hR_pos) _, inv_pos.mpr hR_pos, (inv_lt_one₀ hR_pos).mpr hR_gt1, fun n => ?_⟩
  simp only [matL1Norm, K, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hterm : |(C ^ n) a b| * R ^ n ≤ weightedNorm R (PowerSeries.mk fun k => (C ^ k) a b) := by
    have h1 := Summable.le_tsum (hentry a b) n (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hR_pos) k))
    simpa [weightedNorm] using h1
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR_pos n)]
  exact hterm

/-! ### Part 4: Matrix logarithm `logOneSubMat`, Neumann inverse, and block rounding recursion -/

/-- Entrywise matrix logarithm `log(I - M) = - ∑_{m ≥ 0} M^(m+1) / (m+1)` for `matL1Norm M < 1`. -/
noncomputable def logOneSubMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => - ∑' m : ℕ, ((M ^ (m + 1)) i j) / (m + 1 : ℝ)

lemma summable_logOneSubMat_entry {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : matL1Norm M < 1)
    (i j : Fin d) :
    Summable (fun m : ℕ => ((M ^ (m + 1)) i j) / (m + 1 : ℝ)) := by
  have hgeom : Summable (fun m : ℕ => matL1Norm M ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one (matL1Norm_nonneg M) hM).mul_left (matL1Norm M)
    simpa [pow_succ'] using h
  refine Summable.of_norm_bounded hgeom fun m => ?_
  rw [Real.norm_eq_abs, abs_div]
  have h1 : (1 : ℝ) ≤ |(m + 1 : ℝ)| := by
    rw [abs_of_pos (by positivity)]; exact_mod_cast Nat.succ_pos m
  exact (div_le_self (abs_nonneg _) h1).trans
    ((abs_entry_le_matL1Norm (M ^ (m + 1)) i j).trans (matL1Norm_pow_le M (m + 1) (by omega)))

/-- If `M` is a polynomial in `C`, then `logOneSubMat M` is also a polynomial in `C` (in fact
equals `aeval C (remPoly (logOneSubMat M))`), and commutes with `C` and `C_inv`. -/
lemma logOneSubMat_eq_aeval_remPoly {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : matL1Norm M < 1)
    (hM_alg : ∃ P : ℝ[X], M = Polynomial.aeval (companionMat (d := d) g) P) :
    logOneSubMat M = Polynomial.aeval (companionMat (d := d) g) (remPoly hd (logOneSubMat M)) := by
  rcases hM_alg with ⟨P, rfl⟩
  let C := companionMat (d := d) g
  ext i j
  -- The partial sums `S_K = - ∑_{m < K} (aeval C P)^(m+1) / (m+1)` lie in `ℝ[C]`, hence
  -- `S_K = aeval C (remPoly hd S_K)`, and taking `K → ∞` yields the equality entrywise.
  have hlim_lhs : Filter.Tendsto (fun K : ℕ =>
      - ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) i j) / (m + 1 : ℝ))
      Filter.atTop (nhds ((logOneSubMat (Polynomial.aeval C P)) i j)) :=
    (summable_logOneSubMat_entry hM i j).hasSum.tendsto_sum_nat.neg
  have hlim_col : ∀ r : Fin d, Filter.Tendsto (fun K : ℕ =>
      - ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) r ⟨0, hd⟩) / (m + 1 : ℝ))
      Filter.atTop (nhds ((logOneSubMat (Polynomial.aeval C P)) r ⟨0, hd⟩)) :=
    fun r => (summable_logOneSubMat_entry hM r ⟨0, hd⟩).hasSum.tendsto_sum_nat.neg
  have hlim_rhs : Filter.Tendsto (fun K : ℕ =>
      ∑ r : Fin d, (- ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) r ⟨0, hd⟩) / (m + 1 : ℝ)) *
        (C ^ r.val) i j)
      Filter.atTop (nhds ((Polynomial.aeval C (remPoly hd (logOneSubMat (Polynomial.aeval C P)))) i j)) := by
    have hrhs_eq : (Polynomial.aeval C (remPoly hd (logOneSubMat (Polynomial.aeval C P)))) i j =
        ∑ r : Fin d, ((logOneSubMat (Polynomial.aeval C P)) r ⟨0, hd⟩) * (C ^ r.val) i j := by
      simp [remPoly, map_sum, Matrix.sum_apply, Algebra.algebraMap_eq_smul_one]
    rw [hrhs_eq]
    exact tendsto_finsetSum _ fun r _ => (hlim_col r).mul_const _
  have hstep : ∀ K : ℕ,
      - ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) i j) / (m + 1 : ℝ) =
      ∑ r : Fin d, (- ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) r ⟨0, hd⟩) / (m + 1 : ℝ)) *
        (C ^ r.val) i j := by
    intro K
    let Q_K : ℝ[X] := - ∑ m ∈ Finset.range K, Polynomial.C (((m + 1 : ℝ)⁻¹)) * P ^ (m + 1)
    have hSK : Polynomial.aeval C Q_K =
        Matrix.of fun a b => - ∑ m ∈ Finset.range K, (((Polynomial.aeval C P) ^ (m + 1)) a b) / (m + 1 : ℝ) := by
      ext a b
      simp only [Q_K, map_neg, map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        map_pow, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, div_eq_inv_mul]
    have hrem_eq : Polynomial.aeval C Q_K = Polynomial.aeval C (remPoly hd (Polynomial.aeval C Q_K)) := by
      rw [remPoly_aeval_companionMat hd hg_mon hdeg Q_K]
      conv_lhs => rw [← Polynomial.modByMonic_add_div Q_K g]
      rw [map_add, map_mul, aeval_companionMat_eq_zero hd hg_mon hdeg, zero_mul, add_zero]
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hrem_eq
    rw [hSK] at hij
    simp only [remPoly, map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      map_pow, Polynomial.aeval_X, Matrix.sum_apply, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hij
    exact hij
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr (fun K => (hstep K).symm))

/-- Cancellation formula: for `C_inv * C = 1` and `matL1Norm (C ^ (n + j)) < 1`,
`C_inv ^ n * logOneSubMat (C ^ (n + j)) + C ^ j = - C ^ j * ∑'_{m ≥ 1} (C ^ (n + j)) ^ m / (m + 1)`,
with `matL1Norm` bounded by `matL1Norm (C ^ j) * (matL1Norm (C ^ (n + j)) / (1 - matL1Norm (C ^ (n + j))))`. -/
lemma inv_pow_mul_logOneSubMat_approx {d : ℕ} {C C_inv : Matrix (Fin d) (Fin d) ℝ}
    (hinv : C_inv * C = 1) (n j : ℕ) (hM : matL1Norm (C ^ (n + j)) < 1) :
    matL1Norm (C_inv ^ n * logOneSubMat (C ^ (n + j)) + C ^ j) ≤
      matL1Norm (C ^ j) * (matL1Norm (C ^ (n + j)) / (1 - matL1Norm (C ^ (n + j)))) := by
  have hinv_n : ∀ k : ℕ, C_inv ^ k * C ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C_inv C, hinv, Matrix.one_mul, ih]
  have hpow_cancel : ∀ m : ℕ, C_inv ^ n * (C ^ (n + j)) ^ (m + 1) = C ^ j * (C ^ (n + j)) ^ m := by
    intro m
    have h1 : (C ^ (n + j)) ^ (m + 1) = C ^ n * (C ^ j * (C ^ (n + j)) ^ m) := by
      rw [pow_succ', pow_add, Matrix.mul_assoc]
    rw [h1, ← Matrix.mul_assoc, hinv_n n, Matrix.one_mul]
  -- Express entrywise `C_inv^n * logOneSubMat(C^(n+j)) + C^j = - ∑' m, (C^j * (C^(n+j))^(m+1)) / (m+2)`.
  have hentry : ∀ a b : Fin d,
      (C_inv ^ n * logOneSubMat (C ^ (n + j)) + C ^ j) a b =
      - ∑' m : ℕ, ((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ) := by
    intro a b
    have hmul : (C_inv ^ n * logOneSubMat (C ^ (n + j))) a b =
        - ∑' m : ℕ, ((C_inv ^ n * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 1 : ℝ) := by
      rw [Matrix.mul_apply]
      simp only [logOneSubMat, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib]
      congr 1
      have hs : ∀ k : Fin d, HasSum (fun m : ℕ => (C_inv ^ n) a k * (((C ^ (n + j)) ^ (m + 1)) k b / (m + 1 : ℝ)))
          ((C_inv ^ n) a k * ∑' m : ℕ, ((C ^ (n + j)) ^ (m + 1)) k b / (m + 1 : ℝ)) :=
        fun k => (summable_logOneSubMat_entry hM k b).hasSum.mul_left _
      have htot := hasSum_sum (s := Finset.univ) (fun k _ => hs k)
      rw [← htot.tsum_eq]
      congr 1; ext m
      simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [Matrix.add_apply, hmul]
    have hsum_can : Summable (fun m : ℕ => ((C ^ j * (C ^ (n + j)) ^ m) a b) / (m + 1 : ℝ)) := by
      have h1 : (fun m : ℕ => ((C ^ j * (C ^ (n + j)) ^ m) a b) / (m + 1 : ℝ)) =
          fun m : ℕ => ((C_inv ^ n * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 1 : ℝ) := by
        ext m; rw [hpow_cancel m]
      rw [h1]
      have hs : ∀ k : Fin d, Summable (fun m : ℕ => (C_inv ^ n) a k * (((C ^ (n + j)) ^ (m + 1)) k b / (m + 1 : ℝ))) :=
        fun k => (summable_logOneSubMat_entry hM k b).mul_left _
      have htot := summable_sum (s := Finset.univ) (fun k _ => hs k)
      simpa [Matrix.mul_apply, Finset.sum_div, mul_div_assoc] using htot
    have heq1 : ∑' m : ℕ, ((C_inv ^ n * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 1 : ℝ) =
        (C ^ j) a b + ∑' m : ℕ, ((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ) := by
      have hrewrite : (fun m : ℕ => ((C_inv ^ n * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 1 : ℝ)) =
          fun m : ℕ => ((C ^ j * (C ^ (n + j)) ^ m) a b) / (m + 1 : ℝ) := by
        ext m; rw [hpow_cancel m]
      rw [hrewrite, hsum_can.tsum_eq_zero_add]
      simp only [pow_zero, Matrix.mul_one, Nat.cast_zero, zero_add, div_one]
      refine congrArg ((C ^ j) a b + ·) (tsum_congr fun m => ?_)
      push_cast; ring
    rw [heq1]; ring
  let q := matL1Norm (C ^ (n + j))
  have hq0 : 0 ≤ q := matL1Norm_nonneg _
  have hgeom : Summable (fun m : ℕ => matL1Norm (C ^ j) * q ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one hq0 hM).mul_left (matL1Norm (C ^ j) * q)
    simpa [pow_succ', mul_assoc] using h
  have hterm_s : ∀ a b : Fin d, Summable (fun m : ℕ => |((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)|) := by
    intro a b
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_) hgeom
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 2)]
    have h1 : (1 : ℝ) ≤ m + 2 := by linarith
    calc |(C ^ j * (C ^ (n + j)) ^ (m + 1)) a b| / (m + 2 : ℝ)
        ≤ |(C ^ j * (C ^ (n + j)) ^ (m + 1)) a b| := div_le_self (abs_nonneg _) h1
      _ ≤ matL1Norm (C ^ j * (C ^ (n + j)) ^ (m + 1)) := abs_entry_le_matL1Norm _ a b
      _ ≤ matL1Norm (C ^ j) * matL1Norm ((C ^ (n + j)) ^ (m + 1)) := matL1Norm_mul_le _ _
      _ ≤ matL1Norm (C ^ j) * q ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (matL1Norm_pow_le _ (m + 1) (by omega)) (matL1Norm_nonneg _)
  calc matL1Norm (C_inv ^ n * logOneSubMat (C ^ (n + j)) + C ^ j)
      = ∑ a : Fin d, ∑ b : Fin d, |∑' m : ℕ, ((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)| := by
        simp only [matL1Norm, hentry, abs_neg]
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, ∑' m : ℕ, |((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          have hs_n : Summable (fun m : ℕ => ‖((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)‖) := by
            simpa only [Real.norm_eq_abs] using hterm_s a b
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_n
    _ = ∑' m : ℕ, ∑ a : Fin d, ∑ b : Fin d, |((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)| := by
        exact (hasSum_sum fun a _ => hasSum_sum fun b _ => (hterm_s a b).hasSum).tsum_eq.symm
    _ ≤ ∑' m : ℕ, matL1Norm (C ^ j) * q ^ (m + 1) := by
        refine Summable.tsum_le_tsum (fun m => ?_)
          (summable_sum fun a _ => summable_sum fun b _ => hterm_s a b) hgeom
        have hsum_eq : ∑ a : Fin d, ∑ b : Fin d, |((C ^ j * (C ^ (n + j)) ^ (m + 1)) a b) / (m + 2 : ℝ)| =
            matL1Norm (C ^ j * (C ^ (n + j)) ^ (m + 1)) / (m + 2 : ℝ) := by
          simp only [matL1Norm, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 2), Finset.sum_div]
        rw [hsum_eq]
        exact (div_le_self (matL1Norm_nonneg _) (by linarith : (1 : ℝ) ≤ m + 2)).trans
          ((matL1Norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (matL1Norm_pow_le _ (m + 1) (by omega)) (matL1Norm_nonneg _)))
    _ = matL1Norm (C ^ j) * (q / (1 - q)) := by
        have h1 : (fun m : ℕ => matL1Norm (C ^ j) * q ^ (m + 1)) =
            fun m => (matL1Norm (C ^ j) * q) * q ^ m := by
          ext m; rw [pow_succ']; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hq0 hM, div_eq_mul_inv, mul_assoc]

/-- Neumann series inverse for `A = -1 + E` with `matL1Norm E ≤ 1 / 2`: gives `B` with
`A * B = 1` and `matL1Norm B ≤ 2 * (d : ℝ)` (actually `≤ d + 1`, uniformly bounded!). -/
lemma neumann_inv_of_neg_one_add {d : ℕ} {E : Matrix (Fin d) (Fin d) ℝ}
    (hE : matL1Norm E ≤ 1 / 2) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ,
      ((-1 : Matrix (Fin d) (Fin d) ℝ) + E) * B = 1 ∧
      matL1Norm B ≤ (d : ℝ) + 1 := by
  have hE1 : matL1Norm E < 1 := by linarith
  have hgeom : Summable (fun m : ℕ => matL1Norm E ^ (m + 1)) := by
    have h := (summable_geometric_of_lt_one (matL1Norm_nonneg E) hE1).mul_left (matL1Norm E)
    simpa [pow_succ'] using h
  have hpow_s : ∀ i j : Fin d, Summable (fun m : ℕ => (E ^ (m + 1)) i j) := by
    intro i j
    refine Summable.of_norm_bounded hgeom fun m => ?_
    rw [Real.norm_eq_abs]
    exact (abs_entry_le_matL1Norm (E ^ (m + 1)) i j).trans (matL1Norm_pow_le E (m + 1) (by omega))
  let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => ∑' m : ℕ, (E ^ (m + 1)) i j
  let B : Matrix (Fin d) (Fin d) ℝ := -(1 + S)
  refine ⟨B, ?_, ?_⟩
  · -- Check `(-1 + E) * (-(1 + S)) = (1 - E) * (1 + S) = 1 + S - E - E * S = 1`.
    have hES : E * S + E = S := by
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      have hs : ∀ k : Fin d, HasSum (fun m : ℕ => E i k * (E ^ (m + 1)) k j)
          (E i k * ∑' m : ℕ, (E ^ (m + 1)) k j) :=
        fun k => (hpow_s k j).hasSum.mul_left _
      have htot := hasSum_sum (s := Finset.univ) (fun k _ => hs k)
      have hsum_eq : ∑ k : Fin d, E i k * S k j = ∑' m : ℕ, (E ^ (m + 2)) i j := by
        dsimp [S]
        rw [← htot.tsum_eq]
        congr 1; ext m
        rw [show E ^ (m + 2) = E * E ^ (m + 1) from pow_succ' E (m + 1), Matrix.mul_apply]
      rw [hsum_eq, add_comm]
      dsimp [S]
      rw [(hpow_s i j).tsum_eq_zero_add]
      simp only [zero_add, pow_one]
    have hmul_B : ((-1 : Matrix (Fin d) (Fin d) ℝ) + E) * B = 1 + S - (E * S + E) := by
      dsimp [B]
      rw [mul_neg, add_mul, neg_mul, one_mul, mul_add, mul_one]
      abel
    rw [hmul_B, hES, add_sub_cancel_right]
  · rw [show matL1Norm B = matL1Norm (1 + S) by dsimp [B]; exact matL1Norm_neg _]
    have h1 : matL1Norm (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
      simp only [matL1Norm, Matrix.one_apply]
      trans (∑ i : Fin d, (1 : ℝ))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp
    have hS : matL1Norm S ≤ 1 := by
      have habs_s : ∀ i j : Fin d, Summable (fun m : ℕ => |(E ^ (m + 1)) i j|) :=
        fun i j => (hpow_s i j).abs
      calc matL1Norm S
          ≤ ∑ i : Fin d, ∑ j : Fin d, ∑' m : ℕ, |(E ^ (m + 1)) i j| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              dsimp only [S, Matrix.of_apply]
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hpow_s i j).norm
        _ = ∑' m : ℕ, matL1Norm (E ^ (m + 1)) := by
            exact (hasSum_sum fun i _ => hasSum_sum fun j _ => (habs_s i j).hasSum).tsum_eq.symm
        _ ≤ ∑' m : ℕ, matL1Norm E ^ (m + 1) :=
            Summable.tsum_le_tsum (fun m => matL1Norm_pow_le E (m + 1) (by omega))
              (summable_sum fun i _ => summable_sum fun j _ => habs_s i j) hgeom
        _ = matL1Norm E / (1 - matL1Norm E) := by
            have h1' : (fun m : ℕ => matL1Norm E ^ (m + 1)) = fun m => matL1Norm E * matL1Norm E ^ m := by
              ext m; rw [pow_succ']
            rw [h1', tsum_mul_left, tsum_geometric_of_lt_one (matL1Norm_nonneg E) hE1, div_eq_mul_inv]
        _ ≤ 1 := by
            rw [div_le_one (by linarith)]
            linarith
    exact (matL1Norm_add_le 1 S).trans (by linarith)

/-- Block rounding decomposition in `ℝ[C]`: given monic `g` of degree `d ≥ 1` with all complex
roots in `0 < ‖z‖ < 1`, any `b : ℝ[X]`, and `N ≥ 1`, there exist `n₀ ≥ N`, a bound `E ≥ 0`, and
an integer sequence `e : ℕ → ℤ` vanishing below `n₀` and bounded by `E`, such that
`aeval C b = ∑'_{k ≥ n₀} (e k : ℝ) • logOneSubMat (C ^ k)` entrywise. -/
lemma companionMat_block_rounding {d : ℕ} (hd : 1 ≤ d) {g : ℝ[X]}
    (hg_mon : g.Monic) (hdeg : g.natDegree = d)
    (hroots_lt1 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1)
    (hroots_ne0 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ≠ 0)
    (b : ℝ[X]) (N : ℕ) (hN : 1 ≤ N) :
    let C := companionMat (d := d) g
    ∃ (n₀ : ℕ) (E : ℝ) (e : ℕ → ℤ),
      N ≤ n₀ ∧ 0 ≤ E ∧
      (∀ k < n₀, e k = 0) ∧
      (∀ k : ℕ, |(e k : ℝ)| ≤ E) ∧
      (∀ k : ℕ, n₀ ≤ k → matL1Norm (C ^ k) ≤ 1 / 2) ∧
      (∀ i j : Fin d,
        HasSum (fun k : ℕ => (e k : ℝ) * (logOneSubMat (C ^ k) i j))
          ((Polynomial.aeval C b) i j)) := by
  intro C
  have hg0 : g.coeff 0 ≠ 0 := by
    intro h0
    have hroot : (g.map Complex.ofRealHom).IsRoot 0 := by
      simp [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, h0]
    exact hroots_ne0 0 hroot rfl
  rcases companionMat_inv_in_alg hd hg_mon hdeg hg0 with ⟨p_inv, hC_inv_r, hC_inv_l⟩
  let C_inv := Polynomial.aeval C p_inv
  rcases companionMat_pow_geometric_decay hd hg_mon hdeg hroots_lt1 with
    ⟨K, ρ₁, hK0, hρ₁0, hρ₁1, hC_decay⟩
  -- Let `M_C = max_{j < d} matL1Norm (C ^ j)`.
  let M_C : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j : Fin d => matL1Norm (C ^ j.val))
  have hMC_ge : ∀ j : Fin d, matL1Norm (C ^ j.val) ≤ M_C :=
    fun j => Finset.le_sup' (f := fun j : Fin d => matL1Norm (C ^ j.val)) (Finset.mem_univ j)
  have hMC0 : 0 ≤ M_C := (matL1Norm_nonneg _).trans (hMC_ge ⟨0, hd⟩)
  -- Choose `n₀ ≥ N` large enough that `K * ρ₁ ^ n ≤ min (1/2) (1 / (4 * (d : ℝ) * (M_C + 1)))` for all `n ≥ n₀`.
  let ε : ℝ := min (1 / 2) (1 / (4 * (d : ℝ) * (M_C + 1)))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) ?_
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hlim0 : Filter.Tendsto (fun n : ℕ => K * ρ₁ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ₁0) hρ₁1).const_mul K
  rcases (Metric.tendsto_atTop.mp hlim0) ε hε_pos with ⟨N₁, hN₁⟩
  let n₀ : ℕ := max N N₁
  have hn₀_N : N ≤ n₀ := le_max_left _ _
  have hCn_le : ∀ k : ℕ, n₀ ≤ k → matL1Norm (C ^ k) ≤ ε := by
    intro k hk
    have h1 := hN₁ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK0 (pow_nonneg (le_of_lt hρ₁0) k))] at h1
    exact (hC_decay k).trans (le_of_lt h1)
  have hCn_half : ∀ k : ℕ, n₀ ≤ k → matL1Norm (C ^ k) ≤ 1 / 2 :=
    fun k hk => (hCn_le k hk).trans (min_le_left _ _)
  -- For `n ≥ n₀` and `j : Fin d`, define `v n j := C_inv ^ n * logOneSubMat (C ^ (n + j.val))`.
  let v : ℕ → Fin d → Matrix (Fin d) (Fin d) ℝ :=
    fun n j => C_inv ^ n * logOneSubMat (C ^ (n + j.val))
  have hv_alg : ∀ n : ℕ, n₀ ≤ n → ∀ j : Fin d, ∃ P : ℝ[X], v n j = Polynomial.aeval C P := by
    intro n hn j
    have hM1 : matL1Norm (C ^ (n + j.val)) < 1 := lt_of_le_of_lt (hCn_half (n + j.val) (by omega)) (by norm_num)
    have hlog := logOneSubMat_eq_aeval_remPoly hd hg_mon hdeg hM1 ⟨Polynomial.X ^ (n + j.val), by simp [C]⟩
    refine ⟨p_inv ^ n * remPoly hd (logOneSubMat (C ^ (n + j.val))), ?_⟩
    dsimp [v, C_inv]
    rw [map_mul, map_pow]
    exact congrArg (Polynomial.aeval C p_inv ^ n * ·) hlog
  -- Define column-0 matrix `A n` with columns `col0 (v n j)`: `A n = -1 + E n` with `matL1Norm (E n) ≤ 1/2`.
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n => Matrix.of fun i j => (v n j) i ⟨0, hd⟩
  have hA_inv : ∀ n : ℕ, n₀ ≤ n → ∃ B : Matrix (Fin d) (Fin d) ℝ,
      A n * B = 1 ∧ matL1Norm B ≤ (d : ℝ) + 1 := by
    intro n hn
    let En : Matrix (Fin d) (Fin d) ℝ := A n + 1
    have hEn_le : matL1Norm En ≤ 1 / 2 := by
      have hcol_bound : ∀ j : Fin d, ∑ i : Fin d, |En i j| ≤ 1 / (2 * (d : ℝ)) := by
        intro j
        have hM1 : matL1Norm (C ^ (n + j.val)) < 1 := lt_of_le_of_lt (hCn_half (n + j.val) (by omega)) (by norm_num)
        have happrox := inv_pow_mul_logOneSubMat_approx hC_inv_l n j.val hM1
        have hsum_le : ∑ i : Fin d, |En i j| ≤ matL1Norm (v n j + C ^ j.val) := by
          have hent : ∀ i : Fin d, En i j = (v n j + C ^ j.val) i ⟨0, hd⟩ := by
            intro i
            simp only [En, A, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
            have hcol := companionMat_pow_col0 hd g j.val j.isLt i
            change (C ^ j.val) i ⟨0, hd⟩ = _ at hcol
            rw [hcol]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              simp [hij, hne]
          simp_rw [hent]
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.single_le_sum (fun c _ => abs_nonneg ((v n j + C ^ j.val) i c)) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
        have hq : matL1Norm (C ^ (n + j.val)) ≤ ε := hCn_le (n + j.val) (by omega)
        have hq_half : matL1Norm (C ^ (n + j.val)) ≤ 1 / 2 := hCn_half (n + j.val) (by omega)
        have hdiv : matL1Norm (C ^ (n + j.val)) / (1 - matL1Norm (C ^ (n + j.val))) ≤ 2 * ε := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [min_le_left (1 / 2 : ℝ) (1 / (4 * (d : ℝ) * (M_C + 1)))]
        have hε2 : ε ≤ 1 / (4 * (d : ℝ) * (M_C + 1)) := min_le_right _ _
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        calc ∑ i : Fin d, |En i j|
            ≤ matL1Norm (v n j + C ^ j.val) := hsum_le
          _ ≤ matL1Norm (C ^ j.val) * (matL1Norm (C ^ (n + j.val)) / (1 - matL1Norm (C ^ (n + j.val)))) := happrox
          _ ≤ M_C * (2 * ε) := mul_le_mul (hMC_ge j) hdiv (div_nonneg (matL1Norm_nonneg _) (by linarith)) hMC0
          _ ≤ (M_C + 1) * (2 * (1 / (4 * (d : ℝ) * (M_C + 1)))) := by
              have h1 : 0 ≤ 2 * (1 / (4 * (d : ℝ) * (M_C + 1))) := by positivity
              exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε2 (by norm_num)) hMC0).trans
                (mul_le_mul_of_nonneg_right (by linarith) h1)
          _ = 1 / (2 * (d : ℝ)) := by field_simp; ring
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      calc matL1Norm En
          = ∑ j : Fin d, ∑ i : Fin d, |En i j| := by simp only [matL1Norm]; rw [Finset.sum_comm]
        _ ≤ ∑ _j : Fin d, (1 / (2 * (d : ℝ))) := Finset.sum_le_sum fun j _ => hcol_bound j
        _ = (d : ℝ) * (1 / (2 * (d : ℝ))) := by simp
        _ = 1 / 2 := by field_simp
    rcases neumann_inv_of_neg_one_add hEn_le with ⟨B, hB_mul, hB_norm⟩
    have hAn : (-1 : Matrix (Fin d) (Fin d) ℝ) + En = A n := by dsimp [En]; abel
    rw [hAn] at hB_mul
    exact ⟨B, hB_mul, hB_norm⟩
  -- Pick a canonical inverse `Ainv n` for each `n ≥ n₀`.
  let Ainv : ℕ → Matrix (Fin d) (Fin d) ℝ := fun n =>
    if hn : n₀ ≤ n then Classical.choose (hA_inv n hn) else 0
  have hAinv_mul : ∀ n : ℕ, n₀ ≤ n → A n * Ainv n = 1 := by
    intro n hn; dsimp [Ainv]; rw [dif_pos hn]; exact (Classical.choose_spec (hA_inv n hn)).1
  have hAinv_norm : ∀ n : ℕ, n₀ ≤ n → matL1Norm (Ainv n) ≤ (d : ℝ) + 1 := by
    intro n hn; dsimp [Ainv]; rw [dif_pos hn]; exact (Classical.choose_spec (hA_inv n hn)).2
  -- Uniform bound on `matL1Norm (v n j)` for `n ≥ n₀`.
  have hv_norm : ∀ n : ℕ, n₀ ≤ n → ∀ j : Fin d, matL1Norm (v n j) ≤ 2 * M_C := by
    intro n hn j
    have hM1 : matL1Norm (C ^ (n + j.val)) < 1 := lt_of_le_of_lt (hCn_half (n + j.val) (by omega)) (by norm_num)
    have happrox : matL1Norm (v n j + C ^ j.val) ≤
        matL1Norm (C ^ j.val) * (matL1Norm (C ^ (n + j.val)) / (1 - matL1Norm (C ^ (n + j.val)))) :=
      inv_pow_mul_logOneSubMat_approx hC_inv_l n j.val hM1
    have hq_half : matL1Norm (C ^ (n + j.val)) ≤ 1 / 2 := hCn_half (n + j.val) (by omega)
    have hdiv1 : matL1Norm (C ^ (n + j.val)) / (1 - matL1Norm (C ^ (n + j.val))) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h1 : v n j = (v n j + C ^ j.val) - C ^ j.val := by abel
    rw [h1]
    have hbd1 : matL1Norm (v n j + C ^ j.val) ≤ matL1Norm (C ^ j.val) := by
      simpa [mul_one] using happrox.trans (mul_le_mul_of_nonneg_left hdiv1 (matL1Norm_nonneg _))
    have hbd2 := matL1Norm_sub_le (v n j + C ^ j.val) (C ^ j.val)
    linarith [hMC_ge j]
  -- Define block recursion `W : ℕ → Matrix (Fin d) (Fin d) ℝ` and block coefficients `eb : ℕ → Fin d → ℤ`.
  let stepX : ℕ → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) := fun q W =>
    Ainv (n₀ + q * d) *ᵥ (fun i : Fin d => W i ⟨0, hd⟩)
  let stepE : ℕ → Matrix (Fin d) (Fin d) ℝ → (Fin d → ℤ) := fun q W j =>
    round (stepX q W j)
  let stepR : ℕ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun q W =>
    W - ∑ j : Fin d, (stepE q W j : ℝ) • v (n₀ + q * d) j
  let W : ℕ → Matrix (Fin d) (Fin d) ℝ := Nat.rec
    (C_inv ^ n₀ * Polynomial.aeval C b)
    (fun q Wq => C_inv ^ d * stepR q Wq)
  have hW_alg : ∀ q : ℕ, ∃ P : ℝ[X], W q = Polynomial.aeval C P := by
    intro q
    induction q with
    | zero =>
      refine ⟨p_inv ^ n₀ * b, ?_⟩
      simp [W, C_inv, map_mul, map_pow]
    | succ q ih =>
      rcases ih with ⟨Pq, hPq⟩
      have hsum_alg : ∃ Ps : ℝ[X], ∑ j : Fin d, (stepE q (W q) j : ℝ) • v (n₀ + q * d) j = Polynomial.aeval C Ps := by
        choose Pj hPj using fun j : Fin d => hv_alg (n₀ + q * d) (by omega) j
        refine ⟨∑ j : Fin d, Polynomial.C (stepE q (W q) j : ℝ) * Pj j, ?_⟩
        simp only [map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, Matrix.one_mul, hPj]
      rcases hsum_alg with ⟨Ps, hPs⟩
      refine ⟨p_inv ^ d * (Pq - Ps), ?_⟩
      change C_inv ^ d * (W q - ∑ j : Fin d, (stepE q (W q) j : ℝ) • v (n₀ + q * d) j) = _
      rw [hPs, hPq, map_mul, map_pow, map_sub]
  -- Check `W q = ∑ j, (stepX q (W q) j) • v (n₀ + q * d) j` (both are in `ℝ[C]` and have the same col 0!).
  have hW_expand : ∀ q : ℕ,
      W q = ∑ j : Fin d, (stepX q (W q) j) • v (n₀ + q * d) j := by
    intro q
    rcases hW_alg q with ⟨Pq, hPq⟩
    choose Pj hPj using fun j : Fin d => hv_alg (n₀ + q * d) (by omega) j
    have hrhs_alg : ∑ j : Fin d, (stepX q (W q) j) • v (n₀ + q * d) j =
        Polynomial.aeval C (∑ j : Fin d, Polynomial.C (stepX q (W q) j) * Pj j) := by
      simp only [map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, hPj]
    rw [hrhs_alg, hPq]
    refine aeval_companionMat_eq_of_col0_eq hd hg_mon hdeg fun i => ?_
    rw [← hPq, ← hrhs_alg]
    have hmul : (A (n₀ + q * d) *ᵥ stepX q (W q)) i = W q i ⟨0, hd⟩ := by
      dsimp [stepX]
      rw [Matrix.mulVec_mulVec, hAinv_mul (n₀ + q * d) (by omega), Matrix.one_mulVec]
    rw [← hmul]
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Uniform bound on `matL1Norm (stepR q (W q))` and hence on `matL1Norm (W q)` for `q ≥ 1`.
  let M_R : ℝ := (d : ℝ) * M_C
  have hR_norm : ∀ q : ℕ, matL1Norm (stepR q (W q)) ≤ M_R := by
    intro q
    have hR_eq : stepR q (W q) =
        ∑ j : Fin d, (stepX q (W q) j - (stepE q (W q) j : ℝ)) • v (n₀ + q * d) j := by
      dsimp only [stepR]
      conv_lhs => arg 1; rw [hW_expand q]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
    rw [hR_eq]
    calc matL1Norm (∑ j : Fin d, (stepX q (W q) j - (stepE q (W q) j : ℝ)) • v (n₀ + q * d) j)
        ≤ ∑ j : Fin d, matL1Norm ((stepX q (W q) j - (stepE q (W q) j : ℝ)) • v (n₀ + q * d) j) :=
          matL1Norm_sum_le _ _
      _ = ∑ j : Fin d, |stepX q (W q) j - (stepE q (W q) j : ℝ)| * matL1Norm (v (n₀ + q * d) j) := by
          refine Finset.sum_congr rfl fun j _ => matL1Norm_smul _ _
      _ ≤ ∑ _j : Fin d, (1 / 2) * (2 * M_C) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul (abs_sub_round _)
            (hv_norm (n₀ + q * d) (by omega) j) (matL1Norm_nonneg _) (by norm_num)
      _ = M_R := by simp [M_R]
  let M_W : ℝ := max (matL1Norm (W 0)) (matL1Norm (C_inv ^ d) * M_R)
  have hW_norm : ∀ q : ℕ, matL1Norm (W q) ≤ M_W := by
    intro q
    cases q with
    | zero => exact le_max_left _ _
    | succ q =>
      change matL1Norm (C_inv ^ d * stepR q (W q)) ≤ M_W
      exact ((matL1Norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hR_norm q) (matL1Norm_nonneg _))).trans (le_max_right _ _)
  -- Uniform bound on `|stepE q (W q) j|`.
  let E : ℝ := ((d : ℝ) + 1) * M_W + 1
  have hMW0 : 0 ≤ M_W := (matL1Norm_nonneg (W 0)).trans (le_max_left _ _)
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hE_bd : ∀ (q : ℕ) (j : Fin d), |(stepE q (W q) j : ℝ)| ≤ E := by
    intro q j
    have hx_bd : |stepX q (W q) j| ≤ ((d : ℝ) + 1) * M_W := by
      dsimp [stepX]
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ k : Fin d, Ainv (n₀ + q * d) j k * W q k ⟨0, hd⟩|
          ≤ ∑ k : Fin d, |Ainv (n₀ + q * d) j k| * |W q k ⟨0, hd⟩| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ => abs_mul _ _)
        _ ≤ ∑ k : Fin d, |Ainv (n₀ + q * d) j k| * M_W :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              ((abs_entry_le_matL1Norm (W q) k ⟨0, hd⟩).trans (hW_norm q)) (abs_nonneg _)
        _ = (∑ k : Fin d, |Ainv (n₀ + q * d) j k|) * M_W := (Finset.sum_mul _ _ _).symm
        _ ≤ matL1Norm (Ainv (n₀ + q * d)) * M_W :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun r : Fin d => ∑ c : Fin d, |Ainv (n₀ + q * d) r c|) (fun r _ => Finset.sum_nonneg fun c _ => abs_nonneg _) (Finset.mem_univ j))
              hMW0
        _ ≤ ((d : ℝ) + 1) * M_W := mul_le_mul_of_nonneg_right (hAinv_norm (n₀ + q * d) (by omega)) hMW0
    have hdiff : |(stepE q (W q) j : ℝ) - stepX q (W q) j| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round _
    have htri := abs_add_le ((stepE q (W q) j : ℝ) - stepX q (W q) j) (stepX q (W q) j)
    rw [sub_add_cancel] at htri
    dsimp [E]; linarith
  -- Define the global integer sequence `e : ℕ → ℤ`.
  let e : ℕ → ℤ := fun k =>
    if hk : k < n₀ then 0
    else stepE ((k - n₀) / d) (W ((k - n₀) / d)) ⟨(k - n₀) % d, Nat.mod_lt _ hd⟩
  have he_lt : ∀ k < n₀, e k = 0 := fun k hk => dif_pos hk
  have he_bd : ∀ k : ℕ, |(e k : ℝ)| ≤ E := by
    intro k
    by_cases hk : k < n₀
    · rw [he_lt k hk]; simp [hE0]
    · dsimp only [e]; rw [dif_neg hk]; exact hE_bd _ _
  have he_block : ∀ (q : ℕ) (j : Fin d), e (n₀ + q * d + j.val) = stepE q (W q) j := by
    intro q j
    dsimp only [e]
    rw [dif_neg (by omega)]
    have hsub : n₀ + q * d + j.val - n₀ = q * d + j.val := by omega
    have hdiv : (q * d + j.val) / d = q := by
      rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (q * d + j.val) % d = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [hsub, hdiv]
    congr 1; exact Fin.ext hmod
  -- Telescoping block identity: `aeval C b - ∑_{k < n₀ + Q*d} e k • logOneSubMat (C^k) = C^(n₀ + Q*d) * W Q`.
  have hC_inv_pow_r : ∀ m : ℕ, C ^ m * C_inv ^ m = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc C C_inv, hC_inv_r, Matrix.one_mul, ih]
  have htelescope : ∀ Q : ℕ,
      Polynomial.aeval C b - ∑ k ∈ Finset.range (n₀ + Q * d), (e k : ℝ) • logOneSubMat (C ^ k) =
      C ^ (n₀ + Q * d) * W Q := by
    intro Q
    induction Q with
    | zero =>
      simp only [zero_mul, add_zero]
      rw [Finset.sum_eq_zero (fun k hk => by rw [he_lt k (Finset.mem_range.mp hk), Int.cast_zero, zero_smul]),
        sub_zero]
      change Polynomial.aeval C b = C ^ n₀ * (C_inv ^ n₀ * Polynomial.aeval C b)
      rw [← Matrix.mul_assoc, hC_inv_pow_r n₀, Matrix.one_mul]
    | succ Q ih =>
      have hrange : n₀ + (Q + 1) * d = (n₀ + Q * d) + d := by ring
      rw [hrange, Finset.sum_range_add, sub_add_eq_sub_sub, ih]
      have hblock_sum : ∑ x ∈ Finset.range d, (e (n₀ + Q * d + x) : ℝ) • logOneSubMat (C ^ (n₀ + Q * d + x)) =
          C ^ (n₀ + Q * d) * ∑ j : Fin d, (stepE Q (W Q) j : ℝ) • v (n₀ + Q * d) j := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he_block Q j, Matrix.mul_smul]
        dsimp [v]
        rw [← Matrix.mul_assoc, hC_inv_pow_r (n₀ + Q * d), Matrix.one_mul]
      rw [hblock_sum, ← Matrix.mul_sub]
      change C ^ (n₀ + Q * d) * stepR Q (W Q) = C ^ (n₀ + Q * d + d) * (C_inv ^ d * stepR Q (W Q))
      symm; rw [pow_add, mul_assoc, ← mul_assoc (C ^ d), hC_inv_pow_r d, one_mul]
  -- Summability of `k ↦ e k * logOneSubMat (C^k) i j`, so the subsequence limit `Q → ∞` determines `HasSum`!
  have hs_entry : ∀ i j : Fin d, Summable (fun k : ℕ => (e k : ℝ) * logOneSubMat (C ^ k) i j) := by
    intro i j
    have hgeom : Summable (fun k : ℕ => E * (2 * K * ρ₁ ^ k)) := by
      simpa [mul_assoc] using (summable_geometric_of_lt_one (le_of_lt hρ₁0) hρ₁1).mul_left (E * (2 * K))
    refine Summable.of_norm_bounded_eventually_nat hgeom ?_
    filter_upwards [Filter.eventually_ge_atTop n₀] with k hk
    rw [Real.norm_eq_abs, abs_mul]
    have hM1 : matL1Norm (C ^ k) < 1 := lt_of_le_of_lt (hCn_half k hk) (by norm_num)
    have hlog_le : |logOneSubMat (C ^ k) i j| ≤ 2 * matL1Norm (C ^ k) := by
      have hgeom_k : Summable (fun m : ℕ => matL1Norm (C ^ k) ^ (m + 1)) := by
        have h := (summable_geometric_of_lt_one (matL1Norm_nonneg _) hM1).mul_left (matL1Norm (C ^ k))
        simpa [pow_succ'] using h
      have h1 : |logOneSubMat (C ^ k) i j| ≤ ∑' m : ℕ, matL1Norm (C ^ k) ^ (m + 1) := by
        dsimp [logOneSubMat]
        rw [abs_neg]
        calc |∑' m : ℕ, ((C ^ k) ^ (m + 1)) i j / (m + 1 : ℝ)|
            ≤ ∑' m : ℕ, |((C ^ k) ^ (m + 1)) i j / (m + 1 : ℝ)| :=
              by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_logOneSubMat_entry hM1 i j).norm
          _ ≤ ∑' m : ℕ, matL1Norm (C ^ k) ^ (m + 1) := by
              refine Summable.tsum_le_tsum (fun m => ?_) (summable_logOneSubMat_entry hM1 i j).abs hgeom_k
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
              exact (div_le_self (abs_nonneg _) (by linarith)).trans
                ((abs_entry_le_matL1Norm _ i j).trans (matL1Norm_pow_le _ (m + 1) (by omega)))
      have h2 : ∑' m : ℕ, matL1Norm (C ^ k) ^ (m + 1) =
          matL1Norm (C ^ k) / (1 - matL1Norm (C ^ k)) := by
        have h' : (fun m : ℕ => matL1Norm (C ^ k) ^ (m + 1)) = fun m => matL1Norm (C ^ k) * matL1Norm (C ^ k) ^ m := by
          ext m; rw [pow_succ']
        rw [h', tsum_mul_left, tsum_geometric_of_lt_one (matL1Norm_nonneg _) hM1, div_eq_mul_inv]
      have hhalf := hCn_half k hk
      rw [h2] at h1
      have h3 : matL1Norm (C ^ k) / (1 - matL1Norm (C ^ k)) ≤ 2 * matL1Norm (C ^ k) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [matL1Norm_nonneg (C ^ k)]
      exact h1.trans h3
    calc |(e k : ℝ)| * |logOneSubMat (C ^ k) i j|
        ≤ E * (2 * matL1Norm (C ^ k)) := mul_le_mul (he_bd k) hlog_le (abs_nonneg _) hE0
      _ ≤ E * (2 * (K * ρ₁ ^ k)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC_decay k) (by norm_num)) hE0
      _ = E * (2 * K * ρ₁ ^ k) := by ring
  refine ⟨n₀, E, e, hn₀_N, hE0, he_lt, he_bd, hCn_half, fun i j => ?_⟩
  have hhas := (hs_entry i j).hasSum
  suffices htsum : ∑' k : ℕ, (e k : ℝ) * logOneSubMat (C ^ k) i j = (Polynomial.aeval C b) i j by
    rwa [← htsum]
  have hsubseq : Filter.Tendsto (fun Q : ℕ => ∑ k ∈ Finset.range (n₀ + Q * d), (e k : ℝ) * logOneSubMat (C ^ k) i j)
      Filter.atTop (nhds (∑' k : ℕ, (e k : ℝ) * logOneSubMat (C ^ k) i j)) := by
    refine hhas.tendsto_sum_nat.comp ?_
    exact Filter.tendsto_atTop_atTop.mpr fun M => ⟨M, fun Q hQ => by nlinarith⟩
  have hsubseq2 : Filter.Tendsto (fun Q : ℕ => ∑ k ∈ Finset.range (n₀ + Q * d), (e k : ℝ) * logOneSubMat (C ^ k) i j)
      Filter.atTop (nhds ((Polynomial.aeval C b) i j)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hlim_rem : Filter.Tendsto (fun Q : ℕ => K * ρ₁ ^ (n₀ + Q * d) * M_W) Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun Q : ℕ => ρ₁ ^ (n₀ + Q * d)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ₁0) hρ₁1).comp
          (Filter.tendsto_atTop_atTop.mpr fun M => ⟨M, fun Q hQ => by nlinarith⟩)
      simpa using (hpow.const_mul K).mul_const M_W
    rcases (Metric.tendsto_atTop.mp hlim_rem) δ hδ with ⟨Q₀, hQ₀⟩
    refine ⟨Q₀, fun Q hQ => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hdiff := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) (htelescope Q)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hdiff
    rw [hdiff]
    have hbound : |(C ^ (n₀ + Q * d) * W Q) i j| ≤ K * ρ₁ ^ (n₀ + Q * d) * M_W :=
      ((abs_entry_le_matL1Norm _ i j).trans (matL1Norm_mul_le _ _)).trans
        (mul_le_mul (hC_decay _) (hW_norm Q) (matL1Norm_nonneg _)
          (mul_nonneg hK0 (pow_nonneg (le_of_lt hρ₁0) _)))
    have hlt := hQ₀ Q hQ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hbound hlt
  exact tendsto_nhds_unique hsubseq hsubseq2

/-! ### Part 5: Lemma 3.2 (`lemma_3_2_integer_unit_interpolation`) -/

/-- Helper: Taylor coefficient `n` of `evalDisk u` at `0` equals `n! * coeff n u`. -/
lemma iteratedDeriv_evalDisk_zero {r : ℝ} {S : Subring ℝ} (u : DiskRing r S) (n : ℕ) :
    iteratedDeriv n (evalDisk u) 0 = (n.factorial : ℂ) * ((PowerSeries.coeff n u.val : S) : ℂ) := by
  rcases u.property with ⟨R, hR, hwn⟩
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right r 0) hR
  have hps := evalDisk_hasFPowerSeriesOnBall u hR0 hwn
  have hfs := hps.factorial_smul (n := n) (1 : ℂ)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, one_mul, smul_eq_mul,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfs
  simpa [diskFMSeries] using hfs.symm

/-- **Lemma 3.2 (`lem:integer-unit-interpolation`, exact open-unit-disk statement)**:
Given a monic real polynomial `g` whose complex roots all lie in `0 < ‖z‖ < 1`, a real polynomial
`h` nonzero at every complex root of `g` and strictly positive at every real root of `g`, and
`N ≥ 1`, there exists a single holomorphic zero-free function `U : ℂ → ℂ` on the ENTIRE open unit
disk `Metric.ball 0 1` with integer Taylor series `c : PowerSeries ℤ` at zero such that:
1. `DifferentiableOn ℂ U (Metric.ball 0 1)` and `∀ w ∈ Metric.ball 0 1, U w ≠ 0`,
2. `∀ w ∈ Metric.ball 0 1, HasSum (fun n => (PowerSeries.coeff n c : ℂ) * w ^ n) (U w)`,
3. `c.constantCoeff = 1` and `∀ 1 ≤ j < N, coeff j c = 0` (`U = 1 + O(t^N)`),
4. `U` matches `h` to order `g_ℂ.rootMultiplicity z` at every complex root `z` of `g`. -/
lemma lemma_3_2_integer_unit_interpolation_openUnitDisk
    {g h : ℝ[X]} (hg_mon : g.Monic)
    (hroots_lt1 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1)
    (hroots_ne0 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ≠ 0)
    (hh_ne : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → (h.map Complex.ofRealHom).eval z ≠ 0)
    (hh_pos : ∀ x : ℝ, g.IsRoot x → 0 < h.eval x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (U : ℂ → ℂ) (c : PowerSeries ℤ),
      DifferentiableOn ℂ U (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, U w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n) (U w)) ∧
      PowerSeries.constantCoeff c = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j c = 0) ∧
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => U w - (h.map Complex.ofRealHom).eval w) z) := by
  by_cases hg0 : g.natDegree = 0
  · refine ⟨fun _ => 1, 1, differentiableOn_const 1, fun _ _ => one_ne_zero,
      fun w _ => ?_, by simp, fun j hj1 _ => ?_, fun z hz => ?_⟩
    · have h0 : (fun n : ℕ => ((PowerSeries.coeff n (1 : PowerSeries ℤ) : ℤ) : ℂ) * w ^ n) =
          fun n => if n = 0 then (1 : ℂ) else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [hn, PowerSeries.coeff_one]
      rw [h0]
      simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    · rw [PowerSeries.coeff_one, if_neg (by omega)]
    · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg_mon hg0
      rw [hg1, Polynomial.map_one] at hz; simp [Polynomial.IsRoot] at hz
  · let r : ℝ := 1 / 2
    have hr0 : 0 < r := by norm_num
    have hr1 : r < 1 := by norm_num
    let d := g.natDegree
    have hd : 1 ≤ d := by omega
    -- Step 1: Real polynomial logarithm `b` of `h` modulo `g`.
    rcases exists_real_poly_log d g h le_rfl hg_mon hh_ne hh_pos with ⟨b, hb_log⟩
    -- Step 2: Block rounding representation `aeval C b = ∑' k, e k • logOneSubMat (C^k)`.
    rcases companionMat_block_rounding hd hg_mon rfl hroots_lt1 hroots_ne0 b N hN with
      ⟨n₀, E, e, hn₀_N, hE0, he_lt, he_bd, hCn_half, hC_sum⟩
    let C := companionMat (d := d) g
    -- Step 3: Holomorphic function `L(w) = ∑' k, e k * logOneSubC (w^k)` and `U(w) = exp (L w)` on `ball 0 1`.
    let L : ℂ → ℂ := fun w => ∑' k : ℕ, (e k : ℂ) * logOneSubC (w ^ k)
    let U : ℂ → ℂ := fun w => Complex.exp (L w)
    have hL_summable : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 →
        Summable (fun k : ℕ => E * (ρ ^ k / (1 - ρ))) := by
      intro ρ hρ0 hρ1
      exact ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (E * (1 - ρ)⁻¹)).congr fun k => by ring
    have hL_term_le : ∀ {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) {w : ℂ}, ‖w‖ ≤ ρ →
        ‖(e k : ℂ) * logOneSubC (w ^ k)‖ ≤ E * (ρ ^ k / (1 - ρ)) := by
      intro ρ hρ0 hρ1 k w hw
      by_cases hk0 : k = 0
      · subst hk0
        have he0 : e 0 = 0 := he_lt 0 (by omega)
        rw [he0, Int.cast_zero, zero_mul, norm_zero]
        have : 0 < 1 - ρ := by linarith
        positivity
      · have hw1 : ‖w ^ k‖ < 1 := by
          rw [norm_pow]
          exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hw k)
            (pow_lt_one₀ hρ0 hρ1 hk0)
        have hwk_le : ‖w ^ k‖ ≤ ρ ^ k := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg w) hw k
        have hwk_le_ρ : ‖w ^ k‖ ≤ ρ := hwk_le.trans (pow_le_of_le_one hρ0 (le_of_lt hρ1) hk0)
        rw [norm_mul, Complex.norm_intCast]
        have hlog : ‖logOneSubC (w ^ k)‖ ≤ ρ ^ k / (1 - ρ) :=
          (norm_logOneSubC_le hw1).trans
            (div_le_div₀ (pow_nonneg hρ0 k) hwk_le (by linarith) (by linarith))
        exact mul_le_mul (he_bd k) hlog (norm_nonneg _) hE0
    have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) := by
      intro z hz
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      let ρ : ℝ := (‖z‖ + 1) / 2
      have hρ0 : 0 ≤ ρ := by positivity
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      have hzρ : z ∈ Metric.ball (0 : ℂ) ρ := by rw [Metric.mem_ball, dist_zero_right]; dsimp [ρ]; linarith
      have hdiff_ρ : DifferentiableOn ℂ L (Metric.ball 0 ρ) := by
        refine Complex.differentiableOn_tsum_of_summable_norm (hL_summable hρ0 hρ1) (fun k => ?_)
          Metric.isOpen_ball (fun k w hw => hL_term_le hρ0 hρ1 k (le_of_lt (by simpa [Metric.mem_ball] using hw)))
        by_cases hk0 : k = 0
        · subst hk0; rw [he_lt 0 (by omega)]; simp [differentiableOn_const]
        · refine (differentiableOn_const _).mul (differentiableOn_logOneSubC.comp
            (differentiable_pow k).differentiableOn fun w hw => ?_)
          rw [Metric.mem_ball, dist_zero_right, norm_pow]
          have hwρ : ‖w‖ ≤ ρ := le_of_lt (by simpa [Metric.mem_ball] using hw)
          exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwρ k) (pow_lt_one₀ hρ0 hρ1 hk0)
      exact (hdiff_ρ.differentiableAt (Metric.isOpen_ball.mem_nhds hzρ)).differentiableWithinAt
    have hU_diff : DifferentiableOn ℂ U (Metric.ball 0 1) := hL_diff.cexp
    -- Step 4: Match jets of `L` with `b` at every root `z` of `g_ℂ` via double truncation `P_M`.
    let P_M : ℕ → ℝ[X] := fun M =>
      ∑ k ∈ Finset.range (M + 1), Polynomial.C (e k : ℝ) *
        (- ∑ p ∈ Finset.range (M + 1), Polynomial.C (((p + 1 : ℝ)⁻¹)) * (Polynomial.X ^ k) ^ (p + 1))
    have hPM_unif : TendstoLocallyUniformlyOn
        (fun M w => ((P_M M).map Complex.ofRealHom).eval w) L Filter.atTop (Metric.ball 0 1) := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
      intro K hK_sub hK_comp
      -- Compact `K ⊆ ball 0 1` lies in `closedBall 0 ρ` for some `ρ < 1`.
      have hρ_ex : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ ρ := by
        by_cases hKn : K.Nonempty
        · rcases hK_comp.exists_isMaxOn hKn continuous_norm.continuousOn with ⟨w₀, hw₀, hmax⟩
          have hw₀1 : ‖w₀‖ < 1 := by simpa [Metric.mem_ball] using hK_sub hw₀
          exact ⟨‖w₀‖, norm_nonneg w₀, hw₀1, fun w hw => hmax hw⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hKn; subst hKn
          exact ⟨0, le_rfl, zero_lt_one, fun _ h => False.elim h⟩
      rcases hρ_ex with ⟨ρ, hρ0, hρ1, hKρ⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      -- Bound `‖L w - P_M(w)‖ ≤ ∑_{k > M} E * ρ^k / (1 - ρ) + (M + 1) * E * ρ^(M + 1) / (1 - ρ) → 0`.
      have hlim_tail : Filter.Tendsto (fun M : ℕ =>
          (∑' k : ℕ, if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) +
          ((M + 1 : ℕ) : ℝ) * E * (ρ ^ (M + 1) / (1 - ρ))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun M : ℕ =>
            ∑' k : ℕ, if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) Filter.atTop (nhds 0) := by
          have hs := hL_summable hρ0 hρ1
          have hsub : Filter.Tendsto (fun M : ℕ =>
              (∑' k : ℕ, E * (ρ ^ k / (1 - ρ))) - ∑ k ∈ Finset.range (M + 1), E * (ρ ^ k / (1 - ρ)))
              Filter.atTop (nhds 0) := by
            have := ((tendsto_const_nhds (x := ∑' k : ℕ, E * (ρ ^ k / (1 - ρ)))).sub (hs.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)))
            simpa [sub_self] using this
          refine hsub.congr fun M => ?_
          have hsplit := hs.sum_add_tsum_nat_add (M + 1)
          have htail_eq : ∑' k : ℕ, (if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) =
              ∑' j : ℕ, E * (ρ ^ (j + (M + 1)) / (1 - ρ)) := by
            have hs_if : Summable (fun k : ℕ => if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) :=
              hs.of_nonneg_of_le
                (fun k => if hk : k ≤ M then by simp [hk] else by simp only [hk, ↓reduceIte]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 k) (sub_nonneg.mpr (le_of_lt hρ1))))
                (fun k => if hk : k ≤ M then by simp only [hk, ↓reduceIte]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 k) (sub_nonneg.mpr (le_of_lt hρ1))) else by simp [hk])
            have htot := hs_if.sum_add_tsum_nat_add (M + 1)
            rw [Finset.sum_eq_zero (fun k hk => if_pos (by have := Finset.mem_range.mp hk; omega)), zero_add] at htot
            rw [← htot]
            congr 1; ext j; rw [if_neg (by omega)]
          rw [htail_eq]; linarith
        have h2 : Filter.Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) * E * (ρ ^ (M + 1) / (1 - ρ)))
            Filter.atTop (nhds 0) := by
          have hnp := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := ρ) hρ0 hρ1
          have hcomp : Filter.Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) * ρ ^ (M + 1)) Filter.atTop (nhds 0) :=
            (hnp.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M => by simp
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hcomp.mul_const (E / (1 - ρ))
        simpa using h1.add h2
      rcases (Metric.tendsto_atTop.mp hlim_tail) ε hε with ⟨M₀, hM₀⟩
      refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM w hw => ?_⟩
      have hwρ : ‖w‖ ≤ ρ := hKρ w hw
      rw [dist_eq_norm]
      -- Compare `L w` and `P_M(w)`.
      have hLs : Summable (fun k : ℕ => (e k : ℂ) * logOneSubC (w ^ k)) :=
        Summable.of_norm_bounded (hL_summable hρ0 hρ1) fun k => hL_term_le hρ0 hρ1 k hwρ
      have hL_split := hLs.sum_add_tsum_nat_add (M + 1)
      have hPM_val : ((P_M M).map Complex.ofRealHom).eval w =
          ∑ k ∈ Finset.range (M + 1), (e k : ℂ) *
            (- ∑ p ∈ Finset.range (M + 1), (w ^ k) ^ (p + 1) / (p + 1 : ℂ)) := by
        simp only [P_M, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Complex.ofRealHom_eq_coe, Complex.ofReal_intCast, Complex.ofReal_inv, Complex.ofReal_add,
          Complex.ofReal_natCast, Complex.ofReal_one, div_eq_inv_mul]
      have hdiff_eq : L w - ((P_M M).map Complex.ofRealHom).eval w =
          (∑' j : ℕ, (e (j + (M + 1)) : ℂ) * logOneSubC (w ^ (j + (M + 1)))) +
          ∑ k ∈ Finset.range (M + 1), (e k : ℂ) *
            (logOneSubC (w ^ k) - (- ∑ p ∈ Finset.range (M + 1), (w ^ k) ^ (p + 1) / (p + 1 : ℂ))) := by
        dsimp [L]; rw [← hL_split, hPM_val, add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
        congr 1; refine Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
      rw [hdiff_eq]
      have htail1 : ‖∑' j : ℕ, (e (j + (M + 1)) : ℂ) * logOneSubC (w ^ (j + (M + 1)))‖ ≤
          ∑' k : ℕ, if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ)) := by
        have htsum_eq : ∑' k : ℕ, (if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) =
            ∑' j : ℕ, E * (ρ ^ (j + (M + 1)) / (1 - ρ)) := by
          have hs := hL_summable hρ0 hρ1
          have hs_if : Summable (fun k : ℕ => if k ≤ M then (0 : ℝ) else E * (ρ ^ k / (1 - ρ))) :=
            hs.of_nonneg_of_le
              (fun k => if hk : k ≤ M then by simp [hk] else by simp only [hk, ↓reduceIte]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 k) (sub_nonneg.mpr (le_of_lt hρ1))))
              (fun k => if hk : k ≤ M then by simp only [hk, ↓reduceIte]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 k) (sub_nonneg.mpr (le_of_lt hρ1))) else by simp [hk])
          have htot := hs_if.sum_add_tsum_nat_add (M + 1)
          rw [Finset.sum_eq_zero (fun k hk => if_pos (by have := Finset.mem_range.mp hk; omega)), zero_add] at htot
          rw [← htot]; congr 1; ext j; rw [if_neg (by omega)]
        rw [htsum_eq]
        have hsj : Summable (fun j : ℕ => E * (ρ ^ (j + (M + 1)) / (1 - ρ))) :=
          (hL_summable hρ0 hρ1).comp_injective (add_left_injective (M + 1))
        have hsj_w : Summable (fun j : ℕ => ‖(e (j + (M + 1)) : ℂ) * logOneSubC (w ^ (j + (M + 1)))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun j => hL_term_le hρ0 hρ1 (j + (M + 1)) hwρ) hsj
        exact (norm_tsum_le_tsum_norm hsj_w).trans
          (Summable.tsum_le_tsum (fun j => hL_term_le hρ0 hρ1 (j + (M + 1)) hwρ) hsj_w hsj)
      have htail2 : ‖∑ k ∈ Finset.range (M + 1), (e k : ℂ) *
            (logOneSubC (w ^ k) - (- ∑ p ∈ Finset.range (M + 1), (w ^ k) ^ (p + 1) / (p + 1 : ℂ)))‖ ≤
          ((M + 1 : ℕ) : ℝ) * E * (ρ ^ (M + 1) / (1 - ρ)) := by
        calc _ ≤ ∑ k ∈ Finset.range (M + 1), ‖(e k : ℂ) *
              (logOneSubC (w ^ k) - (- ∑ p ∈ Finset.range (M + 1), (w ^ k) ^ (p + 1) / (p + 1 : ℂ)))‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range (M + 1), E * (ρ ^ (M + 1) / (1 - ρ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk0 : k = 0
            · subst hk0; rw [he_lt 0 (by omega)]; simp
              exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 _) (by linarith))
            · have hwk1 : ‖w ^ k‖ < 1 := by
                rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwρ k) (pow_lt_one₀ hρ0 hρ1 hk0)
              have hwk_le : ‖w ^ k‖ ≤ ρ := by
                rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg w) hwρ k).trans (pow_le_of_le_one hρ0 (le_of_lt hρ1) hk0)
              have hsub_log : logOneSubC (w ^ k) - (- ∑ p ∈ Finset.range (M + 1), (w ^ k) ^ (p + 1) / (p + 1 : ℂ)) =
                  - ∑' j : ℕ, (w ^ k) ^ (j + (M + 1) + 1) / ((j + (M + 1) : ℕ) + 1 : ℂ) := by
                dsimp [logOneSubC]
                rw [← (summable_logOneSubC_terms hwk1).sum_add_tsum_nat_add (M + 1)]
                ring
              rw [norm_mul, Complex.norm_intCast, hsub_log, norm_neg]
              have hgeom_p : Summable (fun j : ℕ => ρ ^ (j + (M + 1) + 1)) := by
                have h := (summable_geometric_of_lt_one hρ0 hρ1).mul_left (ρ ^ (M + 2))
                exact h.congr fun j => by rw [← pow_add]; congr 1; omega
              have hnorm_p : ‖∑' j : ℕ, (w ^ k) ^ (j + (M + 1) + 1) / ((j + (M + 1) : ℕ) + 1 : ℂ)‖ ≤
                  ρ ^ (M + 1) / (1 - ρ) := by
                have hs_p : Summable (fun j : ℕ => ‖(w ^ k) ^ (j + (M + 1) + 1) / ((j + (M + 1) : ℕ) + 1 : ℂ)‖) := by
                  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hgeom_p
                  rw [norm_div, norm_pow]
                  have h1 : (1 : ℝ) ≤ ‖((j + (M + 1) : ℕ) + 1 : ℂ)‖ := by
                    have : (((j + (M + 1) + 1 : ℕ) : ℂ)) = ((j + (M + 1) : ℕ) + 1 : ℂ) := by push_cast; rfl
                    rw [← this, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos _
                  exact (div_le_self (pow_nonneg (norm_nonneg _) _) h1).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hwk_le _)
                calc _ ≤ ∑' j : ℕ, ‖(w ^ k) ^ (j + (M + 1) + 1) / ((j + (M + 1) : ℕ) + 1 : ℂ)‖ :=
                      norm_tsum_le_tsum_norm hs_p
                  _ ≤ ∑' j : ℕ, ρ ^ (j + (M + 1) + 1) := by
                      refine Summable.tsum_le_tsum (fun j => ?_) hs_p hgeom_p
                      rw [norm_div, norm_pow]
                      have h1 : (1 : ℝ) ≤ ‖((j + (M + 1) : ℕ) + 1 : ℂ)‖ := by
                        have : (((j + (M + 1) + 1 : ℕ) : ℂ)) = ((j + (M + 1) : ℕ) + 1 : ℂ) := by push_cast; rfl
                        rw [← this, Complex.norm_natCast]; exact_mod_cast Nat.succ_pos _
                      exact (div_le_self (pow_nonneg (norm_nonneg _) _) h1).trans
                        (pow_le_pow_left₀ (norm_nonneg _) hwk_le _)
                  _ = ρ ^ (M + 2) / (1 - ρ) := by
                      have h1 : (fun j : ℕ => ρ ^ (j + (M + 1) + 1)) = fun j => ρ ^ (M + 2) * ρ ^ j := by
                        ext j; rw [← pow_add]; congr 1; omega
                      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
                  _ ≤ ρ ^ (M + 1) / (1 - ρ) := by
                      refine div_le_div_of_nonneg_right ?_ (by linarith)
                      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ0 _) (le_of_lt hρ1)
              exact mul_le_mul (he_bd k) hnorm_p (norm_nonneg _) hE0
          _ = ((M + 1 : ℕ) : ℝ) * E * (ρ ^ (M + 1) / (1 - ρ)) := by simp [mul_assoc]
      have hlt := hM₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        refine add_nonneg (tsum_nonneg fun k => if hk : k ≤ M then by simp [hk] else by simp only [hk, ↓reduceIte]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg hρ0 k) (sub_nonneg.mpr (le_of_lt hρ1))))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hE0) (div_nonneg (pow_nonneg hρ0 _) (by linarith))))] at hlt
      exact (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add htail1 htail2) hlt)
    -- Also `aeval C (P_M M) → aeval C b` entrywise as `M → ∞`!
    have hPM_mat_lim : ∀ i j : Fin d,
        Filter.Tendsto (fun M : ℕ => (Polynomial.aeval C (P_M M)) i j)
          Filter.atTop (nhds ((Polynomial.aeval C b) i j)) := by
      intro i j
      -- `aeval C (P_M M) i j - ∑_{k ≤ M} e k * logOneSubMat (C^k) i j → 0` and `∑_{k ≤ M} → aeval C b i j`.
      have hsum_lim : Filter.Tendsto (fun M : ℕ =>
          ∑ k ∈ Finset.range (M + 1), (e k : ℝ) * logOneSubMat (C ^ k) i j)
          Filter.atTop (nhds ((Polynomial.aeval C b) i j)) :=
        (hC_sum i j).tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hdiff_lim : Filter.Tendsto (fun M : ℕ =>
          (Polynomial.aeval C (P_M M)) i j -
            ∑ k ∈ Finset.range (M + 1), (e k : ℝ) * logOneSubMat (C ^ k) i j)
          Filter.atTop (nhds 0) := by
        have hdom : Filter.Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) * E * (2 * (1 / 2 : ℝ) ^ (M + 2)))
            Filter.atTop (nhds 0) := by
          have hnp := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
          have hcomp : Filter.Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) Filter.atTop (nhds 0) :=
            (hnp.comp (Filter.tendsto_add_atTop_nat 1)).congr fun M => by simp
          have h1 : (fun M : ℕ => ((M + 1 : ℕ) : ℝ) * E * (2 * (1 / 2 : ℝ) ^ (M + 2))) =
              fun M => (((M + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (M + 1)) * E := by
            ext M; rw [pow_succ]; ring
          rw [h1]; simpa using hcomp.mul_const E
        refine squeeze_zero_norm' ?_ hdom
        refine Filter.eventually_atTop.mpr ⟨n₀, fun M _ => ?_⟩
        rw [Real.norm_eq_abs]
        have hPM_ij : (Polynomial.aeval C (P_M M)) i j =
            ∑ k ∈ Finset.range (M + 1), (e k : ℝ) *
              (- ∑ p ∈ Finset.range (M + 1), (((C ^ k) ^ (p + 1)) i j) / (p + 1 : ℝ)) := by
          simp only [P_M, map_sum, map_mul, map_neg, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            map_pow, Polynomial.aeval_X, Matrix.sum_apply, Matrix.smul_mul, Matrix.one_mul,
            Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, div_eq_inv_mul]
        rw [hPM_ij, ← Finset.sum_sub_distrib]
        calc |∑ k ∈ Finset.range (M + 1), ((e k : ℝ) * (- ∑ p ∈ Finset.range (M + 1), (((C ^ k) ^ (p + 1)) i j) / (p + 1 : ℝ)) -
              (e k : ℝ) * logOneSubMat (C ^ k) i j)|
            ≤ ∑ k ∈ Finset.range (M + 1), |(e k : ℝ) * (- ∑ p ∈ Finset.range (M + 1), (((C ^ k) ^ (p + 1)) i j) / (p + 1 : ℝ)) -
              (e k : ℝ) * logOneSubMat (C ^ k) i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (M + 1), E * (2 * (1 / 2 : ℝ) ^ (M + 2)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            by_cases hk : k < n₀
            · rw [he_lt k hk]; simp; positivity
            · have hkge : n₀ ≤ k := by omega
              have hMk_half : matL1Norm (C ^ k) ≤ 1 / 2 := hCn_half k hkge
              have hMk1 : matL1Norm (C ^ k) < 1 := lt_of_le_of_lt hMk_half (by norm_num)
              have hsub : (e k : ℝ) * (- ∑ p ∈ Finset.range (M + 1), (((C ^ k) ^ (p + 1)) i j) / (p + 1 : ℝ)) -
                  (e k : ℝ) * logOneSubMat (C ^ k) i j =
                  (e k : ℝ) * ∑' p : ℕ, (((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ) := by
                dsimp [logOneSubMat]
                rw [← (summable_logOneSubMat_entry hMk1 i j).sum_add_tsum_nat_add (M + 1)]
                ring
              rw [hsub, abs_mul]
              have hgeom_p : Summable (fun p : ℕ => (1 / 2 : ℝ) ^ (p + (M + 1) + 1)) := by
                have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ (M + 2))
                exact h.congr fun p => by rw [← pow_add]; congr 1; omega
              have hterm_le_p : ∀ p : ℕ,
                  |(((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ)| ≤
                    (1 / 2 : ℝ) ^ (p + (M + 1) + 1) := by
                intro p
                have hden1 : (1 : ℝ) ≤ ((p + (M + 1) : ℕ) + 1 : ℝ) := by
                  have : (0 : ℝ) ≤ ((p + (M + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
                  linarith
                rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < ((p + (M + 1) : ℕ) + 1 : ℝ))]
                exact (div_le_self (abs_nonneg _) hden1).trans
                  (((abs_entry_le_matL1Norm _ i j).trans (matL1Norm_pow_le _ _ (by omega))).trans
                    (pow_le_pow_left₀ (matL1Norm_nonneg _) hMk_half _))
              have hs_p : Summable (fun p : ℕ => |(((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ)|) :=
                Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le_p hgeom_p
              have htail_bd : |∑' p : ℕ, (((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ)| ≤
                  2 * (1 / 2 : ℝ) ^ (M + 2) := by
                have hs_p_norm : Summable (fun p : ℕ => ‖(((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ)‖) := by
                  simpa only [Real.norm_eq_abs] using hs_p
                calc _ ≤ ∑' p : ℕ, |(((C ^ k) ^ (p + (M + 1) + 1)) i j) / ((p + (M + 1) : ℕ) + 1 : ℝ)| := by
                      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_p_norm
                  _ ≤ ∑' p : ℕ, (1 / 2 : ℝ) ^ (p + (M + 1) + 1) :=
                      Summable.tsum_le_tsum hterm_le_p hs_p hgeom_p
                  _ = 2 * (1 / 2 : ℝ) ^ (M + 2) := by
                      have h1 : (fun p : ℕ => (1 / 2 : ℝ) ^ (p + (M + 1) + 1)) =
                          fun p => (1 / 2 : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ p := by
                        ext p; rw [← pow_add]; congr 1; omega
                      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                      ring
              exact mul_le_mul (he_bd k) htail_bd (abs_nonneg _) hE0
          _ = ((M + 1 : ℕ) : ℝ) * E * (2 * (1 / 2 : ℝ) ^ (M + 2)) := by simp [mul_assoc]
      have hadd := hdiff_lim.add hsum_lim
      simpa using hadd
    -- Therefore, at every root `z` of `g_ℂ`, `iteratedDeriv j L z = iteratedDeriv j (eval · b_ℂ) z` for all `j < m`!
    have hL_matches_b : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => L w - (b.map Complex.ofRealHom).eval w) z := by
      intro z hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hroots_lt1 z hz
      have hL_an : AnalyticAt ℂ L z :=
        (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hL_diff z hz1
      have hb_an : AnalyticAt ℂ (fun w => (b.map Complex.ofRealHom).eval w) z :=
        (poly_analyticAt_eval (b.map Complex.ofRealHom) z)
      have hLb_an : AnalyticAt ℂ (fun w => L w - (b.map Complex.ofRealHom).eval w) z := hL_an.sub hb_an
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hLb_an]
      intro j hj
      have hsub_d : iteratedDeriv j (fun w => L w - (b.map Complex.ofRealHom).eval w) z =
          iteratedDeriv j L z - iteratedDeriv j (fun w => (b.map Complex.ofRealHom).eval w) z :=
        iteratedDeriv_fun_sub (hL_an.contDiffAt.of_le (by exact_mod_cast le_top))
          (hb_an.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [hsub_d, sub_eq_zero]
      -- Limit 1: `iteratedDeriv j (eval · (P_M M)_ℂ) z → iteratedDeriv j L z`.
      have hlim1 : Filter.Tendsto
          (fun M : ℕ => iteratedDeriv j (fun w => ((P_M M).map Complex.ofRealHom).eval w) z)
          Filter.atTop (nhds (iteratedDeriv j L z)) :=
        (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hPM_unif
          (Filter.Eventually.of_forall fun M => ((P_M M).map Complex.ofRealHom).differentiable.differentiableOn) j).tendsto_at hz1
      -- For every polynomial `P : ℝ[X]`, `iteratedDeriv j (eval · P_ℂ) z = iteratedDeriv j (eval · (remPoly (aeval C P))_ℂ) z`.
      have hrem_deriv : ∀ P : ℝ[X],
          iteratedDeriv j (fun w => (P.map Complex.ofRealHom).eval w) z =
          iteratedDeriv j (fun w => ((remPoly hd (Polynomial.aeval C P)).map Complex.ofRealHom).eval w) z := by
        intro P
        rw [remPoly_aeval_companionMat hd hg_mon rfl P]
        have hdvd : (Polynomial.X - Polynomial.C z) ^ (g.map Complex.ofRealHom).rootMultiplicity z ∣
            (P.map Complex.ofRealHom - (P %ₘ g).map Complex.ofRealHom) := by
          rw [← Polynomial.map_sub]
          have hsub_eq : P - P %ₘ g = g * (P /ₘ g) := by
            have := Polynomial.modByMonic_add_div P g
            linear_combination -this
          rw [hsub_eq, Polynomial.map_mul]
          exact dvd_mul_of_dvd_left (Polynomial.pow_rootMultiplicity_dvd _ z) _
        have hord := natCast_le_analyticOrderAt_eval_of_pow_dvd hdvd
        have hsub_eval : (fun w => (P.map Complex.ofRealHom - (P %ₘ g).map Complex.ofRealHom).eval w) =
            fun w => (P.map Complex.ofRealHom).eval w - ((P %ₘ g).map Complex.ofRealHom).eval w := by
          ext w; simp [Polynomial.eval_sub]
        have hP_sub_an : AnalyticAt ℂ
            (fun w => (P.map Complex.ofRealHom).eval w - ((P %ₘ g).map Complex.ofRealHom).eval w) z :=
          (poly_analyticAt_eval (P.map Complex.ofRealHom) z).sub (poly_analyticAt_eval ((P %ₘ g).map Complex.ofRealHom) z)
        rw [hsub_eval, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hP_sub_an] at hord
        have h0 := hord j hj
        rw [iteratedDeriv_fun_sub ((poly_analyticAt_eval (P.map Complex.ofRealHom) z) |>.contDiffAt.of_le le_top)
          ((poly_analyticAt_eval ((P %ₘ g).map Complex.ofRealHom) z).contDiffAt.of_le (by exact_mod_cast le_top))] at h0
        exact sub_eq_zero.mp h0
      -- Express `iteratedDeriv j (eval · (remPoly M)_ℂ) z` as a finite linear combination of `M r 0`!
      have hlin_rem : ∀ M : Matrix (Fin d) (Fin d) ℝ,
          iteratedDeriv j (fun w => ((remPoly hd M).map Complex.ofRealHom).eval w) z =
          ∑ r : Fin d, ((M r ⟨0, hd⟩ : ℝ) : ℂ) * iteratedDeriv j (fun w : ℂ => w ^ r.val) z := by
        intro M
        have hev : (fun w => ((remPoly hd M).map Complex.ofRealHom).eval w) =
            fun w => ∑ r : Fin d, ((M r ⟨0, hd⟩ : ℝ) : ℂ) * w ^ r.val := by
          ext w; simp [remPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
        rw [hev]
        have hsum_d : iteratedDeriv j (fun w : ℂ => ∑ r : Fin d, ((M r ⟨0, hd⟩ : ℝ) : ℂ) * w ^ r.val) z =
            ∑ r : Fin d, iteratedDeriv j (fun w : ℂ => ((M r ⟨0, hd⟩ : ℝ) : ℂ) * w ^ r.val) z := by
          clear hlim1 hrem_deriv hL_an hb_an
          induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
          | empty => simp
          | cons a s has ih =>
            simp only [Finset.sum_cons]
            have h1 : ContDiffAt ℂ (j : ℕ∞) (fun w : ℂ => ((M a ⟨0, hd⟩ : ℝ) : ℂ) * w ^ a.val) z :=
              (contDiff_const.mul (contDiff_id.pow a.val)).contDiffAt.of_le le_top
            have h2 : ContDiffAt ℂ (j : ℕ∞) (fun w : ℂ => ∑ x ∈ s, ((M x ⟨0, hd⟩ : ℝ) : ℂ) * w ^ x.val) z :=
              (ContDiff.sum fun x _ => contDiff_const.mul (contDiff_id.pow x.val)).contDiffAt.of_le le_top
            rw [iteratedDeriv_fun_add h1 h2, ih]
        rw [hsum_d]
        refine Finset.sum_congr rfl fun r _ => iteratedDeriv_const_mul_field _ _
      -- Limit 2: via `hrem_deriv` and `hlin_rem` and `hPM_mat_lim`.
      have hlim2 : Filter.Tendsto
          (fun M : ℕ => iteratedDeriv j (fun w => ((P_M M).map Complex.ofRealHom).eval w) z)
          Filter.atTop (nhds (iteratedDeriv j (fun w => (b.map Complex.ofRealHom).eval w) z)) := by
        rw [hrem_deriv b, hlin_rem (Polynomial.aeval C b)]
        have heq_fn : (fun M : ℕ => iteratedDeriv j (fun w => ((P_M M).map Complex.ofRealHom).eval w) z) =
            fun M => ∑ r : Fin d, (((Polynomial.aeval C (P_M M)) r ⟨0, hd⟩ : ℝ) : ℂ) *
              iteratedDeriv j (fun w : ℂ => w ^ r.val) z := by
          ext M; rw [hrem_deriv (P_M M), hlin_rem]
        rw [heq_fn]
        exact tendsto_finsetSum _ fun r _ =>
          ((Complex.continuous_ofReal.tendsto _).comp (hPM_mat_lim r ⟨0, hd⟩)).mul_const _
      exact (tendsto_nhds_unique hlim1 hlim2)
    -- Step 5: `U` matches `h` at every root `z` of `g_ℂ`.
    have hU_matches_h : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => U w - (h.map Complex.ofRealHom).eval w) z := by
      intro z hz
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hroots_lt1 z hz
      have hL_an : AnalyticAt ℂ L z :=
        (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hL_diff z hz1
      have h1 := (hL_matches_b z hz).trans
        (analyticOrderAt_exp_sub_exp_ge hL_an ((poly_analyticAt_eval (b.map Complex.ofRealHom) z)))
      have h2 := hb_log z hz
      have hsplit : (fun w => U w - (h.map Complex.ofRealHom).eval w) =
          fun w => (Complex.exp (L w) - Complex.exp ((b.map Complex.ofRealHom).eval w)) +
            (Complex.exp ((b.map Complex.ofRealHom).eval w) - (h.map Complex.ofRealHom).eval w) := by
        ext w; dsimp [U]; ring
      rw [hsplit]
      exact le_trans (le_min h1 h2) le_analyticOrderAt_add
    -- Step 6: Extract integer Taylor coefficients of `U` using finite disk units `u_M ∈ DiskRing r ⊥`.
    have huk_unit : ∀ k : ℕ, 1 ≤ k →
        IsUnit (polyToDisk r (⊥ : Subring ℝ) (1 - Polynomial.X ^ k)) := by
      intro k hk
      refine isUnit_iff_exists_inv.mpr (disk_inv_of_ne_zero hr0 _ (1 : (⊥ : Subring ℝ)ˣ) ?_ ?_)
      · rw [show (polyToDisk r (⊥ : Subring ℝ) (1 - Polynomial.X ^ k)).val =
            ((1 - Polynomial.X ^ k : (⊥ : Subring ℝ)[X]) : PowerSeries _) from rfl,
            Polynomial.constantCoeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one_zero,
            Polynomial.coeff_X_pow, if_neg (by omega : 0 ≠ k), sub_zero]
        rfl
      · intro w hw
        have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw
        have hwk : ‖w ^ k‖ < 1 := by
          rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr k)
            (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
        rw [evalDisk_polyToDisk]
        simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
        intro h0
        have : w ^ k = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hwk; exact lt_irrefl 1 hwk
    let uk : ∀ k : ℕ, (DiskRing r ⊥)ˣ := fun k =>
      if hk : 1 ≤ k then (huk_unit k hk).unit else 1
    have huk_eval : ∀ (k : ℕ) (hk : 1 ≤ k) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) r →
        evalDisk ((uk k : DiskRing r ⊥)) w = 1 - w ^ k := by
      intro k hk w _
      dsimp [uk]; rw [dif_pos hk]
      have hval : (((huk_unit k hk).unit : DiskRing r ⊥)) = polyToDisk r (⊥ : Subring ℝ) (1 - Polynomial.X ^ k) :=
        IsUnit.unit_spec (huk_unit k hk)
      rw [hval, evalDisk_polyToDisk]
      simp
    let u_M : ℕ → DiskRing r ⊥ := fun M =>
      ∏ k ∈ Finset.range (M + 1), if k = 0 then 1 else (((uk k ^ (e k) : (DiskRing r ⊥)ˣ) : DiskRing r ⊥))
    have huM_eval : ∀ (M : ℕ) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) r →
        evalDisk (u_M M) w = Complex.exp (∑ k ∈ Finset.range (M + 1), (e k : ℂ) * logOneSubC (w ^ k)) := by
      intro M w hw
      have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall] using hw
      have hhom : evalDisk (u_M M) w = (evalDiskHom w hwr) (u_M M) := rfl
      rw [hhom, map_prod, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl, map_one, he_lt 0 (by omega), Int.cast_zero, zero_mul, Complex.exp_zero]
      · rw [if_neg hk0]
        have hk1 : 1 ≤ k := by omega
        have hwk1 : ‖w ^ k‖ < 1 := by
          rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr k)
            (pow_lt_one₀ (le_of_lt hr0) hr1 hk0)
        have hpow_u : (evalDiskHom w hwr) (((uk k ^ (e k) : (DiskRing r ⊥)ˣ) : DiskRing r ⊥)) =
            (evalDisk (uk k : DiskRing r ⊥) w) ^ (e k) := by
          have h1 := map_zpow (Units.map (evalDiskHom w hwr).toMonoidHom) (uk k) (e k)
          have h2 := congrArg Units.val h1
          simp only [Units.val_zpow_eq_zpow_val, Units.coe_map] at h2; exact h2
        rw [hpow_u, huk_eval k hk1 w hw, ← exp_logOneSubC hwk1, ← Complex.exp_int_mul]
    -- Show `iteratedDeriv n U 0 = iteratedDeriv n (evalDisk (u_M n)) 0` for every `n : ℕ`.
    have hderiv_U_eq : ∀ n : ℕ, iteratedDeriv n U 0 = iteratedDeriv n (evalDisk (u_M n)) 0 := by
      intro n
      let L_n : ℂ → ℂ := fun w => ∑ k ∈ Finset.range (n + 1), (e k : ℂ) * logOneSubC (w ^ k)
      let R_n : ℂ → ℂ := fun w => ∑' k : ℕ, if k ≤ n then 0 else (e k : ℂ) * logOneSubC (w ^ k)
      let U_n : ℂ → ℂ := fun w => Complex.exp (L_n w)
      have hLR : ∀ w ∈ Metric.ball (0 : ℂ) r, L w = L_n w + R_n w := by
        intro w hw
        have hwr : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hw)
        have hs : Summable (fun k : ℕ => (e k : ℂ) * logOneSubC (w ^ k)) :=
          Summable.of_norm_bounded (hL_summable (le_of_lt hr0) hr1) fun k => hL_term_le (le_of_lt hr0) hr1 k hwr
        have hsplit := hs.sum_add_tsum_nat_add (n + 1)
        have hRn_eq : R_n w = ∑' j : ℕ, (e (j + (n + 1)) : ℂ) * logOneSubC (w ^ (j + (n + 1))) := by
          have hs_if : Summable (fun k : ℕ => if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k)) :=
            Summable.of_norm_bounded (hL_summable (le_of_lt hr0) hr1) fun k => by
              split_ifs
              · rw [norm_zero]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg (le_of_lt hr0) k) (by linarith))
              · exact hL_term_le (le_of_lt hr0) hr1 k hwr
          have htot := hs_if.sum_add_tsum_nat_add (n + 1)
          rw [Finset.sum_eq_zero (fun k hk => if_pos (by have := Finset.mem_range.mp hk; omega)), zero_add] at htot
          dsimp [R_n]; rw [← htot]; congr 1; ext j; rw [if_neg (by omega)]
        dsimp [L, L_n]; rw [hRn_eq, hsplit]
      have hRn_diff : DifferentiableOn ℂ R_n (Metric.ball 0 r) := by
        refine Complex.differentiableOn_tsum_of_summable_norm (hL_summable (le_of_lt hr0) hr1)
          (fun k => ?_) Metric.isOpen_ball (fun k w hw => by
            split_ifs
            · rw [norm_zero]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg (le_of_lt hr0) k) (by linarith))
            · exact hL_term_le (le_of_lt hr0) hr1 k (le_of_lt (by simpa [Metric.mem_ball] using hw)))
        by_cases hkn : k ≤ n
        · simp [hkn, differentiableOn_const]
        · simp only [hkn, ↓reduceIte]
          refine (differentiableOn_const _).mul (differentiableOn_logOneSubC.comp
            (differentiable_pow k).differentiableOn fun w hw => ?_)
          have hwr : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hw)
          rw [Metric.mem_ball, dist_zero_right, norm_pow]
          exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr k) (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hRn_an : AnalyticAt ℂ R_n 0 :=
        (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hRn_diff 0 (Metric.mem_ball_self hr0)
      -- Every term of `R_n` vanishes to order `≥ n + 1` at `0`, so `iteratedDeriv j R_n 0 = 0` for all `j ≤ n`.
      have hRn_ord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt R_n 0 := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hRn_an]
        intro j hj
        have hunif : TendstoLocallyUniformlyOn
            (fun (s : Finset ℕ) (w : ℂ) => ∑ k ∈ s, if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k))
            R_n Filter.atTop (Metric.ball 0 r) := by
          refine (tendstoUniformlyOn_tsum (hL_summable (le_of_lt hr0) hr1) (fun k w hw => by
            split_ifs
            · rw [norm_zero]; exact mul_nonneg hE0 (div_nonneg (pow_nonneg (le_of_lt hr0) k) (by linarith))
            · exact hL_term_le (le_of_lt hr0) hr1 k (le_of_lt (by simpa [Metric.mem_ball] using hw)))).tendstoLocallyUniformlyOn
        have hFdiff : ∀ᶠ (s : Finset ℕ) in Filter.atTop,
            DifferentiableOn ℂ (fun w : ℂ => ∑ k ∈ s, if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k))
              (Metric.ball 0 r) :=
          Filter.Eventually.of_forall fun s => DifferentiableOn.fun_sum fun k _ => by
            by_cases hkn : k ≤ n
            · simp [hkn, differentiableOn_const]
            · simp only [hkn, ↓reduceIte]
              refine (differentiableOn_const _).mul (differentiableOn_logOneSubC.comp
                (differentiable_pow k).differentiableOn fun w hw => ?_)
              have hwr : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hw)
              rw [Metric.mem_ball, dist_zero_right, norm_pow]
              exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr k) (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
        have hlim := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hunif hFdiff j).tendsto_at
          (Metric.mem_ball_self hr0)
        have hzero : ∀ s : Finset ℕ, iteratedDeriv j
            (fun w : ℂ => ∑ k ∈ s, if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k)) 0 = 0 := by
          intro s
          have hterm0 : ∀ k : ℕ, iteratedDeriv j
              (fun w : ℂ => if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k)) 0 = 0 := by
            intro k
            by_cases hkn : k ≤ n
            · simp [hkn]
            · simp only [hkn, ↓reduceIte]
              have hk1 : 1 ≤ k := by omega
              have hfk_an : AnalyticAt ℂ (fun w : ℂ => (e k : ℂ) * logOneSubC (w ^ k)) 0 :=
                analyticAt_const.mul ((analyticAt_logOneSubC (by rw [zero_pow (by omega), norm_zero]; exact zero_lt_one)).comp
                  (analyticAt_id.pow k))
              have hord_k : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w : ℂ => (e k : ℂ) * logOneSubC (w ^ k)) 0 := by
                have hcomp := AnalyticAt.analyticOrderAt_comp (f := logOneSubC) (g := fun w : ℂ => w ^ k)
                  (by rw [zero_pow (by omega)]; exact analyticAt_logOneSubC (by simp))
                  (analyticAt_id.pow k)
                have hlog_pos : (1 : ℕ∞) ≤ analyticOrderAt logOneSubC 0 :=
                  Order.one_le_iff_ne_zero.mpr ((analyticAt_logOneSubC (by simp)).analyticOrderAt_ne_zero.mpr logOneSubC_zero)
                have hk0 : k ≠ 0 := by omega
                have hpow_k : analyticOrderAt (fun w : ℂ => w ^ k - (0 : ℂ) ^ k) 0 = (k : ℕ∞) := by
                  have hzp : (0 : ℂ) ^ k = 0 := zero_pow hk0
                  simp only [hzp, sub_zero]
                  change analyticOrderAt ((id : ℂ → ℂ) ^ k) 0 = (k : ℕ∞)
                  rw [analyticOrderAt_pow analyticAt_id k, nsmul_eq_mul, analyticOrderAt_id, mul_one]
                have hord_log : (k : ℕ∞) ≤ analyticOrderAt (fun w : ℂ => logOneSubC (w ^ k)) 0 := by
                  change (k : ℕ∞) ≤ analyticOrderAt (logOneSubC ∘ fun w : ℂ => w ^ k) 0
                  rw [hcomp, hpow_k, zero_pow hk0]
                  calc (k : ℕ∞) = 1 * (k : ℕ∞) := (one_mul _).symm
                    _ ≤ analyticOrderAt logOneSubC 0 * (k : ℕ∞) := by gcongr
                have hmul_k : (fun w : ℂ => (e k : ℂ) * logOneSubC (w ^ k)) =
                    (fun _ => (e k : ℂ)) * (fun w => logOneSubC (w ^ k)) := rfl
                have hlog_an_k : AnalyticAt ℂ (fun w : ℂ => logOneSubC (w ^ k)) 0 :=
                  (analyticAt_logOneSubC (by rw [zero_pow hk0, norm_zero]; exact zero_lt_one)).comp
                    (g := logOneSubC) (f := fun w : ℂ => w ^ k) (analyticAt_id.pow k)
                rw [hmul_k, analyticOrderAt_mul analyticAt_const hlog_an_k]
                exact (by exact_mod_cast (by omega : n + 1 ≤ k) : ((n + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞)).trans
                  (hord_log.trans le_add_self)
              exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hfk_an).mp hord_k j hj
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a t hat iht =>
            simp only [Finset.sum_cons]
            have h1 : ContDiffAt ℂ (j : ℕ∞)
                (fun w : ℂ => if a ≤ n then (0 : ℂ) else (e a : ℂ) * logOneSubC (w ^ a)) 0 := by
              by_cases han : a ≤ n
              · simp [han]; exact contDiffAt_const
              · simp only [han, ↓reduceIte]
                have ha0 : a ≠ 0 := by omega
                have hlog_an_a : AnalyticAt ℂ (fun w : ℂ => logOneSubC (w ^ a)) 0 :=
                  (analyticAt_logOneSubC (by rw [zero_pow ha0, norm_zero]; exact zero_lt_one)).comp
                    (g := logOneSubC) (f := fun w : ℂ => w ^ a) (analyticAt_id.pow a)
                exact (analyticAt_const.mul hlog_an_a).contDiffAt.of_le (by exact_mod_cast le_top)
            have h2 : ContDiffAt ℂ (j : ℕ∞)
                (fun w : ℂ => ∑ x ∈ t, if x ≤ n then (0 : ℂ) else (e x : ℂ) * logOneSubC (w ^ x)) 0 := by
              have hdt : DifferentiableOn ℂ
                  (fun w : ℂ => ∑ x ∈ t, if x ≤ n then (0 : ℂ) else (e x : ℂ) * logOneSubC (w ^ x))
                  (Metric.ball 0 r) :=
                DifferentiableOn.fun_sum fun x _ => by
                  by_cases hxn : x ≤ n
                  · simp [hxn, differentiableOn_const]
                  · simp only [hxn, ↓reduceIte]
                    refine (differentiableOn_const _).mul (differentiableOn_logOneSubC.comp
                      (differentiable_pow x).differentiableOn fun w hw => ?_)
                    have hwr : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hw)
                    rw [Metric.mem_ball, dist_zero_right, norm_pow]
                    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr x) (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
              exact ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hdt 0
                (Metric.mem_ball_self hr0)).contDiffAt.of_le (by exact_mod_cast le_top)
            rw [iteratedDeriv_fun_add h1 h2, hterm0 a, iht, add_zero]
        have hlim0 : Filter.Tendsto (fun s : Finset ℕ => iteratedDeriv j
            (fun w : ℂ => ∑ k ∈ s, if k ≤ n then (0 : ℂ) else (e k : ℂ) * logOneSubC (w ^ k)) 0)
            Filter.atTop (nhds 0) := by
          simp [hzero]
        exact tendsto_nhds_unique hlim hlim0
      -- Hence `(n + 1) ≤ analyticOrderAt (U - U_n) 0`, and `U_n =ᶠ[𝓝 0] evalDisk (u_M n)`!
      have hLn_an : AnalyticAt ℂ L_n 0 := by
        have hdiff : DifferentiableOn ℂ L_n (Metric.ball 0 r) :=
          DifferentiableOn.fun_sum fun k _ => by
            by_cases hk0 : k = 0
            · subst hk0; rw [he_lt 0 (by omega)]; simp [differentiableOn_const]
            · refine (differentiableOn_const _).mul (differentiableOn_logOneSubC.comp
                (differentiable_pow k).differentiableOn fun w hw => ?_)
              have hwr : ‖w‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball] using hw)
              rw [Metric.mem_ball, dist_zero_right, norm_pow]
              exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg w) hwr k) (pow_lt_one₀ (le_of_lt hr0) hr1 hk0)
        exact (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hdiff 0 (Metric.mem_ball_self hr0)
      have hU_an : AnalyticAt ℂ U 0 :=
        (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hU_diff 0 (Metric.mem_ball_self zero_lt_one)
      have hUn_eq : U_n =ᶠ[𝓝 0] evalDisk (u_M n) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with w hw
        exact (huM_eval n w (Metric.ball_subset_closedBall hw)).symm
      have hdiff_ord : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w => U w - U_n w) 0 := by
        have h1 : (fun w => L w - L_n w) =ᶠ[𝓝 0] R_n := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with w hw
          rw [hLR w hw, add_sub_cancel_left]
        have hL_an0 : AnalyticAt ℂ L 0 :=
          (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hL_diff 0 (Metric.mem_ball_self zero_lt_one)
        have hord_LL := (hRn_ord.trans_eq (analyticOrderAt_congr h1).symm)
        exact hord_LL.trans (analyticOrderAt_exp_sub_exp_ge hL_an0 hLn_an)
      have hdiff_uM : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w => U w - evalDisk (u_M n) w) 0 :=
        hdiff_ord.trans_eq (analyticOrderAt_congr (by filter_upwards [hUn_eq] with w hw; rw [hw]))
      have huM_an : AnalyticAt ℂ (evalDisk (u_M n)) 0 :=
        (evalDisk_analyticOnNhd_closedBall (u_M n)) 0 (Metric.mem_closedBall_self (le_of_lt hr0))
      have hUuM_an : AnalyticAt ℂ (fun w => U w - evalDisk (u_M n) w) 0 := hU_an.sub huM_an
      have h0 := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hUuM_an).mp hdiff_uM n (Nat.lt_succ_self n)
      rw [iteratedDeriv_fun_sub (hU_an.contDiffAt.of_le (by exact_mod_cast le_top))
        (huM_an.contDiffAt.of_le (by exact_mod_cast le_top))] at h0
      exact sub_eq_zero.mp h0
    -- Step 7: Package integer Taylor series `c : PowerSeries ℤ` converging to `U` on ALL of `Metric.ball 0 1`.
    let c : PowerSeries ℤ := PowerSeries.mk fun n => subringBotEquivInt (PowerSeries.coeff n (u_M n).val)
    have hc_coe : ∀ n : ℕ, ((PowerSeries.coeff n c : ℤ) : ℂ) =
        ((PowerSeries.coeff n (u_M n).val : (⊥ : Subring ℝ)) : ℂ) := by
      intro n
      have h1 : (PowerSeries.coeff n c : ℤ) = subringBotEquivInt (PowerSeries.coeff n (u_M n).val) := by
        simp [c]
      rw [h1]
      have h2 := congrArg (fun x : (⊥ : Subring ℝ) => (x : ℝ))
        (subringBotEquivInt.symm_apply_apply (PowerSeries.coeff n (u_M n).val))
      have h3 : ((subringBotEquivInt (PowerSeries.coeff n (u_M n).val) : ℤ) : ℝ) =
          ((PowerSeries.coeff n (u_M n).val : (⊥ : Subring ℝ)) : ℝ) := by
        simpa [subringBotEquivInt] using h2
      rw [← Complex.ofReal_intCast, h3]
    have hU_hasSum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n) (U w) := by
      intro w hw
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
      let R₂ : ℝ := (‖w‖ + 1) / 2
      have hR₂0 : 0 < R₂ := by dsimp [R₂]; linarith [norm_nonneg w]
      have hR₂_lt1 : R₂ < 1 := by dsimp [R₂]; linarith
      have hw_lt : ‖w‖ < R₂ := by dsimp [R₂]; linarith
      let R₂nn : ℝ≥0 := ⟨R₂, le_of_lt hR₂0⟩
      have hR₂nn_pos : (0 : ℝ≥0) < R₂nn := hR₂0
      have hU_cont_cl : ContinuousOn U (Metric.closedBall 0 (R₂nn : ℝ)) :=
        hU_diff.continuousOn.mono (Metric.closedBall_subset_ball hR₂_lt1)
      have hps_U : HasFPowerSeriesOnBall U (cauchyPowerSeries U 0 R₂nn) 0 (R₂nn : ℝ≥0∞) :=
        Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (s := (∅ : Set ℂ))
          Set.countable_empty hU_cont_cl
          (fun z hz => (hU_diff z (Metric.ball_subset_ball (le_of_lt hR₂_lt1) hz.1)).differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (le_of_lt hR₂_lt1) hz.1)))
          hR₂nn_pos
      have hcoeff_U : ∀ n : ℕ, cauchyPowerSeries U 0 R₂nn n (fun _ => 1) =
          ((PowerSeries.coeff n c : ℤ) : ℂ) := by
        intro n
        have hfs := hps_U.factorial_smul (n := n) (1 : ℂ)
        simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, one_pow, one_mul, smul_eq_mul, nsmul_eq_mul,
          ← iteratedDeriv_eq_iteratedFDeriv] at hfs
        have hd1 : iteratedDeriv n U 0 = (n.factorial : ℂ) * cauchyPowerSeries U 0 R₂nn n (fun _ => 1) := by
          have h1 : cauchyPowerSeries U 0 R₂nn n (fun _ => 1) = (cauchyPowerSeries U 0 R₂nn).coeff n := by
            simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff]
          rw [h1]; exact hfs.symm
        have hd2 := iteratedDeriv_evalDisk_zero (u_M n) n
        have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have heq : (n.factorial : ℂ) * cauchyPowerSeries U 0 R₂nn n (fun _ => 1) =
            (n.factorial : ℂ) * ((PowerSeries.coeff n (u_M n).val : (⊥ : Subring ℝ)) : ℂ) := by
          rw [← hd1, hderiv_U_eq n, hd2]
        rw [hc_coe n]
        exact mul_left_cancel₀ hfac heq
      have hw_eb : w ∈ Metric.eball (0 : ℂ) (R₂nn : ℝ≥0∞) := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hR₂0).mpr hw_lt
      have hsum := hps_U.hasSum (by simpa using hw_eb)
      have hterm_eq : ∀ n : ℕ, cauchyPowerSeries U 0 R₂nn n (fun _ => w) =
          ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n := by
        intro n
        have hv := (cauchyPowerSeries U 0 R₂nn n).map_smul_univ (fun _ => w) (fun _ => (1 : ℂ))
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hv
        rw [hv, hcoeff_U n, mul_comm]
      simpa [hterm_eq] using hsum
    have hu_n_eq_one : ∀ n < n₀, u_M n = 1 := by
      intro n hn
      dsimp [u_M]
      refine Finset.prod_eq_one fun k hk => ?_
      have hklt : k < n₀ := by have := Finset.mem_range.mp hk; omega
      by_cases hk0 : k = 0
      · rw [if_pos hk0]
      · rw [if_neg hk0, he_lt k hklt, zpow_zero]; rfl
    have hc_const : PowerSeries.constantCoeff c = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have h0 : PowerSeries.coeff 0 c = subringBotEquivInt (PowerSeries.coeff 0 (u_M 0).val) := by
        simp [c]
      rw [h0, hu_n_eq_one 0 (by omega)]
      simp
    have hc_vanish : ∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j c = 0 := by
      intro j hj1 hjN
      have hj : PowerSeries.coeff j c = subringBotEquivInt (PowerSeries.coeff j (u_M j).val) := by
        simp [c]
      rw [hj, hu_n_eq_one j (by omega)]
      change subringBotEquivInt (PowerSeries.coeff j (1 : PowerSeries (⊥ : Subring ℝ))) = 0
      rw [PowerSeries.coeff_one, if_neg (by omega), map_zero]
    exact ⟨U, c, hU_diff, fun _ _ => Complex.exp_ne_zero _, hU_hasSum, hc_const, hc_vanish, hU_matches_h⟩

/-- **Lemma 3.2 (`lem:integer-unit-interpolation`, `DiskRing r ⊥` restriction)**:
Corollary of `lemma_3_2_integer_unit_interpolation_openUnitDisk` restricting the open-unit-disk
holomorphic unit `U` to `DiskRing r ⊥` for any `0 < r < 1`. -/
lemma lemma_3_2_integer_unit_interpolation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {g h : ℝ[X]} (hg_mon : g.Monic)
    (hroots_lt1 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → ‖z‖ < 1)
    (hroots_ne0 : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → z ≠ 0)
    (hh_ne : ∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z → (h.map Complex.ofRealHom).eval z ≠ 0)
    (hh_pos : ∀ x : ℝ, g.IsRoot x → 0 < h.eval x)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ u : DiskRing r ⊥,
      IsUnit u ∧
      u.val.constantCoeff = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j u.val = 0) ∧
      (∀ z : ℂ, (g.map Complex.ofRealHom).IsRoot z →
        ((g.map Complex.ofRealHom).rootMultiplicity z : ℕ∞) ≤
          analyticOrderAt (fun w => evalDisk u w - (h.map Complex.ofRealHom).eval w) z) := by
  rcases lemma_3_2_integer_unit_interpolation_openUnitDisk hg_mon hroots_lt1 hroots_ne0 hh_ne hh_pos hN with
    ⟨U, c, _hU_diff, hU_ne0, hU_hasSum, hc_const, hc_vanish, hU_matches⟩
  let u_ps : PowerSeries (⊥ : Subring ℝ) := c.map (Int.castRingHom (⊥ : Subring ℝ))
  let R₁ : ℝ := (r + 1) / 2
  let R₂ : ℝ := (R₁ + 1) / 2
  have hR₁_gt : max r 0 < R₁ := by rw [max_eq_left (le_of_lt hr0)]; dsimp [R₁]; linarith
  have hR₁0 : 0 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hR₂0 : 0 < R₂ := lt_trans hR₁0 hR₁_lt
  have hR₂_lt1 : R₂ < 1 := by dsimp [R₁, R₂]; linarith
  have hsum_R₂ : Summable (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * (R₂ : ℂ) ^ n) :=
    (hU_hasSum (R₂ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR₂0)]; exact hR₂_lt1)).summable
  have hbd_R₂ : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |((PowerSeries.coeff n c : ℤ) : ℝ)| * R₂ ^ n ≤ M := by
    have htend : Filter.Tendsto (fun n : ℕ => ‖((PowerSeries.coeff n c : ℤ) : ℂ) * (R₂ : ℂ) ^ n‖)
        Filter.atTop (nhds 0) := by
      have h1 := hsum_R₂.tendsto_cofinite_zero.norm
      rw [Nat.cofinite_eq_atTop, norm_zero] at h1
      exact h1
    rcases (Metric.tendsto_atTop.mp htend) 1 zero_lt_one with ⟨K, hK⟩
    by_cases hK0 : K = 0
    · refine ⟨1, zero_le_one, fun n => ?_⟩
      have h1 := hK n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR₂0)] at h1
      exact le_of_lt h1
    · have hKne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩
      let M' : ℝ := max 1 ((Finset.range K).sup' hKne fun n => |((PowerSeries.coeff n c : ℤ) : ℝ)| * R₂ ^ n)
      refine ⟨M', le_trans zero_le_one (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n < K
      · exact (Finset.le_sup' (f := fun n => |((PowerSeries.coeff n c : ℤ) : ℝ)| * R₂ ^ n)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have h1 := hK n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
          Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR₂0)] at h1
        exact (le_of_lt h1).trans (le_max_left _ _)
  rcases hbd_R₂ with ⟨M, _hM0, hM⟩
  have hu_wn : HasWeightedNorm R₁ (u_ps.map (⊥ : Subring ℝ).subtype) := by
    have hq0 : 0 ≤ R₁ / R₂ := div_nonneg (le_of_lt hR₁0) (le_of_lt hR₂0)
    have hq1 : R₁ / R₂ < 1 := (div_lt_one hR₂0).mpr hR₁_lt
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg (le_of_lt hR₁0) _))
      (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    have hcoeff_eq : PowerSeries.coeff n (u_ps.map (⊥ : Subring ℝ).subtype) = ((PowerSeries.coeff n c : ℤ) : ℝ) := by
      simp [u_ps, PowerSeries.coeff_map]
    rw [hcoeff_eq]
    calc |((PowerSeries.coeff n c : ℤ) : ℝ)| * R₁ ^ n
        = (|((PowerSeries.coeff n c : ℤ) : ℝ)| * R₂ ^ n) * (R₁ / R₂) ^ n := by
          rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt hR₂0)]
      _ ≤ M * (R₁ / R₂) ^ n := mul_le_mul_of_nonneg_right (hM n) (pow_nonneg hq0 n)
  let u : DiskRing r ⊥ := ⟨u_ps, ⟨R₁, hR₁_gt, hu_wn⟩⟩
  have hu_eval : ∀ w ∈ Metric.ball (0 : ℂ) 1, evalDisk u w = U w := by
    intro w hw
    have hsum := hU_hasSum w hw
    have hterm : (fun n : ℕ => ((PowerSeries.coeff n u.val : (⊥ : Subring ℝ)) : ℂ) * w ^ n) =
        fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n := by
      ext n
      simp [u, u_ps, PowerSeries.coeff_map]
    unfold evalDisk
    rw [hterm]
    exact hsum.tsum_eq
  have hu_const : u.val.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (c.map (Int.castRingHom (⊥ : Subring ℝ))) = 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hc_const, map_one]
  have hu_vanish : ∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j u.val = 0 := by
    intro j hj1 hjN
    change PowerSeries.coeff j (c.map (Int.castRingHom (⊥ : Subring ℝ))) = 0
    rw [PowerSeries.coeff_map, hc_vanish j hj1 hjN, map_zero]
  have hu_unit : IsUnit u := by
    refine isUnit_iff_exists_inv.mpr (disk_inv_of_ne_zero hr0 u (1 : (⊥ : Subring ℝ)ˣ) (by simpa using hu_const) fun w hw => ?_)
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr1 hw
    rw [hu_eval w hw1]
    exact hU_ne0 w hw1
  refine ⟨u, hu_unit, hu_const, hu_vanish, fun z hz => ?_⟩
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hroots_lt1 z hz
  have hev : (fun w => evalDisk u w - (h.map Complex.ofRealHom).eval w) =ᶠ[𝓝 z]
      (fun w => U w - (h.map Complex.ofRealHom).eval w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz1] with w hw
    rw [hu_eval w hw]
  rw [analyticOrderAt_congr hev]
  exact hU_matches z hz


/-- **Lemma 3.2 (Point-set / conjugation-compatible Taylor-jet formulation)**:
Literal point-set form of Lemma 3.2 from Section 3 of the paper. Given distinct nonzero points
`z : Fin s → ℂ` in the open unit disk `Metric.ball 0 1` with positive multiplicities
`m : Fin s → ℕ` invariant under complex conjugation (`conjIdx`), and conjugation-compatible
prescribed Taylor jets `jet i` (representing `w ↦ (jet i).eval (w - z i)` through order `m i - 1`)
that are nonzero at every `z i` and strictly positive at every real `z i`, for every `N ≥ 1`
there exist a zero-free holomorphic function `U : ℂ → ℂ` on the open unit disk `Metric.ball 0 1`
and an integer power series `c : PowerSeries ℤ` with `c(0) = 1`, `c_j = 0` for `1 ≤ j < N`,
Taylor expansion `U(w) = ∑ c_n w^n` on `Metric.ball 0 1`, and
`(m i : ℕ∞) ≤ analyticOrderAt (fun w => U w - (jet i).eval (w - z i)) (z i)` for every `i`. -/
lemma lemma_3_2_integer_unit_interpolation_pointSet {s : ℕ}
    (z : Fin s → ℂ) (m : Fin s → ℕ) (jet : Fin s → ℂ[X])
    (hz_inj : Function.Injective z)
    (hz_lt1 : ∀ i, ‖z i‖ < 1)
    (hz_ne0 : ∀ i, z i ≠ 0)
    (hm_pos : ∀ i, 1 ≤ m i)
    (conjIdx : Fin s → Fin s)
    (hconj_z : ∀ i, z (conjIdx i) = starRingEnd ℂ (z i))
    (hconj_m : ∀ i, m (conjIdx i) = m i)
    (hconj_jet : ∀ i, ∀ k < m i, (jet (conjIdx i)).coeff k = starRingEnd ℂ ((jet i).coeff k))
    (hjet_ne0 : ∀ i, (jet i).eval 0 ≠ 0)
    (hjet_real_pos : ∀ i, (z i).im = 0 → 0 < ((jet i).eval 0).re)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ (U : ℂ → ℂ) (c : PowerSeries ℤ),
      DifferentiableOn ℂ U (Metric.ball 0 1) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, U w ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun n : ℕ => ((PowerSeries.coeff n c : ℤ) : ℂ) * w ^ n) (U w)) ∧
      PowerSeries.constantCoeff c = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < N → PowerSeries.coeff j c = 0) ∧
      (∀ i : Fin s,
        (m i : ℕ∞) ≤ analyticOrderAt (fun w => U w - (jet i).eval (w - z i)) (z i)) := by
  -- Helper: any self-conjugate complex polynomial descends to `ℝ[X]`.
  have descend_real : ∀ p : ℂ[X], p.map (starRingEnd ℂ) = p →
      ∃ r : ℝ[X], r.map Complex.ofRealHom = p := by
    intro p hp
    refine ⟨∑ k ∈ p.support, Polynomial.C (p.coeff k).re * Polynomial.X ^ k, ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hn : n ∈ p.support
    · rw [if_pos hn]
      have hconj_n : starRingEnd ℂ (p.coeff n) = p.coeff n := by
        have := congrArg (fun q : ℂ[X] => q.coeff n) hp
        simpa [Polynomial.coeff_map] using this
      have him : (p.coeff n).im = 0 := Complex.conj_eq_iff_im.mp hconj_n
      exact Complex.ext (by simp) (by simp [him])
    · rw [if_neg hn, map_zero]
      exact (Polynomial.notMem_support_iff.mp hn).symm
  -- 1. Conjugation involution `eConj : Fin s ≃ Fin s`.
  have hconj_inv : ∀ i, conjIdx (conjIdx i) = i := fun i =>
    hz_inj (by rw [hconj_z, hconj_z, RingHomCompTriple.comp_apply, RingHom.id_apply])
  let eConj : Fin s ≃ Fin s := ⟨conjIdx, conjIdx, hconj_inv, hconj_inv⟩
  -- 2. Construct the monic real polynomial `g` with `g_ℂ = ∏ i, (X - C (z i))^(m i)`.
  let fac : Fin s → ℂ[X] := fun i => (Polynomial.X - Polynomial.C (z i)) ^ (m i)
  let gC : ℂ[X] := ∏ i : Fin s, fac i
  have hgC_mon : gC.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (z i)).pow (m i)
  have hgC_ne0 : gC ≠ 0 := hgC_mon.ne_zero
  have hfac_conj : ∀ i, (fac i).map (starRingEnd ℂ) = fac (conjIdx i) := fun i => by
    simp only [fac, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      hconj_z, hconj_m]
  have hgC_conj : gC.map (starRingEnd ℂ) = gC := by
    dsimp only [gC]
    rw [Polynomial.map_prod]
    simp_rw [hfac_conj]
    exact Equiv.prod_comp eConj fac
  rcases descend_real gC hgC_conj with ⟨g, hg_map⟩
  have hg_mon : g.Monic := by
    have hlead : Complex.ofRealHom g.leadingCoeff = gC.leadingCoeff := by
      rw [← hg_map, Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective]
    rw [hgC_mon.leadingCoeff] at hlead
    exact Complex.ofReal_injective (by simpa using hlead)
  have hgC_roots : ∀ w : ℂ, gC.IsRoot w ↔ ∃ i : Fin s, w = z i := by
    intro w
    simp only [Polynomial.IsRoot, gC, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, fac, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    constructor
    · rintro ⟨i, hi⟩
      have h0 : w - z i = 0 := eq_zero_of_pow_eq_zero hi
      exact ⟨i, sub_eq_zero.mp h0⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [sub_self, zero_pow (by have := hm_pos i; omega)]⟩
  have hgC_mult : ∀ i : Fin s, gC.rootMultiplicity (z i) = m i := by
    intro i
    have hsplit : gC = fac i * ∏ j ∈ Finset.univ.erase i, fac j :=
      (Finset.mul_prod_erase Finset.univ fac (Finset.mem_univ i)).symm
    have hprod_ne : gC ≠ 0 := hgC_ne0
    rw [hsplit] at hprod_ne ⊢
    rw [Polynomial.rootMultiplicity_mul hprod_ne]
    have h1 : (fac i).rootMultiplicity (z i) = m i := by
      dsimp only [fac]; simp [Polynomial.rootMultiplicity_X_sub_C_pow]
    have h2 : (∏ j ∈ Finset.univ.erase i, fac j).rootMultiplicity (z i) = 0 := by
      rw [Polynomial.rootMultiplicity_eq_zero_iff]
      intro hroot
      exfalso
      simp only [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
        Finset.mem_erase, Finset.mem_univ, and_true, fac, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hroot
      rcases hroot with ⟨j, hji, hj0⟩
      exact hji (hz_inj (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hj0)).symm)
    rw [h1, h2, add_zero]
  -- 3. Chinese Remainder Theorem on `Finset (Fin s)` to construct `hC : ℂ[X]` matching all jets.
  let target : Fin s → ℂ[X] := fun i => (jet i).comp (Polynomial.X - Polynomial.C (z i))
  have hcrt : ∀ S : Finset (Fin s), ∃ hS : ℂ[X], ∀ i ∈ S, fac i ∣ (hS - target i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a S ha ih =>
      rcases ih with ⟨hS, hhS⟩
      let Q : ℂ[X] := ∏ j ∈ S, fac j
      have hcop : IsCoprime (fac a) Q := by
        refine IsCoprime.prod_right fun j hj => ?_
        have hne : z j - z a ≠ 0 := sub_ne_zero.mpr fun h => ha (hz_inj h ▸ hj)
        have hlin : IsCoprime (Polynomial.X - Polynomial.C (z a)) (Polynomial.X - Polynomial.C (z j)) := by
          refine ⟨Polynomial.C (z j - z a)⁻¹, -Polynomial.C (z j - z a)⁻¹, ?_⟩
          have hsub : (Polynomial.X - Polynomial.C (z a)) - (Polynomial.X - Polynomial.C (z j)) =
              Polynomial.C (z j - z a) := by rw [map_sub]; ring
          calc Polynomial.C (z j - z a)⁻¹ * (Polynomial.X - Polynomial.C (z a)) +
                -Polynomial.C (z j - z a)⁻¹ * (Polynomial.X - Polynomial.C (z j))
              = Polynomial.C (z j - z a)⁻¹ * ((Polynomial.X - Polynomial.C (z a)) - (Polynomial.X - Polynomial.C (z j))) := by ring
            _ = Polynomial.C (z j - z a)⁻¹ * Polynomial.C (z j - z a) := by rw [hsub]
            _ = Polynomial.C ((z j - z a)⁻¹ * (z j - z a)) := (map_mul _ _ _).symm
            _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
        exact (hlin.pow_left (m := m a)).pow_right (n := m j)
      rcases hcop with ⟨u, v, huv⟩
      refine ⟨hS + v * Q * (target a - hS), fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with hi_eq | hiS
      · rw [hi_eq]
        have heq : hS + v * Q * (target a - hS) - target a = fac a * (u * (hS - target a)) := by
          have hv : 1 - v * Q = u * fac a := by linear_combination -huv
          calc hS + v * Q * (target a - hS) - target a
              = (1 - v * Q) * (hS - target a) := by ring
            _ = u * fac a * (hS - target a) := by rw [hv]
            _ = fac a * (u * (hS - target a)) := by ring
        rw [heq]; exact dvd_mul_right _ _
      · have hd1 : fac i ∣ (hS - target i) := hhS i hiS
        have hd2 : fac i ∣ Q := Finset.dvd_prod_of_mem fac hiS
        have heq : hS + v * Q * (target a - hS) - target i =
            (hS - target i) + Q * (v * (target a - hS)) := by ring
        rw [heq]
        exact dvd_add hd1 (dvd_mul_of_dvd_left hd2 _)
  rcases hcrt Finset.univ with ⟨hC, hhC⟩
  -- 4. Symmetrize `hC` under conjugation to obtain a real polynomial `h : ℝ[X]` matching all jets.
  let hSym : ℂ[X] := Polynomial.C ((1 / 2 : ℝ) : ℂ) * (hC + hC.map (starRingEnd ℂ))
  have hhSym_conj : hSym.map (starRingEnd ℂ) = hSym := by
    dsimp only [hSym]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_map,
      Complex.conj_ofReal]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext x; simp
    rw [hcomp, Polynomial.map_id, add_comm]
  rcases descend_real hSym hhSym_conj with ⟨h, hh_map⟩
  have hhSym_dvd : ∀ i : Fin s, fac i ∣ (hSym - target i) := by
    intro i
    have hd1 : fac i ∣ (hC - target i) := hhC i (Finset.mem_univ i)
    have hd_conj : fac i ∣ (hC.map (starRingEnd ℂ) - (target (conjIdx i)).map (starRingEnd ℂ)) := by
      rcases hhC (conjIdx i) (Finset.mem_univ _) with ⟨q, hq⟩
      have hq' := congrArg (Polynomial.map (starRingEnd ℂ)) hq
      rw [Polynomial.map_sub, Polynomial.map_mul, hfac_conj (conjIdx i), hconj_inv i] at hq'
      exact ⟨q.map (starRingEnd ℂ), hq'⟩
    have htar_conj : fac i ∣ ((target (conjIdx i)).map (starRingEnd ℂ) - target i) := by
      have hmap_comp : (target (conjIdx i)).map (starRingEnd ℂ) =
          ((jet (conjIdx i)).map (starRingEnd ℂ)).comp (Polynomial.X - Polynomial.C (z i)) := by
        dsimp only [target]
        rw [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          hconj_z, starRingEnd_self_apply]
      rw [hmap_comp]
      have hdiff_dvd : Polynomial.X ^ (m i) ∣ ((jet (conjIdx i)).map (starRingEnd ℂ) - jet i) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro k hk
        rw [Polynomial.coeff_sub, Polynomial.coeff_map, hconj_jet i k hk,
          RingHomCompTriple.comp_apply, RingHom.id_apply, sub_self]
      rcases hdiff_dvd with ⟨r, hr⟩
      refine ⟨r.comp (Polynomial.X - Polynomial.C (z i)), ?_⟩
      dsimp only [target, fac]
      rw [← Polynomial.sub_comp, hr, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hd2 : fac i ∣ (hC.map (starRingEnd ℂ) - target i) := by
      have heq : hC.map (starRingEnd ℂ) - target i =
          (hC.map (starRingEnd ℂ) - (target (conjIdx i)).map (starRingEnd ℂ)) +
          ((target (conjIdx i)).map (starRingEnd ℂ) - target i) := by ring
      rw [heq]; exact dvd_add hd_conj htar_conj
    have heq_sym : hSym - target i =
        Polynomial.C ((1 / 2 : ℝ) : ℂ) * ((hC - target i) + (hC.map (starRingEnd ℂ) - target i)) := by
      dsimp only [hSym]
      have h2 : Polynomial.C ((1 / 2 : ℝ) : ℂ) * (2 : ℂ[X]) = 1 := by
        rw [show (2 : ℂ[X]) = Polynomial.C (2 : ℂ) from (map_ofNat Polynomial.C 2).symm, ← map_mul]; norm_num
      calc Polynomial.C ((1 / 2 : ℝ) : ℂ) * (hC + hC.map (starRingEnd ℂ)) - target i
          = Polynomial.C ((1 / 2 : ℝ) : ℂ) * (hC + hC.map (starRingEnd ℂ)) -
              (Polynomial.C ((1 / 2 : ℝ) : ℂ) * 2) * target i := by rw [h2, one_mul]
        _ = Polynomial.C ((1 / 2 : ℝ) : ℂ) * ((hC - target i) + (hC.map (starRingEnd ℂ) - target i)) := by ring
    rw [heq_sym]
    exact dvd_mul_of_dvd_right (dvd_add hd1 hd2) _
  have hhSym_eval : ∀ i : Fin s, hSym.eval (z i) = (jet i).eval 0 := by
    intro i
    rcases hhSym_dvd i with ⟨q, hq⟩
    have hev := congrArg (Polynomial.eval (z i)) hq
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, fac, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_pow (by have := hm_pos i; omega : m i ≠ 0), zero_mul, target, Polynomial.eval_comp] at hev
    exact sub_eq_zero.mp hev
  -- 5. Apply `lemma_3_2_integer_unit_interpolation_openUnitDisk` to `(g, h)`.
  have hroots_lt1 : ∀ w : ℂ, (g.map Complex.ofRealHom).IsRoot w → ‖w‖ < 1 := by
    intro w hw; rw [hg_map, hgC_roots] at hw; rcases hw with ⟨i, rfl⟩; exact hz_lt1 i
  have hroots_ne0 : ∀ w : ℂ, (g.map Complex.ofRealHom).IsRoot w → w ≠ 0 := by
    intro w hw; rw [hg_map, hgC_roots] at hw; rcases hw with ⟨i, rfl⟩; exact hz_ne0 i
  have hh_ne : ∀ w : ℂ, (g.map Complex.ofRealHom).IsRoot w → (h.map Complex.ofRealHom).eval w ≠ 0 := by
    intro w hw; rw [hg_map, hgC_roots] at hw; rcases hw with ⟨i, rfl⟩
    rw [hh_map, hhSym_eval i]; exact hjet_ne0 i
  have hh_pos : ∀ x : ℝ, g.IsRoot x → 0 < h.eval x := by
    intro x hx
    have hxC : gC.IsRoot (x : ℂ) := by
      rw [← hg_map, Polynomial.IsRoot]
      change (g.map Complex.ofRealHom).eval (Complex.ofRealHom x) = 0
      rw [Polynomial.eval_map_apply, hx.eq_zero, map_zero]
    rcases (hgC_roots (x : ℂ)).mp hxC with ⟨i, hi⟩
    have him0 : (z i).im = 0 := by rw [← hi]; simp
    have hvalC : ((h.eval x : ℝ) : ℂ) = (jet i).eval 0 := by
      calc ((h.eval x : ℝ) : ℂ) = (h.map Complex.ofRealHom).eval (x : ℂ) := by
            change Complex.ofRealHom (h.eval x) = (h.map Complex.ofRealHom).eval (Complex.ofRealHom x)
            exact (Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := h) x).symm
        _ = hSym.eval (z i) := by rw [hh_map, hi]
        _ = (jet i).eval 0 := hhSym_eval i
    have hre : h.eval x = ((jet i).eval 0).re := by
      simpa using congrArg Complex.re hvalC
    rw [hre]; exact hjet_real_pos i him0
  rcases lemma_3_2_integer_unit_interpolation_openUnitDisk hg_mon hroots_lt1 hroots_ne0 hh_ne hh_pos hN with
    ⟨U, c, hU_diff, hU_ne0, hU_sum, hc0, hc_van, hU_match⟩
  refine ⟨U, c, hU_diff, hU_ne0, hU_sum, hc0, hc_van, fun i => ?_⟩
  have hzi_ball : z i ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; exact hz_lt1 i
  have hU_an : AnalyticAt ℂ U (z i) :=
    (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr hU_diff (z i) hzi_ball
  have h1_ord : (m i : ℕ∞) ≤ analyticOrderAt (fun w => U w - hSym.eval w) (z i) := by
    have hroot : (g.map Complex.ofRealHom).IsRoot (z i) := by
      rw [hg_map, hgC_roots]; exact ⟨i, rfl⟩
    have hm_eq : (g.map Complex.ofRealHom).rootMultiplicity (z i) = m i := by
      rw [hg_map]; exact hgC_mult i
    have h0 := hU_match (z i) hroot
    rw [hm_eq, hh_map] at h0
    exact h0
  have h2_ord : (m i : ℕ∞) ≤ analyticOrderAt (fun w => hSym.eval w - (jet i).eval (w - z i)) (z i) := by
    rcases hhSym_dvd i with ⟨q, hq⟩
    have hfn : (fun w => hSym.eval w - (jet i).eval (w - z i)) =
        fun w => (w - z i) ^ (m i) * q.eval w := by
      ext w
      have hw := congrArg (Polynomial.eval w) hq
      simpa [fac, target, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_comp] using hw
    rw [hfn]
    have hpow_an : AnalyticAt ℂ (fun w => (w - z i) ^ (m i)) (z i) :=
      (analyticAt_id.sub analyticAt_const).pow (m i)
    have hq_an : AnalyticAt ℂ (fun w => q.eval w) (z i) := poly_analyticAt_eval q (z i)
    change (m i : ℕ∞) ≤ analyticOrderAt ((fun w => (w - z i) ^ (m i)) * fun w => q.eval w) (z i)
    rw [analyticOrderAt_mul hpow_an hq_an]
    have hlin_an : AnalyticAt ℂ (fun w => w - z i) (z i) := analyticAt_id.sub analyticAt_const
    have hlin_ord : analyticOrderAt (fun w => w - z i) (z i) = 1 := by
      have hd : HasDerivAt (fun w : ℂ => w - z i) 1 (z i) := (hasDerivAt_id (z i)).sub_const (z i)
      exact hlin_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self _) (by rw [hd.deriv]; exact one_ne_zero)
    have hpow_ord : analyticOrderAt (fun w => (w - z i) ^ (m i)) (z i) = (m i : ℕ∞) := by
      change analyticOrderAt ((fun w => w - z i) ^ (m i)) (z i) = (m i : ℕ∞)
      rw [analyticOrderAt_pow hlin_an, hlin_ord, nsmul_eq_mul, mul_one]
    rw [hpow_ord]
    exact le_self_add
  -- Combine `U - hSym` and `hSym - target` via `iteratedDeriv_add`!
  have h1_an : AnalyticAt ℂ (fun w => U w - hSym.eval w) (z i) :=
    hU_an.sub (poly_analyticAt_eval hSym (z i))
  have htar_an : AnalyticAt ℂ (fun w => (jet i).eval (w - z i)) (z i) := by
    have heq : (fun w => (jet i).eval (w - z i)) = fun w => (target i).eval w := by
      ext w; simp [target, Polynomial.eval_comp]
    rw [heq]; exact poly_analyticAt_eval (target i) (z i)
  have h2_an : AnalyticAt ℂ (fun w => hSym.eval w - (jet i).eval (w - z i)) (z i) :=
    (poly_analyticAt_eval hSym (z i)).sub htar_an
  have hsum_fn : (fun w => U w - (jet i).eval (w - z i)) =
      (fun w => U w - hSym.eval w) + (fun w => hSym.eval w - (jet i).eval (w - z i)) := by
    ext w; simp [Pi.add_apply]
  rw [hsum_fn, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h1_an.add h2_an)]
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h1_an] at h1_ord
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h2_an] at h2_ord
  intro k hk
  rw [iteratedDeriv_add (h1_an.contDiffAt.of_le le_top) (h2_an.contDiffAt.of_le le_top),
    h1_ord k hk, h2_ord k hk, add_zero]

end GeneralizedSpectralConjecture
