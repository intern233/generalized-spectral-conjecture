import Mathlib
import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.WeightedSeries
import GeneralizedSpectralConjecture.StrongShiftEquiv
import GeneralizedSpectralConjecture.ScalarRenewal

/-!
# Holomorphic Disk Ring `𝒜_r(S)` and Common Polynomial Truncation

This module defines the ring `DiskRing r S` of power series over a unital subring `S ⊆ ℝ`
that converge holomorphically on an open neighborhood of the closed disk `{z : ℂ | ‖z‖ ≤ r}`,
establishes its analytic properties (evaluation, unit inversion, exact division across zeros,
finiteness of zeros), and proves the Common Truncation Theorem bridging exact elementary
equivalence over `DiskRing r S` to arbitrary-accuracy `IsElemPoly` approximation over `S[X]`.
-/

namespace GeneralizedSpectralConjecture

open scoped BigOperators Topology NNReal ENNReal Polynomial

/-! ### 1. Basic `HasWeightedNorm` monotonicity and polynomial membership -/

lemma hasWeightedNorm_of_le {p : PowerSeries ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) (h : HasWeightedNorm r₂ p) :
    HasWeightedNorm r₁ p := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle n) (norm_nonneg _)


lemma weightedNorm_sub_psTrunc_tendsto_zero {p : PowerSeries ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hp : HasWeightedNorm r p) :
    Filter.Tendsto (fun L : ℕ => weightedNorm r (p - (psTrunc L p : PowerSeries ℝ)))
      Filter.atTop (nhds 0) := by
  have htail : Filter.Tendsto (fun L : ℕ =>
      ∑' n : ℕ, if n ≤ L then (0 : ℝ) else ‖PowerSeries.coeff n p‖ * r ^ n)
      Filter.atTop (nhds 0) := by
    have hsum : Filter.Tendsto (fun L : ℕ =>
        ∑ n ∈ Finset.range (L + 1), ‖PowerSeries.coeff n p‖ * r ^ n)
        Filter.atTop (nhds (∑' n : ℕ, ‖PowerSeries.coeff n p‖ * r ^ n)) :=
      (hp.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have heq : ∀ L : ℕ,
        (∑' n : ℕ, if n ≤ L then (0 : ℝ) else ‖PowerSeries.coeff n p‖ * r ^ n) =
        (∑' n : ℕ, ‖PowerSeries.coeff n p‖ * r ^ n) -
          ∑ n ∈ Finset.range (L + 1), ‖PowerSeries.coeff n p‖ * r ^ n := by
      intro L
      have h1 : Summable (fun n : ℕ => if n ≤ L then ‖PowerSeries.coeff n p‖ * r ^ n else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (L + 1)) fun n hn => by
          rw [Finset.mem_range, not_lt] at hn; exact if_neg (by omega)
      have h2 : Summable (fun n : ℕ => if n ≤ L then (0 : ℝ) else ‖PowerSeries.coeff n p‖ * r ^ n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs; positivity; exact le_rfl) hp
      have hadd := h1.tsum_add h2
      have hsum_eq : (fun n : ℕ => (if n ≤ L then ‖PowerSeries.coeff n p‖ * r ^ n else 0) +
          (if n ≤ L then 0 else ‖PowerSeries.coeff n p‖ * r ^ n)) =
          fun n : ℕ => ‖PowerSeries.coeff n p‖ * r ^ n := by
        ext n; split_ifs <;> ring
      rw [hsum_eq] at hadd
      have hfin : (∑' n : ℕ, if n ≤ L then ‖PowerSeries.coeff n p‖ * r ^ n else 0) =
          ∑ n ∈ Finset.range (L + 1), ‖PowerSeries.coeff n p‖ * r ^ n := by
        rw [tsum_eq_sum (s := Finset.range (L + 1))]
        · refine Finset.sum_congr rfl fun n hn => if_pos (by rw [Finset.mem_range] at hn; omega)
        · intro n hn; rw [Finset.mem_range, not_lt] at hn; exact if_neg (by omega)
      rw [hfin] at hadd
      linarith
    simp_rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, ‖PowerSeries.coeff n p‖ * r ^ n)).sub hsum
  refine htail.congr fun L => ?_
  unfold weightedNorm
  congr 1; ext n
  rw [map_sub, Polynomial.coeff_coe, coeff_psTrunc]
  split_ifs <;> simp

/-! ### 2. The holomorphic disk subring `diskSubring r S` (`𝒜_r(S)`) -/

/-- The subring of `PowerSeries S` consisting of power series whose real-coefficient image has
finite weighted `R`-norm for some `R > max r 0` (equivalently, holomorphic on a neighborhood of
the closed complex disk `closedBall 0 r`). -/
def diskSubring (r : ℝ) (S : Subring ℝ) : Subring (PowerSeries S) where
  carrier := { p : PowerSeries S | ∃ R : ℝ, max r 0 < R ∧
    HasWeightedNorm R (PowerSeries.map (algebraMap S ℝ) p) }
  zero_mem' := ⟨max r 0 + 1, by linarith, by rw [map_zero]; exact hasWeightedNorm_zero _⟩
  one_mem' := ⟨max r 0 + 1, by linarith, by rw [map_one]; exact hasWeightedNorm_one _⟩
  add_mem' := by
    rintro p q ⟨R₁, hR₁, hp⟩ ⟨R₂, hR₂, hq⟩
    refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
    have hmin_nn : 0 ≤ min R₁ R₂ := le_of_lt (lt_of_le_of_lt (le_max_right r 0) (lt_min hR₁ hR₂))
    rw [map_add]
    exact hasWeightedNorm_add hmin_nn
      (hasWeightedNorm_of_le hmin_nn (min_le_left _ _) hp)
      (hasWeightedNorm_of_le hmin_nn (min_le_right _ _) hq)
  neg_mem' := by
    rintro p ⟨R, hR, hp⟩
    exact ⟨R, hR, by rw [map_neg]; exact hasWeightedNorm_neg hp⟩
  mul_mem' := by
    rintro p q ⟨R₁, hR₁, hp⟩ ⟨R₂, hR₂, hq⟩
    refine ⟨min R₁ R₂, lt_min hR₁ hR₂, ?_⟩
    have hmin_nn : 0 ≤ min R₁ R₂ := le_of_lt (lt_of_le_of_lt (le_max_right r 0) (lt_min hR₁ hR₂))
    rw [map_mul]
    exact hasWeightedNorm_mul hmin_nn
      (hasWeightedNorm_of_le hmin_nn (min_le_left _ _) hp)
      (hasWeightedNorm_of_le hmin_nn (min_le_right _ _) hq)

/-- Type alias for the holomorphic disk ring `𝒜_r(S)`. -/
abbrev DiskRing (r : ℝ) (S : Subring ℝ) := diskSubring r S

/-- The real power series image of an element of `DiskRing r S`. -/
noncomputable def diskToRealPS {r : ℝ} {S : Subring ℝ} : DiskRing r S →+* PowerSeries ℝ :=
  (PowerSeries.map (algebraMap S ℝ)).comp (diskSubring r S).subtype

/-- Embed a polynomial `P : S[X]` into `DiskRing r S`. -/
noncomputable def polyToDisk (r : ℝ) (S : Subring ℝ) : S[X] →+* DiskRing r S where
  toFun P := ⟨(P : PowerSeries S), max r 0 + 1, by linarith, by
    have hmap : PowerSeries.map (algebraMap S ℝ) (P : PowerSeries S) =
        ((P.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ) := by
      ext n; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
    rw [hmap]; exact hasWeightedNorm_of_poly (𝕜 := ℝ) (max r 0 + 1) _⟩
  map_one' := Subtype.ext Polynomial.coe_one
  map_mul' _ _ := Subtype.ext (Polynomial.coe_mul _ _)
  map_zero' := Subtype.ext Polynomial.coe_zero
  map_add' _ _ := Subtype.ext (Polynomial.coe_add _ _)

/-- Embed a constant `c : S` into `DiskRing r S`. -/
noncomputable def constToDisk (r : ℝ) (S : Subring ℝ) : S →+* DiskRing r S :=
  (polyToDisk r S).comp Polynomial.C

lemma diskRing_hasWeightedNorm {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) :
    HasWeightedNorm δ (diskToRealPS f) := by
  rcases f.2 with ⟨R, hR, hfR⟩
  exact hasWeightedNorm_of_le hδ0 (hδr.trans ((le_max_left r 0).trans hR.le)) hfR

/-- Formal multilinear series over `ℂ` associated to `f : DiskRing r S`. -/
noncomputable def diskFMSeries {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ((PowerSeries.coeff n f.val : S) : ℂ))

/-- Complex evaluation of `f : DiskRing r S` by summing its Taylor series. -/
noncomputable def evalDisk {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n

lemma diskFMSeries_radius_ge {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : HasWeightedNorm R (diskToRealPS f)) :
    ENNReal.ofReal R ≤ (diskFMSeries f).radius := by
  let Rnn : ℝ≥0 := ⟨R, hR0⟩
  have h1 : (Rnn : ℝ≥0∞) ≤ (diskFMSeries f).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    refine hR.congr fun n => ?_
    rw [diskFMSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    rfl
  have hReq : ENNReal.ofReal R = (Rnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR0]; rfl
  rwa [hReq]

lemma evalDisk_eq_ofScalarsSum {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (z : ℂ) :
    evalDisk f z = (diskFMSeries f).sum z := by
  rw [diskFMSeries]
  change evalDisk f z = FormalMultilinearSeries.ofScalarsSum _ z
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp [evalDisk, smul_eq_mul]

lemma evalDisk_hasFPowerSeriesOnBall {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {R : ℝ} (hR0 : 0 < R) (hR : HasWeightedNorm R (diskToRealPS f)) :
    HasFPowerSeriesOnBall (evalDisk f) (diskFMSeries f) 0 (ENNReal.ofReal R) := by
  have hrad := diskFMSeries_radius_ge f hR0.le hR
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR0
  have h := ((diskFMSeries f).hasFPowerSeriesOnBall (hpos.trans_le hrad)).mono hpos hrad
  have hfun : evalDisk f = (diskFMSeries f).sum := funext (evalDisk_eq_ofScalarsSum f)
  rwa [hfun]

lemma evalDisk_analyticOnNhd_ball {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {R : ℝ} (hR0 : 0 < R) (hR : HasWeightedNorm R (diskToRealPS f)) :
    AnalyticOnNhd ℂ (evalDisk f) (Metric.ball 0 R) := by
  have h := (evalDisk_hasFPowerSeriesOnBall f hR0 hR).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

lemma evalDisk_analyticOnNhd_closedBall {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) :
    AnalyticOnNhd ℂ (evalDisk f) (Metric.closedBall 0 r) := by
  rcases f.2 with ⟨R, hR, hfR⟩
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right r 0) hR
  have hrR : r < R := lt_of_le_of_lt (le_max_left r 0) hR
  exact (evalDisk_analyticOnNhd_ball f hR0 hfR).mono
    (Metric.closedBall_subset_ball hrR)

lemma evalDisk_summable_of_le {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {R : ℝ} (hR : HasWeightedNorm R (diskToRealPS f)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    Summable (fun n : ℕ => ((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hR
  rw [norm_mul, norm_pow, Complex.norm_real]
  have hcoeff : ‖PowerSeries.coeff n (diskToRealPS f)‖ = ‖((PowerSeries.coeff n f.val : S) : ℝ)‖ := rfl
  rw [hcoeff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (norm_nonneg _)

lemma evalDisk_summable_closedBall {r : ℝ} {S : Subring ℝ} (f : DiskRing r S)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    Summable (fun n : ℕ => ((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n) := by
  rcases f.2 with ⟨R, hR, hfR⟩
  exact evalDisk_summable_of_le f hfR (hz.trans ((le_max_left r 0).trans hR.le))

lemma evalDisk_zero {r : ℝ} {S : Subring ℝ} (z : ℂ) :
    evalDisk (0 : DiskRing r S) z = 0 := by
  simp [evalDisk]

lemma evalDisk_one {r : ℝ} {S : Subring ℝ} (z : ℂ) :
    evalDisk (1 : DiskRing r S) z = 1 := by
  unfold evalDisk
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma evalDisk_add {r : ℝ} {S : Subring ℝ} (f g : DiskRing r S) {z : ℂ}
    (hf : Summable (fun n : ℕ => ((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n))
    (hg : Summable (fun n : ℕ => ((PowerSeries.coeff n g.val : S) : ℂ) * z ^ n)) :
    evalDisk (f + g) z = evalDisk f z + evalDisk g z := by
  unfold evalDisk
  rw [← hf.tsum_add hg]
  congr 1; ext n
  change (((PowerSeries.coeff n (f.val + g.val) : S) : ℂ) * z ^ n) = _
  rw [map_add]; push_cast; ring

lemma evalDisk_neg {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (z : ℂ) :
    evalDisk (-f) z = - evalDisk f z := by
  unfold evalDisk
  rw [← tsum_neg]
  congr 1; ext n
  change (((PowerSeries.coeff n (-f.val) : S) : ℂ) * z ^ n) = _
  rw [map_neg]; push_cast; ring

lemma evalDisk_sub {r : ℝ} {S : Subring ℝ} (f g : DiskRing r S) {z : ℂ}
    (hf : Summable (fun n : ℕ => ((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n))
    (hg : Summable (fun n : ℕ => ((PowerSeries.coeff n g.val : S) : ℂ) * z ^ n)) :
    evalDisk (f - g) z = evalDisk f z - evalDisk g z := by
  rw [sub_eq_add_neg, evalDisk_add f (-g) hf, evalDisk_neg, sub_eq_add_neg]
  refine hg.neg.congr fun n => ?_
  change -(((PowerSeries.coeff n g.val : S) : ℂ) * z ^ n) =
    (((PowerSeries.coeff n (-g.val) : S) : ℂ) * z ^ n)
  rw [map_neg]; push_cast; ring

lemma evalDisk_mul_of_norm_summable {r : ℝ} {S : Subring ℝ} (f g : DiskRing r S) {z : ℂ}
    (hf : Summable (fun n : ℕ => ‖((PowerSeries.coeff n f.val : S) : ℂ) * z ^ n‖))
    (hg : Summable (fun n : ℕ => ‖((PowerSeries.coeff n g.val : S) : ℂ) * z ^ n‖)) :
    evalDisk (f * g) z = evalDisk f z * evalDisk g z := by
  unfold evalDisk
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  congr 1; ext n
  change (((PowerSeries.coeff n (f.val * g.val) : S) : ℂ) * z ^ n) = _
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.1 + p.2 = n := by simpa using hp
  rw [← hp', pow_add]; ring

/-- Ring homomorphism given by evaluating `DiskRing r S` at a point `z` with `‖z‖ ≤ r`. -/
noncomputable def evalDiskHom {r : ℝ} {S : Subring ℝ} (z : ℂ) (hz : ‖z‖ ≤ r) :
    DiskRing r S →+* ℂ where
  toFun f := evalDisk f z
  map_one' := evalDisk_one z
  map_zero' := evalDisk_zero z
  map_add' f g := evalDisk_add f g (evalDisk_summable_closedBall f hz) (evalDisk_summable_closedBall g hz)
  map_mul' f g := by
    apply evalDisk_mul_of_norm_summable f g
    · rcases f.2 with ⟨R, hR, hfR⟩
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hfR
      rw [norm_mul, norm_pow, Complex.norm_real]
      have hcoeff : ‖PowerSeries.coeff n (PowerSeries.map (algebraMap S ℝ) f.val)‖ =
          ‖((PowerSeries.coeff n f.val : S) : ℝ)‖ := by
        rw [PowerSeries.coeff_map]; rfl
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
        (hz.trans ((le_max_left r 0).trans hR.le)) n) (norm_nonneg _)
    · rcases g.2 with ⟨R, hR, hgR⟩
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgR
      rw [norm_mul, norm_pow, Complex.norm_real]
      have hcoeff : ‖PowerSeries.coeff n (PowerSeries.map (algebraMap S ℝ) g.val)‖ =
          ‖((PowerSeries.coeff n g.val : S) : ℝ)‖ := by
        rw [PowerSeries.coeff_map]; rfl
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
        (hz.trans ((le_max_left r 0).trans hR.le)) n) (norm_nonneg _)

lemma evalDisk_at_zero {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) :
    evalDisk f 0 = ((PowerSeries.constantCoeff f.val : S) : ℂ) := by
  unfold evalDisk
  rw [tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro n hn; simp [zero_pow hn]

lemma evalDisk_polyToDisk {r : ℝ} {S : Subring ℝ} (P : S[X]) (z : ℂ) :
    evalDisk (polyToDisk r S P) z = (P.map (Complex.ofRealHom.comp S.subtype)).eval z := by
  unfold evalDisk
  rw [tsum_eq_sum (s := Finset.range (P.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      simp [polyToDisk, Polynomial.coeff_coe, Polynomial.coeff_map]
    · exact Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _)
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [polyToDisk, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]

lemma evalDisk_constToDisk {r : ℝ} {S : Subring ℝ} (c : S) (z : ℂ) :
    evalDisk (constToDisk r S c) z = ((c : ℝ) : ℂ) := by
  simp [constToDisk, evalDisk_polyToDisk]

lemma evalDisk_det {r : ℝ} {S : Subring ℝ} {l : ℕ}
    (M : Matrix (Fin l) (Fin l) (DiskRing r S)) {z : ℂ} (hz : ‖z‖ ≤ r) :
    evalDisk M.det z = (M.map (fun f => evalDisk f z)).det := by
  change evalDiskHom z hz M.det = ((evalDiskHom z hz).mapMatrix M).det
  exact RingHom.map_det (evalDiskHom z hz) M

lemma evalDisk_conj {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (z : ℂ) :
    evalDisk f (starRingEnd ℂ z) = starRingEnd ℂ (evalDisk f z) := by
  unfold evalDisk
  rw [Complex.conj_tsum]
  congr 1; ext n
  simp

lemma evalDisk_real_im {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (x : ℝ) :
    (evalDisk f (x : ℂ)).im = 0 := by
  have h := evalDisk_conj f (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- Real-valued evaluation of `f : DiskRing r S` on real inputs `x : ℝ`. -/
noncomputable def evalDiskR {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (x : ℝ) : ℝ :=
  (evalDisk f (x : ℂ)).re

lemma evalDiskR_coe {r : ℝ} {S : Subring ℝ} (f : DiskRing r S) (x : ℝ) :
    ((evalDiskR f x : ℝ) : ℂ) = evalDisk f (x : ℂ) := by
  apply Complex.ext
  · simp [evalDiskR]
  · simp [evalDisk_real_im]

/-! ### 3. Cauchy coefficient extraction, unit inversion, exact division, and finite zeros -/

private lemma formalMultilinearSeries_eq_ofScalars (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p = FormalMultilinearSeries.ofScalars ℂ (fun n => p n (fun _ => 1)) := by
  ext n
  simp [FormalMultilinearSeries.ofScalars]

/-- **Cauchy Extraction Lemma**: if `f, h : DiskRing r S`, `f(0) = u ∈ Sˣ`, and `g : ℂ → ℂ` is
analytic on `ball 0 R` (`max r 0 < R`) with `evalDisk f z * g z = evalDisk h z` near `0`,
then the formal quotient `q = h * f⁻¹` lies in `DiskRing r S`, satisfies `f * q = h`, and
agrees with `g` on `closedBall 0 r`. -/
lemma diskMem_of_analytic_mul_eq {r : ℝ} {S : Subring ℝ}
    (f h : DiskRing r S) (u : Sˣ) (hu : PowerSeries.constantCoeff f.val = (u : S))
    {R : ℝ} (hR : max r 0 < R) (g : ℂ → ℂ)
    (hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R))
    (hmul : ∀ᶠ z in 𝓝 (0 : ℂ), evalDisk f z * g z = evalDisk h z) :
    ∃ q : DiskRing r S, f * q = h ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, evalDisk q z = g z := by
  let R₁ : ℝ := (max r 0 + R) / 2
  let R₂ : ℝ := (R₁ + R) / 2
  have hR₁_gt : max r 0 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hR₂_lt : R₂ < R := by dsimp [R₁, R₂]; linarith
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt (le_max_right r 0) hR₁_gt
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁_lt
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 R₂) :=
    (hg_an.mono (Metric.closedBall_subset_ball hR₂_lt)).differentiableOn
  let R₂nn : ℝ≥0 := ⟨R₂, hR₂_pos.le⟩
  have hfps_g : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R₂nn) 0 R₂nn :=
    hg_diff.hasFPowerSeriesOnBall (show (0 : ℝ≥0) < R₂nn from hR₂_pos)
  let c : ℕ → ℂ := fun n => cauchyPowerSeries g 0 R₂nn n (fun _ => 1)
  have hF_eq : cauchyPowerSeries g 0 R₂nn = FormalMultilinearSeries.ofScalars ℂ c :=
    formalMultilinearSeries_eq_ofScalars _
  rw [hF_eq] at hfps_g
  let R₁nn : ℝ≥0 := ⟨R₁, hR₁_pos.le⟩
  have hR₁_lt_rad : (R₁nn : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    have h1 : (R₁nn : ℝ≥0∞) < (R₂nn : ℝ≥0∞) := by exact_mod_cast hR₁_lt
    exact h1.trans_le hfps_g.r_le
  have hc_sum : Summable (fun n : ℕ => ‖c n‖ * R₁ ^ n) := by
    have h := (FormalMultilinearSeries.ofScalars ℂ c).summable_norm_mul_pow hR₁_lt_rad
    refine h.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rfl
  -- Now compare Taylor series at `0` using `evalDisk f z * g z = evalDisk h z` near `0`!
  rcases f.2 with ⟨Rf, hRf, hfRf⟩
  rcases h.2 with ⟨Rh, hRh, hhRh⟩
  have hRf0 : 0 < Rf := lt_of_le_of_lt (le_max_right r 0) hRf
  have hRh0 : 0 < Rh := lt_of_le_of_lt (le_max_right r 0) hRh
  let ρ₀ : ℝ := min (min R₁ Rf) Rh
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hR₁_pos hRf0) hRh0
  let fC : PowerSeries ℂ := PowerSeries.map (Complex.ofRealHom.comp S.subtype) f.val
  let hC : PowerSeries ℂ := PowerSeries.map (Complex.ofRealHom.comp S.subtype) h.val
  let gC : PowerSeries ℂ := PowerSeries.mk c
  let pProd : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => PowerSeries.coeff n (fC * gC))
  have hf_sum_ρ : Summable (fun n : ℕ => ‖PowerSeries.coeff n fC‖ * ρ₀ ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hfRf
    have hc : ‖PowerSeries.coeff n fC‖ = ‖PowerSeries.coeff n (diskToRealPS f)‖ := by
      simp only [fC, diskToRealPS, PowerSeries.coeff_map, RingHom.comp_apply,
        Complex.ofRealHom_eq_coe, Subring.coe_subtype, Complex.norm_real]
      rfl
    rw [hc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ₀_pos.le ((min_le_left _ _).trans (min_le_right _ _)) n) (norm_nonneg _)
  have hg_sum_ρ : Summable (fun n : ℕ => ‖c n‖ * ρ₀ ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hc_sum
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ₀_pos.le ((min_le_left _ _).trans (min_le_left _ _)) n) (norm_nonneg _)
  have hprod_sum_ρ : Summable (fun n : ℕ => ‖PowerSeries.coeff n (fC * gC)‖ * ρ₀ ^ n) := by
    have h := hasWeightedNorm_mul hρ₀_pos.le
      (show HasWeightedNorm ρ₀ fC from hf_sum_ρ)
      (show HasWeightedNorm ρ₀ gC from by simpa [HasWeightedNorm, gC] using hg_sum_ρ)
    exact h
  have hfps_fg : HasFPowerSeriesOnBall (fun z => evalDisk f z * g z) pProd 0 (ENNReal.ofReal ρ₀) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hρ₀_pos, ?_⟩
    · let ρnn : ℝ≥0 := ⟨ρ₀, hρ₀_pos.le⟩
      have hrad : (ρnn : ℝ≥0∞) ≤ pProd.radius := by
        apply FormalMultilinearSeries.le_radius_of_summable
        refine hprod_sum_ρ.congr fun n => ?_
        dsimp only [pProd, ρnn]
        rw [FormalMultilinearSeries.ofScalars_norm]
        rfl
      have hReq : ENNReal.ofReal ρ₀ = (ρnn : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hρ₀_pos.le]; rfl
      rwa [hReq]
    · intro z hz
      rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hz
      have hfz : HasSum (fun n : ℕ => PowerSeries.coeff n fC * z ^ n) (evalDisk f z) := by
        have hs := evalDisk_summable_of_le f hfRf
          (hz.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        simpa [evalDisk, fC, PowerSeries.coeff_map] using hs.hasSum
      have hgz : HasSum (fun n : ℕ => c n * z ^ n) (g z) := by
        have hmem : z ∈ Metric.eball (0 : ℂ) R₂nn := by
          rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
          exact hz.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans hR₁_lt.le)
        have hhs := hfps_g.hasSum hmem
        simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hhs
      have hfnorm : Summable (fun n : ℕ => ‖PowerSeries.coeff n fC * z ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf_sum_ρ
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _)
      have hgnorm : Summable (fun n : ℕ => ‖c n * z ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg_sum_ρ
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _)
      -- Convert Cauchy-product `HasSum` to `pProd` `HasSum`
      have hsum_eq : (fun n : ℕ => pProd n (fun _ => z)) =
          fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff p.1 fC * z ^ p.1) * (c p.2 * z ^ p.2) := by
        ext n
        dsimp only [pProd]
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, PowerSeries.coeff_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = n := by simpa using hp
        simp only [gC, PowerSeries.coeff_mk]
        rw [← hp', pow_add]; ring
      rw [zero_add, hsum_eq]
      have hps_sum : Summable (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.coeff p.1 fC * z ^ p.1) * (c p.2 * z ^ p.2)) := by
        rw [← hsum_eq]
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hprod_sum_ρ
        dsimp only [pProd]
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _)
      have hval : (∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (PowerSeries.coeff p.1 fC * z ^ p.1) * (c p.2 * z ^ p.2)) = evalDisk f z * g z := by
        rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfnorm hgnorm,
          hfz.tsum_eq, hgz.tsum_eq]
      rw [← hval]
      exact hps_sum.hasSum
  have hfps_h := evalDisk_hasFPowerSeriesOnBall h hRh0 hhRh
  have hseries_eq : pProd = diskFMSeries h :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hfps_fg.hasFPowerSeriesAt
      hfps_h.hasFPowerSeriesAt hmul
  have hfgC_eq : fC * gC = hC := by
    ext n
    have h1 := congrArg (fun F : FormalMultilinearSeries ℂ ℂ ℂ => F n (fun _ => 1)) hseries_eq
    simpa [pProd, diskFMSeries, hC, PowerSeries.coeff_map,
      FormalMultilinearSeries.ofScalars_apply_eq] using h1
  -- Identify `gC` with the image of `q_ps = h.val * invOfUnit f.val u`!
  let q_ps : PowerSeries S := h.val * PowerSeries.invOfUnit f.val u
  have hf_inv : f.val * PowerSeries.invOfUnit f.val u = 1 :=
    PowerSeries.mul_invOfUnit f.val u hu
  have hqC : gC = PowerSeries.map (Complex.ofRealHom.comp S.subtype) q_ps := by
    have h1 : fC * PowerSeries.map (Complex.ofRealHom.comp S.subtype) (PowerSeries.invOfUnit f.val u) = 1 := by
      rw [← map_mul, hf_inv, map_one]
    calc gC = (PowerSeries.map (Complex.ofRealHom.comp S.subtype) (PowerSeries.invOfUnit f.val u) * fC) * gC := by
            rw [mul_comm _ fC, h1, one_mul]
      _ = PowerSeries.map (Complex.ofRealHom.comp S.subtype) (PowerSeries.invOfUnit f.val u) * (fC * gC) := by
            rw [mul_assoc]
      _ = PowerSeries.map (Complex.ofRealHom.comp S.subtype) (PowerSeries.invOfUnit f.val u) * hC := by
            rw [hfgC_eq]
      _ = PowerSeries.map (Complex.ofRealHom.comp S.subtype) q_ps := by
            dsimp [q_ps, hC]; rw [map_mul, mul_comm]
  have hc_eq : ∀ n : ℕ, c n = ((PowerSeries.coeff n q_ps : S) : ℂ) := by
    intro n
    have h1 := congrArg (PowerSeries.coeff n) hqC
    simpa [gC, PowerSeries.coeff_map] using h1
  have hq_mem : q_ps ∈ diskSubring r S := by
    refine ⟨R₁, hR₁_gt, ?_⟩
    refine hc_sum.congr fun n => ?_
    rw [hc_eq n, Complex.norm_real, PowerSeries.coeff_map]
    rfl
  let q : DiskRing r S := ⟨q_ps, hq_mem⟩
  refine ⟨q, ?_, ?_⟩
  · apply Subtype.ext
    change f.val * (h.val * PowerSeries.invOfUnit f.val u) = h.val
    rw [← mul_assoc, mul_comm f.val h.val, mul_assoc, hf_inv, mul_one]
  · -- `evalDisk q` and `g` are both analytic on `ball 0 R` (Wait: `q` might only have radius `R₁`!)
    -- WAIT: `g` is analytic on `ball 0 R`, so by Cauchy on EVERY `closedBall 0 R'` with `R' < R`,
    -- `q` actually has radius `≥ R`! Let's prove `evalDisk q z = g z` for every `z ∈ ball 0 R`!
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    let R' : ℝ := (max ‖z‖ R₁ + R) / 2
    have hR'_gt_z : ‖z‖ < R' := by
      have : max ‖z‖ R₁ < R := max_lt hz (hR₁_lt.trans hR₂_lt)
      dsimp [R']; linarith [le_max_left ‖z‖ R₁]
    have hR'_gt_R₁ : R₁ < R' := by
      have : max ‖z‖ R₁ < R := max_lt hz (hR₁_lt.trans hR₂_lt)
      dsimp [R']; linarith [le_max_right ‖z‖ R₁]
    have hR'_lt_R : R' < R := by
      have : max ‖z‖ R₁ < R := max_lt hz (hR₁_lt.trans hR₂_lt)
      dsimp [R']; linarith
    have hR'_pos : 0 < R' := hR₁_pos.trans hR'_gt_R₁
    let R'nn : ℝ≥0 := ⟨R', hR'_pos.le⟩
    have hfps_g' : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 R'nn) 0 R'nn :=
      ((hg_an.mono (Metric.closedBall_subset_ball hR'_lt_R)).differentiableOn).hasFPowerSeriesOnBall
        (show (0 : ℝ≥0) < R'nn from hR'_pos)
    have hfps_eq : cauchyPowerSeries g 0 R'nn = FormalMultilinearSeries.ofScalars ℂ c :=
      hfps_g'.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_g.hasFPowerSeriesAt
    rw [hfps_eq] at hfps_g'
    have hz_mem : z ∈ Metric.eball (0 : ℂ) R'nn := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]; exact hR'_gt_z
    have hhs := hfps_g'.hasSum hz_mem
    have htsum : (∑' n : ℕ, ((PowerSeries.coeff n q.val : S) : ℂ) * z ^ n) = g z := by
      have hhs' : HasSum (fun n : ℕ => ((PowerSeries.coeff n q.val : S) : ℂ) * z ^ n) (g z) := by
        simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hc_eq, mul_comm] using hhs
      exact hhs'.tsum_eq
    exact htsum

/-- **Unit Inversion in `DiskRing r S`**: if `f(0) ∈ Sˣ` and `evalDisk f z ≠ 0` on `closedBall 0 r`,
then `f` is a unit in `DiskRing r S`. -/
lemma disk_inv_of_ne_zero {r : ℝ} {S : Subring ℝ} (hr : 0 < r)
    (f : DiskRing r S) (u : Sˣ) (hu : PowerSeries.constantCoeff f.val = (u : S))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z ≠ 0) :
    ∃ g : DiskRing r S, f * g = 1 := by
  rcases f.2 with ⟨Rf, hRf, hfRf⟩
  have hRf0 : 0 < Rf := lt_of_le_of_lt (le_max_right r 0) hRf
  have hrRf : r < Rf := lt_of_le_of_lt (le_max_left r 0) hRf
  have hcont : ContinuousOn (evalDisk f) (Metric.ball 0 Rf) :=
    (evalDisk_analyticOnNhd_ball f hRf0 hfRf).continuousOn
  -- Since `evalDisk f` is continuous and nonzero on compact `closedBall 0 r`, it is nonzero on
  -- some strictly larger ball `ball 0 R` (`r < R ≤ Rf`).
  have hopen : ∃ R : ℝ, r < R ∧ R ≤ Rf ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, evalDisk f z ≠ 0 := by
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ {z ∈ Metric.ball (0 : ℂ) Rf | evalDisk f z ≠ 0} :=
      fun z hz => ⟨Metric.closedBall_subset_ball hrRf hz, hne z hz⟩
    have hisOpen : IsOpen {z ∈ Metric.ball (0 : ℂ) Rf | evalDisk f z ≠ 0} := by
      have h1 : IsOpen (Metric.ball (0 : ℂ) Rf) := Metric.isOpen_ball
      have hcont' : ContinuousOn (fun z => evalDisk f z) (Metric.ball 0 Rf) := hcont
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hzb, hzn⟩
      have hca : ContinuousAt (evalDisk f) z := hcont'.continuousAt (h1.mem_nhds hzb)
      have hne_ev : ∀ᶠ w in 𝓝 z, evalDisk f w ≠ 0 := hca.eventually_ne hzn
      filter_upwards [h1.mem_nhds hzb, hne_ev] with w hwb hwn
      exact ⟨hwb, hwn⟩
    -- Cover compact `closedBall 0 r` or use `IsCompact.exists_thickening_subset_open`!
    rcases (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hisOpen hsub with
      ⟨δ, hδ_pos, hthick⟩
    let R : ℝ := min (r + δ / 2) Rf
    refine ⟨R, lt_min (by linarith) hrRf, min_le_right _ _, fun z hz => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_lt : ‖z‖ < r + δ / 2 := hz.trans_le (min_le_left _ _)
    have hz_mem : z ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r) := by
      rw [Metric.mem_thickening_iff]
      by_cases hzr : ‖z‖ ≤ r
      · exact ⟨z, by simpa using hzr, by simpa using hδ_pos⟩
      · push Not at hzr
        have hz0 : 0 < ‖z‖ := hr.trans hzr
        let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
        refine ⟨w, ?_, ?_⟩
        · simp only [Metric.mem_closedBall, dist_zero_right, w, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (div_pos hr hz0)]
          rw [div_mul_cancel₀ _ hz0.ne']
        · rw [dist_eq_norm]
          have hsub_eq : z - w = (((1 - r / ‖z‖ : ℝ) : ℂ)) * z := by dsimp [w]; push_cast; ring
          rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr ((div_lt_one hz0).mpr hzr)), sub_mul, one_mul,
            div_mul_cancel₀ _ hz0.ne']
          linarith
    exact (hthick hz_mem).2
  rcases hopen with ⟨R, hrR, hRRf, hne_R⟩
  have hmaxR : max r 0 < R := max_lt hrR (hr.trans hrR)
  have hg_an : AnalyticOnNhd ℂ (fun z => (evalDisk f z)⁻¹) (Metric.ball 0 R) :=
    ((evalDisk_analyticOnNhd_ball f hRf0 hfRf).mono (Metric.ball_subset_ball hRRf)).inv hne_R
  have hmul : ∀ᶠ z in 𝓝 (0 : ℂ), evalDisk f z * (evalDisk f z)⁻¹ = evalDisk (1 : DiskRing r S) z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hr.trans hrR))] with z hz
    rw [mul_inv_cancel₀ (hne_R z hz), evalDisk_one]
  rcases diskMem_of_analytic_mul_eq f 1 u hu hmaxR (fun z => (evalDisk f z)⁻¹) hg_an hmul with
    ⟨g, hfg, _⟩
  exact ⟨g, hfg⟩

/-- **Finiteness of zeros on `closedBall 0 r`**: if `f : DiskRing r S` satisfies `f(0) ≠ 0`, then
`evalDisk f` has only finitely many zeros in `Metric.closedBall (0 : ℂ) r`. -/
lemma finite_zeros_closedBall {r : ℝ} {S : Subring ℝ} (_hr : 0 < r)
    (f : DiskRing r S) (hf0 : PowerSeries.constantCoeff f.val ≠ 0) :
    {z ∈ Metric.closedBall (0 : ℂ) r | evalDisk f z = 0}.Finite := by
  rcases f.2 with ⟨R, hR, hfR⟩
  have hR0 : 0 < R := lt_of_le_of_lt (le_max_right r 0) hR
  have hrR : r < R := lt_of_le_of_lt (le_max_left r 0) hR
  have han : AnalyticOnNhd ℂ (evalDisk f) (Metric.ball 0 R) := evalDisk_analyticOnNhd_ball f hR0 hfR
  have h0ne : evalDisk f 0 ≠ 0 := by
    rw [evalDisk_at_zero]
    intro h
    apply hf0
    apply Subtype.ext
    exact Complex.ofReal_injective (by simpa using h)
  have hord_ne_top : ∀ z ∈ Metric.ball (0 : ℂ) R, analyticOrderAt (evalDisk f) z ≠ ⊤ := by
    intro z hz
    have h0_ord : analyticOrderAt (evalDisk f) 0 ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro hev
      exact h0ne hev.self_of_nhds
    exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R).isPreconnected
      (Metric.mem_ball_self hR0) hz h0_ord
  let Z : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) r | evalDisk f z = 0}
  have hZ_closed : IsClosed Z := by
    have hcont : ContinuousOn (evalDisk f) (Metric.closedBall 0 r) :=
      (evalDisk_analyticOnNhd_closedBall f).continuousOn
    exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hZ_compact : IsCompact Z := (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset hZ_closed (fun _ h => h.1)
  have hZ_disc : DiscreteTopology Z := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro ⟨z, hz⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hrR hz.1
    have hne_ev : ∀ᶠ w in 𝓝[≠] z, evalDisk f w ≠ 0 := by
      have ha : AnalyticAt ℂ (evalDisk f) z := han z hz_ball
      have hnt := hord_ne_top z hz_ball
      rcases (ha.analyticOrderAt_eq_natCast (n := analyticOrderNatAt (evalDisk f) z)).mp
        (Nat.cast_analyticOrderNatAt hnt).symm with ⟨g, hg_an, hgz, hfg⟩
      have hg_ne : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg_an.continuousAt.eventually_ne hgz
      filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hg_ne, self_mem_nhdsWithin] with w hfw hgw hwne
      rw [hfw, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hwne)) hgw
    rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne_ev with ⟨U, hU_nhds, hU_sub⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hzV⟩
    have heq : ({⟨z, hz⟩} : Set Z) = Subtype.val ⁻¹' V := by
      ext ⟨w, hw⟩
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq, Set.mem_preimage]
      constructor
      · rintro rfl; exact hzV
      · intro hwV
        by_contra hne
        exact (hU_sub ⟨hVU hwV, hne⟩) hw.2
    rw [heq]
    exact hV_open.preimage continuous_subtype_val
  have hcs : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_compact
  have hcov : (Set.univ : Set Z) ⊆ ⋃ x : Z, ({x} : Set Z) := fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩
  rcases hcs.isCompact_univ.elim_finite_subcover (fun x : Z => ({x} : Set Z))
      (fun x => isOpen_discrete {x}) hcov with ⟨t, ht⟩
  have hfin_univ : (Set.univ : Set Z).Finite :=
    (t.finite_toSet.biUnion fun x _ => Set.finite_singleton x).subset ht
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_univ)

/-- **Exact Division across Zeros in `DiskRing r S`**: if `f, h : DiskRing r S`, `f(0) = u ∈ Sˣ`,
and at every zero `z ∈ closedBall 0 r` of `evalDisk f` we have
`analyticOrderAt (evalDisk f) z ≤ analyticOrderAt (evalDisk h) z`, then `∃ q : DiskRing r S, f * q = h`. -/
lemma disk_div_of_analyticOrder_le {r : ℝ} {S : Subring ℝ} (hr : 0 < r)
    (f h : DiskRing r S) (u : Sˣ) (hu : PowerSeries.constantCoeff f.val = (u : S))
    (hord : ∀ z ∈ Metric.closedBall (0 : ℂ) r, evalDisk f z = 0 →
      analyticOrderAt (evalDisk f) z ≤ analyticOrderAt (evalDisk h) z) :
    ∃ q : DiskRing r S, f * q = h := by
  classical
  rcases f.2 with ⟨Rf, hRf, hfRf⟩
  rcases h.2 with ⟨Rh, hRh, hhRh⟩
  have hRf0 : 0 < Rf := lt_of_le_of_lt (le_max_right r 0) hRf
  have hRh0 : 0 < Rh := lt_of_le_of_lt (le_max_right r 0) hRh
  let R₀ : ℝ := min Rf Rh
  have hrR₀ : r < R₀ := lt_min (lt_of_le_of_lt (le_max_left r 0) hRf) (lt_of_le_of_lt (le_max_left r 0) hRh)
  have hR₀0 : 0 < R₀ := hr.trans hrR₀
  have hf_an0 : AnalyticOnNhd ℂ (evalDisk f) (Metric.ball 0 R₀) :=
    (evalDisk_analyticOnNhd_ball f hRf0 hfRf).mono (Metric.ball_subset_ball (min_le_left _ _))
  have hh_an0 : AnalyticOnNhd ℂ (evalDisk h) (Metric.ball 0 R₀) :=
    (evalDisk_analyticOnNhd_ball h hRh0 hhRh).mono (Metric.ball_subset_ball (min_le_right _ _))
  -- Step 1: Choose `R ∈ (r, R₀)` so that `f` has NO zeros in `ball 0 R \ closedBall 0 r`.
  -- Indeed, `f` has only finitely many zeros in `closedBall 0 ((r + R₀) / 2)`!
  let Rmid : ℝ := (r + R₀) / 2
  have hrRmid : r < Rmid := by dsimp [Rmid]; linarith
  have hRmidR₀ : Rmid < R₀ := by dsimp [Rmid]; linarith
  have hRmid0 : 0 < Rmid := hr.trans hrRmid
  have hf0_ne : PowerSeries.constantCoeff f.val ≠ 0 := by
    rw [hu]; exact Units.ne_zero u
  have hf_mem_mid : f.val ∈ diskSubring Rmid S :=
    ⟨Rf, max_lt (hRmidR₀.trans_le (min_le_left _ _)) hRf0, hfRf⟩
  have hZ_fin : {z ∈ Metric.closedBall (0 : ℂ) Rmid | evalDisk f z = 0}.Finite := by
    simpa [evalDisk] using finite_zeros_closedBall hRmid0 ⟨f.val, hf_mem_mid⟩ hf0_ne
  let Zout : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) Rmid | evalDisk f z = 0 ∧ r < ‖z‖}
  have hZout_fin : Zout.Finite := hZ_fin.subset fun z hz => ⟨hz.1, hz.2.1⟩
  have hR_ex : ∃ R : ℝ, r < R ∧ R ≤ Rmid ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, evalDisk f z = 0 → ‖z‖ ≤ r := by
    by_cases hemp : Zout = ∅
    · refine ⟨Rmid, hrRmid, le_rfl, fun z hz hfz => ?_⟩
      by_contra hgt; push Not at hgt
      have hmem : z ∈ Zout := ⟨Metric.ball_subset_closedBall hz, hfz, hgt⟩
      rw [hemp] at hmem; exact hmem
    · let Sfin : Finset ℝ := hZout_fin.toFinset.image norm
      have hSne : Sfin.Nonempty := by
        rcases Set.nonempty_iff_ne_empty.mpr hemp with ⟨z, hz⟩
        exact ⟨‖z‖, Finset.mem_image.mpr ⟨z, hZout_fin.mem_toFinset.mpr hz, rfl⟩⟩
      let m := Sfin.min' hSne
      have hm_gt : r < m := by
        have hm_mem := Finset.min'_mem Sfin hSne
        rcases Finset.mem_image.mp hm_mem with ⟨z, hz, hzm⟩
        dsimp [m]; rw [← hzm]
        exact (hZout_fin.mem_toFinset.mp hz).2.2
      refine ⟨min Rmid ((r + m) / 2), lt_min hrRmid (by linarith), min_le_left _ _, fun z hz hfz => ?_⟩
      by_contra hgt; push Not at hgt
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz_lt_mid : ‖z‖ < Rmid := hz.trans_le (min_le_left _ _)
      have hz_lt_avg : ‖z‖ < (r + m) / 2 := hz.trans_le (min_le_right _ _)
      have hmem : z ∈ Zout := ⟨by simpa using hz_lt_mid.le, hfz, hgt⟩
      have hm_le : m ≤ ‖z‖ := Finset.min'_le Sfin ‖z‖
        (Finset.mem_image.mpr ⟨z, hZout_fin.mem_toFinset.mpr hmem, rfl⟩)
      linarith
  rcases hR_ex with ⟨R, hrR, hRRmid, hno_out⟩
  have hR_lt_R₀ : R < R₀ := hRRmid.trans_lt hRmidR₀
  have hmaxR : max r 0 < R := max_lt hrR (hr.trans hrR)
  -- Step 2: At every `z ∈ ball 0 R`, `h / f` extends analytically to a neighborhood of `z`!
  have hlocal : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ∃ g_z : ℂ → ℂ, AnalyticAt ℂ g_z z ∧ ∀ᶠ w in 𝓝 z, evalDisk f w * g_z w = evalDisk h w := by
    intro z hz
    have hz0 : z ∈ Metric.ball (0 : ℂ) R₀ := Metric.ball_subset_ball hR_lt_R₀.le hz
    have hfa : AnalyticAt ℂ (evalDisk f) z := hf_an0 z hz0
    have hha : AnalyticAt ℂ (evalDisk h) z := hh_an0 z hz0
    by_cases hfz : evalDisk f z = 0
    · have hzr : z ∈ Metric.closedBall (0 : ℂ) r := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hno_out z hz hfz
      have h0ne : evalDisk f 0 ≠ 0 := by
        rw [evalDisk_at_zero]
        intro h0; apply hf0_ne; apply Subtype.ext; exact Complex.ofReal_injective (by simpa using h0)
      have hnt : analyticOrderAt (evalDisk f) z ≠ ⊤ :=
        hf_an0.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R₀).isPreconnected
          (Metric.mem_ball_self hR₀0) hz0
          (by rw [ne_eq, analyticOrderAt_eq_top]; intro hev; exact h0ne hev.self_of_nhds)
      let m := analyticOrderNatAt (evalDisk f) z
      have hfm : analyticOrderAt (evalDisk f) z = (m : ℕ∞) := by simp [m, hnt]
      have hhm : (m : ℕ∞) ≤ analyticOrderAt (evalDisk h) z := hfm ▸ hord z hzr hfz
      rcases (hfa.analyticOrderAt_eq_natCast.mp hfm) with ⟨f₁, hf₁_an, hf₁z, hff₁⟩
      rcases (natCast_le_analyticOrderAt hha).mp hhm with ⟨h₁, hh₁_an, hhh₁⟩
      refine ⟨fun w => h₁ w / f₁ w, hh₁_an.div hf₁_an hf₁z, ?_⟩
      have hf₁_ne : ∀ᶠ w in 𝓝 z, f₁ w ≠ 0 := hf₁_an.continuousAt.eventually_ne hf₁z
      filter_upwards [hff₁, hhh₁, hf₁_ne] with w hfw hhw hf₁w
      rw [hfw, hhw, smul_eq_mul, smul_eq_mul]
      field_simp [hf₁w]
    · refine ⟨fun w => evalDisk h w / evalDisk f w, hha.div hfa hfz, ?_⟩
      filter_upwards [hfa.continuousAt.eventually_ne hfz] with w hfw
      exact mul_div_cancel₀ _ hfw
  -- Glue the unique analytic quotient on `ball 0 R`!
  let g : ℂ → ℂ := fun z =>
    if hz : z ∈ Metric.ball (0 : ℂ) R then (hlocal z hz).choose z else 0
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := by
    intro z hz
    let g_z := (hlocal z hz).choose
    have hg_z_an : AnalyticAt ℂ g_z z := (hlocal z hz).choose_spec.1
    have hg_z_eq : ∀ᶠ w in 𝓝 z, evalDisk f w * g_z w = evalDisk h w := (hlocal z hz).choose_spec.2
    -- Show `g =ᶠ[𝓝 z] g_z`!
    have h0ne : evalDisk f 0 ≠ 0 := by
      rw [evalDisk_at_zero]
      intro h0; apply hf0_ne; apply Subtype.ext; exact Complex.ofReal_injective (by simpa using h0)
    have hfa : AnalyticAt ℂ (evalDisk f) z := hf_an0 z (Metric.ball_subset_ball hR_lt_R₀.le hz)
    have hnt : analyticOrderAt (evalDisk f) z ≠ ⊤ :=
      hf_an0.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R₀).isPreconnected
        (Metric.mem_ball_self hR₀0) (Metric.ball_subset_ball hR_lt_R₀.le hz)
        (by rw [ne_eq, analyticOrderAt_eq_top]; intro hev; exact h0ne hev.self_of_nhds)
    -- At every `w` near `z`, `g_w` and `g_z` are continuous at `w` and agree on `{u | evalDisk f u ≠ 0}`
    -- which is dense near `w`, hence `g w = g_w w = g_z w`!
    have hgg : g =ᶠ[𝓝 z] g_z := by
      have hopen_ball : Metric.ball (0 : ℂ) R ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
      rcases eventually_nhds_iff.mp ((hg_z_eq.and hopen_ball).and hg_z_an.eventually_analyticAt) with
        ⟨U, hU, hU_open, hzU⟩
      filter_upwards [hU_open.mem_nhds hzU] with w hwU
      have hwR : w ∈ Metric.ball (0 : ℂ) R := (hU w hwU).1.2
      change (if hw : w ∈ Metric.ball (0 : ℂ) R then (hlocal w hw).choose w else 0) = g_z w
      rw [dif_pos hwR]
      let g_w := (hlocal w hwR).choose
      have hg_w_an : AnalyticAt ℂ g_w w := (hlocal w hwR).choose_spec.1
      have hg_w_eq : ∀ᶠ u in 𝓝 w, evalDisk f u * g_w u = evalDisk h u := (hlocal w hwR).choose_spec.2
      have hfa_w : AnalyticAt ℂ (evalDisk f) w := hf_an0 w (Metric.ball_subset_ball hR_lt_R₀.le hwR)
      have hnt_w : analyticOrderAt (evalDisk f) w ≠ ⊤ :=
        hf_an0.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 R₀).isPreconnected
          (Metric.mem_ball_self hR₀0) (Metric.ball_subset_ball hR_lt_R₀.le hwR)
          (by rw [ne_eq, analyticOrderAt_eq_top]; intro hev; exact h0ne hev.self_of_nhds)
      have hf_punc : ∀ᶠ u in 𝓝[≠] w, evalDisk f u ≠ 0 := by
        rcases (hfa_w.analyticOrderAt_eq_natCast (n := analyticOrderNatAt (evalDisk f) w)).mp
          (by simp [hnt_w]) with ⟨f₁, hf₁_an, hf₁w, hff₁⟩
        filter_upwards [nhdsWithin_le_nhds hff₁,
          nhdsWithin_le_nhds (hf₁_an.continuousAt.eventually_ne hf₁w), self_mem_nhdsWithin] with u hfu hf₁u hune
        rw [hfu, smul_eq_mul]; exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hune)) hf₁u
      have heq_punc : ∀ᶠ u in 𝓝[≠] w, g_w u = g_z u := by
        filter_upwards [nhdsWithin_le_nhds hg_w_eq,
          nhdsWithin_le_nhds (hU_open.mem_nhds hwU), hf_punc] with u huw huU hfu
        exact mul_left_cancel₀ hfu (huw.trans (hU u huU).1.1.symm)
      have hg_z_cont_w : ContinuousAt g_z w := (hU w hwU).2.continuousAt
      exact tendsto_nhds_unique (hg_w_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hg_z_cont_w.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
    exact hg_z_an.congr hgg.symm
  have hmul : ∀ᶠ z in 𝓝 (0 : ℂ), evalDisk f z * g z = evalDisk h z := by
    have h0R : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self (hr.trans hrR)
    filter_upwards [Metric.isOpen_ball.mem_nhds h0R, (hlocal 0 h0R).choose_spec.2,
      (hg_an 0 h0R).continuousAt.tendsto.eventually_mem (isOpen_univ.mem_nhds trivial)] with z hzR _ _
    have hfz : evalDisk f z * g z = evalDisk h z := by
      change evalDisk f z * (if hz : z ∈ Metric.ball (0 : ℂ) R then (hlocal z hz).choose z else 0) = evalDisk h z
      rw [dif_pos hzR]
      exact (hlocal z hzR).choose_spec.2.self_of_nhds
    exact hfz
  rcases diskMem_of_analytic_mul_eq f h u hu hmaxR g hg_an hmul with ⟨q, hfq, _⟩
  exact ⟨q, hfq⟩

/-! ### 4. Matrix weighted norm, elementary matrices over `DiskRing r S`, and Common Truncation -/

/-- Matrix weighted `δ`-norm: sum of weighted `δ`-norms of all entries. -/
noncomputable def matWeightedNorm {l : ℕ} (δ : ℝ) (M : Matrix (Fin l) (Fin l) (PowerSeries ℝ)) : ℝ :=
  ∑ i : Fin l, ∑ j : Fin l, weightedNorm δ (M i j)

/-- Entrywise finite weighted `δ`-norm for a power-series matrix. -/
def HasMatWeightedNorm {l : ℕ} (δ : ℝ) (M : Matrix (Fin l) (Fin l) (PowerSeries ℝ)) : Prop :=
  ∀ i j : Fin l, HasWeightedNorm δ (M i j)

lemma matWeightedNorm_nonneg {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (M : Matrix (Fin l) (Fin l) (PowerSeries ℝ)) :
    0 ≤ matWeightedNorm δ M := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hδ n)

lemma hasMatWeightedNorm_add {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : Matrix (Fin l) (Fin l) (PowerSeries ℝ)}
    (hA : HasMatWeightedNorm δ A) (hB : HasMatWeightedNorm δ B) :
    HasMatWeightedNorm δ (A + B) :=
  fun i j => hasWeightedNorm_add hδ (hA i j) (hB i j)

lemma hasMatWeightedNorm_sub {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : Matrix (Fin l) (Fin l) (PowerSeries ℝ)}
    (hA : HasMatWeightedNorm δ A) (hB : HasMatWeightedNorm δ B) :
    HasMatWeightedNorm δ (A - B) :=
  fun i j => hasWeightedNorm_add hδ (hA i j) (hasWeightedNorm_neg (hB i j))

lemma hasMatWeightedNorm_mul {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : Matrix (Fin l) (Fin l) (PowerSeries ℝ)}
    (hA : HasMatWeightedNorm δ A) (hB : HasMatWeightedNorm δ B) :
    HasMatWeightedNorm δ (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
  | empty => simp [hasWeightedNorm_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact hasWeightedNorm_add hδ (hasWeightedNorm_mul hδ (hA i k) (hB k j)) ih

lemma matWeightedNorm_add_le {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : Matrix (Fin l) (Fin l) (PowerSeries ℝ)}
    (hA : HasMatWeightedNorm δ A) (hB : HasMatWeightedNorm δ B) :
    matWeightedNorm δ (A + B) ≤ matWeightedNorm δ A + matWeightedNorm δ B := by
  unfold matWeightedNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact weightedNorm_add_le hδ (hA i j) (hB i j)

lemma matWeightedNorm_mul_le {l : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {A B : Matrix (Fin l) (Fin l) (PowerSeries ℝ)}
    (hA : HasMatWeightedNorm δ A) (hB : HasMatWeightedNorm δ B) :
    matWeightedNorm δ (A * B) ≤ matWeightedNorm δ A * matWeightedNorm δ B := by
  have hsum_has : ∀ (s : Finset (Fin l)) (f : Fin l → PowerSeries ℝ),
      (∀ k ∈ s, HasWeightedNorm δ (f k)) → HasWeightedNorm δ (∑ k ∈ s, f k) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [hasWeightedNorm_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact hasWeightedNorm_add hδ (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hsum_wn : ∀ (s : Finset (Fin l)) (f : Fin l → PowerSeries ℝ),
      (∀ k ∈ s, HasWeightedNorm δ (f k)) →
      weightedNorm δ (∑ k ∈ s, f k) ≤ ∑ k ∈ s, weightedNorm δ (f k) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [weightedNorm]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hrest := hsum_has s f (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      exact (weightedNorm_add_le hδ (hf k (Finset.mem_insert_self k s)) hrest).trans
        (by gcongr; exact ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  unfold matWeightedNorm
  calc ∑ i : Fin l, ∑ j : Fin l, weightedNorm δ ((A * B) i j)
      ≤ ∑ i : Fin l, ∑ j : Fin l, ∑ k : Fin l, weightedNorm δ (A i k) * weightedNorm δ (B k j) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (hsum_wn Finset.univ (fun k => A i k * B k j)
          (fun k _ => hasWeightedNorm_mul hδ (hA i k) (hB k j))).trans ?_
        refine Finset.sum_le_sum fun k _ => weightedNorm_mul_le hδ (hA i k) (hB k j)
    _ ≤ (∑ i : Fin l, ∑ k : Fin l, weightedNorm δ (A i k)) *
          (∑ k' : Fin l, ∑ j : Fin l, weightedNorm δ (B k' j)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg fun n => by positivity)
        exact Finset.single_le_sum (f := fun k' => ∑ j : Fin l, weightedNorm δ (B k' j))
          (fun k' _ => Finset.sum_nonneg fun j _ => tsum_nonneg fun n => by positivity)
          (Finset.mem_univ k)

/-- Elementary matrix over `DiskRing r S`: finite product of constant units `GL_l(S)` and
elementary transvections `E_{ij}(f)` (`i ≠ j`, `f ∈ DiskRing r S`). -/
inductive IsElemDisk (r : ℝ) (S : Subring ℝ) {l : ℕ} :
    Matrix (Fin l) (Fin l) (DiskRing r S) → Prop where
  | constUnit (A : (Matrix (Fin l) (Fin l) S)ˣ) :
      IsElemDisk r S (A.val.map (constToDisk r S))
  | transvection (i j : Fin l) (hij : i ≠ j) (f : DiskRing r S) :
      IsElemDisk r S (Matrix.transvection i j f)
  | mul {A B : Matrix (Fin l) (Fin l) (DiskRing r S)} :
      IsElemDisk r S A → IsElemDisk r S B → IsElemDisk r S (A * B)

lemma IsElemDisk.one (r : ℝ) (S : Subring ℝ) {l : ℕ} :
    IsElemDisk r S (1 : Matrix (Fin l) (Fin l) (DiskRing r S)) := by
  have h : (1 : Matrix (Fin l) (Fin l) (DiskRing r S)) =
      ((1 : (Matrix (Fin l) (Fin l) S)ˣ).val.map (constToDisk r S)) := by
    symm
    exact Matrix.map_one (constToDisk r S) (map_zero _) (map_one _)
  rw [h]; exact IsElemDisk.constUnit 1

lemma IsElemDisk.det_unit {r : ℝ} {S : Subring ℝ} {l : ℕ}
    {U : Matrix (Fin l) (Fin l) (DiskRing r S)} (hU : IsElemDisk r S U) :
    ∃ u : Sˣ, U.det = constToDisk r S (u : S) := by
  induction hU with
  | constUnit A =>
    refine ⟨Units.map Matrix.detMonoidHom A, ?_⟩
    change ((constToDisk r S).mapMatrix A.val).det = _
    rw [← RingHom.map_det]
    rfl
  | transvection i j hij f =>
    exact ⟨1, by rw [Matrix.det_transvection_of_ne i j hij f, Units.val_one, map_one]⟩
  | mul hA hB ihA ihB =>
    rcases ihA with ⟨uA, huA⟩
    rcases ihB with ⟨uB, huB⟩
    exact ⟨uA * uB, by rw [Matrix.det_mul, huA, huB, Units.val_mul, map_mul]⟩

/-- Map a polynomial matrix `M : Matrix (Fin l) (Fin l) S[X]` to a real power-series matrix. -/
noncomputable def polyMatToRealPS {S : Subring ℝ} {l : ℕ}
    (M : Matrix (Fin l) (Fin l) S[X]) : Matrix (Fin l) (Fin l) (PowerSeries ℝ) :=
  M.map (fun P => ((P.map (algebraMap S ℝ) : ℝ[X]) : PowerSeries ℝ))

/-- Map a `DiskRing r S` matrix to a real power-series matrix. -/
noncomputable def diskMatToRealPS {r : ℝ} {S : Subring ℝ} {l : ℕ}
    (M : Matrix (Fin l) (Fin l) (DiskRing r S)) : Matrix (Fin l) (Fin l) (PowerSeries ℝ) :=
  M.map diskToRealPS

lemma polyMatToRealPS_mul {S : Subring ℝ} {l : ℕ}
    (A B : Matrix (Fin l) (Fin l) S[X]) :
    polyMatToRealPS (A * B) = polyMatToRealPS A * polyMatToRealPS B := by
  let φ : S[X] →+* PowerSeries ℝ :=
    (Polynomial.coeToPowerSeries.ringHom (R := ℝ)).comp (Polynomial.mapRingHom (algebraMap S ℝ))
  exact (φ.mapMatrix.map_mul A B)

lemma diskMatToRealPS_mul {r : ℝ} {S : Subring ℝ} {l : ℕ}
    (A B : Matrix (Fin l) (Fin l) (DiskRing r S)) :
    diskMatToRealPS (A * B) = diskMatToRealPS A * diskMatToRealPS B :=
  diskToRealPS.mapMatrix.map_mul A B

lemma hasMatWeightedNorm_disk {r : ℝ} {S : Subring ℝ} {l : ℕ}
    (M : Matrix (Fin l) (Fin l) (DiskRing r S)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) :
    HasMatWeightedNorm δ (diskMatToRealPS M) :=
  fun i j => diskRing_hasWeightedNorm (M i j) hδ0 hδr

lemma hasMatWeightedNorm_poly {S : Subring ℝ} {l : ℕ}
    (M : Matrix (Fin l) (Fin l) S[X]) (δ : ℝ) :
    HasMatWeightedNorm δ (polyMatToRealPS M) :=
  fun _ _ => hasWeightedNorm_of_poly (𝕜 := ℝ) δ _

/-- Every `IsElemDisk r S U` admits a sequence `U_L` of `IsElemPoly` polynomial matrices that
agree with `U` through degree `L`, preserve `det`, and converge to `U` in `matWeightedNorm δ`
for every `0 ≤ δ ≤ r`. -/
lemma IsElemDisk.exists_poly_truncation {r : ℝ} {S : Subring ℝ} {l : ℕ}
    {U : Matrix (Fin l) (Fin l) (DiskRing r S)} (hU : IsElemDisk r S U) :
    ∃ U_seq : ℕ → Matrix (Fin l) (Fin l) S[X],
      (∀ L, IsElemPoly (U_seq L)) ∧
      (∀ L, (U_seq L).det = Polynomial.C (PowerSeries.constantCoeff U.det.val)) ∧
      (∀ L i j, ∀ n ≤ L, (U_seq L i j).coeff n = PowerSeries.coeff n (U i j).val) ∧
      (∀ δ : ℝ, 0 ≤ δ → δ ≤ r →
        Filter.Tendsto (fun L => matWeightedNorm δ (polyMatToRealPS (U_seq L) - diskMatToRealPS U))
          Filter.atTop (nhds 0)) := by
  induction hU with
  | constUnit A =>
    refine ⟨fun _ => A.val.map Polynomial.C, fun _ => IsElemPoly.const A, ?_, ?_, ?_⟩
    · intro L
      have h1 : (A.val.map Polynomial.C).det = Polynomial.C A.val.det := by
        change (Polynomial.C.mapMatrix A.val).det = _
        exact (RingHom.map_det Polynomial.C A.val).symm
      have h2 : (A.val.map (constToDisk r S)).det = constToDisk r S A.val.det := by
        change ((constToDisk r S).mapMatrix A.val).det = _
        exact (RingHom.map_det (constToDisk r S) A.val).symm
      rw [h1, h2]
      change Polynomial.C A.val.det = Polynomial.C (PowerSeries.constantCoeff (Polynomial.C A.val.det : PowerSeries S))
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.coeff_C_zero]
    · intro L i j n _
      change (Polynomial.C (A.val i j)).coeff n =
        PowerSeries.coeff n ((Polynomial.C (A.val i j) : S[X]) : PowerSeries S)
      rw [Polynomial.coeff_coe]
    · intro δ _ _
      have heq : polyMatToRealPS (A.val.map Polynomial.C) - diskMatToRealPS (A.val.map (constToDisk r S)) = 0 := by
        rw [sub_eq_zero]
        ext i j n
        simp only [polyMatToRealPS, diskMatToRealPS, diskToRealPS, constToDisk, polyToDisk,
          Matrix.map_apply, RingHom.comp_apply, PowerSeries.coeff_map, Polynomial.coeff_coe,
          Polynomial.coeff_map, Subring.coe_subtype]
        congr 1
        exact (Polynomial.coeff_coe (Polynomial.C (A.val i j)) n).symm
      dsimp only
      rw [heq]
      have h0 : matWeightedNorm δ (0 : Matrix (Fin l) (Fin l) (PowerSeries ℝ)) = 0 := by
        unfold matWeightedNorm weightedNorm
        simp
      simp [h0]
  | transvection i j hij f =>
    refine ⟨fun L => Matrix.transvection i j (psTrunc L f.val),
      fun L => IsElemPoly.transv i j hij (psTrunc L f.val), ?_, ?_, ?_⟩
    · intro L
      rw [Matrix.det_transvection_of_ne i j hij, Matrix.det_transvection_of_ne i j hij]
      simp
    · intro L a b n hn
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Polynomial.coeff_add]
      rw [Subring.coe_add, map_add]
      congr 1
      · by_cases hab : a = b
        · subst hab; rw [if_pos rfl, if_pos rfl]
          change (1 : S[X]).coeff n = PowerSeries.coeff n (1 : PowerSeries S)
          rw [← Polynomial.coe_one, Polynomial.coeff_coe]
        · rw [if_neg hab, if_neg hab]
          change (0 : S[X]).coeff n = PowerSeries.coeff n (0 : PowerSeries S)
          rw [Polynomial.coeff_zero, map_zero]
      · by_cases hab : i = a ∧ j = b
        · rw [if_pos hab, if_pos hab, coeff_psTrunc, if_pos hn]
        · rw [if_neg hab, if_neg hab]
          change (0 : S[X]).coeff n = PowerSeries.coeff n (0 : PowerSeries S)
          rw [Polynomial.coeff_zero, map_zero]
    · intro δ hδ0 hδr
      have hdiff : ∀ L, matWeightedNorm δ
          (polyMatToRealPS (Matrix.transvection i j (psTrunc L f.val)) -
            diskMatToRealPS (Matrix.transvection i j f)) =
          weightedNorm δ (diskToRealPS f - (psTrunc L (diskToRealPS f) : PowerSeries ℝ)) := by
        intro L
        unfold matWeightedNorm
        have hent : ∀ a b : Fin l,
            (polyMatToRealPS (Matrix.transvection i j (psTrunc L f.val)) -
              diskMatToRealPS (Matrix.transvection i j f)) a b =
            if i = a ∧ j = b then - (diskToRealPS f - (psTrunc L (diskToRealPS f) : PowerSeries ℝ)) else 0 := by
          intro a b
          ext n
          simp only [Matrix.sub_apply, polyMatToRealPS, diskMatToRealPS, Matrix.map_apply,
            Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
            map_add, map_sub]
          by_cases hab : i = a ∧ j = b
          · rw [if_pos hab, if_pos hab, if_pos hab]
            have hne : a ≠ b := fun h => hij (hab.1.trans (h.trans hab.2.symm))
            rw [if_neg hne, if_neg hne]
            simp only [map_zero, zero_add, Polynomial.coeff_coe, Polynomial.coeff_map,
              PowerSeries.coeff_map, diskToRealPS, RingHom.comp_apply, Subring.coe_subtype,
              coeff_psTrunc, map_neg, map_sub]
            split_ifs <;> simp
          · rw [if_neg hab, if_neg hab, if_neg hab]
            by_cases h' : a = b
            · subst h'
              simp only [↓reduceIte, map_zero, add_zero, map_one]
              rw [Polynomial.map_one, Polynomial.coe_one, sub_self]
            · simp [h']
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · rw [hent i j, if_pos ⟨rfl, rfl⟩, weightedNorm_neg]
          · intro b _ hbj; rw [hent i b, if_neg (fun h => hbj h.2.symm)]; simp [weightedNorm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ hai
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [hent a b, if_neg (fun h => hai h.1.symm)]; simp [weightedNorm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiff]
      exact weightedNorm_sub_psTrunc_tendsto_zero hδ0 (diskRing_hasWeightedNorm f hδ0 hδr)
  | @mul A B hA hB ihA ihB =>
    rcases ihA with ⟨A_seq, hA_el, hA_det, hA_mod, hA_lim⟩
    rcases ihB with ⟨B_seq, hB_el, hB_det, hB_mod, hB_lim⟩
    refine ⟨fun L => A_seq L * B_seq L, fun L => IsElemPoly.mul (hA_el L) (hB_el L), ?_, ?_, ?_⟩
    · intro L
      rw [Matrix.det_mul, hA_det L, hB_det L, ← map_mul, Matrix.det_mul]
      simp [map_mul]
    · intro L i j n hn
      simp only [Matrix.mul_apply, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_mul, Subring.coe_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p.1 + p.2 = n := by simpa using hp
      rw [hA_mod L i k p.1 (by omega), hB_mod L k j p.2 (by omega)]
    · intro δ hδ0 hδr
      have hAn := hasMatWeightedNorm_disk A hδ0 hδr
      have hBn := hasMatWeightedNorm_disk B hδ0 hδr
      have hbound : ∀ L, matWeightedNorm δ (polyMatToRealPS (A_seq L * B_seq L) - diskMatToRealPS (A * B)) ≤
          matWeightedNorm δ (polyMatToRealPS (A_seq L) - diskMatToRealPS A) *
            matWeightedNorm δ (polyMatToRealPS (B_seq L) - diskMatToRealPS B) +
          matWeightedNorm δ (polyMatToRealPS (A_seq L) - diskMatToRealPS A) *
            matWeightedNorm δ (diskMatToRealPS B) +
          matWeightedNorm δ (diskMatToRealPS A) *
            matWeightedNorm δ (polyMatToRealPS (B_seq L) - diskMatToRealPS B) := by
        intro L
        let dA := polyMatToRealPS (A_seq L) - diskMatToRealPS A
        let dB := polyMatToRealPS (B_seq L) - diskMatToRealPS B
        have hdecomp : polyMatToRealPS (A_seq L * B_seq L) - diskMatToRealPS (A * B) =
            (dA * dB + dA * diskMatToRealPS B) + diskMatToRealPS A * dB := by
          rw [polyMatToRealPS_mul, diskMatToRealPS_mul]
          dsimp [dA, dB]
          noncomm_ring
        have hdAn : HasMatWeightedNorm δ dA := hasMatWeightedNorm_sub hδ0 (hasMatWeightedNorm_poly _ _) hAn
        have hdBn : HasMatWeightedNorm δ dB := hasMatWeightedNorm_sub hδ0 (hasMatWeightedNorm_poly _ _) hBn
        rw [hdecomp]
        calc matWeightedNorm δ ((dA * dB + dA * diskMatToRealPS B) + diskMatToRealPS A * dB)
            ≤ matWeightedNorm δ (dA * dB + dA * diskMatToRealPS B) +
                matWeightedNorm δ (diskMatToRealPS A * dB) :=
              matWeightedNorm_add_le hδ0
                (hasMatWeightedNorm_add hδ0 (hasMatWeightedNorm_mul hδ0 hdAn hdBn)
                  (hasMatWeightedNorm_mul hδ0 hdAn hBn))
                (hasMatWeightedNorm_mul hδ0 hAn hdBn)
          _ ≤ (matWeightedNorm δ (dA * dB) + matWeightedNorm δ (dA * diskMatToRealPS B)) +
                matWeightedNorm δ (diskMatToRealPS A * dB) := by
              gcongr
              exact matWeightedNorm_add_le hδ0 (hasMatWeightedNorm_mul hδ0 hdAn hdBn)
                (hasMatWeightedNorm_mul hδ0 hdAn hBn)
          _ ≤ (matWeightedNorm δ dA * matWeightedNorm δ dB +
                matWeightedNorm δ dA * matWeightedNorm δ (diskMatToRealPS B)) +
                matWeightedNorm δ (diskMatToRealPS A) * matWeightedNorm δ dB := by
              gcongr
              · exact matWeightedNorm_mul_le hδ0 hdAn hdBn
              · exact matWeightedNorm_mul_le hδ0 hdAn hBn
              · exact matWeightedNorm_mul_le hδ0 hAn hdBn
      have htop : Filter.Tendsto (fun L =>
          matWeightedNorm δ (polyMatToRealPS (A_seq L) - diskMatToRealPS A) *
            matWeightedNorm δ (polyMatToRealPS (B_seq L) - diskMatToRealPS B) +
          matWeightedNorm δ (polyMatToRealPS (A_seq L) - diskMatToRealPS A) *
            matWeightedNorm δ (diskMatToRealPS B) +
          matWeightedNorm δ (diskMatToRealPS A) *
            matWeightedNorm δ (polyMatToRealPS (B_seq L) - diskMatToRealPS B))
          Filter.atTop (nhds 0) := by
        simpa using
          ((((hA_lim δ hδ0 hδr).mul (hB_lim δ hδ0 hδr)).add
            ((hA_lim δ hδ0 hδr).mul (tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS B))))).add
            ((tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS A))).mul (hB_lim δ hδ0 hδr)))
      exact squeeze_zero (fun L => matWeightedNorm_nonneg hδ0 _) hbound htop

/-- The diagonal target polynomial matrix `H = diag(p, 1, ..., 1)` for `l ≥ 1`. -/
noncomputable def diagTargetPoly {S : Subring ℝ} {l : ℕ} (p : S[X]) : Matrix (Fin l) (Fin l) S[X] :=
  Matrix.diagonal fun i : Fin l => if i.val = 0 then p else 1

/-- **Sequence form of polynomial truncation approximation**:
Given an elementary analytic equivalence `U (I - t B) V = diag(p, 1, ..., 1)` over `DiskRing r S`,
Taylor truncation yields sequences `U_seq, V_seq : ℕ → M_l(S[t])` of elementary polynomial matrices
such that for EVERY `L : ℕ`, `P_L = U_seq L * (I - t B) * V_seq L` has `det P_L = p`, agrees with
`diag(p, 1, ..., 1)` through degree `L`, and satisfies `‖P_L - diag(p, 1, ..., 1)‖_δ → 0` as
`L → ∞`. -/
theorem truncation_seq_of_elem_disk_equiv {r : ℝ} {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S)
    {U V : Matrix (Fin l) (Fin l) (DiskRing r S)}
    (hU : IsElemDisk r S U) (hV : IsElemDisk r S V)
    (hUV : U * (((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C).map (polyToDisk r S)) * V =
      (diagTargetPoly (revCharPoly B)).map (polyToDisk r S))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) :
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
  let M : Matrix (Fin l) (Fin l) S[X] := (1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C
  let Md : Matrix (Fin l) (Fin l) (DiskRing r S) := M.map (polyToDisk r S)
  let H : Matrix (Fin l) (Fin l) S[X] := diagTargetPoly (revCharPoly B)
  let Hd : Matrix (Fin l) (Fin l) (DiskRing r S) := H.map (polyToDisk r S)
  rcases hU.exists_poly_truncation with ⟨U_seq, hU_el, hU_det, hU_mod, hU_lim⟩
  rcases hV.exists_poly_truncation with ⟨V_seq, hV_el, hV_det, hV_mod, hV_lim⟩
  -- Constant term of `det U * det V` equals `1`:
  have hUV_det0 : PowerSeries.constantCoeff U.det.val * PowerSeries.constantCoeff V.det.val = 1 := by
    have hdet := congrArg Matrix.det hUV
    rw [Matrix.det_mul, Matrix.det_mul] at hdet
    have hMdet : Md.det = polyToDisk r S (revCharPoly B) := by
      change ((polyToDisk r S).mapMatrix M).det = _
      rw [← RingHom.map_det]; rfl
    have hHdet : Hd.det = polyToDisk r S (revCharPoly B) := by
      change ((polyToDisk r S).mapMatrix H).det = _
      rw [← RingHom.map_det]
      congr 1
      dsimp only [H, diagTargetPoly]
      rw [Matrix.det_diagonal]
      have h0 : (⟨0, hl⟩ : Fin l) ∈ (Finset.univ : Finset (Fin l)) := Finset.mem_univ _
      rw [Finset.prod_eq_single (⟨0, hl⟩ : Fin l)]
      · simp
      · intro i _ hi
        have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd h0 h
    have hrev0 : (revCharPoly B).eval 0 = 1 := by
      unfold revCharPoly
      change (Polynomial.evalRingHom (0 : S)) _ = 1
      rw [RingHom.map_det]
      have hmat : (Polynomial.evalRingHom (0 : S)).mapMatrix
          ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) =
          (1 : Matrix (Fin l) (Fin l) S) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hmat, Matrix.det_one]
    have hc0 := congrArg (fun f : DiskRing r S => PowerSeries.constantCoeff f.val) hdet
    change PowerSeries.constantCoeff (U.det.val * Md.det.val * V.det.val) =
      PowerSeries.constantCoeff Hd.det.val at hc0
    rw [hMdet, hHdet, map_mul, map_mul] at hc0
    have hpc0 : PowerSeries.constantCoeff (polyToDisk r S (revCharPoly B)).val = 1 := by
      change PowerSeries.constantCoeff (revCharPoly B : PowerSeries S) = 1
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, hrev0]
    rw [hpc0, mul_one] at hc0
    exact hc0
  -- Convergence of `matWeightedNorm δ (polyMatToRealPS (U_seq L * M * V_seq L) - polyMatToRealPS H) → 0`:
  have hpoly_eq_disk : ∀ Q : Matrix (Fin l) (Fin l) S[X],
      polyMatToRealPS Q = diskMatToRealPS (Q.map (polyToDisk r S)) := by
    intro Q; ext i j n
    simp [polyMatToRealPS, diskMatToRealPS, diskToRealPS, polyToDisk,
      PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hlim : Filter.Tendsto (fun L =>
      matWeightedNorm δ (polyMatToRealPS (U_seq L * M * V_seq L) - polyMatToRealPS H))
      Filter.atTop (nhds 0) := by
    have hUn := hasMatWeightedNorm_disk U hδ0 hδr
    have hMn := hasMatWeightedNorm_disk Md hδ0 hδr
    have hVn := hasMatWeightedNorm_disk V hδ0 hδr
    have hUMn := hasMatWeightedNorm_mul hδ0 hUn hMn
    have hbound : ∀ L,
        matWeightedNorm δ (polyMatToRealPS (U_seq L * M * V_seq L) - polyMatToRealPS H) ≤
        matWeightedNorm δ (polyMatToRealPS (U_seq L) - diskMatToRealPS U) *
          matWeightedNorm δ (diskMatToRealPS Md) *
          matWeightedNorm δ (polyMatToRealPS (V_seq L) - diskMatToRealPS V) +
        matWeightedNorm δ (polyMatToRealPS (U_seq L) - diskMatToRealPS U) *
          matWeightedNorm δ (diskMatToRealPS Md) *
          matWeightedNorm δ (diskMatToRealPS V) +
        matWeightedNorm δ (diskMatToRealPS U * diskMatToRealPS Md) *
          matWeightedNorm δ (polyMatToRealPS (V_seq L) - diskMatToRealPS V) := by
      intro L
      let dU := polyMatToRealPS (U_seq L) - diskMatToRealPS U
      let dV := polyMatToRealPS (V_seq L) - diskMatToRealPS V
      let Mr := diskMatToRealPS Md
      have hdecomp : polyMatToRealPS (U_seq L * M * V_seq L) - polyMatToRealPS H =
          ((dU * Mr) * dV + (dU * Mr) * diskMatToRealPS V) +
            (diskMatToRealPS U * Mr) * dV := by
        rw [polyMatToRealPS_mul, polyMatToRealPS_mul, hpoly_eq_disk M, hpoly_eq_disk H]
        have hHUV : diskMatToRealPS Hd = diskMatToRealPS U * Mr * diskMatToRealPS V := by
          dsimp only [Hd, H, Mr, Md, M]
          rw [← hUV, diskMatToRealPS_mul, diskMatToRealPS_mul]
        change polyMatToRealPS (U_seq L) * Mr * polyMatToRealPS (V_seq L) - diskMatToRealPS Hd = _
        rw [hHUV]
        dsimp [dU, dV]
        noncomm_ring
      have hdUn := hasMatWeightedNorm_sub hδ0 (hasMatWeightedNorm_poly (U_seq L) δ) hUn
      have hdVn := hasMatWeightedNorm_sub hδ0 (hasMatWeightedNorm_poly (V_seq L) δ) hVn
      have hdUMn := hasMatWeightedNorm_mul hδ0 hdUn hMn
      rw [hdecomp]
      calc matWeightedNorm δ (((dU * Mr) * dV + (dU * Mr) * diskMatToRealPS V) +
              (diskMatToRealPS U * Mr) * dV)
          ≤ matWeightedNorm δ ((dU * Mr) * dV + (dU * Mr) * diskMatToRealPS V) +
              matWeightedNorm δ ((diskMatToRealPS U * Mr) * dV) :=
            matWeightedNorm_add_le hδ0
              (hasMatWeightedNorm_add hδ0 (hasMatWeightedNorm_mul hδ0 hdUMn hdVn)
                (hasMatWeightedNorm_mul hδ0 hdUMn hVn))
              (hasMatWeightedNorm_mul hδ0 hUMn hdVn)
        _ ≤ (matWeightedNorm δ ((dU * Mr) * dV) + matWeightedNorm δ ((dU * Mr) * diskMatToRealPS V)) +
              matWeightedNorm δ ((diskMatToRealPS U * Mr) * dV) := by
            gcongr
            exact matWeightedNorm_add_le hδ0 (hasMatWeightedNorm_mul hδ0 hdUMn hdVn)
              (hasMatWeightedNorm_mul hδ0 hdUMn hVn)
        _ ≤ ((matWeightedNorm δ dU * matWeightedNorm δ Mr) * matWeightedNorm δ dV +
              (matWeightedNorm δ dU * matWeightedNorm δ Mr) * matWeightedNorm δ (diskMatToRealPS V)) +
              matWeightedNorm δ (diskMatToRealPS U * Mr) * matWeightedNorm δ dV := by
            gcongr
            · exact (matWeightedNorm_mul_le hδ0 hdUMn hdVn).trans
                (mul_le_mul_of_nonneg_right (matWeightedNorm_mul_le hδ0 hdUn hMn)
                  (matWeightedNorm_nonneg hδ0 _))
            · exact (matWeightedNorm_mul_le hδ0 hdUMn hVn).trans
                (mul_le_mul_of_nonneg_right (matWeightedNorm_mul_le hδ0 hdUn hMn)
                  (matWeightedNorm_nonneg hδ0 _))
            · exact matWeightedNorm_mul_le hδ0 hUMn hdVn
    have htop : Filter.Tendsto (fun L =>
        matWeightedNorm δ (polyMatToRealPS (U_seq L) - diskMatToRealPS U) *
          matWeightedNorm δ (diskMatToRealPS Md) *
          matWeightedNorm δ (polyMatToRealPS (V_seq L) - diskMatToRealPS V) +
        matWeightedNorm δ (polyMatToRealPS (U_seq L) - diskMatToRealPS U) *
          matWeightedNorm δ (diskMatToRealPS Md) *
          matWeightedNorm δ (diskMatToRealPS V) +
        matWeightedNorm δ (diskMatToRealPS U * diskMatToRealPS Md) *
          matWeightedNorm δ (polyMatToRealPS (V_seq L) - diskMatToRealPS V))
        Filter.atTop (nhds 0) := by
      simpa using
        (((((hU_lim δ hδ0 hδr).mul (tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS Md)))).mul
            (hV_lim δ hδ0 hδr)).add
          (((hU_lim δ hδ0 hδr).mul (tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS Md)))).mul
            (tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS V))))).add
          ((tendsto_const_nhds (x := matWeightedNorm δ (diskMatToRealPS U * diskMatToRealPS Md))).mul
            (hV_lim δ hδ0 hδr)))
    exact squeeze_zero (fun L => matWeightedNorm_nonneg hδ0 _) hbound htop
  refine ⟨U_seq, V_seq, fun L => ⟨hU_el L, hV_el L⟩, ?_, ?_, hlim⟩
  · intro L
    change (U_seq L * M * V_seq L).det = revCharPoly B
    rw [Matrix.det_mul, Matrix.det_mul, hU_det L, hV_det L]
    have hMdet : M.det = revCharPoly B := rfl
    rw [hMdet, mul_comm _ (revCharPoly B), mul_assoc, ← map_mul, hUV_det0, map_one, mul_one]
  · intro L i j n hn
    have h1 : PowerSeries.coeff n ((((U_seq L * M * V_seq L) i j : S[X]) : PowerSeries S)) =
        PowerSeries.coeff n ((U * Md * V) i j).val := by
      have hmul_mod : ∀ (A₁ B₁ : Matrix (Fin l) (Fin l) S[X]) (A₂ B₂ : Matrix (Fin l) (Fin l) (DiskRing r S)),
          (∀ a b, ∀ k ≤ L, (A₁ a b).coeff k = PowerSeries.coeff k (A₂ a b).val) →
          (∀ a b, ∀ k ≤ L, (B₁ a b).coeff k = PowerSeries.coeff k (B₂ a b).val) →
          ∀ a b, ∀ k ≤ L, ((A₁ * B₁) a b).coeff k = PowerSeries.coeff k ((A₂ * B₂) a b).val := by
        intro A₁ B₁ A₂ B₂ hA₁ hB₁ a b k hk
        simp only [Matrix.mul_apply, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Polynomial.coeff_mul, Subring.coe_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p.1 + p.2 = k := by simpa using hp
        rw [hA₁ a c p.1 (by omega), hB₁ c b p.2 (by omega)]
      have hUM := hmul_mod (U_seq L) M U Md (hU_mod L)
        (fun a b k _ => by simp [Md, polyToDisk, Polynomial.coeff_coe])
      rw [Polynomial.coeff_coe]
      exact hmul_mod (U_seq L * M) (V_seq L) (U * Md) V hUM (hV_mod L) i j n hn
    rw [hUV] at h1
    simpa [Hd, polyToDisk, Polynomial.coeff_coe] using h1

theorem truncation_approx_of_elem_disk_equiv {r : ℝ} {S : Subring ℝ} {l : ℕ} (hl : 1 ≤ l)
    (B : Matrix (Fin l) (Fin l) S)
    {U V : Matrix (Fin l) (Fin l) (DiskRing r S)}
    (hU : IsElemDisk r S U) (hV : IsElemDisk r S V)
    (hUV : U * (((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C).map (polyToDisk r S)) * V =
      (diagTargetPoly (revCharPoly B)).map (polyToDisk r S))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ L ≥ L₀, ∃ U_L V_L : Matrix (Fin l) (Fin l) S[X],
      IsElemPoly U_L ∧ IsElemPoly V_L ∧
      let P : Matrix (Fin l) (Fin l) S[X] :=
        U_L * ((1 : Matrix (Fin l) (Fin l) S[X]) - (Polynomial.X : S[X]) • B.map Polynomial.C) * V_L
      P.det = revCharPoly B ∧
      (∀ i j : Fin l, ∀ n ≤ L, (P i j).coeff n = (diagTargetPoly (revCharPoly B) i j).coeff n) ∧
      matWeightedNorm δ (polyMatToRealPS P - polyMatToRealPS (diagTargetPoly (revCharPoly B))) < ε := by
  rcases truncation_seq_of_elem_disk_equiv hl B hU hV hUV hδ0 hδr with
    ⟨U_seq, V_seq, hUV_el, hdet, hmod, hlim⟩
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨L₁, hL₁⟩
  let L := max L₀ L₁
  refine ⟨L, le_max_left _ _, U_seq L, V_seq L, (hUV_el L).1, (hUV_el L).2, hdet L, hmod L, ?_⟩
  have hlt := hL₁ L (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (matWeightedNorm_nonneg hδ0 _)] at hlt
  exact hlt

end GeneralizedSpectralConjecture
