import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import GeneralizedSpectralConjecture.SubringDichotomy

/-!
# Weighted Power Series Norms, Formal Exponential, and Dominant-Pole Asymptotics

This module provides the analytic formal-power-series infrastructure shared by
Sections 2, 3, 4, and 5 of the GSC proof:
1. `polyInvOne`: formal inverse `(p : PowerSeries R)⁻¹` for `p.eval 0 = 1`.
2. `HasWeightedNorm` / `weightedNorm r v = ∑' n, ‖coeff n v‖ * r ^ n`,
   including submultiplicativity (`weightedNorm_mul_le`).
3. `psExp` and `psLogOneSub`, with `psExp (u + v) = psExp u * psExp v`,
   `psExp (psLogOneSub w d) = 1 - w X^d`, and
   `weightedNorm r (psExp u - 1) ≤ Real.exp (weightedNorm r u) - 1`.
4. `coeff_div_poly_tendsto_of_simple_dominant_root`: exact dominant-pole coefficient
   asymptotics and geometric remainder bound for `P(t) / D(t)` when `D` has a unique
   simple smallest-modulus root `δ > 0`, proved algebraically via complex splitting
   and submultiplicativity of the weighted norm.
-/

open scoped BigOperators Polynomial
open Filter Topology

namespace GeneralizedSpectralConjecture

/-! ### Formal Inverse of Polynomials with Constant Coefficient 1 -/

section PolyInvOne

variable {R T : Type*} [CommRing R] [CommRing T]

/-- Formal power series inverse of a polynomial `p` assumed to satisfy `p.eval 0 = 1`. -/
noncomputable def polyInvOne (p : R[X]) : PowerSeries R :=
  PowerSeries.invOfUnit (p : PowerSeries R) 1

lemma coe_poly_constantCoeff (p : R[X]) :
    PowerSeries.constantCoeff (p : PowerSeries R) = p.eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff]

lemma poly_mul_polyInvOne {p : R[X]} (hp : p.eval 0 = 1) :
    (p : PowerSeries R) * polyInvOne p = 1 :=
  PowerSeries.mul_invOfUnit (p : PowerSeries R) 1 (by rw [coe_poly_constantCoeff, hp]; rfl)

lemma polyInvOne_mul_poly {p : R[X]} (hp : p.eval 0 = 1) :
    polyInvOne p * (p : PowerSeries R) = 1 :=
  PowerSeries.invOfUnit_mul (p : PowerSeries R) 1 (by rw [coe_poly_constantCoeff, hp]; rfl)

lemma polyInvOne_unique {p : R[X]} (hp : p.eval 0 = 1) {q : PowerSeries R}
    (hq : (p : PowerSeries R) * q = 1) : q = polyInvOne p := by
  calc q = 1 * q := (one_mul q).symm
    _ = (polyInvOne p * (p : PowerSeries R)) * q := by rw [polyInvOne_mul_poly hp]
    _ = polyInvOne p * ((p : PowerSeries R) * q) := mul_assoc _ _ _
    _ = polyInvOne p := by rw [hq, mul_one]

lemma polyInvOne_one : polyInvOne (1 : R[X]) = 1 :=
  (polyInvOne_unique (by simp) (by simp)).symm

lemma polyInvOne_mul {p q : R[X]} (hp : p.eval 0 = 1) (hq : q.eval 0 = 1) :
    polyInvOne (p * q) = polyInvOne p * polyInvOne q := by
  have hpq : (p * q).eval 0 = 1 := by simp [hp, hq]
  symm
  apply polyInvOne_unique hpq
  rw [Polynomial.coe_mul]
  calc (p : PowerSeries R) * (q : PowerSeries R) * (polyInvOne p * polyInvOne q)
      = ((p : PowerSeries R) * polyInvOne p) * ((q : PowerSeries R) * polyInvOne q) := by ring
    _ = 1 := by rw [poly_mul_polyInvOne hp, poly_mul_polyInvOne hq, mul_one]

lemma polyInvOne_map (f : R →+* T) {p : R[X]} (hp : p.eval 0 = 1) :
    (polyInvOne p).map f = polyInvOne (p.map f) := by
  have hpf : (p.map f).eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_eq_eval_zero, hp, map_one]
  apply polyInvOne_unique hpf
  have hcoe : ((p.map f : T[X]) : PowerSeries T) = (p : PowerSeries R).map f := by
    ext n; simp [PowerSeries.coeff_map]
  rw [hcoe, ← map_mul, poly_mul_polyInvOne hp, map_one]

lemma polyInvOne_one_sub_C_mul_X (α : R) (n : ℕ) :
    PowerSeries.coeff n (polyInvOne (1 - Polynomial.C α * Polynomial.X)) = α ^ n := by
  have h0 : (1 - Polynomial.C α * Polynomial.X).eval 0 = 1 := by simp
  let geom : PowerSeries R := PowerSeries.mk (fun k => α ^ k)
  have hmul : ((1 - Polynomial.C α * Polynomial.X : R[X]) : PowerSeries R) * geom = 1 := by
    ext k
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [geom]
    | succ k =>
      have hterm : PowerSeries.coeff (k + 1) (PowerSeries.C α * PowerSeries.X * geom) = α ^ (k + 1) := by
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        rw [pow_succ']
      rw [hterm, PowerSeries.coeff_mk, sub_self, if_neg (Nat.succ_ne_zero k)]
  have heq := polyInvOne_unique h0 hmul
  rw [← heq, PowerSeries.coeff_mk]

end PolyInvOne

/-! ### Weighted ℓ¹ Power Series Norm -/

section WeightedNorm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `v` has finite weighted ℓ¹ norm at radius `r`: `∑' n, ‖coeff n v‖ * r ^ n < ∞`. -/
def HasWeightedNorm (r : ℝ) (v : PowerSeries 𝕜) : Prop :=
  Summable (fun n : ℕ => ‖PowerSeries.coeff n v‖ * r ^ n)

/-- Weighted ℓ¹ norm `∑' n, ‖coeff n v‖ * r ^ n`. -/
noncomputable def weightedNorm (r : ℝ) (v : PowerSeries 𝕜) : ℝ :=
  ∑' n : ℕ, ‖PowerSeries.coeff n v‖ * r ^ n

lemma weightedNorm_nonneg {r : ℝ} (hr : 0 ≤ r) (v : PowerSeries 𝕜) :
    0 ≤ weightedNorm r v :=
  tsum_nonneg fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)

lemma hasWeightedNorm_zero (r : ℝ) : HasWeightedNorm r (0 : PowerSeries 𝕜) := by
  simp [HasWeightedNorm]

lemma weightedNorm_zero (r : ℝ) : weightedNorm r (0 : PowerSeries 𝕜) = 0 := by
  simp [weightedNorm]

lemma hasWeightedNorm_one (r : ℝ) : HasWeightedNorm r (1 : PowerSeries 𝕜) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  simp [PowerSeries.coeff_one, hn0]

lemma weightedNorm_one (r : ℝ) : weightedNorm r (1 : PowerSeries 𝕜) = 1 := by
  rw [weightedNorm, tsum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma norm_coeff_mul_pow_le_weightedNorm {r : ℝ} (hr : 0 ≤ r) {v : PowerSeries 𝕜}
    (hv : HasWeightedNorm r v) (n : ℕ) :
    ‖PowerSeries.coeff n v‖ * r ^ n ≤ weightedNorm r v :=
  hv.le_tsum n fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr k)

lemma hasWeightedNorm_add {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (hv : HasWeightedNorm r v) :
    HasWeightedNorm r (u + v) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    (fun n => ?_) (hu.add hv)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)

lemma weightedNorm_add_le {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (hv : HasWeightedNorm r v) :
    weightedNorm r (u + v) ≤ weightedNorm r u + weightedNorm r v := by
  rw [weightedNorm, weightedNorm, weightedNorm, ← hu.tsum_add hv]
  refine Summable.tsum_le_tsum (fun n => ?_) (hasWeightedNorm_add hr hu hv) (hu.add hv)
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)

lemma hasWeightedNorm_neg {r : ℝ} {u : PowerSeries 𝕜} (hu : HasWeightedNorm r u) :
    HasWeightedNorm r (-u) := by
  simpa [HasWeightedNorm] using hu

lemma weightedNorm_neg {r : ℝ} (u : PowerSeries 𝕜) :
    weightedNorm r (-u) = weightedNorm r u := by
  simp [weightedNorm]

lemma hasWeightedNorm_sub {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (hv : HasWeightedNorm r v) :
    HasWeightedNorm r (u - v) := by
  rw [sub_eq_add_neg]; exact hasWeightedNorm_add hr hu (hasWeightedNorm_neg hv)

lemma hasWeightedNorm_smul {r : ℝ} (c : 𝕜) {u : PowerSeries 𝕜} (hu : HasWeightedNorm r u) :
    HasWeightedNorm r (c • u) := by
  have : (fun n => ‖PowerSeries.coeff n (c • u)‖ * r ^ n) =
      fun n => ‖c‖ * (‖PowerSeries.coeff n u‖ * r ^ n) := by
    ext n; simp [norm_mul, mul_assoc]
  rw [HasWeightedNorm, this]
  exact hu.mul_left ‖c‖

lemma weightedNorm_smul {r : ℝ} (c : 𝕜) (u : PowerSeries 𝕜) :
    weightedNorm r (c • u) = ‖c‖ * weightedNorm r u := by
  have : (fun n => ‖PowerSeries.coeff n (c • u)‖ * r ^ n) =
      fun n => ‖c‖ * (‖PowerSeries.coeff n u‖ * r ^ n) := by
    ext n; simp [norm_mul, mul_assoc]
  rw [weightedNorm, weightedNorm, this, tsum_mul_left]

private lemma summable_antidiag_prod {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) := by
  refine summable_of_sum_le (c := (∑' i, f i) * (∑' j, g j))
    (fun n => Finset.sum_nonneg fun kl _ => mul_nonneg (hf0 kl.1) (hg0 kl.2))
    (fun s => ?_)
  let M := s.sup id + 1
  calc ∑ n ∈ s, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2
      ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, f p.1 * g p.2 := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2))
            intro p hp
            rw [Finset.mem_biUnion] at hp
            rcases hp with ⟨n, hn, hpn⟩
            rw [Finset.mem_antidiagonal] at hpn
            have hle : n ≤ s.sup id := Finset.le_sup (f := id) hn
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          · intro a _ b _ hab
            show Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
            rw [Finset.disjoint_left]
            intro p hpa hpb
            rw [Finset.mem_antidiagonal] at hpa hpb
            exact hab (hpa.symm.trans hpb)
    _ = (∑ i ∈ Finset.range M, f i) * (∑ j ∈ Finset.range M, g j) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
    _ ≤ (∑' i, f i) * (∑' j, g j) :=
          mul_le_mul (hf.sum_le_tsum _ fun i _ => hf0 i) (hg.sum_le_tsum _ fun j _ => hg0 j)
            (Finset.sum_nonneg fun j _ => hg0 j) (tsum_nonneg hf0)

lemma hasWeightedNorm_mul {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (hv : HasWeightedNorm r v) :
    HasWeightedNorm r (u * v) := by
  set f : ℕ → ℝ := fun n => ‖PowerSeries.coeff n u‖ * r ^ n
  set g : ℕ → ℝ := fun n => ‖PowerSeries.coeff n v‖ * r ^ n
  have hprod_sum : Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) :=
    summable_antidiag_prod
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) hu hv
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) (fun n => ?_) hprod_sum
  rw [PowerSeries.coeff_mul]
  calc ‖∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 u * PowerSeries.coeff kl.2 v‖ * r ^ n
      ≤ (∑ kl ∈ Finset.antidiagonal n, ‖PowerSeries.coeff kl.1 u * PowerSeries.coeff kl.2 v‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
    _ = ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl => ?_
          rw [Finset.mem_antidiagonal] at hkl
          rw [norm_mul, ← hkl, pow_add]
          dsimp [f, g]; ring

lemma weightedNorm_mul_le {r : ℝ} (hr : 0 ≤ r) {u v : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (hv : HasWeightedNorm r v) :
    weightedNorm r (u * v) ≤ weightedNorm r u * weightedNorm r v := by
  set f : ℕ → ℝ := fun n => ‖PowerSeries.coeff n u‖ * r ^ n
  set g : ℕ → ℝ := fun n => ‖PowerSeries.coeff n v‖ * r ^ n
  have hf_norm : Summable fun n => ‖f n‖ := by
    have : (fun n => ‖f n‖) = f := by
      ext n; exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    rw [this]; exact hu
  have hg_norm : Summable fun n => ‖g n‖ := by
    have : (fun n => ‖g n‖) = g := by
      ext n; exact Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    rw [this]; exact hv
  have hprod_sum : Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) :=
    summable_antidiag_prod
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
      (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) hu hv
  rw [weightedNorm, weightedNorm, weightedNorm,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm]
  refine Summable.tsum_le_tsum (fun n => ?_) (hasWeightedNorm_mul hr hu hv) hprod_sum
  rw [PowerSeries.coeff_mul]
  calc ‖∑ kl ∈ Finset.antidiagonal n, PowerSeries.coeff kl.1 u * PowerSeries.coeff kl.2 v‖ * r ^ n
      ≤ (∑ kl ∈ Finset.antidiagonal n, ‖PowerSeries.coeff kl.1 u * PowerSeries.coeff kl.2 v‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
    _ = ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun kl hkl => ?_
          rw [Finset.mem_antidiagonal] at hkl
          rw [norm_mul, ← hkl, pow_add]
          dsimp [f, g]; ring

lemma hasWeightedNorm_pow {r : ℝ} (hr : 0 ≤ r) {u : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (m : ℕ) : HasWeightedNorm r (u ^ m) := by
  induction m with
  | zero => simpa using hasWeightedNorm_one r
  | succ m ih => rw [pow_succ]; exact hasWeightedNorm_mul hr ih hu

lemma weightedNorm_pow_le {r : ℝ} (hr : 0 ≤ r) {u : PowerSeries 𝕜}
    (hu : HasWeightedNorm r u) (m : ℕ) :
    weightedNorm r (u ^ m) ≤ (weightedNorm r u) ^ m := by
  induction m with
  | zero => simp [weightedNorm_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc weightedNorm r (u ^ m * u)
        ≤ weightedNorm r (u ^ m) * weightedNorm r u :=
            weightedNorm_mul_le hr (hasWeightedNorm_pow hr hu m) hu
      _ ≤ (weightedNorm r u) ^ m * weightedNorm r u :=
            mul_le_mul_of_nonneg_right ih (weightedNorm_nonneg hr u)

lemma hasWeightedNorm_of_poly (r : ℝ) (p : 𝕜[X]) : HasWeightedNorm r (p : PowerSeries 𝕜) := by
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  have hc : PowerSeries.coeff n (p : PowerSeries 𝕜) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp [hc]

lemma hasWeightedNorm_polyInvOne_one_sub {r : ℝ} (hr : 0 ≤ r) {α : 𝕜} (hα : ‖α‖ * r < 1) :
    HasWeightedNorm r (polyInvOne (1 - Polynomial.C α * Polynomial.X)) := by
  have heq : (fun n : ℕ => ‖PowerSeries.coeff n (polyInvOne (1 - Polynomial.C α * Polynomial.X))‖ * r ^ n) =
      fun n => (‖α‖ * r) ^ n := by
    ext n; rw [polyInvOne_one_sub_C_mul_X, norm_pow, mul_pow]
  rw [HasWeightedNorm, heq]
  exact summable_geometric_of_lt_one (mul_nonneg (norm_nonneg α) hr) hα

lemma hasWeightedNorm_mono {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) {u : PowerSeries 𝕜}
    (hu : HasWeightedNorm r₂ u) : HasWeightedNorm r₁ u := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg h1 n))
    (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h12 n) (norm_nonneg _)) hu

end WeightedNorm

/-! ### Formal Exponential and Logarithm on Formal Power Series -/

section FormalExp

variable {𝕜 : Type*} [Field 𝕜]

/-- If `constantCoeff u = 0`, then `coeff n (u ^ m) = 0` whenever `n < m`. -/
lemma coeff_pow_eq_zero_of_lt {u : PowerSeries 𝕜} (hu : PowerSeries.constantCoeff u = 0) :
    ∀ {m n : ℕ}, n < m → PowerSeries.coeff n (u ^ m) = 0 := by
  intro m
  induction m with
  | zero => intro n hn; omega
  | succ m ih =>
    intro n hn
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- If `coeff k u = 0` for all `k ≤ N`, then `coeff n (u ^ m) = 0` whenever `m ≥ 1` and `n ≤ N`. -/
lemma coeff_pow_eq_zero_of_vanish {u : PowerSeries 𝕜} {N : ℕ}
    (hu : ∀ k ≤ N, PowerSeries.coeff k u = 0) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ n ≤ N, PowerSeries.coeff n (u ^ m) = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro n hn
    cases m with
    | zero => simpa using hu n hn
    | succ m =>
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≤ N := by omega
      rw [hu p.2 hp2, mul_zero]

/-- Formal exponential `exp(u) = ∑_{m=0}^∞ u^m / m!` (well-defined whenever `constantCoeff u = 0`,
evaluated via the exact finite truncation `m ≤ n` in degree `n`). -/
noncomputable def psExp (u : PowerSeries 𝕜) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), ((m.factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ m)

lemma coeff_psExp (u : PowerSeries 𝕜) (n : ℕ) :
    PowerSeries.coeff n (psExp u) =
      ∑ m ∈ Finset.range (n + 1), ((m.factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ m) :=
  PowerSeries.coeff_mk n _

lemma coeff_psExp_eq_sum_of_le {u : PowerSeries 𝕜} (hu : PowerSeries.constantCoeff u = 0)
    {n M : ℕ} (hM : n ≤ M) :
    PowerSeries.coeff n (psExp u) =
      ∑ m ∈ Finset.range (M + 1), ((m.factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ m) := by
  rw [coeff_psExp]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) ?_
  intro m hm hnot
  rw [Finset.mem_range] at hm hnot
  rw [coeff_pow_eq_zero_of_lt hu (by omega), mul_zero]

lemma psExp_constantCoeff (u : PowerSeries 𝕜) :
    PowerSeries.constantCoeff (psExp u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_psExp]
  simp

lemma psExp_zero : psExp (0 : PowerSeries 𝕜) = 1 := by
  ext n
  rw [coeff_psExp, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m with
    | zero => simp [PowerSeries.coeff_one]
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]

lemma psExp_vanish_tail {u : PowerSeries 𝕜} {N : ℕ}
    (hu : ∀ k ≤ N, PowerSeries.coeff k u = 0) {n : ℕ} (hn : n ≤ N) :
    PowerSeries.coeff n (psExp u - 1) = 0 := by
  rw [map_sub, coeff_psExp, PowerSeries.coeff_one, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, PowerSeries.coeff_one]
  have hrest : ∑ k ∈ Finset.range n,
      (((k + 1).factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [coeff_pow_eq_zero_of_vanish hu (by omega) n hn, mul_zero]
  rw [hrest, zero_add, sub_self]

/-- Multiplicative property: `psExp (u + v) = psExp u * psExp v` when `u(0) = v(0) = 0`. -/
lemma psExp_add [CharZero 𝕜] {u v : PowerSeries 𝕜}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    psExp (u + v) = psExp u * psExp v := by
  have huv : PowerSeries.constantCoeff (u + v) = 0 := by simp [hu, hv]
  ext n
  rw [coeff_psExp, PowerSeries.coeff_mul]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((m.factorial : 𝕜)⁻¹) * PowerSeries.coeff n ((u + v) ^ m) =
      ∑ ab ∈ Finset.antidiagonal m,
        ((ab.1.factorial : 𝕜)⁻¹ * (ab.2.factorial : 𝕜)⁻¹) *
          PowerSeries.coeff n (u ^ ab.1 * v ^ ab.2) := by
    intro m _
    rw [add_pow, map_sum, Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ a * v ^ b))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    have hle : a ≤ m := by omega
    have hnsm : PowerSeries.coeff n (u ^ a * v ^ (m - a) * (m.choose a : PowerSeries 𝕜)) =
        (m.choose a : 𝕜) * PowerSeries.coeff n (u ^ a * v ^ (m - a)) := by
      rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hnsm]
    have hchoose : (m.choose a : 𝕜) * (a.factorial : 𝕜) * ((m - a).factorial : 𝕜) = (m.factorial : 𝕜) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hmf : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have haf : (a.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hbf : ((m - a).factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - a))
    have hcoef : (m.factorial : 𝕜)⁻¹ * (m.choose a : 𝕜) =
        (a.factorial : 𝕜)⁻¹ * ((m - a).factorial : 𝕜)⁻¹ := by
      rw [← hchoose]
      field_simp [haf, hbf, Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne']
    calc (m.factorial : 𝕜)⁻¹ * ((m.choose a : 𝕜) * PowerSeries.coeff n (u ^ a * v ^ (m - a)))
        = ((m.factorial : 𝕜)⁻¹ * (m.choose a : 𝕜)) * PowerSeries.coeff n (u ^ a * v ^ (m - a)) := by ring
      _ = ((a.factorial : 𝕜)⁻¹ * ((m - a).factorial : 𝕜)⁻¹) *
            PowerSeries.coeff n (u ^ a * v ^ (m - a)) := by rw [hcoef]
  rw [Finset.sum_congr rfl hterm]
  -- Expand `PowerSeries.coeff n (u ^ a * v ^ b)` and swap sums!
  have hrhs : ∑ pq ∈ Finset.antidiagonal n,
        PowerSeries.coeff pq.1 (psExp u) * PowerSeries.coeff pq.2 (psExp v) =
      ∑ pq ∈ Finset.antidiagonal n,
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
            (PowerSeries.coeff pq.1 (u ^ a) * PowerSeries.coeff pq.2 (v ^ b)) := by
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [Finset.mem_antidiagonal] at hpq
    rw [coeff_psExp_eq_sum_of_le hu (M := n) (by omega),
      coeff_psExp_eq_sum_of_le hv (M := n) (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hrhs]
  -- Swap `pq` to the inside on the RHS:
  calc ∑ m ∈ Finset.range (n + 1), ∑ ab ∈ Finset.antidiagonal m,
          ((ab.1.factorial : 𝕜)⁻¹ * (ab.2.factorial : 𝕜)⁻¹) *
            PowerSeries.coeff n (u ^ ab.1 * v ^ ab.2)
      = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
            PowerSeries.coeff n (u ^ a * v ^ b) := by
          -- Both equal the sum over `a + b ≤ n`, since for `a + b > n`, `coeff n (u^a * v^b) = 0`!
          have hvan : ∀ a b : ℕ, n < a + b → PowerSeries.coeff n (u ^ a * v ^ b) = 0 := by
            intro a b hab
            rw [PowerSeries.coeff_mul]
            refine Finset.sum_eq_zero fun pq hpq => ?_
            rw [Finset.mem_antidiagonal] at hpq
            by_cases h1 : pq.1 < a
            · rw [coeff_pow_eq_zero_of_lt hu h1, zero_mul]
            · rw [coeff_pow_eq_zero_of_lt hv (by omega), mul_zero]
          let S := (Finset.range (n + 1)).biUnion Finset.antidiagonal
          have hL : ∑ m ∈ Finset.range (n + 1), ∑ ab ∈ Finset.antidiagonal m,
                ((ab.1.factorial : 𝕜)⁻¹ * (ab.2.factorial : 𝕜)⁻¹) *
                  PowerSeries.coeff n (u ^ ab.1 * v ^ ab.2) =
              ∑ ab ∈ S, ((ab.1.factorial : 𝕜)⁻¹ * (ab.2.factorial : 𝕜)⁻¹) *
                PowerSeries.coeff n (u ^ ab.1 * v ^ ab.2) := by
            rw [Finset.sum_biUnion]
            intro m₁ _ m₂ _ hne
            show Disjoint (Finset.antidiagonal m₁) (Finset.antidiagonal m₂)
            rw [Finset.disjoint_left]
            intro ab h1 h2
            rw [Finset.mem_antidiagonal] at h1 h2
            exact hne (h1.symm.trans h2)
          rw [hL, ← Finset.sum_product']
          refine Finset.sum_subset ?_ ?_
          · intro ab hab
            rw [Finset.mem_biUnion] at hab
            rcases hab with ⟨m, hm, habm⟩
            rw [Finset.mem_range] at hm
            rw [Finset.mem_antidiagonal] at habm
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
          · intro ab hab hnot
            have hgt : n < ab.1 + ab.2 := by
              by_contra hle; push Not at hle
              apply hnot
              rw [Finset.mem_biUnion]
              exact ⟨ab.1 + ab.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
            rw [hvan ab.1 ab.2 hgt, mul_zero]
    _ = ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          ∑ pq ∈ Finset.antidiagonal n,
            ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
              (PowerSeries.coeff pq.1 (u ^ a) * PowerSeries.coeff pq.2 (v ^ b)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [PowerSeries.coeff_mul, Finset.mul_sum]
    _ = ∑ pq ∈ Finset.antidiagonal n,
          ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
            ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
              (PowerSeries.coeff pq.1 (u ^ a) * PowerSeries.coeff pq.2 (v ^ b)) := by
          have hswap1 : ∀ a : ℕ,
              ∑ b ∈ Finset.range (n + 1), ∑ pq ∈ Finset.antidiagonal n,
                ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
                  (PowerSeries.coeff pq.1 (u ^ a) * PowerSeries.coeff pq.2 (v ^ b)) =
              ∑ pq ∈ Finset.antidiagonal n, ∑ b ∈ Finset.range (n + 1),
                ((a.factorial : 𝕜)⁻¹ * (b.factorial : 𝕜)⁻¹) *
                  (PowerSeries.coeff pq.1 (u ^ a) * PowerSeries.coeff pq.2 (v ^ b)) :=
            fun _ => Finset.sum_comm
          simp_rw [hswap1]
          rw [Finset.sum_comm]

/-- Derivative identity `(psExp u)' = u' * psExp u` when `constantCoeff u = 0`. -/
lemma derivative_psExp [CharZero 𝕜] {u : PowerSeries 𝕜} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.derivative 𝕜 (psExp u) = PowerSeries.derivative 𝕜 u * psExp u := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_psExp, Finset.sum_mul, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
    PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((k + 1).factorial : 𝕜)⁻¹) * PowerSeries.coeff (n + 1) (u ^ (k + 1)) * ((n : 𝕜) + 1) =
      ((k.factorial : 𝕜)⁻¹) * PowerSeries.coeff n (PowerSeries.derivative 𝕜 u * u ^ k) := by
    intro k _
    have hder := PowerSeries.coeff_derivative (u ^ (k + 1)) n
    rw [PowerSeries.derivative_pow] at hder
    simp only [Nat.add_sub_cancel] at hder
    have hkf : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfac : (((k + 1).factorial : 𝕜)) = ((k : 𝕜) + 1) * (k.factorial : 𝕜) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hmul_comm : ((k + 1 : ℕ) : PowerSeries 𝕜) * u ^ k * PowerSeries.derivative 𝕜 u =
        ((k : 𝕜) + 1) • (PowerSeries.derivative 𝕜 u * u ^ k) := by
      rw [mul_assoc, mul_comm (u ^ k), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul 𝕜]
      push_cast; rfl
    have hcoeff_eq : PowerSeries.coeff (n + 1) (u ^ (k + 1)) * ((n : 𝕜) + 1) =
        ((k : 𝕜) + 1) * PowerSeries.coeff n (PowerSeries.derivative 𝕜 u * u ^ k) := by
      rw [← hder, hmul_comm, map_smul, smul_eq_mul]
    calc (((k + 1).factorial : 𝕜)⁻¹) * PowerSeries.coeff (n + 1) (u ^ (k + 1)) * ((n : 𝕜) + 1)
        = (((k + 1).factorial : 𝕜)⁻¹) * (PowerSeries.coeff (n + 1) (u ^ (k + 1)) * ((n : 𝕜) + 1)) := by ring
      _ = (((k : 𝕜) + 1) * (k.factorial : 𝕜))⁻¹ *
            (((k : 𝕜) + 1) * PowerSeries.coeff n (PowerSeries.derivative 𝕜 u * u ^ k)) := by
            rw [hfac, hcoeff_eq]
      _ = (k.factorial : 𝕜)⁻¹ * PowerSeries.coeff n (PowerSeries.derivative 𝕜 u * u ^ k) := by
            field_simp [hkf, hk1]
  rw [Finset.sum_congr rfl hterm]
  rw [PowerSeries.coeff_mul]
  have hrhs : ∑ pq ∈ Finset.antidiagonal n,
        PowerSeries.coeff pq.1 (PowerSeries.derivative 𝕜 u) * PowerSeries.coeff pq.2 (psExp u) =
      ∑ pq ∈ Finset.antidiagonal n, ∑ k ∈ Finset.range (n + 1),
        (k.factorial : 𝕜)⁻¹ *
          (PowerSeries.coeff pq.1 (PowerSeries.derivative 𝕜 u) * PowerSeries.coeff pq.2 (u ^ k)) := by
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [Finset.mem_antidiagonal] at hpq
    rw [coeff_psExp_eq_sum_of_le hu (M := n) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum]

/-- Formal logarithm `log(1 - w X^d) = - ∑_{j ≥ 1} w^j X^{j d} / j` for `d ≥ 1`. -/
noncomputable def psLogOneSub (w : 𝕜) (d : ℕ) : PowerSeries 𝕜 :=
  PowerSeries.mk fun n =>
    if d ∣ n ∧ n ≠ 0 then - (w ^ (n / d)) / ((n / d : ℕ) : 𝕜) else 0

lemma psLogOneSub_constantCoeff (w : 𝕜) (d : ℕ) :
    PowerSeries.constantCoeff (psLogOneSub w d) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, psLogOneSub, PowerSeries.coeff_mk]
  simp

/-- Fundamental identity: `psExp (psLogOneSub w d) = 1 - C w * X^d` for `d ≥ 1`. -/
lemma psExp_psLogOneSub [CharZero 𝕜] (w : 𝕜) {d : ℕ} (hd : 1 ≤ d) :
    psExp (psLogOneSub w d) = 1 - PowerSeries.C w * PowerSeries.X ^ d := by
  let q : PowerSeries 𝕜 := 1 - PowerSeries.C w * PowerSeries.X ^ d
  let L : PowerSeries 𝕜 := psLogOneSub w d
  have hL0 : PowerSeries.constantCoeff L = 0 := psLogOneSub_constantCoeff w d
  have hq0 : PowerSeries.constantCoeff q = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, show q = 1 - PowerSeries.C w * PowerSeries.X ^ d from rfl,
      map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq,
      PowerSeries.coeff_monomial, if_neg (by omega), mul_zero, sub_zero]
  -- Check `q * L' = q'` coefficientwise!
  have hqL' : q * PowerSeries.derivative 𝕜 L = PowerSeries.derivative 𝕜 q := by
    ext n
    have hL'_coeff : ∀ k : ℕ, PowerSeries.coeff k (PowerSeries.derivative 𝕜 L) =
        if d ∣ (k + 1) then - (d : 𝕜) * w ^ ((k + 1) / d) else 0 := by
      intro k
      rw [PowerSeries.coeff_derivative, show L = psLogOneSub w d from rfl, psLogOneSub,
        PowerSeries.coeff_mk]
      by_cases hdvd : d ∣ (k + 1)
      · simp only [if_pos hdvd, if_pos (And.intro hdvd (Nat.succ_ne_zero k))]
        have hqpos : 0 < (k + 1) / d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hdvd) hd
        have hqne : (((k + 1) / d : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)
        have hmul : (((k + 1) / d : ℕ) : 𝕜) * (d : 𝕜) = (k : 𝕜) + 1 := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        rw [← hmul]
        field_simp [hqne]
      · simp [hdvd]
    have hq'_coeff : PowerSeries.coeff n (PowerSeries.derivative 𝕜 q) =
        if n + 1 = d then - (d : 𝕜) * w else 0 := by
      rw [PowerSeries.coeff_derivative, show q = 1 - PowerSeries.C w * PowerSeries.X ^ d from rfl,
        map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_sub,
        PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_monomial]
      split_ifs with h
      · subst h; push_cast; ring
      · simp
    -- Compute LHS: `(1 - C w * X^d) * L' = L' - C w * X^d * L'`
    have hmul_Xd : ∀ (f : PowerSeries 𝕜),
        PowerSeries.coeff n (PowerSeries.C w * PowerSeries.X ^ d * f) =
        if d ≤ n then w * PowerSeries.coeff (n - d) f else 0 := by
      intro f
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.X_pow_eq, PowerSeries.coeff_mul]
      by_cases hdn : d ≤ n
      · rw [if_pos hdn, Finset.sum_eq_single (d, n - d)]
        · simp
        · intro p hp hne
          rw [Finset.mem_antidiagonal] at hp
          have hp1 : p.1 ≠ d := by
            intro h; apply hne; ext; exact h; omega
          simp [PowerSeries.coeff_monomial, hp1]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
      · rw [if_neg hdn, ← mul_zero w]
        congr 1
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        have hp1 : p.1 ≠ d := by omega
        simp [PowerSeries.coeff_monomial, hp1]
    rw [show q = 1 - PowerSeries.C w * PowerSeries.X ^ d from rfl, sub_mul, one_mul, map_sub,
      hmul_Xd, hL'_coeff n, hq'_coeff]
    by_cases hdn : d ≤ n
    · rw [if_pos hdn, hL'_coeff (n - d)]
      have hne : n + 1 ≠ d := by omega
      rw [if_neg hne]
      have hdvd_iff : d ∣ (n + 1) ↔ d ∣ (n - d + 1) := by
        have h1 : n + 1 = (n - d + 1) + d := by omega
        rw [h1, Nat.dvd_add_self_right]
      by_cases hdvd : d ∣ (n + 1)
      · rw [if_pos hdvd, if_pos (hdvd_iff.mp hdvd)]
        have hdiv : (n + 1) / d = (n - d + 1) / d + 1 := by
          have h1 : n + 1 = (n - d + 1) + d := by omega
          rw [h1, Nat.add_div_right _ hd]
        rw [hdiv, pow_succ']; ring
      · rw [if_neg hdvd, if_neg (mt hdvd_iff.mpr hdvd)]; ring
    · rw [if_neg hdn, sub_zero]
      by_cases heq : n + 1 = d
      · have hdvd : d ∣ (n + 1) := by rw [heq]
        rw [if_pos hdvd, if_pos heq, heq, Nat.div_self hd, pow_one]
      · have hnotdvd : ¬ d ∣ (n + 1) := by
          intro h
          have := Nat.le_of_dvd (Nat.succ_pos n) h
          omega
        rw [if_neg hnotdvd, if_neg heq]
  -- Now prove `psExp L = q` by showing `coeff n (q⁻¹ * psExp L) = coeff n 1`!
  let qinv := PowerSeries.invOfUnit q 1
  have hqqinv : q * qinv = 1 := PowerSeries.mul_invOfUnit q 1 (by rw [hq0]; rfl)
  have hqinvq : qinv * q = 1 := PowerSeries.invOfUnit_mul q 1 (by rw [hq0]; rfl)
  have hder0 : PowerSeries.derivative 𝕜 (qinv * psExp L) = 0 := by
    have hqinv' : q * PowerSeries.derivative 𝕜 qinv + PowerSeries.derivative 𝕜 q * qinv = 0 := by
      have h1 := congrArg (PowerSeries.derivative 𝕜) hqqinv
      rw [Derivation.leibniz, Derivation.map_one_eq_zero] at h1
      simpa [smul_eq_mul, add_comm, mul_comm] using h1
    have hstep : q * PowerSeries.derivative 𝕜 (qinv * psExp L) = 0 := by
      rw [Derivation.leibniz, derivative_psExp hL0]
      simp only [smul_eq_mul]
      calc q * (qinv * (PowerSeries.derivative 𝕜 L * psExp L) +
              psExp L * PowerSeries.derivative 𝕜 qinv)
          = (q * PowerSeries.derivative 𝕜 L) * qinv * psExp L +
              q * PowerSeries.derivative 𝕜 qinv * psExp L := by ring
        _ = (PowerSeries.derivative 𝕜 q * qinv + q * PowerSeries.derivative 𝕜 qinv) * psExp L := by
              rw [hqL']; ring
        _ = 0 * psExp L := by rw [add_comm, hqinv']
        _ = 0 := zero_mul _
    calc PowerSeries.derivative 𝕜 (qinv * psExp L)
        = (qinv * q) * PowerSeries.derivative 𝕜 (qinv * psExp L) := by rw [hqinvq, one_mul]
      _ = qinv * (q * PowerSeries.derivative 𝕜 (qinv * psExp L)) := mul_assoc _ _ _
      _ = 0 := by rw [hstep, mul_zero]
  have hratio : qinv * psExp L = 1 := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_invOfUnit, psExp_constantCoeff, map_one]
      simp
    | succ n =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]
      have h1 := congrArg (PowerSeries.coeff n) hder0
      rw [PowerSeries.coeff_derivative, map_zero] at h1
      have hn1 : ((n : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.mp h1).resolve_right hn1
  calc psExp L = (q * qinv) * psExp L := by rw [hqqinv, one_mul]
    _ = q * (qinv * psExp L) := mul_assoc _ _ _
    _ = q := by rw [hratio, mul_one]

/-- Finite product identity: `∏ i ∈ s, (1 - C (w i) * X^(d i)) = psExp (∑ i ∈ s, psLogOneSub (w i) (d i))`. -/
lemma prod_one_sub_eq_psExp [CharZero 𝕜] {ι : Type*} (s : Finset ι) (w : ι → 𝕜) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 1 ≤ d i) :
    ∏ i ∈ s, (1 - PowerSeries.C (w i) * PowerSeries.X ^ d i) =
      psExp (∑ i ∈ s, psLogOneSub (w i) (d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psExp_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hda : 1 ≤ d a := hd a (Finset.mem_insert_self a s)
    have hds : ∀ i ∈ s, 1 ≤ d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hsum0 : PowerSeries.constantCoeff (∑ i ∈ s, psLogOneSub (w i) (d i)) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => psLogOneSub_constantCoeff (w i) (d i)
    rw [psExp_add (psLogOneSub_constantCoeff (w a) (d a)) hsum0,
      psExp_psLogOneSub (w a) hda, ih hds]

end FormalExp

/-! ### Exponential Weighted-Norm Estimate -/

section ExpNorm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `u(0) = 0` with finite weighted norm at radius `r ≥ 0`,
`psExp u - 1` has finite weighted norm bounded by `Real.exp (weightedNorm r u) - 1`. -/
lemma hasWeightedNorm_psExp_sub_one {r : ℝ} (hr : 0 ≤ r) {u : PowerSeries 𝕜}
    (_hu0 : PowerSeries.constantCoeff u = 0) (hu : HasWeightedNorm r u) :
    HasWeightedNorm r (psExp u - 1) ∧
      weightedNorm r (psExp u - 1) ≤ Real.exp (weightedNorm r u) - 1 := by
  set M := weightedNorm r u
  have hM : 0 ≤ M := weightedNorm_nonneg hr u
  have hterm_le : ∀ n : ℕ, ‖PowerSeries.coeff n (psExp u - 1)‖ * r ^ n ≤
      ∑ m ∈ Finset.range n, (((m + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n) := by
    intro n
    rw [map_sub, coeff_psExp, PowerSeries.coeff_one, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      PowerSeries.coeff_one, add_sub_cancel_right]
    calc ‖∑ k ∈ Finset.range n, (((k + 1).factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ (k + 1))‖ * r ^ n
        ≤ (∑ k ∈ Finset.range n, ‖(((k + 1).factorial : 𝕜)⁻¹) * PowerSeries.coeff n (u ^ (k + 1))‖) * r ^ n :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
      _ = ∑ k ∈ Finset.range n, (((k + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (k + 1))‖ * r ^ n) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_inv, RCLike.norm_natCast]
            ring
  -- Bound every partial sum of `‖coeff n (psExp u - 1)‖ * r^n` by `Real.exp M - 1`!
  have hpartial : ∀ s : Finset ℕ,
      ∑ n ∈ s, ‖PowerSeries.coeff n (psExp u - 1)‖ * r ^ n ≤ Real.exp M - 1 := by
    intro s
    let N := s.sup id + 1
    have hsum_le : ∑ n ∈ s, ‖PowerSeries.coeff n (psExp u - 1)‖ * r ^ n ≤
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (((m + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n) := by
      calc ∑ n ∈ s, ‖PowerSeries.coeff n (psExp u - 1)‖ * r ^ n
          ≤ ∑ n ∈ s, ∑ m ∈ Finset.range n,
              (((m + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n) :=
              Finset.sum_le_sum fun n _ => hterm_le n
        _ ≤ ∑ n ∈ s, ∑ m ∈ Finset.range N,
              (((m + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnN : n ≤ N := by
                have := Finset.le_sup (f := id) hn
                dsimp [N] at *; omega
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN) ?_
              intro m _ _
              exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                (mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
        _ ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
              (((m + 1).factorial : ℝ)⁻¹) * (‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro n hn
                rw [Finset.mem_range]
                have := Finset.le_sup (f := id) hn
                dsimp [N] at *; omega
              · intro n _ _
                exact Finset.sum_nonneg fun m _ =>
                  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
                    (mul_nonneg (norm_nonneg _) (pow_nonneg hr n))
    calc ∑ n ∈ s, ‖PowerSeries.coeff n (psExp u - 1)‖ * r ^ n
        ≤ ∑ m ∈ Finset.range N, (((m + 1).factorial : ℝ)⁻¹) *
            ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n := by
            rw [Finset.sum_comm] at hsum_le
            refine hsum_le.trans_eq ?_
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m ∈ Finset.range N, (((m + 1).factorial : ℝ)⁻¹) * M ^ (m + 1) := by
            refine Finset.sum_le_sum fun m _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
            calc ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n (u ^ (m + 1))‖ * r ^ n
                ≤ weightedNorm r (u ^ (m + 1)) :=
                    (hasWeightedNorm_pow hr hu (m + 1)).sum_le_tsum _ fun n _ =>
                      mul_nonneg (norm_nonneg _) (pow_nonneg hr n)
              _ ≤ M ^ (m + 1) := weightedNorm_pow_le hr hu (m + 1)
      _ ≤ Real.exp M - 1 := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
            have hsum_exp : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * M ^ k) := by
              have h := Real.summable_pow_div_factorial M
              have heq : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * M ^ k) =
                  fun k => M ^ k / (k.factorial : ℝ) := by ext k; ring
              rw [heq]; exact h
            have hshift : ∑ m ∈ Finset.range N, (((m + 1).factorial : ℝ)⁻¹) * M ^ (m + 1) =
                (∑ k ∈ Finset.range (N + 1), ((k.factorial : ℝ)⁻¹) * M ^ k) - 1 := by
              rw [Finset.sum_range_succ' (fun k => ((k.factorial : ℝ)⁻¹) * M ^ k) N]
              simp
            rw [hshift]
            have hle := hsum_exp.sum_le_tsum (Finset.range (N + 1)) fun k _ =>
              mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hM k)
            simpa [smul_eq_mul] using sub_le_sub_right hle 1
  have hsum : HasWeightedNorm r (psExp u - 1) :=
    summable_of_sum_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr n)) hpartial
  exact ⟨hsum, hsum.tsum_le_of_sum_le hpartial⟩

end ExpNorm

/-! ### Dominant-Pole Coefficient Asymptotics for Rational Series `P / D` -/

/-- Complex version of the one-pole remainder bound: if `Q : ℂ[X]` has `Q(0) = 1` and
every complex root of `Q` has modulus strictly greater than `R > 0`, then `polyInvOne Q`
has finite weighted norm at radius `R`. -/
lemma hasWeightedNorm_polyInvOne_of_roots_gt {Q : ℂ[X]} (hQ0 : Q.eval 0 = 1)
    {R : ℝ} (hR : 0 ≤ R) (hroots : ∀ z : ℂ, Q.eval z = 0 → R < ‖z‖) :
    HasWeightedNorm R (polyInvOne Q) := by
  have hQne : Q ≠ 0 := by intro h; rw [h, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  -- Write `Q = C (leadingCoeff Q) * ∏ r ∈ Q.roots, (X - C r)`.
  have hfac := hsplit.eq_prod_roots
  have hlead_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQne
  have hroot_ne0 : ∀ r ∈ Q.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have := (Polynomial.mem_roots hQne).mp hr
    rw [Polynomial.IsRoot.def, hQ0] at this
    exact one_ne_zero this
  -- Rewrite `Q = ∏ r ∈ Q.roots, (1 - C r⁻¹ * X)`:
  have hQ_prod : Q = (Q.roots.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X)).prod := by
    have hprod_eval : (Q.roots.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X)).prod =
        Polynomial.C (Q.roots.map (fun r : ℂ => -r⁻¹)).prod *
          (Q.roots.map (fun r : ℂ => Polynomial.X - Polynomial.C r)).prod := by
      have hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, r ≠ 0) →
          (s.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X)).prod =
            Polynomial.C (s.map (fun r : ℂ => -r⁻¹)).prod *
              (s.map (fun r : ℂ => Polynomial.X - Polynomial.C r)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
          have hs' : ∀ r ∈ s, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            Multiset.map_cons, Multiset.prod_cons, map_mul, ih hs']
          have h1 : (1 : ℂ[X]) - Polynomial.C a⁻¹ * Polynomial.X =
              Polynomial.C (-a⁻¹) * (Polynomial.X - Polynomial.C a) := by
            rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ ha]; simp only [map_neg, map_one]; ring
          rw [h1]; ring
      exact hgen Q.roots hroot_ne0
    have hev0 := congrArg (Polynomial.eval 0) hfac
    rw [hQ0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hev0
    have hev0' : Q.leadingCoeff * (Q.roots.map (fun r : ℂ => -r)).prod = 1 := by
      simpa [Multiset.map_map, Function.comp_def] using hev0.symm
    have hinv_prod : (Q.roots.map (fun r : ℂ => -r⁻¹)).prod = Q.leadingCoeff := by
      have hmul : (Q.roots.map (fun r : ℂ => -r)).prod * (Q.roots.map (fun r : ℂ => -r⁻¹)).prod = 1 := by
        have hgen : ∀ (s : Multiset ℂ), (∀ r ∈ s, r ≠ 0) →
            (s.map (fun r : ℂ => -r)).prod * (s.map (fun r : ℂ => -r⁻¹)).prod = 1 := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro hs
            have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
            have ih' := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
            calc (-a * (s.map (fun r : ℂ => -r)).prod) * (-a⁻¹ * (s.map (fun r : ℂ => -r⁻¹)).prod)
                = ((-a) * (-a⁻¹)) * ((s.map (fun r : ℂ => -r)).prod * (s.map (fun r : ℂ => -r⁻¹)).prod) := by ring
              _ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ ha, ih', mul_one]
        exact hgen Q.roots hroot_ne0
      calc (Q.roots.map (fun r : ℂ => -r⁻¹)).prod
          = 1 * (Q.roots.map (fun r : ℂ => -r⁻¹)).prod := (one_mul _).symm
        _ = (Q.leadingCoeff * (Q.roots.map (fun r : ℂ => -r)).prod) *
              (Q.roots.map (fun r : ℂ => -r⁻¹)).prod := by rw [hev0']
        _ = Q.leadingCoeff * ((Q.roots.map (fun r : ℂ => -r)).prod *
              (Q.roots.map (fun r : ℂ => -r⁻¹)).prod) := mul_assoc _ _ _
        _ = Q.leadingCoeff := by rw [hmul, mul_one]
    rw [hprod_eval, hinv_prod, ← hfac]
  -- Now prove `HasWeightedNorm R (polyInvOne (∏ (1 - r⁻¹ X)))` by induction on `Q.roots`!
  have hgen_inv : ∀ (s : Multiset ℂ), (∀ r ∈ s, R < ‖r‖) →
      HasWeightedNorm R (polyInvOne (s.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X)).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _; simpa [polyInvOne_one] using hasWeightedNorm_one (𝕜 := ℂ) R
    | cons a s ih =>
      intro hs
      have ha : R < ‖a‖ := hs a (Multiset.mem_cons_self a s)
      have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt hR ha
      have hα : ‖a⁻¹‖ * R < 1 := by
        rw [norm_inv, inv_mul_lt_iff₀ ha_pos, mul_one]; exact ha
      have hs0 : (s.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X)).prod.eval 0 = 1 := by
        rw [Polynomial.eval_multiset_prod]
        have : (Multiset.map (Polynomial.eval 0)
            (s.map (fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X))) =
            Multiset.replicate (Multiset.card s) 1 := by
          rw [Multiset.map_map]
          have hfn : (Polynomial.eval 0 ∘ fun r : ℂ => (1 : ℂ[X]) - Polynomial.C r⁻¹ * Polynomial.X) =
              fun _ => (1 : ℂ) := by ext r; simp
          rw [hfn, Multiset.map_const']
        rw [this, Multiset.prod_replicate, one_pow]
      rw [Multiset.map_cons, Multiset.prod_cons, polyInvOne_mul (by simp) hs0]
      exact hasWeightedNorm_mul hR (hasWeightedNorm_polyInvOne_one_sub hR hα)
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
  rw [hQ_prod]
  exact hgen_inv Q.roots fun r hr => hroots r ((Polynomial.mem_roots hQne).mp hr)

/-- **Dominant simple pole asymptotics** for rational power series `P(t) / D(t)` over `ℝ`.
If `D(0) = 1`, `δ > 0` is a simple root of `D`, and every other complex root `z` of `D`
satisfies `‖z‖ > δ`, then with `μ = δ⁻¹`:
1. `∃ C > 0, ∀ n, |coeff n (D⁻¹)| ≤ C * μ^n`, and
2. `coeff n (P * D⁻¹) / μ^n → -P(δ) / (δ * D'(δ))` as `n → ∞`. -/
theorem coeff_div_poly_tendsto_of_simple_dominant_root
    (P D : ℝ[X]) (hD0 : D.eval 0 = 1) {δ : ℝ} (hδ : 0 < δ)
    (hroot : D.eval δ = 0) (hderiv : D.derivative.eval δ ≠ 0)
    (hdom : ∀ z : ℂ, (D.map (algebraMap ℝ ℂ)).eval z = 0 → z ≠ (δ : ℂ) → δ < ‖z‖) :
    (∃ C > 0, ∀ n : ℕ, |PowerSeries.coeff n (polyInvOne D)| ≤ C * (δ⁻¹) ^ n) ∧
    Tendsto (fun n : ℕ => PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D) / (δ⁻¹) ^ n)
      atTop (nhds (- P.eval δ / (δ * D.derivative.eval δ))) := by
  set μ : ℝ := δ⁻¹
  have hμ_pos : 0 < μ := inv_pos.mpr hδ
  have hμδ : μ * δ = 1 := inv_mul_cancel₀ hδ.ne'
  -- Factor `D = (1 - C μ * X) * Q` where `Q.eval 0 = 1` and `Q.eval δ = -δ * D'(δ) ≠ 0`!
  have hdvd : (Polynomial.X - Polynomial.C δ) ∣ D := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨Q₀, hQ₀⟩
  let Q : ℝ[X] := Polynomial.C (-δ) * Q₀
  have hD_fac : D = (1 - Polynomial.C μ * Polynomial.X) * Q := by
    have hlin : Polynomial.X - Polynomial.C δ = (1 - Polynomial.C μ * Polynomial.X) * Polynomial.C (-δ) := by
      rw [sub_mul, one_mul, mul_comm (Polynomial.C μ) Polynomial.X, mul_assoc, ← map_mul]
      have : μ * (-δ) = -1 := by rw [mul_neg, hμδ]
      rw [this]; simp only [map_neg, map_one]; ring
    rw [hQ₀, hlin, mul_assoc]
  have hQ0 : Q.eval 0 = 1 := by
    have := congrArg (Polynomial.eval 0) hD_fac
    rw [hD0, Polynomial.eval_mul] at this
    simpa using this.symm
  have hQδ : Q.eval δ = - δ * D.derivative.eval δ := by
    have hder := congrArg Polynomial.derivative hD_fac
    rw [Polynomial.derivative_mul] at hder
    have h1 : (1 - Polynomial.C μ * Polynomial.X).derivative = Polynomial.C (-μ) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    rw [h1] at hder
    have hev := congrArg (Polynomial.eval δ) hder
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, hμδ, sub_self, zero_mul, add_zero] at hev
    calc Q.eval δ = (-δ) * (-μ * Q.eval δ) := by linear_combination -Q.eval δ * hμδ
      _ = -δ * D.derivative.eval δ := by rw [← hev]
  have hQδ_ne : Q.eval δ ≠ 0 := by
    rw [hQδ]; exact mul_ne_zero (neg_ne_zero.mpr hδ.ne') hderiv
  -- Every complex root of `Q` has modulus strictly greater than `δ`!
  have hQ_roots_gt : ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → δ < ‖z‖ := by
    intro z hz
    have hD_z : (D.map (algebraMap ℝ ℂ)).eval z = 0 := by
      rw [hD_fac, Polynomial.map_mul, Polynomial.eval_mul, hz, mul_zero]
    by_cases hzd : z = (δ : ℂ)
    · subst hzd
      have hreal : ((Q.eval δ : ℝ) : ℂ) = 0 := by
        change algebraMap ℝ ℂ (Q.eval δ) = 0
        rw [← Polynomial.eval_map_apply]; exact hz
      exact absurd (Complex.ofReal_eq_zero.mp hreal) hQδ_ne
    · exact hdom z hD_z hzd
  -- Choose `R > δ` strictly smaller than `‖z‖` for all complex roots `z` of `Q`!
  have hR_exists : ∃ R : ℝ, δ < R ∧ ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).eval z = 0 → R < ‖z‖ := by
    set QC := Q.map (algebraMap ℝ ℂ)
    have hQCne : QC ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      have h0 : QC.eval 0 = 1 := by
        change (Q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ 0) = 1
        rw [Polynomial.eval_map_apply, hQ0, map_one]
      rw [h0, Polynomial.eval_zero] at this
      exact one_ne_zero this
    by_cases hempty : QC.roots.toFinset = ∅
    · refine ⟨δ + 1, by linarith, fun z hz => ?_⟩
      have hmem : z ∈ QC.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQCne).mpr hz)
      rw [hempty] at hmem
      exact absurd hmem (Finset.notMem_empty z)
    · have hne : QC.roots.toFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      set m := QC.roots.toFinset.inf' hne (fun z => ‖z‖)
      have hm_gt : δ < m := by
        rw [Finset.lt_inf'_iff]
        intro z hz
        exact hQ_roots_gt z ((Polynomial.mem_roots hQCne).mp (Multiset.mem_toFinset.mp hz))
      refine ⟨(δ + m) / 2, by linarith, fun z hz => ?_⟩
      have hmem : z ∈ QC.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQCne).mpr hz)
      have hle : m ≤ ‖z‖ := Finset.inf'_le (fun w => ‖w‖) hmem
      linarith
  rcases hR_exists with ⟨R, hδR, hQ_roots_R⟩
  have hR_pos : 0 < R := lt_trans hδ hδR
  have hQC0 : (Q.map (algebraMap ℝ ℂ)).eval 0 = 1 := by
    change (Q.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ 0) = 1
    rw [Polynomial.eval_map_apply, hQ0, map_one]
  have hQinv_wn : HasWeightedNorm R (polyInvOne (Q.map (algebraMap ℝ ℂ))) :=
    hasWeightedNorm_polyInvOne_of_roots_gt hQC0 hR_pos.le hQ_roots_R
  -- General one-pole asymptotics for ANY polynomial `F : ℝ[X]`!
  have hgeneral : ∀ F : ℝ[X],
      ∃ M ≥ 0, ∀ n : ℕ,
        |PowerSeries.coeff n ((F : PowerSeries ℝ) * polyInvOne D) - (F.eval δ / Q.eval δ) * μ ^ n| ≤
          M * R⁻¹ ^ n := by
    intro F
    let c : ℝ := F.eval δ / Q.eval δ
    have hrem_root : (F - Polynomial.C c * Q).eval δ = 0 := by
      simp [c, div_mul_cancel₀ _ hQδ_ne]
    rcases Polynomial.dvd_iff_isRoot.mpr hrem_root with ⟨A₀, hA₀⟩
    let A : ℝ[X] := Polynomial.C (-δ) * A₀
    have hsplit_F : F - Polynomial.C c * Q = (1 - Polynomial.C μ * Polynomial.X) * A := by
      have hlin : Polynomial.X - Polynomial.C δ = (1 - Polynomial.C μ * Polynomial.X) * Polynomial.C (-δ) := by
        rw [sub_mul, one_mul, mul_comm (Polynomial.C μ) Polynomial.X, mul_assoc, ← map_mul]
        have : μ * (-δ) = -1 := by rw [mul_neg, hμδ]
        rw [this]; simp only [map_neg, map_one]; ring
      rw [hA₀, hlin, mul_assoc]
    -- Formal series identity: `F * D⁻¹ = C c * (1 - μ X)⁻¹ + A * Q⁻¹`!
    have hser : (F : PowerSeries ℝ) * polyInvOne D =
        PowerSeries.C c * polyInvOne (1 - Polynomial.C μ * Polynomial.X) +
          (A : PowerSeries ℝ) * polyInvOne Q := by
      have h10 : (1 - Polynomial.C μ * Polynomial.X : ℝ[X]).eval 0 = 1 := by simp
      rw [hD_fac, polyInvOne_mul h10 hQ0]
      have hF : (F : PowerSeries ℝ) =
          PowerSeries.C c * (Q : PowerSeries ℝ) +
            ((1 - Polynomial.C μ * Polynomial.X : ℝ[X]) : PowerSeries ℝ) * (A : PowerSeries ℝ) := by
        have h1 : ((F - Polynomial.C c * Q : ℝ[X]) : PowerSeries ℝ) =
            (((1 - Polynomial.C μ * Polynomial.X) * A : ℝ[X]) : PowerSeries ℝ) :=
          congrArg Polynomial.toPowerSeries hsplit_F
        rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C] at h1
        conv_rhs at h1 => rw [Polynomial.coe_mul]
        exact (sub_eq_iff_eq_add'.mp h1)
      rw [hF, add_mul]
      congr 1
      · calc PowerSeries.C c * (Q : PowerSeries ℝ) *
                (polyInvOne (1 - Polynomial.C μ * Polynomial.X) * polyInvOne Q)
            = PowerSeries.C c * polyInvOne (1 - Polynomial.C μ * Polynomial.X) *
                ((Q : PowerSeries ℝ) * polyInvOne Q) := by ring
          _ = PowerSeries.C c * polyInvOne (1 - Polynomial.C μ * Polynomial.X) := by
                rw [poly_mul_polyInvOne hQ0, mul_one]
      · calc ((1 - Polynomial.C μ * Polynomial.X : ℝ[X]) : PowerSeries ℝ) * (A : PowerSeries ℝ) *
                (polyInvOne (1 - Polynomial.C μ * Polynomial.X) * polyInvOne Q)
            = (((1 - Polynomial.C μ * Polynomial.X : ℝ[X]) : PowerSeries ℝ) *
                polyInvOne (1 - Polynomial.C μ * Polynomial.X)) *
                ((A : PowerSeries ℝ) * polyInvOne Q) := by ring
          _ = (A : PowerSeries ℝ) * polyInvOne Q := by
                rw [poly_mul_polyInvOne h10, one_mul]
    -- Map `A * Q⁻¹` to `ℂ` to use `hQinv_wn`!
    let AQ_C : PowerSeries ℂ := ((A.map (algebraMap ℝ ℂ) : ℂ[X]) : PowerSeries ℂ) *
      polyInvOne (Q.map (algebraMap ℝ ℂ))
    have hAQ_wn : HasWeightedNorm R AQ_C :=
      hasWeightedNorm_mul hR_pos.le (hasWeightedNorm_of_poly R _) hQinv_wn
    refine ⟨weightedNorm R AQ_C, weightedNorm_nonneg hR_pos.le _, fun n => ?_⟩
    have hcoeff_eq : PowerSeries.coeff n ((F : PowerSeries ℝ) * polyInvOne D) - c * μ ^ n =
        PowerSeries.coeff n ((A : PowerSeries ℝ) * polyInvOne Q) := by
      rw [hser, map_add, PowerSeries.coeff_C_mul, polyInvOne_one_sub_C_mul_X]
      ring
    rw [hcoeff_eq]
    have hmap_coeff : ((PowerSeries.coeff n ((A : PowerSeries ℝ) * polyInvOne Q) : ℝ) : ℂ) =
        PowerSeries.coeff n AQ_C := by
      have hmap : PowerSeries.map (algebraMap ℝ ℂ) ((A : PowerSeries ℝ) * polyInvOne Q) = AQ_C := by
        rw [map_mul, polyInvOne_map (algebraMap ℝ ℂ) hQ0]
        congr 1; ext k; simp [PowerSeries.coeff_map]
      rw [← hmap, PowerSeries.coeff_map]
      rfl
    have hle := norm_coeff_mul_pow_le_weightedNorm hR_pos.le hAQ_wn n
    rw [← hmap_coeff, Complex.norm_real, Real.norm_eq_abs] at hle
    have hRpow : 0 < R ^ n := pow_pos hR_pos n
    calc |PowerSeries.coeff n ((A : PowerSeries ℝ) * polyInvOne Q)|
        = (|PowerSeries.coeff n ((A : PowerSeries ℝ) * polyInvOne Q)| * R ^ n) * R⁻¹ ^ n := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one]
      _ ≤ weightedNorm R AQ_C * R⁻¹ ^ n :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg (inv_nonneg.mpr hR_pos.le) n)
  constructor
  · -- Part 1: bound on `|coeff n (D⁻¹)|` using `F = 1`
    rcases hgeneral 1 with ⟨M, hM, hbound⟩
    refine ⟨|1 / Q.eval δ| + M + 1, by positivity, fun n => ?_⟩
    have h1 := hbound n
    simp only [Polynomial.coe_one, one_mul, Polynomial.eval_one] at h1
    have hRle : R⁻¹ ^ n ≤ μ ^ n := by
      refine pow_le_pow_left₀ (inv_nonneg.mpr hR_pos.le) ?_ n
      exact inv_anti₀ hδ hδR.le
    calc |PowerSeries.coeff n (polyInvOne D)|
        = |(PowerSeries.coeff n (polyInvOne D) - (1 / Q.eval δ) * μ ^ n) + (1 / Q.eval δ) * μ ^ n| := by
            ring_nf
      _ ≤ |PowerSeries.coeff n (polyInvOne D) - (1 / Q.eval δ) * μ ^ n| + |(1 / Q.eval δ) * μ ^ n| :=
            abs_add_le _ _
      _ ≤ M * R⁻¹ ^ n + |1 / Q.eval δ| * μ ^ n := by
            rw [abs_mul, abs_of_pos (pow_pos hμ_pos n)]
            linarith
      _ ≤ M * μ ^ n + |1 / Q.eval δ| * μ ^ n := by
            gcongr
      _ ≤ (|1 / Q.eval δ| + M + 1) * μ ^ n := by
            have hpos := pow_pos hμ_pos n
            nlinarith
  · -- Part 2: limit of `coeff n (P * D⁻¹) / μ^n`
    rcases hgeneral P with ⟨M, hM, hbound⟩
    have hlim_eq : P.eval δ / Q.eval δ = -P.eval δ / (δ * D.derivative.eval δ) := by
      rw [hQδ, neg_mul, div_neg, neg_div]
    rw [← hlim_eq, Metric.tendsto_atTop]
    intro ε hε
    have hratio_lt : δ / R < 1 := (div_lt_one hR_pos).mpr hδR
    have hratio_nn : 0 ≤ δ / R := div_nonneg hδ.le hR_pos.le
    have hzero : Tendsto (fun n : ℕ => M * (δ / R) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul M
    rw [Metric.tendsto_atTop] at hzero
    rcases hzero ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hμn_pos : 0 < μ ^ n := pow_pos hμ_pos n
    have hsub : PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D) / μ ^ n - P.eval δ / Q.eval δ =
        (PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D) - (P.eval δ / Q.eval δ) * μ ^ n) / μ ^ n := by
      field_simp [hμn_pos.ne']
    rw [hsub, abs_div, abs_of_pos hμn_pos]
    have h1 : |PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D) -
          (P.eval δ / Q.eval δ) * μ ^ n| / μ ^ n ≤ M * (δ / R) ^ n := by
      calc |PowerSeries.coeff n ((P : PowerSeries ℝ) * polyInvOne D) -
              (P.eval δ / Q.eval δ) * μ ^ n| / μ ^ n
          ≤ (M * R⁻¹ ^ n) / μ ^ n := div_le_div_of_nonneg_right (hbound n) hμn_pos.le
        _ = M * (δ / R) ^ n := by
            rw [mul_div_assoc, ← div_pow, show R⁻¹ / μ = δ / R by
              dsimp [μ]; field_simp [hδ.ne', hR_pos.ne']]
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM (pow_nonneg hratio_nn n))] at h2
    exact lt_of_le_of_lt h1 h2

end GeneralizedSpectralConjecture
