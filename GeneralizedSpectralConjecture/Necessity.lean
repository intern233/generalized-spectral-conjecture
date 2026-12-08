import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.SubringDichotomy
import GeneralizedSpectralConjecture.MainTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Necessity Direction of the Generalized Spectral Conjecture (Theorem 1.1)

This module proves the necessity half of Theorem 1.1 and combines it with
`theorem_1_1_generalized_spectral_conjecture` to establish the full iff characterization
(`theorem_1_1_iff` and `theorem_1_1_integer_iff`):

1. **Shift-equivalence spectral & trace invariance**:
   * `shiftEquivalent_nonzero_roots_count_eq`: shift equivalent matrices over `ℂ` have identical
     nonzero eigenvalues with multiplicities (pure finite Lagrange interpolation proof).
   * `shiftEquivalent_tracePow_eq`: shift equivalent matrices over `S : Subring ℝ` (or `ℤ`)
     have identical power traces `tracePow A n = tracePow B n` for all `n ≥ 1`.
   * `shiftEquivalent_revCharPoly_eq`: shift equivalence preserves `revCharPoly`.
   * `shiftEquivalent_hasDominantSimplePositiveEigenvalue`: shift equivalence preserves
     `HasDominantSimplePositiveEigenvalue`.
2. **Trace conditions for primitive matrices**:
   * `isPrimitive_denseTraceCondition`: every primitive matrix over `S : Subring ℝ` satisfies
     `DenseTraceCondition`.
   * `isPrimitiveInt_integerTraceCondition`: every primitive integer matrix satisfies
     `IntegerTraceCondition` via exact combinatorial Möbius inversion on closed multigraph walks.
3. **Perron–Frobenius for primitive matrices (`perron_frobenius_primitive`)**:
   * Every primitive real matrix has a simple positive eigenvalue `ρ > 0` strictly exceeding
     every other eigenvalue in modulus (proved directly via the Collatz–Wielandt functional on the
     compact simplex, strict triangle-inequality phase rigidity, and an explicit invariant
     complement `ker(uᵀ)`).
4. **Full Theorem 1.1 (`theorem_1_1_necessity`, `theorem_1_1_iff`, `theorem_1_1_integer_iff`)**.
-/

open scoped Matrix Polynomial BigOperators
open Filter Topology

namespace GeneralizedSpectralConjecture

/-! ### Part 1: Shift-Equivalence Invariance of Nonzero Spectrum and Power Traces -/

lemma shiftEquivalent_tracePow_ge {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    {d : ℕ} (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin m) R)
    (hAX : A * X = X * B) (hYA : Y * A = B * Y) (hXY : X * Y = A ^ d) (hYX : Y * X = B ^ d)
    {k : ℕ} (hk : d ≤ k) :
    tracePow A k = tracePow B k := by
  have hYA_pow : ∀ r : ℕ, Y * A ^ r = B ^ r * Y := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc Y * A ^ (r + 1) = (Y * A ^ r) * A := by rw [pow_succ, Matrix.mul_assoc]
        _ = B ^ r * (Y * A) := by rw [ih, Matrix.mul_assoc]
        _ = B ^ r * (B * Y) := by rw [hYA]
        _ = B ^ (r + 1) * Y := by rw [← Matrix.mul_assoc, ← pow_succ]
  have _ := hAX
  dsimp [tracePow]
  calc (A ^ k).trace
      = (A ^ (k - d) * A ^ d).trace := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ = ((A ^ (k - d) * X) * Y).trace := by rw [← hXY, Matrix.mul_assoc]
    _ = (Y * (A ^ (k - d) * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((Y * A ^ (k - d)) * X).trace := by rw [Matrix.mul_assoc]
    _ = (B ^ (k - d) * (Y * X)).trace := by rw [hYA_pow, Matrix.mul_assoc]
    _ = (B ^ (k - d) * B ^ d).trace := by rw [hYX]
    _ = (B ^ k).trace := by rw [← pow_add, Nat.sub_add_cancel hk]

private lemma multiset_sum_pow_eq_finset {s : Multiset ℂ} {S₀ : Finset ℂ}
    (hsub : ∀ μ ∈ s, μ ≠ 0 → μ ∈ S₀) {j : ℕ} (hj : 1 ≤ j) :
    (s.map (· ^ j)).sum = ∑ μ ∈ S₀, (s.count μ : ℂ) * μ ^ j := by
  classical
  have h1 : (s.map (· ^ j)).sum = ∑ μ ∈ s.toFinset, (s.count μ : ℂ) * μ ^ j := by
    have := Finset.sum_multiset_map_count s (fun μ : ℂ => μ ^ j)
    simpa [nsmul_eq_mul] using this
  rw [h1]
  have h2 : ∑ μ ∈ s.toFinset, (s.count μ : ℂ) * μ ^ j =
      ∑ μ ∈ s.toFinset.filter (· ≠ 0), (s.count μ : ℂ) * μ ^ j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hnot => ?_
    have hμ0 : μ = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    rw [hμ0, zero_pow (by omega), mul_zero]
  rw [h2]
  refine Finset.sum_subset (fun μ hμ => ?_) (fun μ _ hnot => ?_)
  · rcases Finset.mem_filter.mp hμ with ⟨hmem, hne⟩
    exact hsub μ (Multiset.mem_toFinset.mp hmem) hne
  · by_cases hμ0 : μ = 0
    · rw [hμ0, zero_pow (by omega), mul_zero]
    · have hnotin : μ ∉ s := fun h => hnot (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h, hμ0⟩)
      rw [Multiset.count_eq_zero.mpr hnotin]; simp

/-- Shift-equivalent complex matrices have identical nonzero eigenvalues with multiplicities. -/
theorem shiftEquivalent_nonzero_roots_count_eq_complex {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hSE : ShiftEquivalent A B) (μ₀ : ℂ) (hμ₀ : μ₀ ≠ 0) :
    A.charpoly.roots.count μ₀ = B.charpoly.roots.count μ₀ := by
  classical
  rcases hSE with ⟨d, hd, X, Y, hAX, hYA, hXY, hYX⟩
  let sA := A.charpoly.roots
  let sB := B.charpoly.roots
  let S₀ : Finset ℂ := insert μ₀ ((sA.toFinset ∪ sB.toFinset).filter (· ≠ 0))
  have hμ₀_S : μ₀ ∈ S₀ := Finset.mem_insert_self _ _
  have hsubA : ∀ μ ∈ sA, μ ≠ 0 → μ ∈ S₀ := fun μ hμ hne =>
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hμ), hne⟩)
  have hsubB : ∀ μ ∈ sB, μ ≠ 0 → μ ∈ S₀ := fun μ hμ hne =>
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hμ), hne⟩)
  -- Lagrange polynomial `P(x) = x^d * ∏_{μ ∈ S₀.erase μ₀} (x - μ)` vanishes at every `μ ∈ S₀ \ {μ₀}`
  -- and has `P.coeff j = 0` for all `j < d`.
  let Q : ℂ[X] := ∏ μ ∈ S₀.erase μ₀, (Polynomial.X - Polynomial.C μ)
  let P : ℂ[X] := Polynomial.X ^ d * Q
  have hP_eval_ne : ∀ μ ∈ S₀, μ ≠ μ₀ → P.eval μ = 0 := by
    intro μ hμ hne
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
    have hprod0 : (∏ ν ∈ S₀.erase μ₀, (Polynomial.X - Polynomial.C ν).eval μ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hμ⟩) ?_
      simp
    rw [hprod0, mul_zero]
  have hP_eval_self : P.eval μ₀ ≠ 0 := by
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
    refine mul_ne_zero (pow_ne_zero d hμ₀) ?_
    rw [Finset.prod_ne_zero_iff]
    intro ν hν
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hν).1.symm
  have hP_coeff_lt : ∀ j < d, P.coeff j = 0 := by
    intro j hj
    dsimp [P]
    rw [Polynomial.coeff_X_pow_mul']
    exact if_neg (by omega)
  have hsum_zero : ∑ μ ∈ S₀, ((sA.count μ : ℂ) - (sB.count μ : ℂ)) * P.eval μ = 0 := by
    have hexpand : ∀ μ : ℂ, P.eval μ = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * μ ^ j := by
      intro μ
      rw [Polynomial.eval_eq_sum_range]
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hjd : j < d
    · simp [hP_coeff_lt j hjd]
    · have hj_ge : d ≤ j := by omega
      have hpull : ∑ μ ∈ S₀, ((sA.count μ : ℂ) - (sB.count μ : ℂ)) * (P.coeff j * μ ^ j) =
          P.coeff j * ((∑ μ ∈ S₀, (sA.count μ : ℂ) * μ ^ j) - (∑ μ ∈ S₀, (sB.count μ : ℂ) * μ ^ j)) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun μ _ => by ring
      rw [hpull, ← multiset_sum_pow_eq_finset hsubA (by omega),
        ← multiset_sum_pow_eq_finset hsubB (by omega),
        ← trace_pow_eq_sum_roots_charpoly A j, ← trace_pow_eq_sum_roots_charpoly B j]
      have htr : tracePow A j = tracePow B j :=
        shiftEquivalent_tracePow_ge X Y hAX hYA hXY hYX hj_ge
      dsimp [tracePow] at htr
      rw [htr, sub_self, mul_zero]
  rw [Finset.sum_eq_single μ₀] at hsum_zero
  · have hdiff : (sA.count μ₀ : ℂ) - (sB.count μ₀ : ℂ) = 0 :=
      (mul_eq_zero.mp hsum_zero).resolve_right hP_eval_self
    have hceq : (sA.count μ₀ : ℂ) = (sB.count μ₀ : ℂ) := sub_eq_zero.mp hdiff
    exact_mod_cast hceq
  · intro μ hμ hne; rw [hP_eval_ne μ hμ hne, mul_zero]
  · intro h; exact absurd hμ₀_S h

/-- Shift-equivalent matrices over any `S : Subring ℝ` have identical nonzero complex eigenvalues
with multiplicities. -/
theorem shiftEquivalent_nonzero_roots_count_eq {S : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) S} {B : Matrix (Fin n) (Fin n) S}
    (hSE : ShiftEquivalent A B) (μ₀ : ℂ) (hμ₀ : μ₀ ≠ 0) :
    (toComplexMatrix A).charpoly.roots.count μ₀ = (toComplexMatrix B).charpoly.roots.count μ₀ :=
  shiftEquivalent_nonzero_roots_count_eq_complex (hSE.map _) μ₀ hμ₀

/-- Shift-equivalent matrices over `ℤ` have identical nonzero complex eigenvalues with multiplicities. -/
theorem shiftEquivalent_nonzero_roots_count_eq_int {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hSE : ShiftEquivalent A B) (μ₀ : ℂ) (hμ₀ : μ₀ ≠ 0) :
    (intToComplexMatrix A).charpoly.roots.count μ₀ = (intToComplexMatrix B).charpoly.roots.count μ₀ :=
  shiftEquivalent_nonzero_roots_count_eq_complex (hSE.map _) μ₀ hμ₀

/-- Shift-equivalent matrices over `ℂ` have equal power traces for ALL `k ≥ 1`. -/
theorem shiftEquivalent_tracePow_eq_complex {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hSE : ShiftEquivalent A B) {k : ℕ} (hk : 1 ≤ k) :
    tracePow A k = tracePow B k := by
  classical
  let sA := A.charpoly.roots
  let sB := B.charpoly.roots
  let S₀ : Finset ℂ := (sA.toFinset ∪ sB.toFinset).filter (· ≠ 0)
  have hsubA : ∀ μ ∈ sA, μ ≠ 0 → μ ∈ S₀ := fun μ hμ hne =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hμ), hne⟩
  have hsubB : ∀ μ ∈ sB, μ ≠ 0 → μ ∈ S₀ := fun μ hμ hne =>
    Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hμ), hne⟩
  dsimp [tracePow]
  rw [trace_pow_eq_sum_roots_charpoly A k, trace_pow_eq_sum_roots_charpoly B k,
    multiset_sum_pow_eq_finset hsubA hk, multiset_sum_pow_eq_finset hsubB hk]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hne : μ ≠ 0 := (Finset.mem_filter.mp hμ).2
  rw [shiftEquivalent_nonzero_roots_count_eq_complex hSE μ hne]

/-- Shift-equivalent matrices over `S : Subring ℝ` have equal power traces for ALL `k ≥ 1`. -/
theorem shiftEquivalent_tracePow_eq {S : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) S} {B : Matrix (Fin n) (Fin n) S}
    (hSE : ShiftEquivalent A B) {k : ℕ} (hk : 1 ≤ k) :
    tracePow A k = tracePow B k := by
  have hC : tracePow (toComplexMatrix A) k = tracePow (toComplexMatrix B) k :=
    shiftEquivalent_tracePow_eq_complex (hSE.map (Complex.ofRealHom.comp S.subtype)) hk
  have hmap_tr : ∀ {l : ℕ} (M : Matrix (Fin l) (Fin l) S),
      tracePow (toComplexMatrix M) k = ((tracePow M k : S) : ℂ) := by
    intro l M
    have hpow : (toComplexMatrix M) ^ k = (M ^ k).map (Complex.ofRealHom.comp S.subtype) := by
      change ((Complex.ofRealHom.comp S.subtype).mapMatrix M) ^ k =
        (Complex.ofRealHom.comp S.subtype).mapMatrix (M ^ k)
      rw [map_pow]
    dsimp [tracePow]
    rw [hpow, Matrix.trace, Matrix.trace]
    simp [Matrix.diag]
  rw [hmap_tr A, hmap_tr B] at hC
  exact Subtype.ext (Complex.ofReal_injective hC)

/-- Shift-equivalent matrices over `ℤ` have equal power traces for ALL `k ≥ 1`. -/
theorem shiftEquivalent_tracePow_eq_int {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hSE : ShiftEquivalent A B) {k : ℕ} (hk : 1 ≤ k) :
    tracePow A k = tracePow B k := by
  have hC : tracePow (intToComplexMatrix A) k = tracePow (intToComplexMatrix B) k :=
    shiftEquivalent_tracePow_eq_complex (hSE.map (Int.castRingHom ℂ)) hk
  have hmap_tr : ∀ {l : ℕ} (M : Matrix (Fin l) (Fin l) ℤ),
      tracePow (intToComplexMatrix M) k = ((tracePow M k : ℤ) : ℂ) := by
    intro l M
    have hpow : (intToComplexMatrix M) ^ k = (M ^ k).map (Int.castRingHom ℂ) := by
      change ((Int.castRingHom ℂ).mapMatrix M) ^ k = (Int.castRingHom ℂ).mapMatrix (M ^ k)
      rw [map_pow]
    dsimp [tracePow]
    rw [hpow, Matrix.trace, Matrix.trace]
    simp [Matrix.diag]
  rw [hmap_tr A, hmap_tr B] at hC
  exact_mod_cast hC

/-- Shift-equivalent matrices over `S : Subring ℝ` have the same reversed characteristic polynomial. -/
theorem shiftEquivalent_revCharPoly_eq {S : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) S} {B : Matrix (Fin n) (Fin n) S}
    (hSE : ShiftEquivalent A B) :
    revCharPoly A = revCharPoly B := by
  let f : S →+* ℂ := Complex.ofRealHom.comp S.subtype
  have hfinj : Function.Injective f := Complex.ofReal_injective.comp Subtype.val_injective
  apply Polynomial.map_injective f hfinj
  rw [revCharPoly_map f A, revCharPoly_map f B]
  change revCharPoly (toComplexMatrix A) = revCharPoly (toComplexMatrix B)
  rw [revCharPoly_eq_prod_nonzero_roots, revCharPoly_eq_prod_nonzero_roots]
  have hfilt : (toComplexMatrix A).charpoly.roots.filter (· ≠ 0) =
      (toComplexMatrix B).charpoly.roots.filter (· ≠ 0) := by
    ext μ
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hμ : μ ≠ 0
    · rw [if_pos hμ, if_pos hμ]
      exact shiftEquivalent_nonzero_roots_count_eq hSE μ hμ
    · rw [if_neg hμ, if_neg hμ]
  rw [hfilt]

/-- Shift-equivalent matrices over `ℤ` have the same reversed characteristic polynomial. -/
theorem shiftEquivalent_revCharPoly_eq_int {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hSE : ShiftEquivalent A B) :
    revCharPoly A = revCharPoly B := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hfinj : Function.Injective f := Int.cast_injective
  apply Polynomial.map_injective f hfinj
  rw [revCharPoly_map f A, revCharPoly_map f B]
  change revCharPoly (intToComplexMatrix A) = revCharPoly (intToComplexMatrix B)
  rw [revCharPoly_eq_prod_nonzero_roots, revCharPoly_eq_prod_nonzero_roots]
  have hfilt : (intToComplexMatrix A).charpoly.roots.filter (· ≠ 0) =
      (intToComplexMatrix B).charpoly.roots.filter (· ≠ 0) := by
    ext μ
    rw [Multiset.count_filter, Multiset.count_filter]
    by_cases hμ : μ ≠ 0
    · rw [if_pos hμ, if_pos hμ]
      exact shiftEquivalent_nonzero_roots_count_eq_int hSE μ hμ
    · rw [if_neg hμ, if_neg hμ]
  rw [hfilt]

/-- Shift equivalence preserves `HasDominantSimplePositiveEigenvalue`. -/
theorem shiftEquivalent_hasDominantSimplePositiveEigenvalue {S : Subring ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) S} {B : Matrix (Fin n) (Fin n) S}
    (hSE : ShiftEquivalent A B) {ρ : ℝ} :
    HasDominantSimplePositiveEigenvalue A ρ ↔ HasDominantSimplePositiveEigenvalue B ρ := by
  have hdir : ∀ {p q : ℕ} {P : Matrix (Fin p) (Fin p) S} {Q : Matrix (Fin q) (Fin q) S},
      ShiftEquivalent P Q → HasDominantSimplePositiveEigenvalue P ρ →
      HasDominantSimplePositiveEigenvalue Q ρ := by
    intro p q P Q hPQ ⟨hρ_pos, hcnt, hdom⟩
    have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
    refine ⟨hρ_pos, ?_, ?_⟩
    · rw [← shiftEquivalent_nonzero_roots_count_eq hPQ (ρ : ℂ) hρ_ne]; exact hcnt
    · intro μ hμ hne
      by_cases hμ0 : μ = 0
      · rw [hμ0, norm_zero]; exact hρ_pos
      · have hposQ : 0 < (toComplexMatrix Q).charpoly.roots.count μ := Multiset.count_pos.mpr hμ
        rw [← shiftEquivalent_nonzero_roots_count_eq hPQ μ hμ0] at hposQ
        exact hdom μ (Multiset.count_pos.mp hposQ) hne
  exact ⟨hdir hSE, hdir hSE.symm⟩

/-! ### Part 2: Trace Conditions for Primitive Matrices -/

private lemma matrix_pow_nonneg_of_nonneg {S : Subring ℝ} {N : ℕ}
    {A : Matrix (Fin N) (Fin N) S} (hnn : ∀ i j, (0 : ℝ) ≤ (A i j : ℝ)) :
    ∀ n : ℕ, ∀ i j : Fin N, (0 : ℝ) ≤ ((A ^ n) i j : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro i j; rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    have hcoe : (((∑ k : Fin N, (A ^ n) i k * A k j : S) : ℝ)) =
        ∑ k : Fin N, ((A ^ n) i k : ℝ) * (A k j : ℝ) := by
      simp
    rw [hcoe]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hnn k j)

/-- Every primitive matrix over `S : Subring ℝ` satisfies `DenseTraceCondition`. -/
theorem isPrimitive_denseTraceCondition {S : Subring ℝ} {N : ℕ}
    {A : Matrix (Fin N) (Fin N) S} (hprim : IsPrimitive A) :
    DenseTraceCondition A := by
  have hnn := hprim.2.1
  have hpow_nn := matrix_pow_nonneg_of_nonneg hnn
  refine ⟨fun n _ => ?_, fun k n hk _ hpos => ?_⟩
  · dsimp [tracePow]; rw [Matrix.trace]; dsimp [Matrix.diag]
    have hcoe : ((∑ i : Fin N, (A ^ n) i i : S) : ℝ) = ∑ i : Fin N, ((A ^ n) i i : ℝ) := by simp
    rw [hcoe]
    exact Finset.sum_nonneg fun i _ => hpow_nn n i i
  · dsimp [tracePow] at hpos ⊢
    rw [Matrix.trace] at hpos ⊢; dsimp [Matrix.diag] at hpos ⊢
    have hcoe_n : ((∑ i : Fin N, (A ^ n) i i : S) : ℝ) = ∑ i : Fin N, ((A ^ n) i i : ℝ) := by simp
    rw [hcoe_n] at hpos
    have hex : ∃ i₀ : Fin N, (0 : ℝ) < ((A ^ n) i₀ i₀ : ℝ) := by
      by_contra hall
      push Not at hall
      have hle : ∑ i : Fin N, ((A ^ n) i i : ℝ) ≤ 0 := Finset.sum_nonpos fun i _ => hall i
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    -- By induction on `k ≥ 1`, `((A^n)^k) i₀ i₀ ≥ ((A^n) i₀ i₀)^k > 0`.
    have hdiag_pow : ∀ r : ℕ, 1 ≤ r → (0 : ℝ) < (((A ^ n) ^ r) i₀ i₀ : ℝ) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simpa using hi₀
        · have hprev := ih (by omega)
          rw [pow_succ, Matrix.mul_apply]
          have hcoe : (((∑ j : Fin N, ((A ^ n) ^ r) i₀ j * (A ^ n) j i₀ : S) : ℝ)) =
              ∑ j : Fin N, (((A ^ n) ^ r) i₀ j : ℝ) * ((A ^ n) j i₀ : ℝ) := by simp
          rw [hcoe]
          have hge : (((A ^ n) ^ r) i₀ i₀ : ℝ) * ((A ^ n) i₀ i₀ : ℝ) ≤
              ∑ j : Fin N, (((A ^ n) ^ r) i₀ j : ℝ) * ((A ^ n) j i₀ : ℝ) := by
            refine Finset.single_le_sum (f := fun j : Fin N => (((A ^ n) ^ r) i₀ j : ℝ) * ((A ^ n) j i₀ : ℝ))
              (fun j _ => mul_nonneg (by rw [← pow_mul]; exact hpow_nn (n * r) i₀ j) (hpow_nn n j i₀))
              (Finset.mem_univ i₀)
          exact lt_of_lt_of_le (mul_pos hprev hi₀) hge
    have hcoe_kn : ((∑ i : Fin N, (A ^ (k * n)) i i : S) : ℝ) =
        ∑ i : Fin N, ((A ^ (k * n)) i i : ℝ) := by simp
    rw [hcoe_kn]
    have hsingle : ((A ^ (k * n)) i₀ i₀ : ℝ) ≤ ∑ i : Fin N, ((A ^ (k * n)) i i : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin N => ((A ^ (k * n)) i i : ℝ))
        (fun i _ => hpow_nn (k * n) i i) (Finset.mem_univ i₀)
    have heq_pow : A ^ (k * n) = (A ^ n) ^ k := by rw [mul_comm, pow_mul]
    rw [heq_pow] at hsingle ⊢
    exact lt_of_lt_of_le (hdiag_pow k hk) hsingle

/-! #### Combinatorial Möbius inversion for nonnegative integer matrices -/

section NonnegIntMobius

private def stepBound {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) : ℕ :=
  Finset.univ.sup (fun p : Fin N × Fin N => A p.1 p.2)

/-- Open multigraph walk of length `m` starting at `u` and ending at `v`:
represented as vertices `v₀, ..., vₘ` and edge labels `e₀, ..., e_{m-1}` with `eₖ < A vₖ v_{k+1}`. -/
private def OpenWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (m : ℕ) (u v : Fin N) :=
  {p : (Fin (m + 1) → Fin N) × (Fin m → Fin (stepBound A + 1)) //
    p.1 0 = u ∧ p.1 ⟨m, Nat.lt_succ_self m⟩ = v ∧
    ∀ k : Fin m, (p.2 k).val < A (p.1 ⟨k.val, by omega⟩) (p.1 ⟨k.val + 1, by omega⟩)}

private instance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (m : ℕ) (u v : Fin N) :
    Fintype (OpenWalk A m u v) := by
  dsimp [OpenWalk]; infer_instance

private lemma card_openWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) :
    ∀ m : ℕ, ∀ u v : Fin N, Fintype.card (OpenWalk A m u v) = (A ^ m) u v := by
  intro m
  induction m with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; rw [if_pos rfl]
      refine Fintype.card_eq_one_iff.mpr ?_
      refine ⟨⟨(fun _ => u, fun k => Fin.elim0 k), rfl, rfl, fun k => Fin.elim0 k⟩, ?_⟩
      rintro ⟨⟨vs, es⟩, h0, _, _⟩
      apply Subtype.ext; apply Prod.ext
      · funext x; fin_cases x; exact h0
      · funext k; exact Fin.elim0 k
    · rw [if_neg huv, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨⟨vs, _⟩, h0, h1, _⟩ => huv (h0.symm.trans h1)⟩
  | succ m ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    -- Bijection `OpenWalk A (m + 1) u v ≃ Σ w : Fin N, OpenWalk A m u w × Fin (A w v)`.
    let e : OpenWalk A (m + 1) u v ≃ Σ w : Fin N, OpenWalk A m u w × Fin (A w v) :=
      { toFun := fun ⟨⟨vs, es⟩, h0, hlast, hstep⟩ =>
          let w := vs ⟨m, by omega⟩
          let ow : OpenWalk A m u w :=
            ⟨(fun i => vs ⟨i.val, by omega⟩, fun k => es ⟨k.val, by omega⟩),
              h0, rfl, fun k => hstep ⟨k.val, by omega⟩⟩
          let elast : Fin (A w v) :=
            ⟨(es ⟨m, Nat.lt_succ_self m⟩).val, by
              have h := hstep ⟨m, Nat.lt_succ_self m⟩
              rwa [hlast] at h⟩
          ⟨w, ow, elast⟩
        invFun := fun ⟨w, ⟨⟨vs, es⟩, h0, hwm, hstep⟩, elast⟩ =>
          let vs' : Fin (m + 2) → Fin N := fun i =>
            if hi : i.val < m + 1 then vs ⟨i.val, hi⟩ else v
          let es' : Fin (m + 1) → Fin (stepBound A + 1) := fun k =>
            if hk : k.val < m then es ⟨k.val, hk⟩
            else ⟨elast.val, by
              have hle : A w v ≤ stepBound A :=
                Finset.le_sup (f := fun p : Fin N × Fin N => A p.1 p.2) (Finset.mem_univ (w, v))
              have := elast.isLt; omega⟩
          ⟨(vs', es'), by dsimp [vs']; exact h0,
            by dsimp [vs']; rw [dif_neg (by omega)],
            fun k => by
              by_cases hk : k.val < m
              · have hk1 : k.val + 1 < m + 1 := by omega
                simp only [vs', es', hk, k.isLt, hk1, ↓reduceDIte]
                exact hstep ⟨k.val, hk⟩
              · have hkm : k.val = m := by have := k.isLt; omega
                have hnot : ¬ (k.val + 1 < m + 1) := by omega
                simp only [vs', es', hk, k.isLt, hnot, ↓reduceDIte]
                have heq : (⟨k.val, k.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hkm
                rw [heq]; exact hwm.symm ▸ elast.isLt⟩
        left_inv := fun ⟨⟨vs, es⟩, h0, hlast, hstep⟩ => by
          apply Subtype.ext; apply Prod.ext
          · funext i
            by_cases hi : i.val < m + 1
            · simp [hi]
            · have hval : i.val = m + 1 := by have hlt : i.val < m + 1 + 1 := i.isLt; omega
              have him : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hval
              rw [him]; dsimp; rw [if_neg (by omega)]; exact hlast.symm
          · funext k
            by_cases hk : k.val < m
            · simp [hk]
            · have hval : k.val = m := by have hlt : k.val < m + 1 := k.isLt; omega
              have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hval
              rw [hkm]; apply Fin.ext; simp
        right_inv := fun ⟨w, ⟨⟨vs, es⟩, h0, hwm, hstep⟩, elast⟩ => by
          have hsig : ∀ (a b : Fin N) (hab : a = b)
              (x : OpenWalk A m u a × Fin (A a v)) (y : OpenWalk A m u b × Fin (A b v)),
              x.1.1 = y.1.1 → x.2.val = y.2.val →
              (⟨a, x⟩ : Σ z : Fin N, OpenWalk A m u z × Fin (A z v)) = ⟨b, y⟩ := by
            rintro a _ rfl ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h1 h2
            congr 1; apply Prod.ext; exact Subtype.ext h1; exact Fin.ext h2
          refine hsig _ w (by simp; exact hwm) _ _ ?_ (by simp)
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext k; simp [k.isLt] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Fintype.card_prod, ih u w, Fintype.card_fin]

/-- Closed cyclic multigraph walks of length `n ≥ 1` on `A : Matrix (Fin N) (Fin N) ℕ`. -/
private def ClosedWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (n : ℕ) :=
  {w : Fin n → Fin N × Fin (stepBound A + 1) //
    ∀ k : Fin n, (w k).2.val < A (w k).1 (w ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h; subst h; exact Fin.elim0 k))⟩).1}

private instance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (n : ℕ) : Fintype (ClosedWalk A n) := by
  dsimp [ClosedWalk]; infer_instance

private lemma card_closedWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ClosedWalk A n) = (A ^ n).trace := by
  -- Bijection `ClosedWalk A n ≃ Σ u : Fin N, OpenWalk A n u u`.
  let e : ClosedWalk A n ≃ Σ u : Fin N, OpenWalk A n u u :=
    { toFun := fun ⟨w, hw⟩ =>
        let u := (w ⟨0, by omega⟩).1
        let vs : Fin (n + 1) → Fin N := fun i =>
          if hi : i.val < n then (w ⟨i.val, hi⟩).1 else u
        let es : Fin n → Fin (stepBound A + 1) := fun k => (w k).2
        ⟨u, ⟨(vs, es), dif_pos (show ((0 : Fin (n + 1)) : ℕ) < n by simp; omega),
          by simp [vs],
          fun k => by
            dsimp [vs, es]
            rw [if_pos k.isLt]
            by_cases hkn : k.val + 1 < n
            · rw [dif_pos hkn]
              have hmod : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hkn
              have h := hw k
              have hidx : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k.val + 1, hkn⟩ :=
                Fin.ext hmod
              rwa [hidx] at h
            · rw [dif_neg hkn]
              have hk_eq : k.val + 1 = n := by have := k.isLt; omega
              have hmod : (k.val + 1) % n = 0 := by rw [hk_eq, Nat.mod_self]
              have h := hw k
              have hidx : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
                Fin.ext hmod
              rwa [hidx] at h⟩⟩
      invFun := fun ⟨u, ⟨⟨vs, es⟩, h0, hlast, hstep⟩⟩ =>
        ⟨fun k => (vs ⟨k.val, by omega⟩, es k), fun k => by
          by_cases hkn : k.val + 1 < n
          · have hmod : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt hkn
            have hidx : (⟨(k.val + 1) % n, by omega⟩ : Fin (n + 1)) = ⟨k.val + 1, by omega⟩ := Fin.ext hmod
            simpa [hidx] using hstep k
          · have hk_eq : k.val + 1 = n := by have := k.isLt; omega
            have hmod : (k.val + 1) % n = 0 := by rw [hk_eq, Nat.mod_self]
            have h1 : (⟨(k.val + 1) % n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hmod
            have h2 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk_eq
            have hs := hstep k
            rw [h2, hlast, ← h0] at hs
            dsimp only; rw [h1]; exact hs⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext; funext k; simp [k.isLt]
      right_inv := fun ⟨u, ⟨⟨vs, es⟩, h0, hlast, hstep⟩⟩ => by
        subst h0
        dsimp only
        have hsig : ∀ (a b : Fin N) (_ : a = b) (x : OpenWalk A n a a) (y : OpenWalk A n b b),
            x.1 = y.1 → (⟨a, x⟩ : Σ u : Fin N, OpenWalk A n u u) = ⟨b, y⟩ := by
          rintro a _ rfl x y hxy; congr 1; exact Subtype.ext hxy
        refine hsig _ _ (congrArg vs (Fin.ext rfl)) _ _ (Prod.ext ?_ rfl)
        funext i
        by_cases hi : i.val < n
        · simp [hi]
        · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
          rw [hin]; simp; exact (congrArg vs (Fin.ext rfl)).trans hlast.symm }
  rw [Fintype.card_congr e, Fintype.card_sigma, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ => card_openWalk A n u u

/-- A closed walk `w` of length `n ≥ 1` has cyclic period `d ≥ 1` if `w (k + d mod n) = w k` for all `k`. -/
private def IsPeriod {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ k : Fin n, w.1 ⟨(k.val + d) % n, Nat.mod_lt _ (by omega)⟩ = w.1 k

private lemma isPeriod_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) : IsPeriod hn w n :=
  ⟨hn, fun k => congrArg w.1 (Fin.ext (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]))⟩

open Classical in
/-- Minimal cyclic period of a closed walk of length `n ≥ 1`. -/
private noncomputable def minPeriod {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) : ℕ :=
  Nat.find ⟨n, isPeriod_self hn w⟩

open Classical in
private lemma minPeriod_spec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) : IsPeriod hn w (minPeriod hn w) :=
  Nat.find_spec ⟨n, isPeriod_self hn w⟩

open Classical in
private lemma minPeriod_min {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) {d : ℕ} (hd : IsPeriod hn w d) : minPeriod hn w ≤ d :=
  Nat.find_min' ⟨n, isPeriod_self hn w⟩ hd

private lemma isPeriod_mul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    {w : ClosedWalk A n} {d : ℕ} (hd : IsPeriod hn w d) (q : ℕ) :
    ∀ k : Fin n, w.1 ⟨(k.val + q * d) % n, Nat.mod_lt _ (by omega)⟩ = w.1 k := by
  induction q with
  | zero =>
    intro k; exact congrArg w.1 (Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt]))
  | succ q ih =>
    intro k
    have hstep : (k.val + (q + 1) * d) % n = ((k.val + q * d) % n + d) % n := by
      symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ring
    have h1 := hd.2 ⟨(k.val + q * d) % n, Nat.mod_lt _ (by omega)⟩
    have h2 := ih k
    calc w.1 ⟨(k.val + (q + 1) * d) % n, Nat.mod_lt _ (by omega)⟩
        = w.1 ⟨((k.val + q * d) % n + d) % n, Nat.mod_lt _ (by omega)⟩ :=
            congrArg w.1 (Fin.ext hstep)
      _ = w.1 ⟨(k.val + q * d) % n, Nat.mod_lt _ (by omega)⟩ := h1
      _ = w.1 k := h2

private lemma minPeriod_dvd {N : ℕ} {A : Matrix (Fin N) (Fin N) ℕ} {n : ℕ} (hn : 1 ≤ n)
    (w : ClosedWalk A n) : minPeriod hn w ∣ n := by
  set d := minPeriod hn w
  have hd : IsPeriod hn w d := minPeriod_spec hn w
  have hd_pos : 1 ≤ d := hd.1
  by_contra hndvd
  let r := n % d
  have hr_pos : 1 ≤ r := by
    have hne : r ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr_lt : r < d := Nat.mod_lt n (by omega)
  have hdiv : n = (n / d) * d + r := by
    have := Nat.div_add_mod n d; dsimp [r]; linarith
  have hper_r : IsPeriod hn w r := by
    refine ⟨hr_pos, fun k => ?_⟩
    have h1 := isPeriod_mul hn hd (n / d) ⟨(k.val + r) % n, Nat.mod_lt _ (by omega)⟩
    have hmod : ((k.val + r) % n + (n / d) * d) % n = k.val := by
      calc ((k.val + r) % n + (n / d) * d) % n
          = (k.val + r + (n / d) * d) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (k.val + n) % n := by congr 1; linarith
        _ = k.val % n := Nat.add_mod_right _ _
        _ = k.val := Nat.mod_eq_of_lt k.isLt
    calc w.1 ⟨(k.val + r) % n, Nat.mod_lt _ (by omega)⟩
        = w.1 ⟨((k.val + r) % n + (n / d) * d) % n, Nat.mod_lt _ (by omega)⟩ := h1.symm
      _ = w.1 k := congrArg w.1 (Fin.ext hmod)
  have hle := minPeriod_min hn w hper_r
  omega

/-- Aperiodic closed walks of length `d` (minimal period equal to `d`). -/
private def AperiodicWalk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (d : ℕ) :=
  {w : ClosedWalk A d // ∃ hd : 1 ≤ d, minPeriod hd w = d}

private noncomputable instance {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ) (d : ℕ) :
    Fintype (AperiodicWalk A d) := by
  letI := Classical.decPred (fun w : ClosedWalk A d => ∃ hd : 1 ≤ d, minPeriod hd w = d)
  dsimp [AperiodicWalk]; infer_instance

/-- Exact partition of closed walks of length `n` by minimal period `d ∣ n`:
`Fintype.card (ClosedWalk A n) = ∑ d ∈ n.divisors, Fintype.card (AperiodicWalk A d)`. -/
private lemma card_closedWalk_eq_sum_aperiodic {N : ℕ} (A : Matrix (Fin N) (Fin N) ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ClosedWalk A n) = ∑ d ∈ n.divisors, Fintype.card (AperiodicWalk A d) := by
  classical
  let e : ClosedWalk A n ≃ Σ d : {e // e ∈ n.divisors}, AperiodicWalk A d.1 :=
    { toFun := fun w =>
        let d := minPeriod hn w
        have hd_spec : IsPeriod hn w d := minPeriod_spec hn w
        have hd_dvd : d ∣ n := minPeriod_dvd hn w
        have hd_pos : 1 ≤ d := hd_spec.1
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
        have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
        let w' : ClosedWalk A d :=
          ⟨fun k => w.1 ⟨k.val, by omega⟩, fun k => by
            by_cases hkd : k.val + 1 < d
            · have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt hkd
              have hmodn : (k.val + 1) % n = k.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hw := w.2 ⟨k.val, by omega⟩
              have h1 : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨k.val + 1, by omega⟩ :=
                Fin.ext hmodn
              have h2 : (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k.val + 1, hkd⟩ :=
                Fin.ext hmod
              rw [h1] at hw; rw [h2]; exact hw
            · have hkeq : k.val + 1 = d := by have := k.isLt; omega
              have hmod : (k.val + 1) % d = 0 := by rw [hkeq, Nat.mod_self]
              have h2 : (⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext hmod
              rw [h2]
              have hw := w.2 ⟨k.val, by omega⟩
              have hper0 := hd_spec.2 ⟨0, by omega⟩
              have h1 : (⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                  ⟨(0 + d) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hkeq])
              rw [h1, hper0] at hw
              exact hw⟩
        have hmin_w' : minPeriod hd_pos w' = d := by
          apply le_antisymm (minPeriod_min hd_pos w' (isPeriod_self hd_pos w'))
          set r := minPeriod hd_pos w'
          have hr_spec : IsPeriod hd_pos w' r := minPeriod_spec hd_pos w'
          have hr_pos : 1 ≤ r := hr_spec.1
          have hr_le : r ≤ d := minPeriod_min hd_pos w' (isPeriod_self hd_pos w')
          have hr_per_w : IsPeriod hn w r := by
            refine ⟨hr_pos, fun k => ?_⟩
            have hmod_n_d : ∀ m : ℕ, w.1 ⟨m % n, Nat.mod_lt _ (by omega)⟩ =
                w.1 ⟨m % d, by have := Nat.mod_lt m (by omega : 0 < d); omega⟩ := by
              intro m
              have h1 := isPeriod_mul hn hd_spec (m / d) ⟨m % d, by have := Nat.mod_lt m (by omega : 0 < d); omega⟩
              have hadd : (m % d + (m / d) * d) % n = m % n := by
                congr 1; linarith [Nat.div_add_mod m d]
              calc w.1 ⟨m % n, Nat.mod_lt _ (by omega)⟩
                  = w.1 ⟨(m % d + (m / d) * d) % n, Nat.mod_lt _ (by omega)⟩ :=
                      congrArg w.1 (Fin.ext hadd.symm)
                _ = w.1 ⟨m % d, by have := Nat.mod_lt m (by omega : 0 < d); omega⟩ := h1
            have hrem_r : (k.val + r) % d = (k.val % d + r) % d := by
              symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hstep := hr_spec.2 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩
            calc w.1 ⟨(k.val + r) % n, Nat.mod_lt _ (by omega)⟩
                = w.1 ⟨(k.val + r) % d, by have := Nat.mod_lt (k.val + r) (by omega : 0 < d); omega⟩ := hmod_n_d (k.val + r)
              _ = w'.1 ⟨(k.val % d + r) % d, Nat.mod_lt _ (by omega)⟩ :=
                    congrArg w.1 (Fin.ext hrem_r)
              _ = w'.1 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩ := hstep
              _ = w.1 ⟨k.val % n, Nat.mod_lt _ (by omega)⟩ := (hmod_n_d k.val).symm
              _ = w.1 k := congrArg w.1 (Fin.ext (Nat.mod_eq_of_lt k.isLt))
          exact minPeriod_min hn w hr_per_w
        ⟨⟨d, hd_mem⟩, ⟨w', hd_pos, hmin_w'⟩⟩
      invFun := fun ⟨⟨d, hd_mem⟩, ⟨w', _⟩⟩ =>
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
        ⟨fun k => w'.1 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩, fun k => by
          have hmod_next : ((k.val + 1) % n) % d = (k.val % d + 1) % d := by
            rw [Nat.mod_mod_of_dvd _ hd_dvd]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hw' := w'.2 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((k.val + 1) % n) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
              ⟨(k.val % d + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod_next
          dsimp only; rw [hidx]; exact hw'⟩
      left_inv := fun w => by
        apply Subtype.ext; funext k
        set d := minPeriod hn w
        have hd_spec : IsPeriod hn w d := minPeriod_spec hn w
        have hd_pos : 1 ≤ d := hd_spec.1
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) (minPeriod_dvd hn w)
        have h1 := isPeriod_mul hn hd_spec (k.val / d) ⟨k.val % d, by have := Nat.mod_lt k.val (by omega : 0 < d); omega⟩
        have hadd : (k.val % d + (k.val / d) * d) % n = k.val := by
          have hsum : k.val % d + (k.val / d) * d = k.val := by linarith [Nat.div_add_mod k.val d]
          rw [hsum, Nat.mod_eq_of_lt k.isLt]
        dsimp
        calc w.1 ⟨k.val % d, by have := Nat.mod_lt k.val (by omega : 0 < d); omega⟩
            = w.1 ⟨(k.val % d + (k.val / d) * d) % n, Nat.mod_lt _ (by omega)⟩ := h1.symm
          _ = w.1 k := congrArg w.1 (Fin.ext hadd)
      right_inv := fun ⟨⟨d, hd_mem⟩, ⟨w', hw'_ex⟩⟩ => by
        have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd_mem).1
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd_mem
        have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd_dvd
        have hmin_w' : minPeriod hd_pos w' = d := by rcases hw'_ex with ⟨_, h⟩; exact h
        let w : ClosedWalk A n :=
          ⟨fun k => w'.1 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩, fun k => by
            have hmod_next : ((k.val + 1) % n) % d = (k.val % d + 1) % d := by
              rw [Nat.mod_mod_of_dvd _ hd_dvd]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hw' := w'.2 ⟨k.val % d, Nat.mod_lt _ (by omega)⟩
            have hidx : (⟨((k.val + 1) % n) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
                ⟨(k.val % d + 1) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod_next
            dsimp only; rw [hidx]; exact hw'⟩
        have hmin_eq : minPeriod hn w = d := by
          apply le_antisymm
          · refine minPeriod_min hn w ⟨hd_pos, fun k => ?_⟩
            dsimp [w]
            exact congrArg w'.1 (Fin.ext (by change ((k.val + d) % n) % d = k.val % d; rw [Nat.mod_mod_of_dvd _ hd_dvd, Nat.add_mod_right]))
          · set r := minPeriod hn w
            have hr_spec : IsPeriod hn w r := minPeriod_spec hn w
            have hr_per_w' : IsPeriod hd_pos w' r := by
              refine ⟨hr_spec.1, fun k => ?_⟩
              have hstep := hr_spec.2 ⟨k.val, by omega⟩
              dsimp [w] at hstep
              have h1 : ((k.val + r) % n) % d = (k.val + r) % d := Nat.mod_mod_of_dvd _ hd_dvd
              have h2 : k.val % d = k.val := Nat.mod_eq_of_lt k.isLt
              have hi1 : (⟨((k.val + r) % n) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
                  ⟨(k.val + r) % d, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1
              have hi2 : (⟨k.val % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = k := Fin.ext h2
              rw [hi1, hi2] at hstep
              exact hstep
            have hle := minPeriod_min hd_pos w' hr_per_w'
            omega
        have hsig : ∀ (a b : {e // e ∈ n.divisors}) (hab : a = b)
            (x : AperiodicWalk A a.1) (y : AperiodicWalk A b.1),
            (∀ k : Fin b.1, x.1.1 ⟨k.val, by rw [hab]; exact k.isLt⟩ = y.1.1 k) →
            (⟨a, x⟩ : Σ z : {e // e ∈ n.divisors}, AperiodicWalk A z.1) = ⟨b, y⟩ := by
          rintro a _ rfl x y hxy
          congr 1; apply Subtype.ext; apply Subtype.ext; funext k; exact hxy k
        refine hsig _ ⟨d, hd_mem⟩ (Subtype.ext hmin_eq) _ ⟨w', hw'_ex⟩ fun k => ?_
        dsimp [w]
        exact congrArg w'.1 (Fin.ext (Nat.mod_eq_of_lt k.isLt)) }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.univ_eq_attach]
  exact Finset.sum_attach n.divisors (fun d => Fintype.card (AperiodicWalk A d))

/-- **Combinatorial Möbius inversion for nonnegative integer matrices**:
for any `A : Matrix (Fin N) (Fin N) ℤ` with `A i j ≥ 0`, `A` satisfies `IntegerTraceCondition`. -/
theorem nonneg_int_integerTraceCondition {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℤ} (hnn : ∀ i j, 0 ≤ A i j) :
    IntegerTraceCondition A := by
  let A_nat : Matrix (Fin N) (Fin N) ℕ := A.map Int.toNat
  have hcast_A : A_nat.map (Nat.castRingHom ℤ) = A := by
    funext i j; simp [A_nat, Int.toNat_of_nonneg (hnn i j)]
  have htr_nat : ∀ k : ℕ, 1 ≤ k → tracePow A k = (Fintype.card (ClosedWalk A_nat k) : ℤ) := by
    intro k hk
    rw [card_closedWalk A_nat hk]
    dsimp [tracePow]
    rw [← hcast_A]
    have hpow : (A_nat.map (Nat.castRingHom ℤ)) ^ k = (A_nat ^ k).map (Nat.castRingHom ℤ) := by
      change ((Nat.castRingHom ℤ).mapMatrix A_nat) ^ k = (Nat.castRingHom ℤ).mapMatrix (A_nat ^ k)
      rw [map_pow]
    rw [hpow, Matrix.trace, Matrix.trace]
    simp
  let f : ℕ → ℤ := fun d => if d = 0 then 0 else (Fintype.card (AperiodicWalk A_nat d) : ℤ)
  let g : ℕ → ℤ := fun n => if n = 0 then 0 else tracePow A n
  have hgf : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := by
    intro n hn_pos
    have hn : 1 ≤ n := hn_pos
    have hn0 : n ≠ 0 := by omega
    simp only [g, hn0, ↓reduceIte]
    rw [htr_nat n hn, card_closedWalk_eq_sum_aperiodic A_nat hn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [f, hd0]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hgf
  intro n hn
  have h1 := hinv n hn
  have hn0 : n ≠ 0 := by omega
  have hsum_eq : ∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow A e =
      ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℤ) * g p.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a : ℤ) * g b)]
    refine Finset.sum_congr rfl fun e he => ?_
    have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors he).ne'
    simp [g, he0]
  have h1' : ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℤ) * g p.2 = f n := by
    simpa using h1
  rw [hsum_eq, h1']
  simp only [f, hn0, ↓reduceIte]
  exact Nat.cast_nonneg _

end NonnegIntMobius

/-- Every primitive integer matrix satisfies `IntegerTraceCondition`. -/
theorem isPrimitiveInt_integerTraceCondition {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℤ} (hprim : IsPrimitiveInt A) :
    IntegerTraceCondition A :=
  nonneg_int_integerTraceCondition hprim.2.1

/-- Every primitive matrix over `⊥ : Subring ℝ` satisfies `SubringIntegerTraceCondition`. -/
theorem isPrimitive_subringIntegerTraceCondition {N : ℕ}
    {A : Matrix (Fin N) (Fin N) (⊥ : Subring ℝ)} (hprim : IsPrimitive A) :
    SubringIntegerTraceCondition A := by
  let A_int : Matrix (Fin N) (Fin N) ℤ := A.map subringBotEquivInt.toRingHom
  have hcoe_eq : ∀ x : (⊥ : Subring ℝ), ((subringBotEquivInt x : ℤ) : ℝ) = (x : ℝ) := by
    intro x
    have := congrArg (fun y : (⊥ : Subring ℝ) => (y : ℝ)) (subringBotEquivInt.symm_apply_apply x)
    simpa [subringBotEquivInt] using this
  have hnn_int : ∀ i j, 0 ≤ A_int i j := by
    intro i j
    have := hprim.2.1 i j
    rw [← hcoe_eq (A i j)] at this
    exact_mod_cast this
  have htr_int := nonneg_int_integerTraceCondition hnn_int
  intro n hn
  have h1 : (0 : ℝ) ≤ ((∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow A_int e : ℤ) : ℝ) := by
    exact_mod_cast htr_int n hn
  have htr_eq : ∀ e : ℕ, ((tracePow A e : (⊥ : Subring ℝ)) : ℝ) = ((tracePow A_int e : ℤ) : ℝ) := by
    intro e
    dsimp [tracePow]
    have hpow : A_int ^ e = (A ^ e).map subringBotEquivInt.toRingHom := by
      change (subringBotEquivInt.toRingHom.mapMatrix A) ^ e = subringBotEquivInt.toRingHom.mapMatrix (A ^ e)
      rw [map_pow]
    rw [hpow, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag, Matrix.map_apply, Int.cast_sum, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have hcoe_sum : ((∑ i : Fin N, (A ^ e) i i : (⊥ : Subring ℝ)) : ℝ) =
        ∑ i : Fin N, (((A ^ e) i i : (⊥ : Subring ℝ)) : ℝ) := by simp
    rw [hcoe_sum]
    refine Finset.sum_congr rfl fun i _ => (hcoe_eq ((A ^ e) i i)).symm
  simp_rw [htr_eq]
  simpa [Int.cast_sum, Int.cast_mul] using h1

/-! ### Part 3: Perron–Frobenius Theorem for Primitive Matrices -/

section PerronFrobenius

/-- Complex triangle-inequality equality: if `‖∑ j, w j‖ = ∑ j, ‖w j‖`, then all nonzero terms
have the exact same unit direction (`‖w k‖ • w j = ‖w j‖ • w k`). -/
private lemma complex_sum_norm_eq_implies_collinear {ι : Type*} [Fintype ι] (w : ι → ℂ)
    (heq : ‖∑ j : ι, w j‖ = ∑ j : ι, ‖w j‖) (j k : ι) :
    (‖w k‖ : ℂ) * w j = (‖w j‖ : ℂ) * w k := by
  have hsq : ‖∑ a : ι, w a‖ ^ 2 = (∑ a : ι, ‖w a‖) ^ 2 := by rw [heq]
  -- Expand `‖∑ a, w a‖^2 = ∑ a, ∑ b, (w a * star (w b)).re` and `(∑ ‖w a‖)^2 = ∑ a, ∑ b, ‖w a‖ * ‖w b‖`.
  have hnorm_sq_expand : ‖∑ a : ι, w a‖ ^ 2 = ∑ a : ι, ∑ b : ι, (w a * starRingEnd ℂ (w b)).re := by
    have h1 : (‖∑ a : ι, w a‖ ^ 2 : ℝ) = ((∑ a : ι, w a) * starRingEnd ℂ (∑ b : ι, w b)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  have hsum_sq_expand : (∑ a : ι, ‖w a‖) ^ 2 = ∑ a : ι, ∑ b : ι, ‖w a‖ * ‖w b‖ := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [hnorm_sq_expand, hsum_sq_expand] at hsq
  have hdiff_zero : ∑ a : ι, ∑ b : ι, (‖w a‖ * ‖w b‖ - (w a * starRingEnd ℂ (w b)).re) = 0 := by
    simp_rw [Finset.sum_sub_distrib]; linarith
  have hterm_nn : ∀ a b : ι, 0 ≤ ‖w a‖ * ‖w b‖ - (w a * starRingEnd ℂ (w b)).re := by
    intro a b
    have hre : (w a * starRingEnd ℂ (w b)).re ≤ ‖w a * starRingEnd ℂ (w b)‖ := Complex.re_le_norm _
    rw [norm_mul, Complex.norm_conj] at hre
    linarith
  have hrow_zero : ∑ b : ι, (‖w j‖ * ‖w b‖ - (w j * starRingEnd ℂ (w b)).re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => hterm_nn a b)).mp
      hdiff_zero j (Finset.mem_univ j)
  have hjk_zero : ‖w j‖ * ‖w k‖ - (w j * starRingEnd ℂ (w k)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm_nn j b)).mp hrow_zero k (Finset.mem_univ k)
  have hre_eq : (w j * starRingEnd ℂ (w k)).re = ‖w j‖ * ‖w k‖ := by linarith
  -- Now `‖‖w k‖ * w j - ‖w j‖ * w k‖^2 = 2 * ‖w j‖ * ‖w k‖ * (‖w j‖ * ‖w k‖ - Re(w j * conj (w k))) = 0`!
  have hdiff_norm_sq : ‖(‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k‖ ^ 2 = 0 := by
    have hcs : ((‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k) *
        starRingEnd ℂ ((‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k) =
        ((‖w k‖ ^ 2 * ‖w j‖ ^ 2 + ‖w j‖ ^ 2 * ‖w k‖ ^ 2 : ℝ) : ℂ) -
        ((‖w k‖ * ‖w j‖ : ℝ) : ℂ) * (w j * starRingEnd ℂ (w k) + w k * starRingEnd ℂ (w j)) := by
      simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      have hj_sq : w j * starRingEnd ℂ (w j) = (‖w j‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hk_sq : w k * starRingEnd ℂ (w k) = (‖w k‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      linear_combination (‖w k‖ : ℂ) ^ 2 * hj_sq + (‖w j‖ : ℂ) ^ 2 * hk_sq
    have hre1 : ‖(‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k‖ ^ 2 =
        (((‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k) *
          starRingEnd ℂ ((‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre1, hcs, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    have hconj_re : (w k * starRingEnd ℂ (w j)).re = (w j * starRingEnd ℂ (w k)).re := by
      have : starRingEnd ℂ (w j * starRingEnd ℂ (w k)) = w k * starRingEnd ℂ (w j) := by
        simp [mul_comm]
      rw [← this, Complex.conj_re]
    rw [hconj_re, hre_eq]; ring
  have hnorm0 : ‖(‖w k‖ : ℂ) * w j - (‖w j‖ : ℂ) * w k‖ = 0 := sq_eq_zero_iff.mp hdiff_norm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Existence of a strictly positive Perron eigenvector `v > 0` with eigenvalue `ρ > 0` for any
primitive real matrix `A`. -/
private lemma perron_positive_eigenvector {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hnn : ∀ i j, 0 ≤ A i j)
    {m : ℕ} (hm : 1 ≤ m) (hpos : ∀ i j, 0 < (A ^ m) i j) :
    ∃ (ρ : ℝ) (v : Fin N → ℝ), 0 < ρ ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v := by
  let Δ : Set (Fin N → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := by
      intro x ⟨hx_nn, hx_sum⟩ i _
      refine ⟨hx_nn i, ?_⟩
      calc x i ≤ ∑ j : Fin N, x j := Finset.single_le_sum (fun j _ => hx_nn j) (Finset.mem_univ i)
        _ = 1 := hx_sum
    have hclosed : IsClosed Δ := by
      have hΔeq : Δ = (⋂ i : Fin N, {x : Fin N → ℝ | 0 ≤ x i}) ∩ {x : Fin N → ℝ | ∑ i : Fin N, x i = 1} := by
        ext x; simp [Δ]
      rw [hΔeq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_nonempty : Δ.Nonempty := by
    refine ⟨fun _ => (N : ℝ)⁻¹, fun _ => inv_nonneg.mpr (Nat.cast_nonneg N), ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne')]
  let S_set : Set ℝ := {t : ℝ | ∃ x ∈ Δ, ∀ i, t * x i ≤ (A *ᵥ x) i}
  have h0_mem : (0 : ℝ) ∈ S_set := by
    rcases hΔ_nonempty with ⟨x₀, hx₀⟩
    refine ⟨x₀, hx₀, fun i => ?_⟩
    rw [zero_mul]; dsimp [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (hx₀.1 j)
  have hbdd : BddAbove S_set := by
    refine ⟨∑ i : Fin N, ∑ j : Fin N, A i j, ?_⟩
    rintro t ⟨x, ⟨hx_nn, hx_sum⟩, htx⟩
    have h1 : ∑ i : Fin N, t * x i ≤ ∑ i : Fin N, (A *ᵥ x) i :=
      Finset.sum_le_sum fun i _ => htx i
    rw [← Finset.mul_sum, hx_sum, mul_one] at h1
    have h2 : ∑ i : Fin N, (A *ᵥ x) i ≤ ∑ i : Fin N, ∑ j : Fin N, A i j := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun j _ => ?_
      have hxj1 : x j ≤ 1 := by
        calc x j ≤ ∑ k : Fin N, x k := Finset.single_le_sum (fun k _ => hx_nn k) (Finset.mem_univ j)
          _ = 1 := hx_sum
      nlinarith [hnn i j]
    linarith
  let ρ : ℝ := sSup S_set
  have hρ_nn : 0 ≤ ρ := le_csSup hbdd h0_mem
  -- Compactness gives `v ∈ Δ` with `ρ • v ≤ A *ᵥ v`.
  have hchoose : ∀ n : ℕ, ∃ t : ℝ, ∃ x ∈ Δ, ρ - 1 / ((n : ℝ) + 1) < t ∧ t ≤ ρ ∧ ∀ i, t * x i ≤ (A *ᵥ x) i := by
    intro n
    have hlt : ρ - 1 / ((n : ℝ) + 1) < ρ := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup ⟨0, h0_mem⟩ hlt with ⟨t, ht_mem, hlt_t⟩
    rcases ht_mem with ⟨x, hxΔ, htx⟩
    exact ⟨t, x, hxΔ, hlt_t, le_csSup hbdd ⟨x, hxΔ, htx⟩, htx⟩
  choose t_seq x_seq hxΔ hlt_t hle_t htx using hchoose
  rcases hΔ_compact.tendsto_subseq hxΔ with ⟨v, hvΔ, φ, hφ_mono, hφ_tendsto⟩
  have ht_tendsto : Tendsto (fun n => t_seq (φ n)) atTop (𝓝 ρ) := by
    have hlow : Tendsto (fun n => ρ - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (ρ - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact hdiv.comp hφ_mono.tendsto_atTop
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => le_of_lt (hlt_t (φ n))) (fun n => hle_t (φ n))
  have hρv_le : ∀ i : Fin N, ρ * v i ≤ (A *ᵥ v) i := by
    intro i
    have hL : Tendsto (fun n => t_seq (φ n) * x_seq (φ n) i) atTop (𝓝 (ρ * v i)) :=
      ht_tendsto.mul ((continuous_apply i).tendsto v |>.comp hφ_tendsto)
    have hR : Tendsto (fun n => (A *ᵥ x_seq (φ n)) i) atTop (𝓝 ((A *ᵥ v) i)) := by
      have hcont : Continuous (fun x : Fin N → ℝ => (A *ᵥ x) i) := by
        dsimp [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
      exact (hcont.tendsto v).comp hφ_tendsto
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => htx (φ n) i)
  -- `A^m *ᵥ v` is strictly positive everywhere!
  have hAmv_pos : ∀ i : Fin N, 0 < ((A ^ m) *ᵥ v) i := by
    intro i
    have hex : ∃ j₀ : Fin N, 0 < v j₀ := by
      by_contra hall; push Not at hall
      have : ∑ j : Fin N, v j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith [hvΔ.2]
    rcases hex with ⟨j₀, hj₀⟩
    dsimp [Matrix.mulVec, dotProduct]
    have hle : (A ^ m) i j₀ * v j₀ ≤ ∑ j : Fin N, (A ^ m) i j * v j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hpos i j)) (hvΔ.1 j)) (Finset.mem_univ j₀)
    exact lt_of_lt_of_le (mul_pos (hpos i j₀) hj₀) hle
  -- Prove `A *ᵥ v = ρ • v`!
  have hAv_eq : A *ᵥ v = ρ • v := by
    funext i₀
    by_contra hne
    have hstrict : ρ * v i₀ < (A *ᵥ v) i₀ := lt_of_le_of_ne (hρv_le i₀) (Ne.symm hne)
    let y : Fin N → ℝ := (A ^ m) *ᵥ v
    have hy_pos : ∀ i : Fin N, 0 < y i := hAmv_pos
    have hAy_gt : ∀ i : Fin N, ρ * y i < (A *ᵥ y) i := by
      intro i
      have hcomm : A *ᵥ y = (A ^ m) *ᵥ (A *ᵥ v) := by
        dsimp [y]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ', pow_succ]
      rw [hcomm]
      have hsub_eq : ((A ^ m) *ᵥ (A *ᵥ v)) i - ρ * ((A ^ m) *ᵥ v) i =
          ∑ j : Fin N, (A ^ m) i j * ((A *ᵥ v) j - ρ * v j) := by
        dsimp [Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hpos_diff : 0 < ∑ j : Fin N, (A ^ m) i j * ((A *ᵥ v) j - ρ * v j) := by
        have hle : (A ^ m) i i₀ * ((A *ᵥ v) i₀ - ρ * v i₀) ≤
            ∑ j : Fin N, (A ^ m) i j * ((A *ᵥ v) j - ρ * v j) :=
          Finset.single_le_sum
            (fun j _ => mul_nonneg (le_of_lt (hpos i j)) (sub_nonneg.mpr (hρv_le j)))
            (Finset.mem_univ i₀)
        exact lt_of_lt_of_le (mul_pos (hpos i i₀) (sub_pos.mpr hstrict)) hle
      linarith
    -- Normalize `y` into `Δ` and push `ρ` strictly higher!
    let s : ℝ := ∑ i : Fin N, y i
    have hs_pos : 0 < s := by
      have hle : y ⟨0, hN⟩ ≤ s :=
        Finset.single_le_sum (fun i _ => le_of_lt (hy_pos i)) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
      exact lt_of_lt_of_le (hy_pos ⟨0, hN⟩) hle
    let y' : Fin N → ℝ := s⁻¹ • y
    have hy'Δ : y' ∈ Δ := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (le_of_lt hs_pos)) (le_of_lt (hy_pos i)), ?_⟩
      dsimp [y', Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hs_pos)]
    have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let ratios : Fin N → ℝ := fun i => ((A *ᵥ y) i - ρ * y i) / y i
    rcases Finset.exists_mem_eq_inf' hne_univ ratios with ⟨i₁, _, hi₁_eq⟩
    let ε : ℝ := Finset.univ.inf' hne_univ ratios
    have hε_pos : 0 < ε := by
      dsimp [ε]; rw [hi₁_eq]; exact div_pos (sub_pos.mpr (hAy_gt i₁)) (hy_pos i₁)
    have hmem_hi : ρ + ε ∈ S_set := by
      refine ⟨y', hy'Δ, fun i => ?_⟩
      have hε_le : ε ≤ ratios i := Finset.inf'_le ratios (Finset.mem_univ i)
      have hεy : ε * y i ≤ (A *ᵥ y) i - ρ * y i := (le_div_iff₀ (hy_pos i)).mp hε_le
      have hmul : (ρ + ε) * y i ≤ (A *ᵥ y) i := by linarith
      have hsc : (A *ᵥ y') i = s⁻¹ * (A *ᵥ y) i := by
        dsimp [y']; rw [Matrix.mulVec_smul]; rfl
      rw [hsc]
      dsimp [y', Pi.smul_apply, smul_eq_mul]
      nlinarith [inv_pos.mpr hs_pos]
    have hle_sup := le_csSup hbdd hmem_hi
    linarith
  -- Deduce `ρ > 0` and `∀ i, 0 < v i` from `A^m *ᵥ v = ρ^m • v` and `A^m *ᵥ v > 0`!
  have hAm_eig : (A ^ m) *ᵥ v = (ρ ^ m) • v := by
    have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = (ρ ^ k) • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv_eq, smul_smul, ← pow_succ]
    exact hpow m
  have hρ_pos : 0 < ρ := by
    by_contra hle
    have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ_nn
    have h0 := congrFun hAm_eig ⟨0, hN⟩
    rw [hρ0, zero_pow (by omega), zero_smul] at h0
    simp only [Pi.zero_apply] at h0
    linarith [hAmv_pos ⟨0, hN⟩]
  have hv_pos : ∀ i : Fin N, 0 < v i := by
    intro i
    have hi := congrFun hAm_eig i
    dsimp [Pi.smul_apply, smul_eq_mul] at hi
    have hpos_i := hAmv_pos i
    rw [hi] at hpos_i
    have hpm : 0 < ρ ^ m := pow_pos hρ_pos m
    nlinarith
  exact ⟨ρ, v, hρ_pos, hv_pos, hAv_eq⟩

/-- **Perron–Frobenius Theorem for Primitive Matrices**:
Every primitive matrix `A : Matrix (Fin N) (Fin N) S` has a simple positive eigenvalue `ρ > 0`
strictly exceeding every other eigenvalue in modulus. -/
theorem perron_frobenius_primitive {S : Subring ℝ} {N : ℕ}
    {A : Matrix (Fin N) (Fin N) S} (hprim : IsPrimitive A) :
    ∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue A ρ := by
  rcases hprim with ⟨hN, hnn, m, hm, hpos⟩
  let AR : Matrix (Fin N) (Fin N) ℝ := A.map S.subtype
  have hAR_pow : ∀ k : ℕ, AR ^ k = (A ^ k).map S.subtype := by
    intro k
    change (S.subtype.mapMatrix A) ^ k = S.subtype.mapMatrix (A ^ k)
    rw [map_pow]
  have hAR_nn : ∀ i j, 0 ≤ AR i j := hnn
  have hAR_pos : ∀ i j, 0 < (AR ^ m) i j := fun i j => by rw [hAR_pow m]; exact hpos i j
  -- Right Perron eigenvector `(ρ, v)` for `AR` and left Perron eigenvector `(ρ', u)` for `ARᵀ`.
  rcases perron_positive_eigenvector hN AR hAR_nn hm hAR_pos with ⟨ρ, v, hρ_pos, hv_pos, hAv⟩
  have hAT_nn : ∀ i j, 0 ≤ ARᵀ i j := fun i j => hAR_nn j i
  have hAT_pos : ∀ i j, 0 < (ARᵀ ^ m) i j := fun i j => by
    rw [← Matrix.transpose_pow]; exact hAR_pos j i
  rcases perron_positive_eigenvector hN ARᵀ hAT_nn hm hAT_pos with ⟨ρ', u, _, hu_pos, hATu⟩
  have huv_pos : 0 < u ⬝ᵥ v := by
    dsimp [dotProduct]
    have hle : u ⟨0, hN⟩ * v ⟨0, hN⟩ ≤ ∑ i : Fin N, u i * v i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hu_pos i)) (le_of_lt (hv_pos i)))
        (Finset.mem_univ (⟨0, hN⟩ : Fin N))
    exact lt_of_lt_of_le (mul_pos (hu_pos ⟨0, hN⟩) (hv_pos ⟨0, hN⟩)) hle
  have hρ'_eq : ρ' = ρ := by
    have h1 : ρ' * (u ⬝ᵥ v) = ρ * (u ⬝ᵥ v) := by
      calc ρ' * (u ⬝ᵥ v) = (ρ' • u) ⬝ᵥ v := by rw [smul_dotProduct, smul_eq_mul]
        _ = (ARᵀ *ᵥ u) ⬝ᵥ v := by rw [hATu]
        _ = u ⬝ᵥ (AR *ᵥ v) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = u ⬝ᵥ (ρ • v) := by rw [hAv]
        _ = ρ * (u ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
    exact mul_right_cancel₀ (ne_of_gt huv_pos) h1
  rw [hρ'_eq] at hATu
  -- Setup complex version `AC = toComplexMatrix A = AR.map Complex.ofReal`.
  let AC : Matrix (Fin N) (Fin N) ℂ := toComplexMatrix A
  have hAC_eq : AC = AR.map Complex.ofReal := by funext i j; rfl
  have hAC_pow : ∀ k : ℕ, AC ^ k = (AR ^ k).map Complex.ofReal := by
    intro k
    have : AC = Complex.ofRealHom.mapMatrix AR := hAC_eq
    rw [this, ← map_pow]; rfl
  let vC : Fin N → ℂ := fun i => (v i : ℂ)
  let uC : Fin N → ℂ := fun i => (u i : ℂ)
  have hACv : AC *ᵥ vC = (ρ : ℂ) • vC := by
    funext i
    simp only [hAC_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, vC, Pi.smul_apply, smul_eq_mul]
    have hi := congrFun hAv i
    dsimp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [← Complex.ofReal_mul, ← hi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
  have hACTu : ACᵀ *ᵥ uC = (ρ : ℂ) • uC := by
    funext i
    simp only [hAC_eq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, uC,
      Pi.smul_apply, smul_eq_mul]
    have hi := congrFun hATu i
    dsimp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← Complex.ofReal_mul, ← hi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => (Complex.ofReal_mul _ _).symm
  have hATm_u : (ARᵀ ^ m) *ᵥ u = (ρ ^ m) • u := by
    have hpow : ∀ k : ℕ, (ARᵀ ^ k) *ᵥ u = (ρ ^ k) • u := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hATu, smul_smul, ← pow_succ]
    exact hpow m
  -- Core Perron rigidity lemma: for any eigenvalue `μ` with eigenvector `z ≠ 0`:
  -- `‖μ‖ ≤ ρ`, and if `‖μ‖ = ρ` then `μ = ρ` AND `∃ c : ℂ, z = c • vC`!
  have hrigidity : ∀ (μ : ℂ) (z : Fin N → ℂ), z ≠ 0 → AC *ᵥ z = μ • z →
      ‖μ‖ ≤ ρ ∧ (‖μ‖ = ρ → μ = (ρ : ℂ) ∧ ∃ c : ℂ, z = c • vC) := by
    intro μ z hz_ne hAz
    let az : Fin N → ℝ := fun i => ‖z i‖
    have haz_nn : ∀ i, 0 ≤ az i := fun i => norm_nonneg (z i)
    have hex_j0 : ∃ j₀ : Fin N, z j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    rcases hex_j0 with ⟨j₀, hj₀⟩
    have huaz_pos : 0 < u ⬝ᵥ az := by
      dsimp [dotProduct]
      have hle : u j₀ * az j₀ ≤ ∑ i : Fin N, u i * az i :=
        Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hu_pos i)) (haz_nn i)) (Finset.mem_univ j₀)
      exact lt_of_lt_of_le (mul_pos (hu_pos j₀) (norm_pos_iff.mpr hj₀)) hle
    have htri : ∀ i : Fin N, ‖μ‖ * az i ≤ (AR *ᵥ az) i := by
      intro i
      have hi := congrFun hAz i
      dsimp [Pi.smul_apply, smul_eq_mul] at hi
      calc ‖μ‖ * az i = ‖μ * z i‖ := (norm_mul _ _).symm
        _ = ‖(AC *ᵥ z) i‖ := by rw [hi]
        _ = ‖∑ j : Fin N, (AR i j : ℂ) * z j‖ := by
              simp [hAC_eq, Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : Fin N, ‖(AR i j : ℂ) * z j‖ := norm_sum_le _ _
        _ = (AR *ᵥ az) i := by
              dsimp [Matrix.mulVec, dotProduct, az]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, Complex.norm_of_nonneg (hAR_nn i j)]
    have hμ_le : ‖μ‖ ≤ ρ := by
      have h1 : ∑ i : Fin N, u i * (‖μ‖ * az i) ≤ ∑ i : Fin N, u i * (AR *ᵥ az) i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htri i) (le_of_lt (hu_pos i))
      have hL : ∑ i : Fin N, u i * (‖μ‖ * az i) = ‖μ‖ * (u ⬝ᵥ az) := by
        dsimp [dotProduct]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hR : ∑ i : Fin N, u i * (AR *ᵥ az) i = ρ * (u ⬝ᵥ az) := by
        calc ∑ i : Fin N, u i * (AR *ᵥ az) i = u ⬝ᵥ (AR *ᵥ az) := rfl
          _ = (ARᵀ *ᵥ u) ⬝ᵥ az := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = (ρ • u) ⬝ᵥ az := by rw [hATu]
          _ = ρ * (u ⬝ᵥ az) := by rw [smul_dotProduct, smul_eq_mul]
      rw [hL, hR] at h1
      exact le_of_mul_le_mul_right h1 huaz_pos
    refine ⟨hμ_le, fun hμ_eq => ?_⟩
    -- Power `m`: `AC^m *ᵥ z = μ^m • z`.
    have hACm_z : (AC ^ m) *ᵥ z = (μ ^ m) • z := by
      have hpow : ∀ k : ℕ, (AC ^ k) *ᵥ z = (μ ^ k) • z := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAz, smul_smul, ← pow_succ]
      exact hpow m
    have htri_m : ∀ i : Fin N, ρ ^ m * az i ≤ ((AR ^ m) *ᵥ az) i := by
      intro i
      have hi := congrFun hACm_z i
      dsimp [Pi.smul_apply, smul_eq_mul] at hi
      calc ρ ^ m * az i = ‖μ ^ m * z i‖ := by rw [norm_mul, norm_pow, hμ_eq]
        _ = ‖((AC ^ m) *ᵥ z) i‖ := by rw [hi]
        _ = ‖∑ j : Fin N, ((AR ^ m) i j : ℂ) * z j‖ := by
              simp [hAC_pow m, Matrix.mulVec, dotProduct]
        _ ≤ ∑ j : Fin N, ‖((AR ^ m) i j : ℂ) * z j‖ := norm_sum_le _ _
        _ = ((AR ^ m) *ᵥ az) i := by
              dsimp [Matrix.mulVec, dotProduct, az]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul, Complex.norm_of_nonneg (le_of_lt (hAR_pos i j))]
    have hsum_eq0 : ∑ i : Fin N, u i * (((AR ^ m) *ᵥ az) i - ρ ^ m * az i) = 0 := by
      have h1 : ∑ i : Fin N, u i * ((AR ^ m) *ᵥ az) i = ρ ^ m * (u ⬝ᵥ az) := by
        calc ∑ i : Fin N, u i * ((AR ^ m) *ᵥ az) i = u ⬝ᵥ ((AR ^ m) *ᵥ az) := rfl
          _ = ((AR ^ m)ᵀ *ᵥ u) ⬝ᵥ az := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = ((ARᵀ ^ m) *ᵥ u) ⬝ᵥ az := by rw [Matrix.transpose_pow]
          _ = (ρ ^ m • u) ⬝ᵥ az := by rw [hATm_u]
          _ = ρ ^ m * (u ⬝ᵥ az) := by rw [smul_dotProduct, smul_eq_mul]
      have h2 : ∑ i : Fin N, u i * (ρ ^ m * az i) = ρ ^ m * (u ⬝ᵥ az) := by
        dsimp [dotProduct]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    have htri_eq : ∀ i : Fin N, ‖∑ j : Fin N, ((AR ^ m) i j : ℂ) * z j‖ =
        ∑ j : Fin N, ‖((AR ^ m) i j : ℂ) * z j‖ := by
      intro i
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_nonneg (le_of_lt (hu_pos a)) (sub_nonneg.mpr (htri_m a))).mp hsum_eq0 i (Finset.mem_univ i)
      have hdiff0 : ((AR ^ m) *ᵥ az) i - ρ ^ m * az i = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hu_pos i))
      have hi := congrFun hACm_z i
      dsimp [Pi.smul_apply, smul_eq_mul] at hi
      have hL : ‖∑ j : Fin N, ((AR ^ m) i j : ℂ) * z j‖ = ρ ^ m * az i := by
        calc ‖∑ j : Fin N, ((AR ^ m) i j : ℂ) * z j‖ = ‖((AC ^ m) *ᵥ z) i‖ := by
              simp [hAC_pow m, Matrix.mulVec, dotProduct]
          _ = ‖μ ^ m * z i‖ := by rw [hi]
          _ = ρ ^ m * az i := by rw [norm_mul, norm_pow, hμ_eq]
      have hR : ∑ j : Fin N, ‖((AR ^ m) i j : ℂ) * z j‖ = ((AR ^ m) *ᵥ az) i := by
        dsimp [Matrix.mulVec, dotProduct, az]
        refine Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_of_nonneg (le_of_lt (hAR_pos i j))]
      linarith
    -- All coordinates of `z` share the unit phase `ω = z j₀ / ‖z j₀‖`!
    let ω : ℂ := z j₀ / (az j₀ : ℂ)
    have hω_ne : ω ≠ 0 := div_ne_zero hj₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hj₀)))
    have hz_phase : ∀ j : Fin N, z j = ω * (az j : ℂ) := by
      intro j
      have hcol := complex_sum_norm_eq_implies_collinear (fun k => ((AR ^ m) ⟨0, hN⟩ k : ℂ) * z k)
        (htri_eq ⟨0, hN⟩) j j₀
      have hnorm_k : ∀ k, ‖((AR ^ m) ⟨0, hN⟩ k : ℂ) * z k‖ = (AR ^ m) ⟨0, hN⟩ k * az k := fun k => by
        rw [norm_mul, Complex.norm_of_nonneg (le_of_lt (hAR_pos ⟨0, hN⟩ k))]
      rw [hnorm_k j, hnorm_k j₀] at hcol
      have hpos0 : ((AR ^ m) ⟨0, hN⟩ j₀ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hAR_pos ⟨0, hN⟩ j₀))
      have hposj : ((AR ^ m) ⟨0, hN⟩ j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (hAR_pos ⟨0, hN⟩ j))
      have hcancel : (az j₀ : ℂ) * z j = (az j : ℂ) * z j₀ := by
        have h1 : (((AR ^ m) ⟨0, hN⟩ j₀ : ℂ) * ((AR ^ m) ⟨0, hN⟩ j : ℂ)) * ((az j₀ : ℂ) * z j) =
            (((AR ^ m) ⟨0, hN⟩ j₀ : ℂ) * ((AR ^ m) ⟨0, hN⟩ j : ℂ)) * ((az j : ℂ) * z j₀) := by
          simp only [Complex.ofReal_mul] at hcol; linear_combination hcol
        exact mul_left_cancel₀ (mul_ne_zero hpos0 hposj) h1
      dsimp [ω]
      have hj0_ne : (az j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hj₀))
      field_simp [hj0_ne]
      linear_combination hcancel
    -- Divide `AC *ᵥ z = μ • z` by `ω ≠ 0` to get `μ = ρ` and `AR *ᵥ az = ρ • az`!
    have hAaz_C : ∀ i : Fin N, ((AR *ᵥ az) i : ℂ) = μ * (az i : ℂ) := by
      intro i
      have hi := congrFun hAz i
      dsimp [Pi.smul_apply, smul_eq_mul] at hi
      have hL : (AC *ᵥ z) i = ω * ((AR *ᵥ az) i : ℂ) := by
        simp only [hAC_eq, Matrix.mulVec, dotProduct, Matrix.map_apply, hz_phase, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR : μ * z i = ω * (μ * (az i : ℂ)) := by rw [hz_phase i]; ring
      rw [hL, hR] at hi
      exact mul_left_cancel₀ hω_ne hi
    have hμ_real : μ = (ρ : ℂ) := by
      have hj0_eq := hAaz_C j₀
      have hμ_val : μ = (((AR *ᵥ az) j₀ / az j₀ : ℝ) : ℂ) := by
        rw [Complex.ofReal_div]
        have hj0_ne : (az j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hj₀))
        field_simp [hj0_ne]; exact hj0_eq.symm
      have hnn_val : 0 ≤ (AR *ᵥ az) j₀ / az j₀ := by
        dsimp [Matrix.mulVec, dotProduct]
        exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hAR_nn j₀ k) (haz_nn k)) (haz_nn j₀)
      have hnorm_val : ‖μ‖ = (AR *ᵥ az) j₀ / az j₀ := by
        rw [hμ_val, Complex.norm_of_nonneg hnn_val]
      rw [hμ_val, ← hnorm_val, hμ_eq]
    have hAaz : AR *ᵥ az = ρ • az := by
      funext i
      have hi := hAaz_C i
      rw [hμ_real, ← Complex.ofReal_mul] at hi
      exact Complex.ofReal_injective hi
    -- Prove `az = c • v` via `c = min_i (az i / v i)` and `A^m > 0`!
    have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let cR : ℝ := Finset.univ.inf' hne_univ (fun i => az i / v i)
    rcases Finset.exists_mem_eq_inf' hne_univ (fun i => az i / v i) with ⟨i₁, _, hi₁_eq⟩
    let w : Fin N → ℝ := az - cR • v
    have hw_nn : ∀ i, 0 ≤ w i := fun i => by
      have hle : cR ≤ az i / v i := Finset.inf'_le _ (Finset.mem_univ i)
      have hmul : cR * v i ≤ az i := (le_div_iff₀ (hv_pos i)).mp hle
      dsimp [w]; linarith
    have hw_i1 : w i₁ = 0 := by
      dsimp [w]
      have heq : cR = az i₁ / v i₁ := hi₁_eq
      rw [heq, div_mul_cancel₀ _ (ne_of_gt (hv_pos i₁)), sub_self]
    have hAw : AR *ᵥ w = ρ • w := by
      dsimp [w]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAaz, hAv, smul_sub, smul_comm]
    have hAm_w : (AR ^ m) *ᵥ w = (ρ ^ m) • w := by
      have hpow : ∀ k : ℕ, (AR ^ k) *ᵥ w = (ρ ^ k) • w := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAw, smul_smul, ← pow_succ]
      exact hpow m
    have hsum_w0 : ∑ j : Fin N, (AR ^ m) i₁ j * w j = 0 := by
      have h1 := congrFun hAm_w i₁
      dsimp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
      rw [hw_i1, mul_zero] at h1
      exact h1
    have hw_zero : ∀ j : Fin N, w j = 0 := fun j => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (le_of_lt (hAR_pos i₁ k)) (hw_nn k)).mp hsum_w0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hAR_pos i₁ j))
    refine ⟨hμ_real, ω * (cR : ℂ), ?_⟩
    funext i
    have haz_i : az i = cR * v i := sub_eq_zero.mp (hw_zero i)
    rw [hz_phase i, haz_i, Complex.ofReal_mul]; simp [vC, mul_assoc]
  -- Now prove algebraic multiplicity of `ρ` is `1` via explicit invertible block matrix `Q`!
  -- Column `0` of `Q` is `vC`, column `k ≠ 0` is `Pi.single k 1 - (uC k / uC 0) • Pi.single 0 1 ∈ ker(uCᵀ)`.
  let j0 : Fin N := ⟨0, hN⟩
  have hu0_ne : uC j0 ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hu_pos j0))
  have huv_C_ne : uC ⬝ᵥ vC ≠ 0 := by
    have : uC ⬝ᵥ vC = ((u ⬝ᵥ v : ℝ) : ℂ) := by
      dsimp [dotProduct, uC, vC]; rw [Complex.ofReal_sum]; simp [Complex.ofReal_mul]
    rw [this]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt huv_pos)
  let Q : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
    if k = j0 then vC i else (if i = k then 1 else 0) - (uC k / uC j0) * (if i = j0 then 1 else 0)
  have hQ_col0 : ∀ i : Fin N, Q i j0 = vC i := fun i => by simp [Q]
  have hQ_orth : ∀ k : Fin N, k ≠ j0 → ∑ i : Fin N, uC i * Q i k = 0 := by
    intro k hk
    have hsplit : ∀ i : Fin N, uC i * Q i k =
        (if i = k then uC k else 0) - (if i = j0 then uC k else 0) := by
      intro i
      dsimp [Q, Matrix.of_apply]; rw [if_neg hk]
      by_cases hik : i = k
      · simp only [hik, hk, ↓reduceIte]; ring
      · by_cases hij : i = j0
        · simp only [hij, hk.symm, ↓reduceIte]; field_simp [hu0_ne]; ring
        · simp only [hik, hij, ↓reduceIte]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    simp
  have hQ_inj : Function.Injective Q.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hQc : Q *ᵥ c = 0 := hc
    have hdot0 : uC ⬝ᵥ (Q *ᵥ c) = c j0 * (uC ⬝ᵥ vC) := by
      dsimp [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j0]
      · simp_rw [hQ_col0]; refine Finset.sum_congr rfl fun i _ => by ring
      · intro k _ hk
        have hpull : ∑ i : Fin N, uC i * (Q i k * c k) = (∑ i : Fin N, uC i * Q i k) * c k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, hQ_orth k hk, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j0) h
    rw [hQc, dotProduct_zero] at hdot0
    have hc0 : c j0 = 0 := (mul_eq_zero.mp hdot0.symm).resolve_right huv_C_ne
    funext i
    by_cases hij : i = j0
    · rw [hij]; exact hc0
    · have hi := congrFun hQc i
      dsimp [Matrix.mulVec, dotProduct] at hi
      have hterm : ∀ k : Fin N, Q i k * c k = if k = i then c i else 0 := by
        intro k
        by_cases hkj : k = j0
        · rw [hkj, hc0, mul_zero, if_neg (Ne.symm hij)]
        · dsimp [Q, Matrix.of_apply]; rw [if_neg hkj, if_neg hij, mul_zero, sub_zero]
          by_cases hki : k = i
          · rw [hki, if_pos rfl, if_pos rfl, one_mul]
          · rw [if_neg (Ne.symm hki), if_neg hki, zero_mul]
      simp_rw [hterm] at hi
      simpa using hi
  have hQ_unit : IsUnit Q := by
    have hbi : Function.Bijective Q.mulVecLin :=
      ⟨hQ_inj, LinearMap.injective_iff_surjective.mp hQ_inj⟩
    let eQ := LinearEquiv.ofBijective Q.mulVecLin hbi
    let Q_inv : Matrix (Fin N) (Fin N) ℂ := LinearMap.toMatrix' eQ.symm.toLinearMap
    have hQi : ∀ x : Fin N → ℂ, Q_inv *ᵥ x = eQ.symm x := fun x => by
      change (Matrix.toLin' (LinearMap.toMatrix' eQ.symm.toLinearMap)) x = eQ.symm x
      rw [Matrix.toLin'_toMatrix']; rfl
    have h1 : Q * Q_inv = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      change Q *ᵥ (Q_inv *ᵥ x) = x
      rw [hQi x]; exact eQ.apply_symm_apply x
    have h2 : Q_inv * Q = 1 := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
      change Q_inv *ᵥ (Q *ᵥ x) = x
      rw [hQi (Q *ᵥ x)]; exact eQ.symm_apply_apply x
    exact ⟨⟨Q, Q_inv, h1, h2⟩, rfl⟩
  rcases hQ_unit with ⟨uQ, huQ⟩
  let M : Matrix (Fin N) (Fin N) ℂ := uQ.inv * AC * Q
  have hM_sim : AC.charpoly = M.charpoly := by
    have hM_eq : M = uQ.inv * AC * uQ.val := by rw [huQ]
    rw [hM_eq]
    have h := Matrix.charpoly_mul_comm (uQ.inv * AC) uQ.val
    rw [← Matrix.mul_assoc uQ.val uQ.inv AC, uQ.val_inv, Matrix.one_mul] at h
    exact h.symm
  have hQM : Q * M = AC * Q := by
    dsimp [M]; rw [← huQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hM_col0 : ∀ i : Fin N, M i j0 = if i = j0 then (ρ : ℂ) else 0 := by
    have hcol_eq : Q *ᵥ (fun i => M i j0) = Q *ᵥ (fun i => if i = j0 then (ρ : ℂ) else 0) := by
      have hL : Q *ᵥ (fun i => M i j0) = fun a => (Q * M) a j0 := by funext a; rfl
      have hR : Q *ᵥ (fun i => if i = j0 then (ρ : ℂ) else 0) = (ρ : ℂ) • vC := by
        funext a; simp [Matrix.mulVec, dotProduct, hQ_col0, mul_comm]
      rw [hL, hR, hQM]
      funext a
      have ha := congrFun hACv a
      rw [← ha]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ_col0]
    exact fun i => congrFun (hQ_inj hcol_eq) i
  have hM_row0 : ∀ k : Fin N, k ≠ j0 → M j0 k = 0 := by
    intro k hk
    have hL : uC ⬝ᵥ (Q *ᵥ (fun i => M i k)) = M j0 k * (uC ⬝ᵥ vC) := by
      dsimp [Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single j0]
      · simp_rw [hQ_col0]; refine Finset.sum_congr rfl fun i _ => by ring
      · intro r _ hr
        have hpull : ∑ i : Fin N, uC i * (Q i r * M r k) = (∑ i : Fin N, uC i * Q i r) * M r k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, hQ_orth r hr, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j0) h
    have hR : uC ⬝ᵥ (Q *ᵥ (fun i => M i k)) = 0 := by
      have heq : Q *ᵥ (fun i => M i k) = AC *ᵥ (fun i => Q i k) := by
        funext a
        have := congrFun (congrFun hQM a) k
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      rw [heq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hACTu, smul_dotProduct]
      have h0 : uC ⬝ᵥ (fun i => Q i k) = 0 := hQ_orth k hk
      rw [h0, smul_zero]
    rw [hR] at hL
    exact (mul_eq_zero.mp hL.symm).resolve_right huv_C_ne
  let eSplit : Fin 1 ⊕ Fin (N - 1) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (N - 1) = N))
  let M_rest : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
    Matrix.of fun a b => M (eSplit (Sum.inr a)) (eSplit (Sum.inr b))
  have heSplit_inl : eSplit (Sum.inl 0) = j0 := by
    apply Fin.ext; simp [eSplit, j0]
  have heSplit_inr_ne : ∀ a : Fin (N - 1), eSplit (Sum.inr a) ≠ j0 := fun a h => by
    have := congrArg Fin.val h; simp [eSplit, j0] at this
  have hM_blk : M.reindex eSplit.symm eSplit.symm =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => (ρ : ℂ)) 0 0 M_rest := by
    funext x y
    cases x with
    | inl a =>
      fin_cases a
      cases y with
      | inl b =>
        fin_cases b
        simp [Matrix.reindex_apply, heSplit_inl, hM_col0 j0]
      | inr b =>
        simp [Matrix.reindex_apply, heSplit_inl, hM_row0 _ (heSplit_inr_ne b)]
    | inr a =>
      cases y with
      | inl b =>
        fin_cases b
        simp [Matrix.reindex_apply, heSplit_inl, hM_col0, heSplit_inr_ne a]
      | inr b =>
        simp [Matrix.reindex_apply, M_rest]
  have hchar_factor : M.charpoly = (Polynomial.X - Polynomial.C (ρ : ℂ)) * M_rest.charpoly := by
    have hre := Matrix.charpoly_reindex eSplit.symm M
    rw [← hre, hM_blk, Matrix.charpoly_fromBlocks_zero₁₂]
    congr 1
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
    simp
  have hρ_not_rest : ¬ Polynomial.IsRoot M_rest.charpoly (ρ : ℂ) := by
    intro hroot
    have hdet0 : ((ρ : ℂ) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) - M_rest).det = 0 := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly] at hroot
      change Polynomial.evalRingHom (ρ : ℂ) M_rest.charmatrix.det = 0 at hroot
      rw [RingHom.map_det] at hroot
      have hmat : (Polynomial.evalRingHom (ρ : ℂ)).mapMatrix M_rest.charmatrix =
          (ρ : ℂ) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) - M_rest := by
        funext a b
        simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> simp
      rwa [hmat] at hroot
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨y, hy_ne, hy_eq⟩
    have hMrest_y : M_rest *ᵥ y = (ρ : ℂ) • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy_eq
      exact hy_eq.symm
    let wM : Fin N → ℂ := fun i => match eSplit.symm i with | Sum.inl _ => 0 | Sum.inr a => y a
    have hwM_j0 : wM j0 = 0 := by
      have h0 : eSplit.symm j0 = Sum.inl 0 := by apply eSplit.injective; simpa using heSplit_inl.symm
      simp [wM, h0]
    have hwM_ne : wM ≠ 0 := by
      intro h0; apply hy_ne; funext a
      have ha := congrFun h0 (eSplit (Sum.inr a))
      simpa [wM] using ha
    have hMwM : M *ᵥ wM = (ρ : ℂ) • wM := by
      funext i
      cases hi : eSplit.symm i with
      | inl a =>
        fin_cases a
        have hi0 : i = j0 := by rw [← heSplit_inl]; exact (Equiv.symm_apply_eq eSplit).mp hi
        rw [hi0, Pi.smul_apply, hwM_j0, smul_zero]
        dsimp [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = j0
        · rw [hk0, hwM_j0, mul_zero]
        · rw [hM_row0 k hk0, zero_mul]
      | inr a =>
        have hi_eq : i = eSplit (Sum.inr a) := by rw [← hi, Equiv.apply_symm_apply]
        rw [hi_eq, Pi.smul_apply]
        have hwM_a : wM (eSplit (Sum.inr a)) = y a := by simp [wM]
        rw [hwM_a]
        have hsum : (M *ᵥ wM) (eSplit (Sum.inr a)) = (M_rest *ᵥ y) a := by
          dsimp [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have hleft : ∑ b : Fin 1, M (eSplit (Sum.inr a)) (eSplit (Sum.inl b)) * wM (eSplit (Sum.inl b)) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_; fin_cases b; simp [wM]
          rw [hleft, zero_add]
          refine Finset.sum_congr rfl fun b _ => by simp [M_rest, wM]
        rw [hsum, hMrest_y]; rfl
    let z : Fin N → ℂ := Q *ᵥ wM
    have hz_ne : z ≠ 0 := fun h0 => hwM_ne (hQ_inj (by simpa [z] using h0))
    have hACz : AC *ᵥ z = (ρ : ℂ) • z := by
      calc AC *ᵥ (Q *ᵥ wM) = (AC * Q) *ᵥ wM := by rw [Matrix.mulVec_mulVec]
        _ = (Q * M) *ᵥ wM := by rw [← hQM]
        _ = Q *ᵥ (M *ᵥ wM) := by rw [← Matrix.mulVec_mulVec]
        _ = Q *ᵥ ((ρ : ℂ) • wM) := by rw [hMwM]
        _ = (ρ : ℂ) • (Q *ᵥ wM) := by rw [Matrix.mulVec_smul]
    rcases (hrigidity (ρ : ℂ) z hz_ne hACz).2 (Complex.norm_of_nonneg (le_of_lt hρ_pos)) with ⟨_, c, hz_eq⟩
    have hc_ne : c ≠ 0 := fun hc0 => hz_ne (by rw [hz_eq, hc0, zero_smul])
    have hu_z0 : uC ⬝ᵥ z = 0 := by
      dsimp [z, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j0
      · rw [hk, hwM_j0]; simp
      · have hpull : ∑ i : Fin N, uC i * (Q i k * wM k) = (∑ i : Fin N, uC i * Q i k) * wM k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hpull, hQ_orth k hk, zero_mul]
    rw [hz_eq, dotProduct_smul, smul_eq_mul] at hu_z0
    exact (mul_ne_zero hc_ne huv_C_ne) hu_z0
  refine ⟨ρ, hρ_pos, ?_, ?_⟩
  · change AC.charpoly.roots.count (ρ : ℂ) = 1
    rw [hM_sim, hchar_factor]
    have hprod_ne : (Polynomial.X - Polynomial.C (ρ : ℂ)) * M_rest.charpoly ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) M_rest.charpoly_monic.ne_zero
    rw [Polynomial.roots_mul hprod_ne, Multiset.count_add, Polynomial.roots_X_sub_C,
      Multiset.count_singleton_self]
    have hcnt0 : M_rest.charpoly.roots.count (ρ : ℂ) = 0 := by
      rw [Multiset.count_eq_zero, Polynomial.mem_roots M_rest.charpoly_monic.ne_zero]
      exact hρ_not_rest
    omega
  · intro μ hμ hne
    change μ ∈ AC.charpoly.roots at hμ
    have hroot : Polynomial.IsRoot AC.charpoly μ := (Polynomial.mem_roots AC.charpoly_monic.ne_zero).mp hμ
    have hdet0 : (μ • (1 : Matrix (Fin N) (Fin N) ℂ) - AC).det = 0 := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly] at hroot
      change Polynomial.evalRingHom μ AC.charmatrix.det = 0 at hroot
      rw [RingHom.map_det] at hroot
      have hmat : (Polynomial.evalRingHom μ).mapMatrix AC.charmatrix =
          μ • (1 : Matrix (Fin N) (Fin N) ℂ) - AC := by
        funext a b
        simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> simp
      rwa [hmat] at hroot
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨z, hz_ne, hz_eq⟩
    have hACz : AC *ᵥ z = μ • z := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hz_eq
      exact hz_eq.symm
    rcases hrigidity μ z hz_ne hACz with ⟨hle, heq_imp⟩
    exact lt_of_le_of_ne hle fun heq => hne (heq_imp heq).1

end PerronFrobenius

/-! ### Part 4: Necessity Direction and Full If-and-Only-If Theorem 1.1 -/

/-- **Necessity direction of Theorem 1.1**:
If `B ∈ M_l(S)` is shift equivalent over `S : Subring ℝ` to a primitive matrix `A ∈ M_N(S)`,
then `B` has a dominant simple positive eigenvalue `ρ > 0`, satisfies `DenseTraceCondition B`
(for every `S`), and satisfies `SubringIntegerTraceCondition B` when `S = ⊥`. -/
theorem theorem_1_1_necessity {S : Subring ℝ} {l N : ℕ}
    {B : Matrix (Fin l) (Fin l) S} {A : Matrix (Fin N) (Fin N) S}
    (hprim : IsPrimitive A) (hSE : ShiftEquivalent A B) :
    (∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
    DenseTraceCondition B ∧
    (S = ⊥ → SubringIntegerTraceCondition B) := by
  have htr_eq : ∀ n : ℕ, 1 ≤ n → tracePow B n = tracePow A n := fun n hn =>
    (shiftEquivalent_tracePow_eq hSE hn).symm
  refine ⟨?_, ?_, ?_⟩
  · rcases perron_frobenius_primitive hprim with ⟨ρ, hdomA⟩
    exact ⟨ρ, (shiftEquivalent_hasDominantSimplePositiveEigenvalue hSE).mp hdomA⟩
  · rcases isPrimitive_denseTraceCondition hprim with ⟨hnnA, hmulA⟩
    refine ⟨fun n hn => by rw [htr_eq n hn]; exact hnnA n hn,
      fun m n hm hn hpos => by
        rw [htr_eq (m * n) (by nlinarith)]
        rw [htr_eq n hn] at hpos
        exact hmulA m n hm hn hpos⟩
  · intro hbot
    subst hbot
    have hintA := isPrimitive_subringIntegerTraceCondition hprim
    intro n hn
    have hsum : ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (n / e) : ℝ) * ((tracePow B e : (⊥ : Subring ℝ)) : ℝ) =
        ∑ e ∈ n.divisors, (ArithmeticFunction.moebius (n / e) : ℝ) * ((tracePow A e : (⊥ : Subring ℝ)) : ℝ) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
      rw [htr_eq e he1]
    rw [hsum]
    exact hintA n hn

/-- **Full Theorem 1.1 (If-and-Only-If Generalized Spectral Conjecture over any unital real subring `S`)**:
For any unital subring `S : Subring ℝ` and finite square matrix `B ∈ M_l(S)`, the following are equivalent:
1. There exists a primitive matrix `A ∈ M_N(S)` that is strongly shift equivalent over `S` to `B`.
2. There exists a primitive matrix `A ∈ M_N(S)` that is shift equivalent over `S` to `B`.
3. `B` has a simple positive dominant eigenvalue `ρ > 0`, satisfies `DenseTraceCondition B` when
   `S ≠ ⊥` (i.e. `Dense S`), and satisfies `SubringIntegerTraceCondition B` when `S = ⊥`. -/
theorem theorem_1_1_iff {S : Subring ℝ} {l : ℕ} (B : Matrix (Fin l) (Fin l) S) :
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ StrongShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B))) ∧
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ ShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B))) := by
  have h12 : (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ StrongShiftEquivalent A B) →
      (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ ShiftEquivalent A B) :=
    fun ⟨N, A, hp, hsse⟩ => ⟨N, A, hp, hsse.toShiftEquivalent⟩
  have h23 : (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ ShiftEquivalent A B) →
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B)) := by
    rintro ⟨N, A, hp, hse⟩
    rcases theorem_1_1_necessity hp hse with ⟨hdom, hdtr, hitr⟩
    exact ⟨hdom, fun _ => hdtr, hitr⟩
  have h31 : ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalue B ρ) ∧
        (Dense (S : Set ℝ) → DenseTraceCondition B) ∧
        (S = ⊥ → SubringIntegerTraceCondition B)) →
      (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) S), IsPrimitive A ∧ StrongShiftEquivalent A B) := by
    rintro ⟨⟨ρ, hdom⟩, hdtr, hitr⟩
    rcases theorem_1_1_generalized_spectral_conjecture B hdom hdtr hitr with ⟨N, A, hp, hsse, _⟩
    exact ⟨N, A, hp, hsse⟩
  exact ⟨⟨fun h => h23 (h12 h), h31⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **Full Integer Generalized Spectral Conjecture (`ℤ` iff characterization)**. -/
theorem theorem_1_1_integer_iff {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) :
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ StrongShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B)) ∧
    ((∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ ShiftEquivalent A B) ↔
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B)) := by
  have h12 : (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ StrongShiftEquivalent A B) →
      (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ ShiftEquivalent A B) :=
    fun ⟨N, A, hp, hsse⟩ => ⟨N, A, hp, hsse.toShiftEquivalent⟩
  have h23 : (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ ShiftEquivalent A B) →
      ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B) := by
    rintro ⟨N, A, hp, hse⟩
    -- Lift `A` to `⊥ : Subring ℝ` to invoke `perron_frobenius_primitive` and use `isPrimitiveInt_integerTraceCondition`!
    let A_bot : Matrix (Fin N) (Fin N) (⊥ : Subring ℝ) := A.map subringBotEquivInt.symm.toRingHom
    have hmap_C : toComplexMatrix A_bot = intToComplexMatrix A := by
      funext i j; simp [toComplexMatrix, intToComplexMatrix, A_bot, subringBotEquivInt]
    have hcoe_symm : ∀ z : ℤ, ((subringBotEquivInt.symm z : (⊥ : Subring ℝ)) : ℝ) = (z : ℝ) := fun z => by
      simp [subringBotEquivInt]
    have hprim_bot : IsPrimitive A_bot := by
      rcases hp with ⟨hN, hnn, m, hm, hpos⟩
      refine ⟨hN, fun i j => ?_, m, hm, fun i j => ?_⟩
      · dsimp [A_bot]; change (0 : ℝ) ≤ ((subringBotEquivInt.symm (A i j) : (⊥ : Subring ℝ)) : ℝ)
        rw [hcoe_symm]; exact_mod_cast hnn i j
      · have hpow : A_bot ^ m = (A ^ m).map subringBotEquivInt.symm.toRingHom := by
          change (subringBotEquivInt.symm.toRingHom.mapMatrix A) ^ m =
            subringBotEquivInt.symm.toRingHom.mapMatrix (A ^ m)
          rw [map_pow]
        rw [hpow, Matrix.map_apply]
        change (0 : ℝ) < ((subringBotEquivInt.symm ((A ^ m) i j) : (⊥ : Subring ℝ)) : ℝ)
        rw [hcoe_symm]; exact_mod_cast hpos i j
    rcases perron_frobenius_primitive hprim_bot with ⟨ρ, hdom_bot⟩
    have hdom_A : HasDominantSimplePositiveEigenvalueInt A ρ := by
      dsimp [HasDominantSimplePositiveEigenvalueInt, HasDominantSimplePositiveEigenvalue] at hdom_bot ⊢
      rwa [← hmap_C]
    have hdom_B : HasDominantSimplePositiveEigenvalueInt B ρ := by
      rcases hdom_A with ⟨hρ_pos, hcnt, hdom⟩
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ_pos)
      refine ⟨hρ_pos, ?_, ?_⟩
      · rw [← shiftEquivalent_nonzero_roots_count_eq_int hse (ρ : ℂ) hρ_ne]; exact hcnt
      · intro μ hμ hne
        by_cases hμ0 : μ = 0
        · rw [hμ0, norm_zero]; exact hρ_pos
        · have hposB : 0 < (intToComplexMatrix B).charpoly.roots.count μ := Multiset.count_pos.mpr hμ
          rw [← shiftEquivalent_nonzero_roots_count_eq_int hse μ hμ0] at hposB
          exact hdom μ (Multiset.count_pos.mp hposB) hne
    have htr_B : IntegerTraceCondition B := by
      have htr_A := isPrimitiveInt_integerTraceCondition hp
      intro n hn
      have hsum : ∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow B e =
          ∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow A e := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [shiftEquivalent_tracePow_eq_int hse (Nat.pos_of_mem_divisors he)]
      rw [hsum]; exact htr_A n hn
    exact ⟨⟨ρ, hdom_B⟩, htr_B⟩
  have h31 : ((∃ ρ : ℝ, HasDominantSimplePositiveEigenvalueInt B ρ) ∧ IntegerTraceCondition B) →
      (∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ), IsPrimitiveInt A ∧ StrongShiftEquivalent A B) := by
    rintro ⟨⟨ρ, hdom⟩, htr⟩
    rcases theorem_1_1_integer_gsc B hdom htr with ⟨N, A, hp, hsse, _⟩
    exact ⟨N, A, hp, hsse⟩
  exact ⟨⟨fun h => h23 (h12 h), h31⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

end GeneralizedSpectralConjecture
