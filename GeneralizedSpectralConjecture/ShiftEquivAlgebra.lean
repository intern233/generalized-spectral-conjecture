import GeneralizedSpectralConjecture.Defs
import GeneralizedSpectralConjecture.SubringDichotomy
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dimension Modules, Laurent Presentation Equivalence, and PID Strong Shift Equivalence

This module proves:
* `dimensionModuleEquivCoker`: `𝒟_C ≃ₗ[R[T;T⁻¹]] coker_{R[T;T⁻¹]}(I - t C)`.
* **Lemma 6.2 (`lem:graph-SE`)**: `lemma_6_2_shiftEquivalent_of_dimModule_equiv`:
  an `R[t, t⁻¹]`-linear isomorphism `𝒟_A ≅ 𝒟_B` gives a shift equivalence of `A` and `B` over `R`.
* `shiftEquivalent_of_laurent_unimodular`: unimodular equivalence of `(I - t A) ⊕ I` and
  `(I - t B) ⊕ I` over `R[t, t⁻¹]` implies shift equivalence of `A` and `B` over `R`.
* **PID Shift Equivalence Theorem**: `strongShiftEquivalent_of_shiftEquivalent_int`:
  over `ℤ`, shift equivalence implies strong shift equivalence.
-/

namespace GeneralizedSpectralConjecture

open Matrix LaurentPolynomial
open scoped BigOperators

section DimensionModule

variable {R : Type*} [CommRing R]

/-- Equivalence relation defining `𝒟_C = lim_{→} (R^k → R^k → ⋯)` on pairs `(v, j)`. -/
def dimRel {k : ℕ} (C : Matrix (Fin k) (Fin k) R) (p q : (Fin k → R) × ℕ) : Prop :=
  ∃ s : ℕ, (C ^ (s + q.2)) *ᵥ p.1 = (C ^ (s + p.2)) *ᵥ q.1

lemma dimRel_refl {k : ℕ} (C : Matrix (Fin k) (Fin k) R) (p : (Fin k → R) × ℕ) :
    dimRel C p p := ⟨0, rfl⟩

lemma dimRel_symm {k : ℕ} (C : Matrix (Fin k) (Fin k) R) {p q : (Fin k → R) × ℕ}
    (h : dimRel C p q) : dimRel C q p := by
  rcases h with ⟨s, hs⟩; exact ⟨s, hs.symm⟩

lemma dimRel_trans {k : ℕ} (C : Matrix (Fin k) (Fin k) R) {p q r : (Fin k → R) × ℕ}
    (h1 : dimRel C p q) (h2 : dimRel C q r) : dimRel C p r := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  refine ⟨s1 + s2 + q.2, ?_⟩
  have h1' := congrArg (fun v => (C ^ (s2 + r.2)) *ᵥ v) hs1
  have h2' := congrArg (fun v => (C ^ (s1 + p.2)) *ᵥ v) hs2
  rw [Matrix.mulVec_mulVec, ← pow_add, Matrix.mulVec_mulVec, ← pow_add] at h1' h2'
  have e1 : s2 + r.2 + (s1 + q.2) = s1 + s2 + q.2 + r.2 := by omega
  have e2 : s2 + r.2 + (s1 + p.2) = s1 + p.2 + (s2 + r.2) := by omega
  have e3 : s1 + p.2 + (s2 + q.2) = s1 + s2 + q.2 + p.2 := by omega
  rw [← e1, h1', e2, h2', e3]

def dimSetoid {k : ℕ} (C : Matrix (Fin k) (Fin k) R) : Setoid ((Fin k → R) × ℕ) where
  r := dimRel C
  iseqv := ⟨dimRel_refl C, dimRel_symm C, dimRel_trans C⟩

/-- The direct-limit dimension module `𝒟_C = lim_{→} (R^k → R^k → ⋯)`. -/
def DimensionModule {k : ℕ} (C : Matrix (Fin k) (Fin k) R) : Type _ :=
  Quotient (dimSetoid C)

namespace DimensionModule

variable {k : ℕ} {C : Matrix (Fin k) (Fin k) R}

/-- Stage-`j` class `[v, j]` in `𝒟_C`. -/
def mk (C : Matrix (Fin k) (Fin k) R) (v : Fin k → R) (j : ℕ) : DimensionModule C :=
  Quotient.mk (dimSetoid C) (v, j)

lemma mk_eq_mk {v w : Fin k → R} {i j : ℕ} :
    mk C v i = mk C w j ↔ ∃ s : ℕ, (C ^ (s + j)) *ᵥ v = (C ^ (s + i)) *ᵥ w :=
  Quotient.eq (r := dimSetoid C)

lemma mk_shift (v : Fin k → R) (j : ℕ) : mk C (C *ᵥ v) (j + 1) = mk C v j := by
  rw [mk_eq_mk]; refine ⟨0, ?_⟩; simp [Matrix.mulVec_mulVec, pow_succ]

lemma mk_pow_shift (v : Fin k → R) (j d : ℕ) : mk C ((C ^ d) *ᵥ v) (j + d) = mk C v j := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ← add_assoc, mk_shift, ih]

lemma mk_zero_stage (j : ℕ) : mk C 0 j = mk C 0 0 := by
  rw [mk_eq_mk]; exact ⟨0, by simp⟩

instance instZero : Zero (DimensionModule C) := ⟨mk C 0 0⟩

instance instAdd : Add (DimensionModule C) :=
  ⟨fun x y => Quotient.liftOn₂ x y
    (fun p q => mk C ((C ^ q.2) *ᵥ p.1 + (C ^ p.2) *ᵥ q.1) (p.2 + q.2))
    (by
      rintro ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨w1, j1⟩ ⟨w2, j2⟩ ⟨s1, hs1⟩ ⟨s2, hs2⟩
      dsimp only at hs1 hs2
      rw [mk_eq_mk]
      refine ⟨s1 + s2, ?_⟩
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_add]
      have h1 : (C ^ (s1 + s2 + (j1 + j2) + i2)) *ᵥ v1 =
          (C ^ (s1 + s2 + (i1 + i2) + j2)) *ᵥ w1 := by
        have e1 : s1 + s2 + (j1 + j2) + i2 = (s2 + j2 + i2) + (s1 + j1) := by omega
        have e3 : s1 + s2 + (i1 + i2) + j2 = (s2 + j2 + i2) + (s1 + i1) := by omega
        calc (C ^ (s1 + s2 + (j1 + j2) + i2)) *ᵥ v1
            = (C ^ (s2 + j2 + i2) * C ^ (s1 + j1)) *ᵥ v1 := by rw [e1, pow_add]
          _ = (C ^ (s2 + j2 + i2)) *ᵥ ((C ^ (s1 + j1)) *ᵥ v1) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (C ^ (s2 + j2 + i2)) *ᵥ ((C ^ (s1 + i1)) *ᵥ w1) := by rw [hs1]
          _ = (C ^ (s2 + j2 + i2) * C ^ (s1 + i1)) *ᵥ w1 := Matrix.mulVec_mulVec _ _ _
          _ = (C ^ (s1 + s2 + (i1 + i2) + j2)) *ᵥ w1 := by rw [← pow_add, ← e3]
      have h2 : (C ^ (s1 + s2 + (j1 + j2) + i1)) *ᵥ v2 =
          (C ^ (s1 + s2 + (i1 + i2) + j1)) *ᵥ w2 := by
        have e2 : s1 + s2 + (j1 + j2) + i1 = (s1 + j1 + i1) + (s2 + j2) := by omega
        have e4 : s1 + s2 + (i1 + i2) + j1 = (s1 + j1 + i1) + (s2 + i2) := by omega
        calc (C ^ (s1 + s2 + (j1 + j2) + i1)) *ᵥ v2
            = (C ^ (s1 + j1 + i1) * C ^ (s2 + j2)) *ᵥ v2 := by rw [e2, pow_add]
          _ = (C ^ (s1 + j1 + i1)) *ᵥ ((C ^ (s2 + j2)) *ᵥ v2) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (C ^ (s1 + j1 + i1)) *ᵥ ((C ^ (s2 + i2)) *ᵥ w2) := by rw [hs2]
          _ = (C ^ (s1 + j1 + i1) * C ^ (s2 + i2)) *ᵥ w2 := Matrix.mulVec_mulVec _ _ _
          _ = (C ^ (s1 + s2 + (i1 + i2) + j1)) *ᵥ w2 := by rw [← pow_add, ← e4]
      rw [h1, h2])⟩

instance instNeg : Neg (DimensionModule C) :=
  ⟨fun x => Quotient.liftOn x (fun p => mk C (-p.1) p.2) (by
    rintro ⟨v, i⟩ ⟨w, j⟩ ⟨s, hs⟩
    dsimp only at hs
    rw [mk_eq_mk]
    exact ⟨s, by simp [Matrix.mulVec_neg, hs]⟩)⟩

lemma mk_add_mk (v w : Fin k → R) (i j : ℕ) :
    mk C v i + mk C w j = mk C ((C ^ j) *ᵥ v + (C ^ i) *ᵥ w) (i + j) := rfl

lemma mk_add_same (v w : Fin k → R) (j : ℕ) :
    mk C v j + mk C w j = mk C (v + w) j := by
  rw [mk_add_mk, ← Matrix.mulVec_add, mk_pow_shift]

lemma neg_mk (v : Fin k → R) (j : ℕ) : -(mk C v j) = mk C (-v) j := rfl

instance instAddCommGroup : AddCommGroup (DimensionModule C) where
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z fun ⟨v1, i1⟩ ⟨v2, i2⟩ ⟨v3, i3⟩ => ?_
    change mk C _ _ = mk C _ _
    rw [mk_eq_mk]; refine ⟨0, ?_⟩
    simp only [zero_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_add]
    have e1 : i1 + (i2 + i3) + (i3 + i2) = i1 + i2 + i3 + (i2 + i3) := by omega
    have e2 : i1 + (i2 + i3) + (i3 + i1) = i1 + i2 + i3 + (i1 + i3) := by omega
    have e3 : i1 + (i2 + i3) + (i1 + i2) = i1 + i2 + i3 + (i1 + i2) := by omega
    rw [e1, e2, e3, add_assoc]
  zero_add x := by
    refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
    change mk C ((C ^ j) *ᵥ 0 + (C ^ 0) *ᵥ v) (0 + j) = mk C v j
    simp
  add_zero x := by
    refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
    change mk C ((C ^ 0) *ᵥ v + (C ^ j) *ᵥ 0) (j + 0) = mk C v j
    simp
  add_comm x y := by
    refine Quotient.inductionOn₂ x y fun ⟨v, i⟩ ⟨w, j⟩ => ?_
    change mk C ((C ^ j) *ᵥ v + (C ^ i) *ᵥ w) (i + j) =
      mk C ((C ^ i) *ᵥ w + (C ^ j) *ᵥ v) (j + i)
    rw [add_comm i j, add_comm ((C ^ j) *ᵥ v)]
  neg_add_cancel x := by
    refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
    change -(mk C v j) + mk C v j = mk C 0 0
    rw [neg_mk, mk_add_same, neg_add_cancel, mk_zero_stage]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Action of `r * T^z` on `𝒟_C`: `r • t^n [v, j] = [r v, j + n]` and
`r • t^{-n} [v, j] = [r C^n v, j]`. -/
def monomialAct (z : ℤ) (r : R) (x : DimensionModule C) : DimensionModule C :=
  Quotient.liftOn x
    (fun p => match z with
      | Int.ofNat n => mk C (r • p.1) (p.2 + n)
      | Int.negSucc n => mk C (r • ((C ^ (n + 1)) *ᵥ p.1)) p.2)
    (by
      rintro ⟨v, i⟩ ⟨w, j⟩ ⟨s, hs⟩
      dsimp only at hs
      cases z with
      | ofNat n =>
        dsimp only
        rw [mk_eq_mk]
        refine ⟨s, ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 1
        have e1 : s + (j + n) = n + (s + j) := by omega
        have e2 : s + (i + n) = n + (s + i) := by omega
        calc (C ^ (s + (j + n))) *ᵥ v = (C ^ n * C ^ (s + j)) *ᵥ v := by rw [e1, pow_add]
          _ = (C ^ n) *ᵥ ((C ^ (s + j)) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (C ^ n) *ᵥ ((C ^ (s + i)) *ᵥ w) := by rw [hs]
          _ = (C ^ n * C ^ (s + i)) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = (C ^ (s + (i + n))) *ᵥ w := by rw [← pow_add, ← e2]
      | negSucc n =>
        dsimp only
        rw [mk_eq_mk]
        refine ⟨s, ?_⟩
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
        congr 1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, ← pow_add]
        have e1 : s + j + (n + 1) = (n + 1) + (s + j) := by omega
        have e2 : s + i + (n + 1) = (n + 1) + (s + i) := by omega
        calc (C ^ (s + j + (n + 1))) *ᵥ v = (C ^ (n + 1) * C ^ (s + j)) *ᵥ v := by rw [e1, pow_add]
          _ = (C ^ (n + 1)) *ᵥ ((C ^ (s + j)) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = (C ^ (n + 1)) *ᵥ ((C ^ (s + i)) *ᵥ w) := by rw [hs]
          _ = (C ^ (n + 1) * C ^ (s + i)) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = (C ^ (s + i + (n + 1))) *ᵥ w := by rw [← pow_add, ← e2])

lemma monomialAct_zero_coeff (z : ℤ) (x : DimensionModule C) : monomialAct z (0 : R) x = 0 := by
  refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
  cases z <;> simp [monomialAct, zero_smul, mk_zero_stage] <;> rfl

lemma monomialAct_add_coeff (z : ℤ) (r₁ r₂ : R) (x : DimensionModule C) :
    monomialAct z (r₁ + r₂) x = monomialAct z r₁ x + monomialAct z r₂ x := by
  refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
  cases z with
  | ofNat n =>
    change mk C ((r₁ + r₂) • v) (j + n) = mk C (r₁ • v) (j + n) + mk C (r₂ • v) (j + n)
    rw [mk_add_same, add_smul]
  | negSucc n =>
    change mk C ((r₁ + r₂) • ((C ^ (n + 1)) *ᵥ v)) j =
      mk C (r₁ • ((C ^ (n + 1)) *ᵥ v)) j + mk C (r₂ • ((C ^ (n + 1)) *ᵥ v)) j
    rw [mk_add_same, add_smul]

lemma monomialAct_add_elem (z : ℤ) (r : R) (x y : DimensionModule C) :
    monomialAct z r (x + y) = monomialAct z r x + monomialAct z r y := by
  refine Quotient.inductionOn₂ x y fun ⟨v, i⟩ ⟨w, j⟩ => ?_
  cases z with
  | ofNat n =>
    change mk C (r • ((C ^ j) *ᵥ v + (C ^ i) *ᵥ w)) (i + j + n) =
      mk C (r • v) (i + n) + mk C (r • w) (j + n)
    rw [mk_add_mk, mk_eq_mk]
    refine ⟨0, ?_⟩
    simp only [zero_add, smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← pow_add]
    congr 1 <;> congr 2 <;> congr 1 <;> omega
  | negSucc n =>
    change mk C (r • ((C ^ (n + 1)) *ᵥ ((C ^ j) *ᵥ v + (C ^ i) *ᵥ w))) (i + j) =
      mk C (r • ((C ^ (n + 1)) *ᵥ v)) i + mk C (r • ((C ^ (n + 1)) *ᵥ w)) j
    rw [mk_add_mk]
    congr 1
    simp only [Matrix.mulVec_add, smul_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
    congr 1 <;> congr 2 <;> congr 1 <;> omega

lemma monomialAct_mul (z₁ z₂ : ℤ) (r₁ r₂ : R) (x : DimensionModule C) :
    monomialAct (z₁ + z₂) (r₁ * r₂) x = monomialAct z₁ r₁ (monomialAct z₂ r₂ x) := by
  refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
  cases z₁ with
  | ofNat n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      change mk C ((r₁ * r₂) • v) (j + (n₁ + n₂)) = mk C (r₁ • (r₂ • v)) (j + n₂ + n₁)
      rw [mul_smul, show j + (n₁ + n₂) = j + n₂ + n₁ by omega]
    | negSucc n₂ =>
      by_cases h : n₂ + 1 ≤ n₁
      · have hz : (Int.ofNat n₁) + (Int.negSucc n₂) = Int.ofNat (n₁ - (n₂ + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hz]
        change mk C ((r₁ * r₂) • v) (j + (n₁ - (n₂ + 1))) =
          mk C (r₁ • (r₂ • ((C ^ (n₂ + 1)) *ᵥ v))) (j + n₁)
        rw [← mul_smul, ← Matrix.mulVec_smul,
          show j + n₁ = j + (n₁ - (n₂ + 1)) + (n₂ + 1) by omega, mk_pow_shift]
      · have hz : (Int.ofNat n₁) + (Int.negSucc n₂) = Int.negSucc (n₂ - n₁) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hz]
        change mk C ((r₁ * r₂) • ((C ^ (n₂ - n₁ + 1)) *ᵥ v)) j =
          mk C (r₁ • (r₂ • ((C ^ (n₂ + 1)) *ᵥ v))) (j + n₁)
        have hstep : r₁ • (r₂ • ((C ^ (n₂ + 1)) *ᵥ v)) =
            (C ^ n₁) *ᵥ ((r₁ * r₂) • ((C ^ (n₂ - n₁ + 1)) *ᵥ v)) := by
          rw [← mul_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add,
            show n₁ + (n₂ - n₁ + 1) = n₂ + 1 by omega]
        rw [hstep, mk_pow_shift]
  | negSucc n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      by_cases h : n₁ + 1 ≤ n₂
      · have hz : (Int.negSucc n₁) + (Int.ofNat n₂) = Int.ofNat (n₂ - (n₁ + 1)) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hz]
        change mk C ((r₁ * r₂) • v) (j + (n₂ - (n₁ + 1))) =
          mk C (r₁ • ((C ^ (n₁ + 1)) *ᵥ (r₂ • v))) (j + n₂)
        rw [Matrix.mulVec_smul, smul_comm r₁ r₂, ← mul_smul, mul_comm r₂ r₁,
          ← Matrix.mulVec_smul, show j + n₂ = j + (n₂ - (n₁ + 1)) + (n₁ + 1) by omega,
          mk_pow_shift]
      · have hz : (Int.negSucc n₁) + (Int.ofNat n₂) = Int.negSucc (n₁ - n₂) := by
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
        rw [hz]
        change mk C ((r₁ * r₂) • ((C ^ (n₁ - n₂ + 1)) *ᵥ v)) j =
          mk C (r₁ • ((C ^ (n₁ + 1)) *ᵥ (r₂ • v))) (j + n₂)
        have hstep : r₁ • ((C ^ (n₁ + 1)) *ᵥ (r₂ • v)) =
            (C ^ n₂) *ᵥ ((r₁ * r₂) • ((C ^ (n₁ - n₂ + 1)) *ᵥ v)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_comm r₁ r₂, ← mul_smul, mul_comm r₂ r₁,
            Matrix.mulVec_mulVec, ← pow_add, show n₂ + (n₁ - n₂ + 1) = n₁ + 1 by omega]
        rw [hstep, mk_pow_shift]
    | negSucc n₂ =>
      have hz : (Int.negSucc n₁) + (Int.negSucc n₂) = Int.negSucc (n₁ + n₂ + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [hz]
      change mk C ((r₁ * r₂) • ((C ^ (n₁ + n₂ + 2)) *ᵥ v)) j =
        mk C (r₁ • ((C ^ (n₁ + 1)) *ᵥ (r₂ • ((C ^ (n₂ + 1)) *ᵥ v)))) j
      rw [Matrix.mulVec_smul, smul_comm r₁ r₂, ← mul_smul, mul_comm r₂ r₁,
        Matrix.mulVec_mulVec, ← pow_add, show n₁ + 1 + (n₂ + 1) = n₁ + n₂ + 2 by omega]

/-- `R[T;T⁻¹]`-module structure on `𝒟_C`. -/
instance instSMulLaurent : SMul R[T;T⁻¹] (DimensionModule C) :=
  ⟨fun f x => f.coeff.sum (fun z r => monomialAct z r x)⟩

lemma smul_def (f : R[T;T⁻¹]) (x : DimensionModule C) :
    f • x = f.coeff.sum (fun z r => monomialAct z r x) := rfl

lemma single_smul (z : ℤ) (r : R) (x : DimensionModule C) :
    (AddMonoidAlgebra.single z r : R[T;T⁻¹]) • x = monomialAct z r x := by
  change (Finsupp.single z r).sum (fun z r => monomialAct z r x) = monomialAct z r x
  exact Finsupp.sum_single_index (monomialAct_zero_coeff z x)

lemma T_smul_mk (n : ℕ) (v : Fin k → R) (j : ℕ) :
    (T (n : ℤ) : R[T;T⁻¹]) • mk C v j = mk C v (j + n) := by
  change (AddMonoidAlgebra.single (n : ℤ) (1 : R) : R[T;T⁻¹]) • mk C v j = mk C v (j + n)
  rw [single_smul]
  change mk C ((1 : R) • v) (j + n) = mk C v (j + n)
  simp

lemma T_neg_one_smul_mk (v : Fin k → R) (j : ℕ) :
    (T (-1 : ℤ) : R[T;T⁻¹]) • mk C v j = mk C (C *ᵥ v) j := by
  change (AddMonoidAlgebra.single (-1 : ℤ) (1 : R) : R[T;T⁻¹]) • mk C v j = mk C (C *ᵥ v) j
  rw [single_smul]
  change mk C ((1 : R) • ((C ^ 1) *ᵥ v)) j = mk C (C *ᵥ v) j
  simp

lemma C_smul_mk (r : R) (v : Fin k → R) (j : ℕ) :
    (LaurentPolynomial.C r) • mk C v j = mk C (r • v) j := by
  change (AddMonoidAlgebra.single (0 : ℤ) r : R[T;T⁻¹]) • mk C v j = mk C (r • v) j
  rw [single_smul]
  change mk C (r • v) (j + 0) = mk C (r • v) j
  simp

instance instModuleLaurent : Module R[T;T⁻¹] (DimensionModule C) where
  one_smul x := by
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : R) : R[T;T⁻¹]) • x = x
    rw [single_smul]
    refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
    change mk C ((1 : R) • v) (j + 0) = mk C v j
    simp
  smul_zero f := by
    rw [smul_def, Finsupp.sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    cases z with
    | ofNat n =>
      change mk C (f.coeff (Int.ofNat n) • (0 : Fin k → R)) (0 + n) = mk C 0 0
      rw [smul_zero, mk_zero_stage]
    | negSucc n =>
      change mk C (f.coeff (Int.negSucc n) • ((C ^ (n + 1)) *ᵥ (0 : Fin k → R))) 0 = mk C 0 0
      rw [Matrix.mulVec_zero, smul_zero]
  smul_add f x y := by
    rw [smul_def, smul_def, smul_def, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => monomialAct_add_elem z (f.coeff z) x y
  zero_smul x := by
    rw [smul_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  add_smul f g x := by
    rw [smul_def, smul_def, smul_def, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun z => monomialAct_zero_coeff z x)
      (fun z r₁ r₂ => monomialAct_add_coeff z r₁ r₂ x)
  mul_smul f g x := by
    have hadd_smul : ∀ p q : R[T;T⁻¹], ∀ y : DimensionModule C, (p + q) • y = p • y + q • y :=
      fun p q y => by
        rw [smul_def, smul_def, smul_def, AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun z => monomialAct_zero_coeff z y)
          (fun z r₁ r₂ => monomialAct_add_coeff z r₁ r₂ y)
    have hsmul_add : ∀ p : R[T;T⁻¹], ∀ y₁ y₂ : DimensionModule C,
        p • (y₁ + y₂) = p • y₁ + p • y₂ := fun p y₁ y₂ => by
      rw [smul_def, smul_def, smul_def, Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => monomialAct_add_elem z (p.coeff z) y₁ y₂
    have hzero_smul : ∀ y : DimensionModule C, (0 : R[T;T⁻¹]) • y = 0 := fun y => by
      rw [smul_def, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, hzero_smul, hzero_smul]
    | add f₁ f₂ ih₁ ih₂ => rw [add_mul, hadd_smul, hadd_smul, ih₁, ih₂]
    | single z₁ r₁ =>
      induction g using AddMonoidAlgebra.induction_linear with
      | zero =>
        rw [mul_zero, hzero_smul]
        symm
        rw [smul_def, Finsupp.sum]
        refine Finset.sum_eq_zero fun z _ => ?_
        cases z with
        | ofNat n =>
          change mk C ((AddMonoidAlgebra.single z₁ r₁).coeff (Int.ofNat n) • (0 : Fin k → R)) (0 + n) = mk C 0 0
          rw [smul_zero, mk_zero_stage]
        | negSucc n =>
          change mk C ((AddMonoidAlgebra.single z₁ r₁).coeff (Int.negSucc n) • ((C ^ (n + 1)) *ᵥ (0 : Fin k → R))) 0 = mk C 0 0
          rw [Matrix.mulVec_zero, smul_zero]
      | add g₁ g₂ ih₁ ih₂ => rw [mul_add, hadd_smul, hadd_smul, hsmul_add, ih₁, ih₂]
      | single z₂ r₂ =>
        rw [AddMonoidAlgebra.single_mul_single, single_smul, single_smul, single_smul]
        exact monomialAct_mul z₁ z₂ r₁ r₂ x

lemma sum_mk_same {ι : Type*} (s : Finset ι) (f : ι → Fin k → R) (j : ℕ) :
    ∑ i ∈ s, mk C (f i) j = mk C (∑ i ∈ s, f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mk_zero_stage]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mk_add_same]

/-- Matrix representation of an `R[T;T⁻¹]`-linear map `𝒟_A → 𝒟_B` at stage 0. -/
lemma exists_matrix_of_linearMap {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (φ : DimensionModule A →ₗ[R[T;T⁻¹]] DimensionModule B) :
    ∃ (a : ℕ) (J : Matrix (Fin n) (Fin m) R),
      ∀ v : Fin m → R, φ (mk A v 0) = mk B (J *ᵥ v) a := by
  have hrep : ∀ i : Fin m, ∃ p : (Fin n → R) × ℕ, φ (mk A (Pi.single i 1) 0) = mk B p.1 p.2 := by
    intro i
    rcases Quotient.exists_rep (φ (mk A (Pi.single i 1) 0)) with ⟨p, hp⟩
    exact ⟨p, hp.symm⟩
  choose p hp using hrep
  let a : ℕ := Finset.univ.sup (fun i : Fin m => (p i).2)
  have ha : ∀ i : Fin m, (p i).2 ≤ a := fun i => Finset.le_sup (f := fun j : Fin m => (p j).2) (Finset.mem_univ i)
  let J : Matrix (Fin n) (Fin m) R :=
    Matrix.of (fun r i => ((B ^ (a - (p i).2)) *ᵥ (p i).1) r)
  refine ⟨a, J, fun v => ?_⟩
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : R) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hmk : mk A v 0 = ∑ i : Fin m, (LaurentPolynomial.C (v i)) • mk A (Pi.single i 1) 0 := by
    conv_lhs => rw [hv]
    rw [← sum_mk_same]
    refine Finset.sum_congr rfl fun i _ => (C_smul_mk (v i) (Pi.single i 1) 0).symm
  rw [hmk, map_sum]
  have hterm : ∀ i : Fin m, φ ((LaurentPolynomial.C (v i)) • mk A (Pi.single i 1) 0) =
      mk B (v i • (fun r => J r i)) a := by
    intro i
    rw [map_smul, hp i, C_smul_mk]
    have hshift : mk B (p i).1 (p i).2 = mk B ((B ^ (a - (p i).2)) *ᵥ (p i).1) a := by
      have h1 := mk_pow_shift (C := B) (p i).1 (p i).2 (a - (p i).2)
      rw [Nat.add_sub_cancel' (ha i)] at h1
      exact h1.symm
    calc mk B (v i • (p i).1) (p i).2
        = (LaurentPolynomial.C (v i)) • mk B (p i).1 (p i).2 := (C_smul_mk _ _ _).symm
      _ = (LaurentPolynomial.C (v i)) • mk B ((B ^ (a - (p i).2)) *ᵥ (p i).1) a := by rw [hshift]
      _ = mk B (v i • (fun r => J r i)) a := C_smul_mk _ _ _
  calc ∑ i : Fin m, φ ((LaurentPolynomial.C (v i)) • mk A (Pi.single i 1) 0)
      = ∑ i : Fin m, mk B (v i • (fun r => J r i)) a := Finset.sum_congr rfl fun i _ => hterm i
    _ = mk B (∑ i : Fin m, v i • (fun r => J r i)) a := sum_mk_same _ _ _
    _ = mk B (J *ᵥ v) a := by
        congr 1; ext r
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **Lemma 6.2 (`lem:graph-SE`)**: An `R[t, t⁻¹]`-module isomorphism `𝒟_A ≅ 𝒟_B` gives a shift
equivalence of `A` and `B` over `R`. -/
theorem lemma_6_2_shiftEquivalent_of_dimModule_equiv {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (e : DimensionModule A ≃ₗ[R[T;T⁻¹]] DimensionModule B) :
    ShiftEquivalent A B := by
  rcases exists_matrix_of_linearMap e.toLinearMap with ⟨a, J, hJ⟩
  rcases exists_matrix_of_linearMap e.symm.toLinearMap with ⟨b, H, hH⟩
  have hJA_eq : ∀ i : Fin m, ∃ k : ℕ, (B ^ k) *ᵥ ((J * A - B * J) *ᵥ Pi.single i 1) = 0 := by
    intro i
    have h1 : e.toLinearMap ((T (-1 : ℤ) : R[T;T⁻¹]) • mk A (Pi.single i 1) 0) =
        (T (-1 : ℤ) : R[T;T⁻¹]) • e.toLinearMap (mk A (Pi.single i 1) 0) :=
      e.toLinearMap.map_smul _ _
    rw [T_neg_one_smul_mk, hJ, hJ, T_neg_one_smul_mk, mk_eq_mk] at h1
    rcases h1 with ⟨s, hs⟩
    refine ⟨s + a, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec _ J A, ← Matrix.mulVec_mulVec _ B J]
    exact sub_eq_zero.mpr hs
  choose kJ hkJ using hJA_eq
  let k₁ : ℕ := Finset.univ.sup kJ
  have hJA : (B ^ k₁ * J) * A = B * (B ^ k₁ * J) := by
    ext r i
    have hle : kJ i ≤ k₁ := Finset.le_sup (Finset.mem_univ i)
    have h0 : (B ^ k₁) *ᵥ ((J * A - B * J) *ᵥ Pi.single i 1) = 0 := by
      rw [show k₁ = (k₁ - kJ i) + kJ i by omega, pow_add, ← Matrix.mulVec_mulVec, hkJ i,
        Matrix.mulVec_zero]
    have hcomm : B ^ k₁ * B = B * B ^ k₁ := by rw [← pow_succ, ← pow_succ']
    have hsub : ((B ^ k₁ * J) * A - B * (B ^ k₁ * J)) *ᵥ Pi.single i 1 = 0 := by
      calc ((B ^ k₁ * J) * A - B * (B ^ k₁ * J)) *ᵥ Pi.single i 1
          = (B ^ k₁ * (J * A - B * J)) *ᵥ Pi.single i 1 := by
              congr 1; symm; rw [Matrix.mul_sub, ← Matrix.mul_assoc (B ^ k₁), ← Matrix.mul_assoc (B ^ k₁), hcomm, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (B ^ k₁) *ᵥ ((J * A - B * J) *ᵥ Pi.single i 1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := h0
    have hr := congrFun hsub r
    have hr' : (B ^ k₁ * J * A) r i - (B * (B ^ k₁ * J)) r i = 0 := by
      simpa [Matrix.mulVec_single] using hr
    exact sub_eq_zero.mp hr'
  have hHB_eq : ∀ j : Fin n, ∃ k : ℕ, (A ^ k) *ᵥ ((H * B - A * H) *ᵥ Pi.single j 1) = 0 := by
    intro j
    have h1 : e.symm.toLinearMap ((T (-1 : ℤ) : R[T;T⁻¹]) • mk B (Pi.single j 1) 0) =
        (T (-1 : ℤ) : R[T;T⁻¹]) • e.symm.toLinearMap (mk B (Pi.single j 1) 0) :=
      e.symm.toLinearMap.map_smul _ _
    rw [T_neg_one_smul_mk, hH, hH, T_neg_one_smul_mk, mk_eq_mk] at h1
    rcases h1 with ⟨s, hs⟩
    refine ⟨s + b, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec _ H B, ← Matrix.mulVec_mulVec _ A H]
    exact sub_eq_zero.mpr hs
  choose kH hkH using hHB_eq
  let k₂ : ℕ := Finset.univ.sup kH
  have hHB : (A ^ k₂ * H) * B = A * (A ^ k₂ * H) := by
    ext r j
    have hle : kH j ≤ k₂ := Finset.le_sup (Finset.mem_univ j)
    have h0 : (A ^ k₂) *ᵥ ((H * B - A * H) *ᵥ Pi.single j 1) = 0 := by
      rw [show k₂ = (k₂ - kH j) + kH j by omega, pow_add, ← Matrix.mulVec_mulVec, hkH j,
        Matrix.mulVec_zero]
    have hcomm : A ^ k₂ * A = A * A ^ k₂ := by rw [← pow_succ, ← pow_succ']
    have hsub : ((A ^ k₂ * H) * B - A * (A ^ k₂ * H)) *ᵥ Pi.single j 1 = 0 := by
      calc ((A ^ k₂ * H) * B - A * (A ^ k₂ * H)) *ᵥ Pi.single j 1
          = (A ^ k₂ * (H * B - A * H)) *ᵥ Pi.single j 1 := by
              congr 1; symm; rw [Matrix.mul_sub, ← Matrix.mul_assoc (A ^ k₂), ← Matrix.mul_assoc (A ^ k₂), hcomm, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (A ^ k₂) *ᵥ ((H * B - A * H) *ᵥ Pi.single j 1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := h0
    have hr := congrFun hsub r
    have hr' : (A ^ k₂ * H * B) r j - (A * (A ^ k₂ * H)) r j = 0 := by
      simpa [Matrix.mulVec_single] using hr
    exact sub_eq_zero.mp hr'
  set J₁ := B ^ k₁ * J
  set a₁ := a + k₁
  set H₁ := A ^ k₂ * H
  set b₁ := b + k₂
  have hJ₁ : ∀ v : Fin m → R, e.toLinearMap (mk A v 0) = mk B (J₁ *ᵥ v) a₁ := by
    intro v; rw [hJ v, ← mk_pow_shift (C := B) (J *ᵥ v) a k₁, Matrix.mulVec_mulVec]
  have hH₁ : ∀ u : Fin n → R, e.symm.toLinearMap (mk B u 0) = mk A (H₁ *ᵥ u) b₁ := by
    intro u; rw [hH u, ← mk_pow_shift (C := A) (H *ᵥ u) b k₂, Matrix.mulVec_mulVec]
  have hHJ_eq : ∀ i : Fin m, ∃ s : ℕ, (A ^ s) *ᵥ ((H₁ * J₁ - A ^ (a₁ + b₁)) *ᵥ Pi.single i 1) = 0 := by
    intro i
    have h1 : e.symm.toLinearMap (e.toLinearMap (mk A (Pi.single i 1) 0)) = mk A (Pi.single i 1) 0 :=
      e.symm_apply_apply _
    rw [hJ₁] at h1
    have hshift : mk B (J₁ *ᵥ Pi.single i 1) a₁ = (T (a₁ : ℤ) : R[T;T⁻¹]) • mk B (J₁ *ᵥ Pi.single i 1) 0 := by
      rw [T_smul_mk, zero_add]
    rw [hshift, e.symm.toLinearMap.map_smul, hH₁, T_smul_mk, mk_eq_mk] at h1
    rcases h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [add_zero] at hs
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec _ H₁ J₁,
      Matrix.mulVec_mulVec _ (A ^ s) (A ^ (a₁ + b₁)), ← pow_add, show s + (a₁ + b₁) = s + (b₁ + a₁) by omega]
    exact sub_eq_zero.mpr hs
  have hJH_eq : ∀ j : Fin n, ∃ s : ℕ, (B ^ s) *ᵥ ((J₁ * H₁ - B ^ (a₁ + b₁)) *ᵥ Pi.single j 1) = 0 := by
    intro j
    have h1 : e.toLinearMap (e.symm.toLinearMap (mk B (Pi.single j 1) 0)) = mk B (Pi.single j 1) 0 :=
      e.apply_symm_apply _
    rw [hH₁] at h1
    have hshift : mk A (H₁ *ᵥ Pi.single j 1) b₁ = (T (b₁ : ℤ) : R[T;T⁻¹]) • mk A (H₁ *ᵥ Pi.single j 1) 0 := by
      rw [T_smul_mk, zero_add]
    rw [hshift, e.toLinearMap.map_smul, hJ₁, T_smul_mk, mk_eq_mk] at h1
    rcases h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    rw [add_zero] at hs
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec _ J₁ H₁,
      Matrix.mulVec_mulVec _ (B ^ s) (B ^ (a₁ + b₁)), ← pow_add]
    exact sub_eq_zero.mpr hs
  choose sA hsA using hHJ_eq
  choose sB hsB using hJH_eq
  let s : ℕ := max 1 (max (Finset.univ.sup sA) (Finset.univ.sup sB))
  have hs_pos : 1 ≤ s := le_max_left _ _
  have hHJ_pow : A ^ s * (H₁ * J₁) = A ^ (a₁ + b₁ + s) := by
    ext r i
    have hle : sA i ≤ s := le_trans (Finset.le_sup (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    have h0 : (A ^ s) *ᵥ ((H₁ * J₁ - A ^ (a₁ + b₁)) *ᵥ Pi.single i 1) = 0 := by
      rw [show s = (s - sA i) + sA i by omega, pow_add, ← Matrix.mulVec_mulVec, hsA i,
        Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, mul_sub, ← pow_add, add_comm s (a₁ + b₁)] at h0
    have hr := congrFun h0 r
    have hr' : (A ^ s * (H₁ * J₁) - A ^ (a₁ + b₁ + s)) r i = 0 := by
      simpa [Matrix.mulVec_single] using hr
    exact sub_eq_zero.mp hr'
  have hJH_pow : B ^ s * (J₁ * H₁) = B ^ (a₁ + b₁ + s) := by
    ext r j
    have hle : sB j ≤ s := le_trans (Finset.le_sup (Finset.mem_univ j))
      (le_trans (le_max_right _ _) (le_max_right _ _))
    have h0 : (B ^ s) *ᵥ ((J₁ * H₁ - B ^ (a₁ + b₁)) *ᵥ Pi.single j 1) = 0 := by
      rw [show s = (s - sB j) + sB j by omega, pow_add, ← Matrix.mulVec_mulVec, hsB j,
        Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, mul_sub, ← pow_add, add_comm s (a₁ + b₁)] at h0
    have hr := congrFun h0 r
    have hr' : (B ^ s * (J₁ * H₁) - B ^ (a₁ + b₁ + s)) r j = 0 := by
      simpa [Matrix.mulVec_single] using hr
    exact sub_eq_zero.mp hr'
  have hH₁Bpow : ∀ t, H₁ * B ^ t = A ^ t * H₁ := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hHB, ← Matrix.mul_assoc]
  refine ⟨a₁ + b₁ + s, by omega, H₁, B ^ s * J₁, ?_, ?_, ?_, ?_⟩
  · exact hHB.symm
  · calc (B ^ s * J₁) * A = B ^ s * (J₁ * A) := by rw [Matrix.mul_assoc]
      _ = B ^ s * (B * J₁) := by rw [hJA]
      _ = (B ^ s * B) * J₁ := by rw [← Matrix.mul_assoc]
      _ = (B * B ^ s) * J₁ := by rw [← pow_succ, ← pow_succ']
      _ = B * (B ^ s * J₁) := by rw [Matrix.mul_assoc]
  · calc H₁ * (B ^ s * J₁) = (H₁ * B ^ s) * J₁ := by rw [← Matrix.mul_assoc]
      _ = (A ^ s * H₁) * J₁ := by rw [hH₁Bpow s]
      _ = A ^ s * (H₁ * J₁) := by rw [Matrix.mul_assoc]
      _ = A ^ (a₁ + b₁ + s) := hHJ_pow
  · rw [Matrix.mul_assoc, hJH_pow]

/-- The Laurent presentation matrix `I - T • C` over `R[T;T⁻¹]`. -/
noncomputable def laurentPencil {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) R[T;T⁻¹] :=
  (1 : Matrix (Fin k) (Fin k) R[T;T⁻¹]) - (T (1 : ℤ) : R[T;T⁻¹]) • C.map LaurentPolynomial.C

/-- The Laurent cokernel `R[T;T⁻¹]^k / im(I - T C)`. -/
abbrev LaurentCoker {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :=
  (Fin k → R[T;T⁻¹]) ⧸ LinearMap.range (laurentPencil C).mulVecLin

private lemma laurentCoker_rel_step {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (v : Fin k → R) (j : ℕ) :
    (LinearMap.range (laurentPencil C).mulVecLin).mkQ
      ((T (j : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (v i))) =
    (LinearMap.range (laurentPencil C).mulVecLin).mkQ
      ((T ((j + 1 : ℕ) : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C ((C *ᵥ v) i))) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨(T (j : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (v i)), ?_⟩
  funext i
  simp only [Matrix.mulVecLin_apply, laurentPencil, Matrix.sub_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Matrix.map_apply]
  have hT : (T ((j + 1 : ℕ) : ℤ) : R[T;T⁻¹]) = T 1 * T (j : ℤ) := by
    rw [← LaurentPolynomial.T_add]; congr 1; omega
  rw [hT, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul]
  ring

private lemma laurentCoker_rel_pow {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (v : Fin k → R) (j d : ℕ) :
    (LinearMap.range (laurentPencil C).mulVecLin).mkQ
      ((T (j : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (v i))) =
    (LinearMap.range (laurentPencil C).mulVecLin).mkQ
      ((T ((j + d : ℕ) : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (((C ^ d) *ᵥ v) i))) := by
  induction d generalizing v j with
  | zero => simp
  | succ d ih =>
    rw [laurentCoker_rel_step C v j, ih (C *ᵥ v) (j + 1)]
    congr 2
    · congr 1; omega
    · ext i; rw [Matrix.mulVec_mulVec, pow_succ]

/-- Map from `DimensionModule C` to `LaurentCoker C`. -/
noncomputable def dimensionModuleToCoker {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    DimensionModule C → LaurentCoker C :=
  Quotient.lift (fun p : (Fin k → R) × ℕ =>
    (LinearMap.range (laurentPencil C).mulVecLin).mkQ
      ((T (p.2 : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (p.1 i))))
    (by
      rintro ⟨v, i⟩ ⟨w, j⟩ ⟨s, hs⟩
      dsimp only at hs
      rw [laurentCoker_rel_pow C v i (s + j), laurentCoker_rel_pow C w j (s + i), hs]
      congr 2; congr 1; omega)

private lemma dimensionModuleToCoker_mk {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (v : Fin k → R) (j : ℕ) :
    dimensionModuleToCoker C (mk C v j) =
      (LinearMap.range (laurentPencil C).mulVecLin).mkQ
        ((T (j : ℤ) : R[T;T⁻¹]) • (fun i => LaurentPolynomial.C (v i))) := rfl

private lemma dimensionModuleToCoker_zero {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    dimensionModuleToCoker C 0 = 0 := by
  change dimensionModuleToCoker C (mk C 0 0) = 0
  rw [dimensionModuleToCoker_mk]
  have h0 : (T ((0 : ℕ) : ℤ) : R[T;T⁻¹]) • (fun i : Fin k => LaurentPolynomial.C ((0 : Fin k → R) i)) = 0 := by
    funext _; simp
  rw [h0, map_zero]

private lemma dimensionModuleToCoker_add {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (x₁ x₂ : DimensionModule C) :
    dimensionModuleToCoker C (x₁ + x₂) =
      dimensionModuleToCoker C x₁ + dimensionModuleToCoker C x₂ := by
  refine Quotient.inductionOn₂ x₁ x₂ fun ⟨v, i⟩ ⟨w, j⟩ => ?_
  change dimensionModuleToCoker C (mk C ((C ^ j) *ᵥ v + (C ^ i) *ᵥ w) (i + j)) =
    dimensionModuleToCoker C (mk C v i) + dimensionModuleToCoker C (mk C w j)
  rw [dimensionModuleToCoker_mk, dimensionModuleToCoker_mk, dimensionModuleToCoker_mk]
  rw [laurentCoker_rel_pow C v i j, laurentCoker_rel_pow C w j i, ← map_add]
  congr 1; funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  rw [add_comm j i, mul_add]

private lemma dimensionModuleToCoker_mono {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (z : ℤ) (r : R) (x : DimensionModule C) :
    dimensionModuleToCoker C (monomialAct z r x) =
      (AddMonoidAlgebra.single z r : R[T;T⁻¹]) • dimensionModuleToCoker C x := by
  refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
  cases z with
  | ofNat n =>
    change dimensionModuleToCoker C (mk C (r • v) (j + n)) =
      (AddMonoidAlgebra.single (n : ℤ) r : R[T;T⁻¹]) • dimensionModuleToCoker C (mk C v j)
    rw [dimensionModuleToCoker_mk, dimensionModuleToCoker_mk, ← map_smul]
    congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, LaurentPolynomial.single_eq_C_mul_T]
    have hT : (T ((j + n : ℕ) : ℤ) : R[T;T⁻¹]) = T (n : ℤ) * T (j : ℤ) := by
      rw [← LaurentPolynomial.T_add]; congr 1; omega
    rw [hT]; ring
  | negSucc n =>
    change dimensionModuleToCoker C (mk C (r • ((C ^ (n + 1)) *ᵥ v)) j) =
      (AddMonoidAlgebra.single (Int.negSucc n) r : R[T;T⁻¹]) • dimensionModuleToCoker C (mk C v j)
    rw [dimensionModuleToCoker_mk, dimensionModuleToCoker_mk]
    rw [laurentCoker_rel_pow C v j (n + 1), ← map_smul]
    congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, LaurentPolynomial.single_eq_C_mul_T]
    have hT : (T (Int.negSucc n) : R[T;T⁻¹]) * T ((j + (n + 1) : ℕ) : ℤ) = T (j : ℤ) := by
      rw [← LaurentPolynomial.T_add]; congr 1
      simp only [Int.negSucc_eq]; omega
    calc (T (j : ℤ) : R[T;T⁻¹]) * (LaurentPolynomial.C r * LaurentPolynomial.C (((C ^ (n + 1)) *ᵥ v) i))
        = (T (Int.negSucc n) * T ((j + (n + 1) : ℕ) : ℤ)) *
            (LaurentPolynomial.C r * LaurentPolynomial.C (((C ^ (n + 1)) *ᵥ v) i)) := by rw [hT]
      _ = LaurentPolynomial.C r * T (Int.negSucc n) *
            (T ((j + (n + 1) : ℕ) : ℤ) * LaurentPolynomial.C (((C ^ (n + 1)) *ᵥ v) i)) := by ring

private lemma dimensionModuleToCoker_smul {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (f : R[T;T⁻¹]) (x : DimensionModule C) :
    dimensionModuleToCoker C (f • x) = f • dimensionModuleToCoker C x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, zero_smul, dimensionModuleToCoker_zero]
  | add f₁ f₂ ih₁ ih₂ => rw [add_smul, add_smul, dimensionModuleToCoker_add, ih₁, ih₂]
  | single z r => rw [single_smul]; exact dimensionModuleToCoker_mono C z r x

private lemma dimensionModuleToCoker_sum {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    {ι : Type} (s : Finset ι) (g : ι → DimensionModule C) :
    dimensionModuleToCoker C (∑ i ∈ s, g i) = ∑ i ∈ s, dimensionModuleToCoker C (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dimensionModuleToCoker_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dimensionModuleToCoker_add, ih]

/-- Linear map from `LaurentCoker C` to `DimensionModule C`. -/
noncomputable def cokerToDimensionModule {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    LaurentCoker C →ₗ[R[T;T⁻¹]] DimensionModule C :=
  let liftBack : (Fin k → R[T;T⁻¹]) →ₗ[R[T;T⁻¹]] DimensionModule C :=
    { toFun := fun v => ∑ i : Fin k, v i • mk C (Pi.single i 1) 0
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun f v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hker : LinearMap.range (laurentPencil C).mulVecLin ≤ LinearMap.ker liftBack := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i : Fin k, ((laurentPencil C) *ᵥ u) i • mk C (Pi.single i 1) 0 = 0
    have hP : ∀ i : Fin k, ((laurentPencil C) *ᵥ u) i = u i - (T (1 : ℤ) : R[T;T⁻¹]) *
        ∑ j : Fin k, LaurentPolynomial.C (C i j) * u j := by
      intro i
      have h1 : ((laurentPencil C) *ᵥ u) i =
          ((1 - (T (1 : ℤ) : R[T;T⁻¹]) • C.map LaurentPolynomial.C) *ᵥ u) i := rfl
      rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hP, sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    calc ∑ i : Fin k, u i • mk C (Pi.single i 1) 0
        = ∑ j : Fin k, u j • ((T (1 : ℤ) : R[T;T⁻¹]) • mk C (C *ᵥ Pi.single j 1) 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [show (T (1 : ℤ) : R[T;T⁻¹]) = T ((1 : ℕ) : ℤ) by rfl, T_smul_mk, zero_add, mk_shift]
      _ = ∑ j : Fin k, u j • ((T (1 : ℤ) : R[T;T⁻¹]) •
            ∑ i : Fin k, LaurentPolynomial.C (C i j) • mk C (Pi.single i 1) 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 2
            have hcol : C *ᵥ Pi.single j 1 = ∑ i : Fin k, C i j • Pi.single i (1 : R) := by
              ext r; simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hcol]
            rw [← sum_mk_same]
            refine Finset.sum_congr rfl fun i _ => (C_smul_mk (C i j) (Pi.single i 1) 0).symm
      _ = ∑ i : Fin k, ((T (1 : ℤ) : R[T;T⁻¹]) * ∑ j : Fin k, LaurentPolynomial.C (C i j) * u j) •
            mk C (Pi.single i 1) 0 := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_smul, ← mul_smul]
            congr 1; ring
  (LinearMap.range (laurentPencil C).mulVecLin).liftQ liftBack hker

private lemma cokerToDimensionModule_mkQ {k : ℕ} (C : Matrix (Fin k) (Fin k) R)
    (u : Fin k → R[T;T⁻¹]) :
    cokerToDimensionModule C ((LinearMap.range (laurentPencil C).mulVecLin).mkQ u) =
      ∑ i : Fin k, u i • mk C (Pi.single i 1) 0 := rfl

/-- Identification `𝒟_C ≃ₗ[R[T;T⁻¹]] coker_{R[T;T⁻¹]}(I - T C)`. -/
noncomputable def dimensionModuleEquivCoker {k : ℕ} (C : Matrix (Fin k) (Fin k) R) :
    DimensionModule C ≃ₗ[R[T;T⁻¹]] LaurentCoker C := by
  have hleft : Function.LeftInverse (cokerToDimensionModule C) (dimensionModuleToCoker C) := by
    intro x
    refine Quotient.inductionOn x fun ⟨v, j⟩ => ?_
    change cokerToDimensionModule C (dimensionModuleToCoker C (mk C v j)) = mk C v j
    rw [dimensionModuleToCoker_mk, cokerToDimensionModule_mkQ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    have hsum : ∑ i : Fin k, LaurentPolynomial.C (v i) • mk C (Pi.single i 1) 0 = mk C v 0 := by
      have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : R) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [← sum_mk_same]
      exact Finset.sum_congr rfl fun i _ => C_smul_mk (v i) (Pi.single i 1) 0
    rw [hsum, T_smul_mk, zero_add]
  have hright : Function.RightInverse (cokerToDimensionModule C) (dimensionModuleToCoker C) := by
    intro y
    refine Quotient.inductionOn y fun u => ?_
    change dimensionModuleToCoker C
      (cokerToDimensionModule C ((LinearMap.range (laurentPencil C).mulVecLin).mkQ u)) =
      (LinearMap.range (laurentPencil C).mulVecLin).mkQ u
    rw [cokerToDimensionModule_mkQ, dimensionModuleToCoker_sum]
    have hunit : ∀ i : Fin k,
        dimensionModuleToCoker C (u i • mk C (Pi.single i 1) 0) =
        (LinearMap.range (laurentPencil C).mulVecLin).mkQ (u i • Pi.single i (1 : R[T;T⁻¹])) := by
      intro i
      rw [dimensionModuleToCoker_smul, dimensionModuleToCoker_mk,
        Nat.cast_zero, LaurentPolynomial.T_zero, one_smul, ← map_smul]
      congr 1; funext r
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hri : r = i
      · subst hri; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hri, map_zero]
    simp_rw [hunit, ← map_sum]
    congr 1; funext r
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    · intro i _ hir
      rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hir), mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  exact (LinearEquiv.ofBijective (cokerToDimensionModule C)
    ⟨hright.injective, hleft.surjective⟩).symm

/-- Unimodular equivalence of `(I - T A) ⊕ I` and `(I - T B) ⊕ I` over `R[T;T⁻¹]` implies
shift equivalence of `A` and `B` over `R`. -/
theorem shiftEquivalent_of_laurent_unimodular {m n p q : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (hsz : m + p = n + q)
    (U V : (Matrix (Fin (m + p)) (Fin (m + p)) R[T;T⁻¹])ˣ)
    (hUV : U.val *
      ((Matrix.fromBlocks (laurentPencil A) 0 0 (1 : Matrix (Fin p) (Fin p) R[T;T⁻¹])).reindex
        finSumFinEquiv finSumFinEquiv) * V.val =
      ((Matrix.fromBlocks (laurentPencil B) 0 0 (1 : Matrix (Fin q) (Fin q) R[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr hsz.symm))
        (finSumFinEquiv.trans (finCongr hsz.symm)))) :
    ShiftEquivalent A B := by
  let A_pad : Matrix (Fin (m + p)) (Fin (m + p)) R :=
    (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin p) (Fin p) R)).reindex finSumFinEquiv finSumFinEquiv
  let B_pad : Matrix (Fin (n + q)) (Fin (n + q)) R :=
    (Matrix.fromBlocks B 0 0 (0 : Matrix (Fin q) (Fin q) R)).reindex finSumFinEquiv finSumFinEquiv
  let B_pad' : Matrix (Fin (m + p)) (Fin (m + p)) R := B_pad.reindex (finCongr hsz.symm) (finCongr hsz.symm)
  have hLA : laurentPencil A_pad =
      (Matrix.fromBlocks (laurentPencil A) 0 0 (1 : Matrix (Fin p) (Fin p) R[T;T⁻¹])).reindex
        finSumFinEquiv finSumFinEquiv := by
    ext i j
    simp only [laurentPencil, A_pad, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul]
    cases hi : finSumFinEquiv.symm i with
    | inl i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h; apply finSumFinEquiv.symm.injective; rw [hi, hj]
        simp [Matrix.fromBlocks_apply₁₁, hij, Matrix.one_apply]
      | inr j' =>
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
        simp [Matrix.fromBlocks_apply₁₂, hij]
    | inr i' =>
      cases hj : finSumFinEquiv.symm j with
      | inl j' =>
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
        simp [Matrix.fromBlocks_apply₂₁, hij]
      | inr j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h; apply finSumFinEquiv.symm.injective; rw [hi, hj]
        simp [Matrix.fromBlocks_apply₂₂, hij, Matrix.one_apply]
  have hLB : laurentPencil B_pad' =
      (Matrix.fromBlocks (laurentPencil B) 0 0 (1 : Matrix (Fin q) (Fin q) R[T;T⁻¹])).reindex
        (finSumFinEquiv.trans (finCongr hsz.symm))
        (finSumFinEquiv.trans (finCongr hsz.symm)) := by
    ext i j
    simp only [laurentPencil, B_pad', B_pad, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, smul_eq_mul,
      Equiv.symm_trans_apply]
    cases hi : finSumFinEquiv.symm ((finCongr hsz.symm).symm i) with
    | inl i' =>
      cases hj : finSumFinEquiv.symm ((finCongr hsz.symm).symm j) with
      | inl j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
          · intro h; subst h
            exact (finCongr hsz.symm).symm.injective (finSumFinEquiv.symm.injective (by rw [hi, hj]))
        simp [Matrix.fromBlocks_apply₁₁, hij, Matrix.one_apply]
      | inr j' =>
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; exact Sum.inl_ne_inr hj
        simp [Matrix.fromBlocks_apply₁₂, hij]
    | inr i' =>
      cases hj : finSumFinEquiv.symm ((finCongr hsz.symm).symm j) with
      | inl j' =>
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; exact Sum.inr_ne_inl hj
        simp [Matrix.fromBlocks_apply₂₁, hij]
      | inr j' =>
        have hij : (i = j) ↔ (i' = j') := by
          constructor
          · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
          · intro h; subst h
            exact (finCongr hsz.symm).symm.injective (finSumFinEquiv.symm.injective (by rw [hi, hj]))
        simp [Matrix.fromBlocks_apply₂₂, hij, Matrix.one_apply]
  rw [← hLA, ← hLB] at hUV
  let eU : (Fin (m + p) → R[T;T⁻¹]) ≃ₗ[R[T;T⁻¹]] (Fin (m + p) → R[T;T⁻¹]) :=
    LinearEquiv.ofLinearMap U.val.mulVecLin U.inv.mulVecLin
      (by apply LinearMap.ext; intro v; change U.val *ᵥ (U.inv *ᵥ v) = v; rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec])
      (by apply LinearMap.ext; intro v; change U.inv *ᵥ (U.val *ᵥ v) = v; rw [Matrix.mulVec_mulVec, U.inv_val, Matrix.one_mulVec])
  have hmap_range : Submodule.map eU.toLinearMap (LinearMap.range (laurentPencil A_pad).mulVecLin) =
      LinearMap.range (laurentPencil B_pad').mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨V.inv *ᵥ x, ?_⟩
      change (laurentPencil B_pad') *ᵥ (V.inv *ᵥ x) = U.val *ᵥ ((laurentPencil A_pad) *ᵥ x)
      rw [← hUV, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, V.val_inv, Matrix.mul_one]
    · rintro ⟨x, rfl⟩
      refine ⟨(laurentPencil A_pad) *ᵥ (V.val *ᵥ x), ⟨V.val *ᵥ x, rfl⟩, ?_⟩
      change U.val *ᵥ ((laurentPencil A_pad) *ᵥ (V.val *ᵥ x)) = (laurentPencil B_pad') *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUV]
  let eCoker : LaurentCoker A_pad ≃ₗ[R[T;T⁻¹]] LaurentCoker B_pad' :=
    Submodule.Quotient.equiv _ _ eU hmap_range
  let eDim : DimensionModule A_pad ≃ₗ[R[T;T⁻¹]] DimensionModule B_pad' :=
    (dimensionModuleEquivCoker A_pad).trans
      (eCoker.trans (dimensionModuleEquivCoker B_pad').symm)
  have hSE_pad : ShiftEquivalent A_pad B_pad' := lemma_6_2_shiftEquivalent_of_dimModule_equiv eDim
  have hA_pad : ShiftEquivalent A A_pad := (ElemStrongShiftEquivalent.zeroPad A).toShiftEquivalent
  have hB_pad : ShiftEquivalent B B_pad := (ElemStrongShiftEquivalent.zeroPad B).toShiftEquivalent
  have hB_re : ShiftEquivalent B_pad B_pad' :=
    (StrongShiftEquivalent.of_equiv (finCongr hsz.symm) B_pad).toShiftEquivalent
  exact hA_pad.trans (hSE_pad.trans (hB_pad.trans hB_re).symm)

end DimensionModule

end DimensionModule

/-! ### PID Shift Equivalence Theorem: Over `ℤ`, `ShiftEquivalent` implies `StrongShiftEquivalent` -/

section PIDStrongShiftEquiv

/-- Every square integer matrix is strongly shift equivalent over `ℤ` to an injective integer matrix
(i.e. with trivial kernel). -/
lemma exists_injective_strongShiftEquivalent_int :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ),
      ∃ (r : ℕ) (A' : Matrix (Fin r) (Fin r) ℤ),
        StrongShiftEquivalent A A' ∧ Function.Injective A'.mulVec := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro A
    by_cases hinj : Function.Injective A.mulVec
    · exact ⟨m, A, StrongShiftEquivalent.refl A, hinj⟩
    · let W : Submodule ℤ (Fin m → ℤ) := LinearMap.range A.mulVecLin
      rcases Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin m)) W with ⟨r, ⟨b⟩⟩
      let X : Matrix (Fin m) (Fin r) ℤ := Matrix.of (fun i j => (b j : Fin m → ℤ) i)
      let Y : Matrix (Fin r) (Fin m) ℤ :=
        Matrix.of (fun j i => b.repr ⟨A *ᵥ Pi.single i 1, ⟨Pi.single i 1, rfl⟩⟩ j)
      have hXY : A = X * Y := by
        ext i k
        simp only [X, Y, Matrix.mul_apply, Matrix.of_apply]
        have hrepr := congrArg (fun w : W => (w : Fin m → ℤ) i)
          (b.sum_repr ⟨A *ᵥ Pi.single k 1, ⟨Pi.single k 1, rfl⟩⟩)
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at hrepr
        calc A i k = (A *ᵥ Pi.single k 1) i := by simp [Matrix.mulVec_single]
          _ = ∑ x : Fin r, b.repr ⟨A *ᵥ Pi.single k 1, _⟩ x * (b x : Fin m → ℤ) i := hrepr.symm
          _ = ∑ x : Fin r, (b x : Fin m → ℤ) i * b.repr ⟨A *ᵥ Pi.single k 1, _⟩ x :=
              Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hr_lt : r < m := by
        let Aℚ : Matrix (Fin m) (Fin m) ℚ := A.map (Int.castRingHom ℚ)
        let Xℚ : Matrix (Fin m) (Fin r) ℚ := X.map (Int.castRingHom ℚ)
        have hAℚ_not_inj : ¬ Function.Injective Aℚ.mulVec := by
          intro h
          apply hinj
          intro u v huv
          have hq : Aℚ *ᵥ (fun i => (u i : ℚ)) = Aℚ *ᵥ (fun i => (v i : ℚ)) := by
            ext i
            have := congrFun huv i
            have hcast : ((A *ᵥ u) i : ℚ) = ((A *ᵥ v) i : ℚ) := congrArg Int.cast this
            simpa [Aℚ, Matrix.mulVec, dotProduct] using hcast
          have heq := h hq
          ext i; exact Int.cast_injective (congrFun heq i)
        have hXℚ_inj : Function.Injective Xℚ.mulVec := by
          intro u v huv
          have hsub : Xℚ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
          let D : ℕ := ∏ j : Fin r, (u j - v j).den
          have hDpos : 0 < D := Finset.prod_pos fun j _ => (u j - v j).pos
          let qn : Fin r → ℕ := fun j => D / (u j - v j).den
          let w : Fin r → ℤ := fun j => (u j - v j).num * (qn j : ℤ)
          have hw_cast : ∀ j : Fin r, (w j : ℚ) = (D : ℚ) * (u j - v j) := by
            intro j
            have hdvd : (u j - v j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
            have hmul : (qn j : ℚ) * ((u j - v j).den : ℚ) = (D : ℚ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd
            dsimp [w]
            have hnum : ((u j - v j).num : ℚ) = (u j - v j) * ((u j - v j).den : ℚ) := (Rat.mul_den_eq_num (u j - v j)).symm
            rw [Int.cast_mul, Int.cast_natCast, hnum]
            calc ((u j - v j) * ((u j - v j).den : ℚ)) * (qn j : ℚ)
                = (u j - v j) * ((qn j : ℚ) * ((u j - v j).den : ℚ)) := by ring
              _ = (D : ℚ) * (u j - v j) := by rw [hmul, mul_comm]
          have hXw0 : X *ᵥ w = 0 := by
            ext i
            apply Int.cast_injective (α := ℚ)
            have hq0 : (Xℚ *ᵥ (fun j => (w j : ℚ))) i = 0 := by
              have hfun : (fun j => (w j : ℚ)) = (D : ℚ) • (u - v) := by
                ext j; exact hw_cast j
              rw [hfun, Matrix.mulVec_smul, hsub, smul_zero]; rfl
            simpa [Xℚ, Matrix.mulVec, dotProduct] using hq0
          have hw0 : w = 0 := by
            have hcomb : ∑ j : Fin r, w j • b j = 0 := by
              apply Subtype.ext
              ext i
              have := congrFun hXw0 i
              simpa [X, Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply,
                mul_comm] using this
            have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent w hcomb
            ext j; exact h0 j
          ext j
          have hwj : (D : ℚ) * (u j - v j) = 0 := by rw [← hw_cast j, congrFun hw0 j]; simp
          have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
          exact sub_eq_zero.mp ((mul_eq_zero.mp hwj).resolve_left hDne)
        have hrange_le : LinearMap.range Xℚ.mulVecLin ≤ LinearMap.range Aℚ.mulVecLin := by
          rintro _ ⟨u, rfl⟩
          have hcol : ∀ j : Fin r, ∃ c : Fin m → ℤ, A *ᵥ c = fun i => X i j := by
            intro j
            rcases (b j).2 with ⟨c, hc⟩
            exact ⟨c, hc⟩
          choose c hc using hcol
          refine ⟨∑ j : Fin r, u j • (fun i => (c j i : ℚ)), ?_⟩
          rw [map_sum]
          ext i
          simp only [LinearMap.map_smul, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          have hcQ : ∀ j : Fin r, (Aℚ *ᵥ (fun k => (c j k : ℚ))) i = Xℚ i j := by
            intro j
            have := congrArg (Int.cast (R := ℚ)) (congrFun (hc j) i)
            simpa [Aℚ, Xℚ, Matrix.mulVec, dotProduct] using this
          simp_rw [hcQ]
          simp [Matrix.mulVec, dotProduct, mul_comm]
        have hr_le : r ≤ Module.finrank ℚ (LinearMap.range Aℚ.mulVecLin) := by
          have h1 : Module.finrank ℚ (LinearMap.range Xℚ.mulVecLin) = r := by
            rw [LinearMap.finrank_range_of_inj hXℚ_inj]
            simp
          rw [← h1]
          exact Submodule.finrank_mono hrange_le
        have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Aℚ.mulVecLin) := by
          rw [Module.finrank_pos_iff_exists_ne_zero]
          have hne : LinearMap.ker Aℚ.mulVecLin ≠ ⊥ := by
            intro hbot
            exact hAℚ_not_inj (LinearMap.ker_eq_bot.mp hbot)
          rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hvne⟩
          exact ⟨⟨v, hv⟩, fun h => hvne (congrArg Subtype.val h)⟩
        have hrank_null := LinearMap.finrank_range_add_finrank_ker Aℚ.mulVecLin
        simp only [Module.finrank_fin_fun] at hrank_null
        omega
      let A1 : Matrix (Fin r) (Fin r) ℤ := Y * X
      have hESSE : ElemStrongShiftEquivalent A A1 := ⟨X, Y, hXY, rfl⟩
      rcases ih r hr_lt A1 with ⟨r', A', hSSE, hA'inj⟩
      exact ⟨r', A', (StrongShiftEquivalent.single hESSE).trans hSSE, hA'inj⟩

/-- Over `ℤ`, shift equivalence of two injective matrices implies strong shift equivalence
(by induction on the lag `d ≥ 1`). -/
lemma strongShiftEquivalent_of_shiftEquivalent_injective_int :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ),
        Function.Injective A.mulVec → Function.Injective B.mulVec →
        (∃ (X : Matrix (Fin m) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin m) ℤ),
          A * X = X * B ∧ Y * A = B * Y ∧ X * Y = A ^ d ∧ Y * X = B ^ d) →
        StrongShiftEquivalent A B := by
  intro d
  induction d with
  | zero => intro hd; omega
  | succ d ih =>
    intro _ m n A B hAinj hBinj hSE
    rcases hSE with ⟨X, Y, hAX, hYA, hXY, hYX⟩
    by_cases hd0 : d = 0
    · subst hd0
      exact StrongShiftEquivalent.single ⟨X, Y, by simpa using hXY.symm, by simpa using hYX.symm⟩
    · have hd1 : 1 ≤ d := by omega
      let U : Submodule ℤ (Fin m → ℤ) := LinearMap.range A.mulVecLin ⊔ LinearMap.range X.mulVecLin
      rcases Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ (Fin m)) U with ⟨r, ⟨b⟩⟩
      let IU : Matrix (Fin m) (Fin r) ℤ := Matrix.of (fun i j => (b j : Fin m → ℤ) i)
      let Abar : Matrix (Fin r) (Fin m) ℤ :=
        Matrix.of (fun j i => b.repr ⟨A *ᵥ Pi.single i 1,
          Submodule.mem_sup_left ⟨Pi.single i 1, rfl⟩⟩ j)
      let X₁ : Matrix (Fin r) (Fin n) ℤ :=
        Matrix.of (fun j i => b.repr ⟨X *ᵥ Pi.single i 1,
          Submodule.mem_sup_right ⟨Pi.single i 1, rfl⟩⟩ j)
      have hIU_inj : Function.Injective IU.mulVec := by
        intro u v huv
        have hsub : IU *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
        have hcomb : ∑ j : Fin r, (u j - v j) • b j = 0 := by
          apply Subtype.ext; ext i
          have := congrFun hsub i
          simpa [IU, Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply,
            mul_comm] using this
        have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (u - v) hcomb
        ext j; exact sub_eq_zero.mp (h0 j)
      have hIU_Abar : IU * Abar = A := by
        ext i k
        simp only [IU, Abar, Matrix.mul_apply, Matrix.of_apply]
        have hrepr := congrArg (fun w : U => (w : Fin m → ℤ) i)
          (b.sum_repr ⟨A *ᵥ Pi.single k 1, Submodule.mem_sup_left ⟨Pi.single k 1, rfl⟩⟩)
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at hrepr
        calc ∑ x : Fin r, (b x : Fin m → ℤ) i * b.repr _ x
            = ∑ x : Fin r, b.repr _ x * (b x : Fin m → ℤ) i :=
                Finset.sum_congr rfl fun x _ => mul_comm _ _
          _ = (A *ᵥ Pi.single k 1) i := hrepr
          _ = A i k := by simp [Matrix.mulVec_single]
      have hIU_X₁ : IU * X₁ = X := by
        ext i k
        simp only [IU, X₁, Matrix.mul_apply, Matrix.of_apply]
        have hrepr := congrArg (fun w : U => (w : Fin m → ℤ) i)
          (b.sum_repr ⟨X *ᵥ Pi.single k 1, Submodule.mem_sup_right ⟨Pi.single k 1, rfl⟩⟩)
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at hrepr
        calc ∑ x : Fin r, (b x : Fin m → ℤ) i * b.repr _ x
            = ∑ x : Fin r, b.repr _ x * (b x : Fin m → ℤ) i :=
                Finset.sum_congr rfl fun x _ => mul_comm _ _
          _ = (X *ᵥ Pi.single k 1) i := hrepr
          _ = X i k := by simp [Matrix.mulVec_single]
      let A₁ : Matrix (Fin r) (Fin r) ℤ := Abar * IU
      have hESSE : ElemStrongShiftEquivalent A A₁ := ⟨IU, Abar, hIU_Abar.symm, rfl⟩
      have hIU_A₁ : IU * A₁ = A * IU := by
        dsimp [A₁]; rw [← Matrix.mul_assoc, hIU_Abar]
      have hA₁_inj : Function.Injective A₁.mulVec := by
        intro u v huv
        apply hIU_inj
        apply hAinj
        calc A *ᵥ (IU *ᵥ u) = (A * IU) *ᵥ u := Matrix.mulVec_mulVec _ _ _
          _ = (IU * A₁) *ᵥ u := by rw [← hIU_A₁]
          _ = IU *ᵥ (A₁ *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = IU *ᵥ (A₁ *ᵥ v) := by rw [huv]
          _ = (IU * A₁) *ᵥ v := Matrix.mulVec_mulVec _ _ _
          _ = (A * IU) *ᵥ v := by rw [hIU_A₁]
          _ = A *ᵥ (IU *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      have hcolY : ∀ j : Fin r, ∃ w : Fin n → ℤ, B *ᵥ w = Y *ᵥ (b j : Fin m → ℤ) := by
        intro j
        rcases Submodule.mem_sup.mp (b j).2 with ⟨u₁, ⟨w₁, hw₁⟩, u₂, ⟨w₂, hw₂⟩, hsum⟩
        refine ⟨Y *ᵥ w₁ + (B ^ d) *ᵥ w₂, ?_⟩
        rw [← hsum, ← hw₁, ← hw₂]
        change B *ᵥ (Y *ᵥ w₁ + (B ^ d) *ᵥ w₂) = Y *ᵥ (A *ᵥ w₁ + X *ᵥ w₂)
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hYA, ← pow_succ', hYX]
      choose wY hwY using hcolY
      let Y₁ : Matrix (Fin n) (Fin r) ℤ := Matrix.of (fun i j => wY j i)
      have hBY₁ : B * Y₁ = Y * IU := by
        ext i j
        have hj := congrFun (hwY j) i
        have hL : (B * Y₁) i j = (B *ᵥ wY j) i := by
          simp [Y₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hR : (Y * IU) i j = (Y *ᵥ (b j : Fin m → ℤ)) i := by
          simp [IU, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hL, hR, hj]
      have left_cancel_mat : ∀ {a b c : ℕ} {M : Matrix (Fin a) (Fin b) ℤ}
          (hM : Function.Injective M.mulVec) {P Q : Matrix (Fin b) (Fin c) ℤ},
          M * P = M * Q → P = Q := by
        intro a b c M hM P Q hPQ
        ext i j
        have hcol : M *ᵥ (fun k => P k j) = M *ᵥ (fun k => Q k j) := by
          ext r
          have := congrFun (congrFun hPQ r) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        exact congrFun (hM hcol) i
      have hA₁X₁ : A₁ * X₁ = X₁ * B := by
        apply left_cancel_mat hIU_inj
        calc IU * (A₁ * X₁) = (IU * A₁) * X₁ := (Matrix.mul_assoc IU A₁ X₁).symm
          _ = (A * IU) * X₁ := by rw [hIU_A₁]
          _ = A * (IU * X₁) := Matrix.mul_assoc A IU X₁
          _ = A * X := by rw [hIU_X₁]
          _ = X * B := hAX
          _ = (IU * X₁) * B := by rw [hIU_X₁]
          _ = IU * (X₁ * B) := Matrix.mul_assoc IU X₁ B
      have hY₁A₁ : Y₁ * A₁ = B * Y₁ := by
        apply left_cancel_mat hBinj
        calc B * (Y₁ * A₁) = (B * Y₁) * A₁ := (Matrix.mul_assoc B Y₁ A₁).symm
          _ = (Y * IU) * A₁ := by rw [hBY₁]
          _ = Y * (IU * A₁) := Matrix.mul_assoc Y IU A₁
          _ = Y * (A * IU) := by rw [hIU_A₁]
          _ = (Y * A) * IU := (Matrix.mul_assoc Y A IU).symm
          _ = (B * Y) * IU := by rw [hYA]
          _ = B * (Y * IU) := Matrix.mul_assoc B Y IU
          _ = B * (B * Y₁) := by rw [hBY₁]
      have hY₁X₁ : Y₁ * X₁ = B ^ d := by
        apply left_cancel_mat hBinj
        calc B * (Y₁ * X₁) = (B * Y₁) * X₁ := (Matrix.mul_assoc B Y₁ X₁).symm
          _ = (Y * IU) * X₁ := by rw [hBY₁]
          _ = Y * (IU * X₁) := Matrix.mul_assoc Y IU X₁
          _ = Y * X := by rw [hIU_X₁]
          _ = B ^ (d + 1) := hYX
          _ = B * B ^ d := pow_succ' B d
      have hIU_A₁pow : ∀ t, IU * A₁ ^ t = A ^ t * IU := by
        intro t; induction t with
        | zero => simp
        | succ t ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
            hIU_A₁, ← Matrix.mul_assoc]
      have hX₁Y₁ : X₁ * Y₁ = A₁ ^ d := by
        apply left_cancel_mat hA₁_inj
        apply left_cancel_mat hIU_inj
        calc IU * (A₁ * (X₁ * Y₁)) = IU * ((A₁ * X₁) * Y₁) := by rw [Matrix.mul_assoc A₁ X₁ Y₁]
          _ = IU * ((X₁ * B) * Y₁) := by rw [hA₁X₁]
          _ = (IU * X₁) * (B * Y₁) := by simp [Matrix.mul_assoc]
          _ = X * (Y * IU) := by rw [hIU_X₁, hBY₁]
          _ = (X * Y) * IU := (Matrix.mul_assoc X Y IU).symm
          _ = A ^ (d + 1) * IU := by rw [hXY]
          _ = IU * A₁ ^ (d + 1) := (hIU_A₁pow (d + 1)).symm
          _ = IU * (A₁ * A₁ ^ d) := by rw [pow_succ']
      exact (StrongShiftEquivalent.single hESSE).trans
        (ih hd1 A₁ B hA₁_inj hBinj ⟨X₁, Y₁, hA₁X₁, hY₁A₁, hX₁Y₁, hY₁X₁⟩)

/-- **PID Shift Equivalence Theorem**: Over `ℤ`, shift equivalence implies strong shift
equivalence. -/
theorem strongShiftEquivalent_of_shiftEquivalent_int {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (h : ShiftEquivalent A B) : StrongShiftEquivalent A B := by
  rcases exists_injective_strongShiftEquivalent_int A with ⟨m', A', hAA', hA'inj⟩
  rcases exists_injective_strongShiftEquivalent_int B with ⟨n', B', hBB', hB'inj⟩
  have hSE' : ShiftEquivalent A' B' :=
    hAA'.symm.toShiftEquivalent.trans (h.trans hBB'.toShiftEquivalent)
  rcases hSE' with ⟨d, hd, X, Y, h1, h2, h3, h4⟩
  have hSSE' : StrongShiftEquivalent A' B' :=
    strongShiftEquivalent_of_shiftEquivalent_injective_int d hd A' B' hA'inj hB'inj ⟨X, Y, h1, h2, h3, h4⟩
  exact hAA'.trans (hSSE'.trans hBB'.symm)

/-- Corollary: when `B ∈ M_l(ℤ)` has `ρ = 1`, `B` is strongly shift equivalent over `ℤ` to `(1)`. -/
theorem int_rho_eq_one_strongShiftEquivalent_one {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ)
    (hdom : HasDominantSimplePositiveEigenvalueInt B 1) :
    StrongShiftEquivalent B (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
  strongShiftEquivalent_of_shiftEquivalent_int (int_rho_eq_one_shiftEquivalent_one B hdom)

end PIDStrongShiftEquiv

end GeneralizedSpectralConjecture
