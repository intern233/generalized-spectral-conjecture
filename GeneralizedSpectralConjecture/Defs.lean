import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Real.Basic

/-!
# Core Definitions for the Generalized Spectral Conjecture

This module defines the fundamental notions from Section 1 of the manuscript:
* Primitive matrices over a unital real subring `S : Subring ℝ`.
* Shift equivalence (`ShiftEquivalent`) and strong shift equivalence (`StrongShiftEquivalent`)
  over an arbitrary commutative ring `R`.
* Reversed characteristic polynomial `revCharPoly B = det (I - t B)` and power traces `tracePow B n`.
* The Perron dominance condition (`HasDominantSimplePositiveEigenvalue`) over `ℂ`.
* The trace conditions for dense subrings (`DenseTraceCondition`) and for `ℤ` (`IntegerTraceCondition`).
-/

namespace GeneralizedSpectralConjecture

open Matrix Polynomial
open scoped BigOperators

/-- A finite square matrix over a unital real subring `S ⊆ ℝ` is primitive if it has
positive order, nonnegative entries, and some positive power with strictly positive entries. -/
def IsPrimitive {S : Subring ℝ} {n : ℕ} (A : Matrix (Fin n) (Fin n) S) : Prop :=
  0 < n ∧
    (∀ i j, (0 : ℝ) ≤ (A i j : ℝ)) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j, (0 : ℝ) < ((A ^ m) i j : ℝ)

/-- Primitive integer matrix (specialization of `IsPrimitive` to `ℤ`). -/
def IsPrimitiveInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  0 < n ∧
    (∀ i j, (0 : ℤ) ≤ A i j) ∧
    ∃ m : ℕ, 1 ≤ m ∧ ∀ i j, (0 : ℤ) < (A ^ m) i j

/-- Shift equivalence over a commutative ring `R`: there exist `d ≥ 1` and rectangular
matrices `X, Y` over `R` such that `A X = X B`, `Y A = B Y`, `X Y = A^d`, `Y X = B^d`. -/
def ShiftEquivalent {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧
    ∃ (X : Matrix (Fin m) (Fin n) R) (Y : Matrix (Fin n) (Fin m) R),
      A * X = X * B ∧ Y * A = B * Y ∧ X * Y = A ^ d ∧ Y * X = B ^ d

/-- Elementary strong shift equivalence over `R`: `A = M N` and `B = N M`. -/
def ElemStrongShiftEquivalent {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ (M : Matrix (Fin m) (Fin n) R) (N : Matrix (Fin n) (Fin m) R),
    A = M * N ∧ B = N * M

/-- Elementary strong shift equivalence over nonnegative integers (`ℤ≥0`). -/
def ElemStrongShiftEquivalentNonnegInt {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ (M : Matrix (Fin m) (Fin n) ℤ) (N : Matrix (Fin n) (Fin m) ℤ),
    (∀ i j, 0 ≤ M i j) ∧ (∀ i j, 0 ≤ N i j) ∧ A = M * N ∧ B = N * M

/-- Bundled square matrices over `R` of arbitrary finite size. -/
abbrev SquareMatrix (R : Type*) := Σ n : ℕ, Matrix (Fin n) (Fin n) R

/-- Strong shift equivalence over `R`: reflexive-transitive closure of elementary strong
shift equivalences, allowing matrix size changes. -/
def StrongShiftEquivalent {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) : Prop :=
  Relation.ReflTransGen
    (fun (P Q : SquareMatrix R) => ElemStrongShiftEquivalent P.2 Q.2)
    ⟨m, A⟩ ⟨n, B⟩

/-- Reversed characteristic polynomial `p(t) = det(I - t B)`. -/
noncomputable def revCharPoly {R : Type*} [CommRing R] {l : ℕ}
    (B : Matrix (Fin l) (Fin l) R) : Polynomial R :=
  ((1 : Matrix (Fin l) (Fin l) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • B.map Polynomial.C).det

/-- The `n`-th power trace `T_n = tr(B^n)`. -/
def tracePow {R : Type*} [CommRing R] {l : ℕ}
    (B : Matrix (Fin l) (Fin l) R) (n : ℕ) : R :=
  (B ^ n).trace

/-- Embedding a matrix over `S : Subring ℝ` into `ℂ`. -/
def toComplexMatrix {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) : Matrix (Fin l) (Fin l) ℂ :=
  B.map (Complex.ofRealHom.comp S.subtype)

/-- Embedding an integer matrix into `ℂ`. -/
def intToComplexMatrix {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) : Matrix (Fin l) (Fin l) ℂ :=
  B.map (Int.castRingHom ℂ)

/-- `B` has a simple positive eigenvalue `ρ` whose modulus strictly exceeds that of
every other eigenvalue (in the multiset of complex eigenvalues `charpoly.roots`). -/
noncomputable def HasDominantSimplePositiveEigenvalue {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    (toComplexMatrix B).charpoly.roots.count (ρ : ℂ) = 1 ∧
    ∀ μ ∈ (toComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ < ρ

/-- `HasDominantSimplePositiveEigenvalue` specialized to integer matrices. -/
noncomputable def HasDominantSimplePositiveEigenvalueInt {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℤ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    (intToComplexMatrix B).charpoly.roots.count (ρ : ℂ) = 1 ∧
    ∀ μ ∈ (intToComplexMatrix B).charpoly.roots, μ ≠ (ρ : ℂ) → ‖μ‖ < ρ

/-- Trace condition for a non-integer (dense) unital subring `S ⊆ ℝ`:
`T_n ≥ 0` for all `n ≥ 1`, and `T_n > 0 → T_{m n} > 0` for all `m, n ≥ 1`. -/
def DenseTraceCondition {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (0 : ℝ) ≤ ((tracePow B n : S) : ℝ)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (0 : ℝ) < ((tracePow B n : S) : ℝ) → (0 : ℝ) < ((tracePow B (m * n) : S) : ℝ))

/-- Integral net-trace (Möbius) condition for `B ∈ M_l(ℤ)`:
`∑_{e ∣ n} μ(n/e) T_e ≥ 0` for all `n ≥ 1`. -/
def IntegerTraceCondition {l : ℕ} (B : Matrix (Fin l) (Fin l) ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (0 : ℤ) ≤ ∑ e ∈ n.divisors, ArithmeticFunction.moebius (n / e) * tracePow B e

/-- Integral net-trace condition stated directly for `B` over a subring `S : Subring ℝ`. -/
def SubringIntegerTraceCondition {S : Subring ℝ} {l : ℕ}
    (B : Matrix (Fin l) (Fin l) S) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (0 : ℝ) ≤ ∑ e ∈ n.divisors,
      (ArithmeticFunction.moebius (n / e) : ℝ) * ((tracePow B e : S) : ℝ)

/-! ### Basic equivalence-relation properties of `ShiftEquivalent` and `StrongShiftEquivalent` -/

lemma ShiftEquivalent.refl {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : ShiftEquivalent A A :=
  ⟨1, le_rfl, 1, A, by simp, by simp, by simp, by simp⟩

lemma ShiftEquivalent.symm {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ShiftEquivalent A B) : ShiftEquivalent B A := by
  rcases h with ⟨d, hd, X, Y, hAX, hYA, hXY, hYX⟩
  exact ⟨d, hd, Y, X, hYA.symm, hAX.symm, hYX, hXY⟩

lemma ShiftEquivalent.trans {R : Type*} [CommRing R] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin k) (Fin k) R}
    (h1 : ShiftEquivalent A B) (h2 : ShiftEquivalent B C) : ShiftEquivalent A C := by
  rcases h1 with ⟨d1, hd1, X1, Y1, hAX1, hY1A, hX1Y1, hY1X1⟩
  rcases h2 with ⟨d2, hd2, X2, Y2, hBX2, hY2B, hX2Y2, hY2X2⟩
  refine ⟨d1 + d2, by omega, X1 * X2, Y2 * Y1, ?_, ?_, ?_, ?_⟩
  · calc A * (X1 * X2) = (A * X1) * X2 := by rw [Matrix.mul_assoc]
      _ = (X1 * B) * X2 := by rw [hAX1]
      _ = X1 * (B * X2) := by rw [Matrix.mul_assoc]
      _ = X1 * (X2 * C) := by rw [hBX2]
      _ = (X1 * X2) * C := by rw [Matrix.mul_assoc]
  · calc (Y2 * Y1) * A = Y2 * (Y1 * A) := by rw [Matrix.mul_assoc]
      _ = Y2 * (B * Y1) := by rw [hY1A]
      _ = (Y2 * B) * Y1 := by rw [Matrix.mul_assoc]
      _ = (C * Y2) * Y1 := by rw [hY2B]
      _ = C * (Y2 * Y1) := by rw [Matrix.mul_assoc]
  · have hAX1pow : ∀ r, A ^ r * X1 = X1 * B ^ r := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ, Matrix.mul_assoc, hAX1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    calc (X1 * X2) * (Y2 * Y1) = X1 * (X2 * Y2) * Y1 := by simp [Matrix.mul_assoc]
      _ = X1 * B ^ d2 * Y1 := by rw [hX2Y2]
      _ = (A ^ d2 * X1) * Y1 := by rw [hAX1pow d2]
      _ = A ^ d2 * (X1 * Y1) := by rw [Matrix.mul_assoc]
      _ = A ^ d2 * A ^ d1 := by rw [hX1Y1]
      _ = A ^ (d1 + d2) := by rw [← pow_add, add_comm]
  · have hY2Bpow : ∀ r, Y2 * B ^ r = C ^ r * Y2 := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hY2B, ← Matrix.mul_assoc]
    calc (Y2 * Y1) * (X1 * X2) = Y2 * (Y1 * X1) * X2 := by simp [Matrix.mul_assoc]
      _ = Y2 * B ^ d1 * X2 := by rw [hY1X1]
      _ = (C ^ d1 * Y2) * X2 := by rw [hY2Bpow d1]
      _ = C ^ d1 * (Y2 * X2) := by rw [Matrix.mul_assoc]
      _ = C ^ d1 * C ^ d2 := by rw [hY2X2]
      _ = C ^ (d1 + d2) := by rw [← pow_add]

lemma ElemStrongShiftEquivalent.symm {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ElemStrongShiftEquivalent A B) : ElemStrongShiftEquivalent B A := by
  rcases h with ⟨M, N, hA, hB⟩
  exact ⟨N, M, hB, hA⟩

lemma ElemStrongShiftEquivalent.toShiftEquivalent {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ElemStrongShiftEquivalent A B) : ShiftEquivalent A B := by
  rcases h with ⟨M, N, hA, hB⟩
  refine ⟨1, le_rfl, M, N, ?_, ?_, ?_, ?_⟩
  · rw [hA, hB, Matrix.mul_assoc]
  · rw [hA, hB, Matrix.mul_assoc]
  · rw [pow_one, hA]
  · rw [pow_one, hB]

lemma StrongShiftEquivalent.refl {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : StrongShiftEquivalent A A :=
  Relation.ReflTransGen.refl

lemma StrongShiftEquivalent.single {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ElemStrongShiftEquivalent A B) : StrongShiftEquivalent A B :=
  Relation.ReflTransGen.single h

lemma StrongShiftEquivalent.trans {R : Type*} [CommRing R] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    {C : Matrix (Fin k) (Fin k) R}
    (h1 : StrongShiftEquivalent A B) (h2 : StrongShiftEquivalent B C) :
    StrongShiftEquivalent A C :=
  Relation.ReflTransGen.trans h1 h2

lemma StrongShiftEquivalent.symm {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : StrongShiftEquivalent A B) : StrongShiftEquivalent B A := by
  have hsym : ∀ {P Q : SquareMatrix R},
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2) P Q →
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2) Q P := by
    intro P Q hPQ
    induction hPQ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih
  exact hsym h

lemma StrongShiftEquivalent.toShiftEquivalent {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : StrongShiftEquivalent A B) : ShiftEquivalent A B := by
  have haux : ∀ {P Q : SquareMatrix R},
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2) P Q →
      ShiftEquivalent P.2 Q.2 := by
    intro P Q hPQ
    induction hPQ with
    | refl => exact ShiftEquivalent.refl _
    | tail _ hstep ih => exact ih.trans hstep.toShiftEquivalent
  exact haux h

lemma ShiftEquivalent.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ShiftEquivalent A B) : ShiftEquivalent (A.map f) (B.map f) := by
  rcases h with ⟨d, hd, X, Y, hAX, hYA, hXY, hYX⟩
  refine ⟨d, hd, X.map f, Y.map f, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hAX]
  · rw [← Matrix.map_mul, ← Matrix.map_mul, hYA]
  · rw [← Matrix.map_mul, ← Matrix.map_pow, hXY]
  · rw [← Matrix.map_mul, ← Matrix.map_pow, hYX]

lemma ElemStrongShiftEquivalent.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ElemStrongShiftEquivalent A B) : ElemStrongShiftEquivalent (A.map f) (B.map f) := by
  rcases h with ⟨M, N, hA, hB⟩
  exact ⟨M.map f, N.map f, by rw [← Matrix.map_mul, hA], by rw [← Matrix.map_mul, hB]⟩

lemma StrongShiftEquivalent.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {m n : ℕ} {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : StrongShiftEquivalent A B) : StrongShiftEquivalent (A.map f) (B.map f) := by
  have haux : ∀ {P Q : SquareMatrix R},
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2) P Q →
      Relation.ReflTransGen (fun X Y : SquareMatrix S => ElemStrongShiftEquivalent X.2 Y.2)
        ⟨P.1, P.2.map f⟩ ⟨Q.1, Q.2.map f⟩ := by
    intro P Q hPQ
    induction hPQ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hstep.map f)
  exact haux h

lemma ElemStrongShiftEquivalent.transpose {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : ElemStrongShiftEquivalent A B) : ElemStrongShiftEquivalent Aᵀ Bᵀ := by
  rcases h with ⟨M, N, hA, hB⟩
  exact ⟨Nᵀ, Mᵀ, by rw [hA, Matrix.transpose_mul], by rw [hB, Matrix.transpose_mul]⟩

lemma StrongShiftEquivalent.transpose {R : Type*} [CommRing R] {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) R} {B : Matrix (Fin n) (Fin n) R}
    (h : StrongShiftEquivalent A B) : StrongShiftEquivalent Aᵀ Bᵀ := by
  have haux : ∀ {P Q : SquareMatrix R},
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2) P Q →
      Relation.ReflTransGen (fun X Y : SquareMatrix R => ElemStrongShiftEquivalent X.2 Y.2)
        ⟨P.1, P.2ᵀ⟩ ⟨Q.1, Q.2ᵀ⟩ := by
    intro P Q hPQ
    induction hPQ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih hstep.transpose
  exact haux h

lemma StrongShiftEquivalent.of_conj {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (P : (Matrix (Fin n) (Fin n) R)ˣ) :
    StrongShiftEquivalent A (P.val * A * P.inv) := by
  apply StrongShiftEquivalent.single
  exact ⟨P.inv, P.val * A, by simp [← Matrix.mul_assoc], by simp [Matrix.mul_assoc]⟩

lemma StrongShiftEquivalent.of_equiv {R : Type*} [CommRing R] {m n : ℕ}
    (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) R) :
    StrongShiftEquivalent A (A.reindex e e) := by
  apply StrongShiftEquivalent.single
  let M : Matrix (Fin m) (Fin n) R := Matrix.of (fun i j => if e i = j then 1 else 0)
  let N : Matrix (Fin n) (Fin m) R := Matrix.of (fun j i => if e i = j then 1 else 0)
  refine ⟨M, N * A, ?_, ?_⟩
  · ext i j
    simp [M, N, Matrix.mul_apply]
  · ext i j
    simp only [M, N, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (e.symm j)]
    · rw [if_pos (e.apply_symm_apply j), Finset.sum_eq_single (e.symm i)]
      · rw [if_pos (e.apply_symm_apply i)]
      · intro b _ hb
        rw [if_neg (fun h => hb (by rw [← h, Equiv.symm_apply_apply]))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [if_neg (fun h => hb (by rw [← h, Equiv.symm_apply_apply]))]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Zero-padding `A ↦ A ⊕ 0` is an elementary strong shift equivalence. -/
lemma ElemStrongShiftEquivalent.zeroPad {R : Type*} [CommRing R] {m k : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    ElemStrongShiftEquivalent A
      ((Matrix.fromBlocks A 0 0 (0 : Matrix (Fin k) (Fin k) R)).reindex
        finSumFinEquiv finSumFinEquiv) := by
  let e := finSumFinEquiv (m := m) (n := k)
  let M : Matrix (Fin m) (Fin (m + k)) R :=
    Matrix.of (fun i j => match e.symm j with | Sum.inl j' => A i j' | Sum.inr _ => 0)
  let N : Matrix (Fin (m + k)) (Fin m) R :=
    Matrix.of (fun j i => match e.symm j with | Sum.inl j' => if j' = i then 1 else 0 | Sum.inr _ => 0)
  refine ⟨M, N, ?_, ?_⟩
  · ext i j
    simp only [M, N, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [e]
  · ext i j
    simp only [M, N, Matrix.mul_apply, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    cases hi : e.symm i with
    | inl i' =>
      cases hj : e.symm j with
      | inl j' =>
        simp [Matrix.fromBlocks_apply₁₁]
      | inr j' =>
        simp [Matrix.fromBlocks_apply₁₂]
    | inr i' =>
      cases hj : e.symm j with
      | inl j' =>
        simp [Matrix.fromBlocks_apply₂₁]
      | inr j' =>
        simp [Matrix.fromBlocks_apply₂₂]

end GeneralizedSpectralConjecture
