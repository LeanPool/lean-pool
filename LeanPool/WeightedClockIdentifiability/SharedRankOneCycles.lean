/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Shared determinant normalization and known-cycle exclusion (DRE13 §§3–4)

This is an algebraic theorem over a field. It does not establish positivity,
physical realizability, singleton/pair observation extraction, finite orientation
coverage, generic success, or the 43-reading physical theorem. The incidence
factorization below permits any finite ambient hidden type; no root-star or
projection premise is used.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.SharedRankOneCycles

variable {K : Type*} [Field K]
variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The pointwise product of the two rank-one factors, giving the diagonal signal. -/
def signal (j h : E → K) : E → K := fun i => j i * h i

/-- The actual order-two principal determinant, with the displayed edge order. -/
def pairMinor (X : Matrix E E K) (i k : E) : K :=
  (X.submatrix ![i, k] ![i, k]).det

omit [Fintype E] [DecidableEq E] in
lemma pairMinor_eq (X : Matrix E E K) (i k : E) :
    pairMinor X i k = X i i * X k k - X i k * X k i := by
  simp [pairMinor, Matrix.det_fin_two, Matrix.submatrix]

/-- Entries of the numerator matrix divided by the corresponding rank-one factors. -/
def normalizedEntries (B : Matrix E E K) (j h : E → K) : Matrix E E K :=
  fun i k => B i k / (j i * h k)

/-- The canonical numerator matrix obtained by multiplying each normalized row by its signal. -/
def canonicalB (B : Matrix E E K) (j h : E → K) : Matrix E E K :=
  diagonal (signal j h) * normalizedEntries B j h

/-- The canonical denominator matrix after adding the normalized rank-one contribution. -/
def canonicalA (B : Matrix E E K) (j h : E → K) : Matrix E E K :=
  diagonal (signal j h) * (normalizedEntries B j h + Matrix.of (fun (_ _ : E) => (1 : K)))

/-- Conjugation by the diagonal scaling, with its inverse on the left. -/
def diagonalConjugate (h : E → K) (X : Matrix E E K) : Matrix E E K :=
  diagonal (fun i => (h i)⁻¹) * X * diagonal h

lemma diagonalConjugate_apply (h : E → K) (X : Matrix E E K) (i k : E) :
    diagonalConjugate h X i k = (h i)⁻¹ * X i k * h k := by
  simp [diagonalConjugate, Matrix.diagonal_mul, Matrix.mul_diagonal]

omit [Fintype E] [DecidableEq E] in
lemma signal_factors_nonzero (j h : E → K)
    (hg : ∀ i, signal j h i ≠ 0) :
    (∀ i, j i ≠ 0) ∧ (∀ i, h i ≠ 0) := by
  exact ⟨fun i => (mul_ne_zero_iff.mp (hg i)).1,
    fun i => (mul_ne_zero_iff.mp (hg i)).2⟩

omit [Fintype E] [DecidableEq E] in
/-- Diagonal observations force `g_i=j_i h_i`. -/
theorem diagonal_signal (A B : Matrix E E K) (j h : E → K)
    (hAB : A = B + vecMulVec j h) (i : E) :
    A i i - B i i = signal j h i := by
  rw [hAB]
  simp [signal, Matrix.vecMulVec_apply]

omit [Fintype E] [DecidableEq E] in
theorem normalized_diagonal (B : Matrix E E K) (j h : E → K) (i : E) :
    normalizedEntries B j h i i = B i i / signal j h i := rfl

/-- Entry normalization equals `H G⁻¹ B H⁻¹`, with inverse diagonals explicit. -/
theorem normalized_matrix (B : Matrix E E K) (j h : E → K)
    (hg : ∀ i, signal j h i ≠ 0) :
    normalizedEntries B j h =
      diagonal h * diagonal (fun i => (signal j h i)⁻¹) * B *
        diagonal (fun i => (h i)⁻¹) := by
  obtain ⟨hj, hh⟩ := signal_factors_nonzero j h hg
  ext i k
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    normalizedEntries, signal]
  field_simp [hj i, hh i, hh k]

omit [Fintype E] [DecidableEq E] in
/-- The measured principal minors give the sum of each unordered normalized pair.
No nonzero off-diagonal-entry premise is needed. -/
theorem normalized_pair_sum (A B : Matrix E E K) (j h : E → K)
    (hAB : A = B + vecMulVec j h) (hg : ∀ i, signal j h i ≠ 0)
    (i k : E) :
    normalizedEntries B j h i k + normalizedEntries B j h k i =
      (B i i * signal j h k + B k k * signal j h i -
        (pairMinor A i k - pairMinor B i k)) /
        (signal j h i * signal j h k) := by
  obtain ⟨hj, hh⟩ := signal_factors_nonzero j h hg
  rw [hAB, pairMinor_eq, pairMinor_eq]
  simp only [normalizedEntries, signal, Matrix.add_apply, Matrix.vecMulVec_apply]
  field_simp [hj i, hj k, hh i, hh k]
  ring

omit [Fintype E] [DecidableEq E] in
/-- The measured numerator principal minor gives the normalized pair product.
Zero products and repeated roots are allowed. -/
theorem normalized_pair_product (B : Matrix E E K) (j h : E → K)
    (hg : ∀ i, signal j h i ≠ 0) (i k : E) :
    normalizedEntries B j h i k * normalizedEntries B j h k i =
      (B i i * B k k - pairMinor B i k) /
        (signal j h i * signal j h k) := by
  obtain ⟨hj, hh⟩ := signal_factors_nonzero j h hg
  rw [pairMinor_eq]
  simp only [normalizedEntries, signal]
  field_simp [hj i, hj k, hh i, hh k]
  ring

omit [Fintype E] [DecidableEq E] in
/-- Every directed entry is a root of the data-determined monic quadratic. -/
theorem normalized_entry_quadratic (A B : Matrix E E K) (j h : E → K)
    (hAB : A = B + vecMulVec j h) (hg : ∀ i, signal j h i ≠ 0)
    (i k : E) :
    (normalizedEntries B j h i k)^2 -
      ((B i i * signal j h k + B k k * signal j h i -
        (pairMinor A i k - pairMinor B i k)) /
        (signal j h i * signal j h k)) * normalizedEntries B j h i k +
      (B i i * B k k - pairMinor B i k) /
        (signal j h i * signal j h k) = 0 := by
  rw [← normalized_pair_sum A B j h hAB hg i k,
    ← normalized_pair_product B j h hg i k]
  ring

omit [Fintype E] [DecidableEq E] in
/-- The quadratic contains exactly the two directed entries, including zero
and repeated roots. This is the pairwise completeness needed by orientations. -/
theorem normalized_pair_roots_exact (A B : Matrix E E K) (j h : E → K)
    (hAB : A = B + vecMulVec j h) (hg : ∀ i, signal j h i ≠ 0)
    (i k : E) (x : K) :
    (x^2 - ((B i i * signal j h k + B k k * signal j h i -
        (pairMinor A i k - pairMinor B i k)) /
        (signal j h i * signal j h k)) * x +
      (B i i * B k k - pairMinor B i k) /
        (signal j h i * signal j h k) = 0) ↔
      x = normalizedEntries B j h i k ∨ x = normalizedEntries B j h k i := by
  rw [← normalized_pair_sum A B j h hAB hg i k,
    ← normalized_pair_product B j h hg i k]
  have hf : x^2 -
      (normalizedEntries B j h i k + normalizedEntries B j h k i) * x +
      normalizedEntries B j h i k * normalizedEntries B j h k i =
      (x - normalizedEntries B j h i k) * (x - normalizedEntries B j h k i) := by
    ring
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem canonical_similarity (A B : Matrix E E K) (j h : E → K)
    (hAB : A = B + vecMulVec j h) (hg : ∀ i, signal j h i ≠ 0) :
    B = diagonalConjugate h (canonicalB B j h) ∧
      A = diagonalConjugate h (canonicalA B j h) := by
  obtain ⟨hj, hh⟩ := signal_factors_nonzero j h hg
  constructor
  · ext i k
    simp only [diagonalConjugate_apply, canonicalB, Matrix.diagonal_mul,
      signal, normalizedEntries]
    field_simp [hj i, hh i, hh k]
  · rw [hAB]
    ext i k
    simp only [diagonalConjugate_apply, canonicalA, Matrix.diagonal_mul,
      signal, normalizedEntries, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
    field_simp [hj i, hh i, hh k]

lemma diagonal_inverse_product (h : E → K) (hh : ∀ i, h i ≠ 0) :
    diagonal (fun i => (h i)⁻¹) * diagonal h = (1 : Matrix E E K) := by
  rw [Matrix.diagonal_mul_diagonal]
  simp [hh]

theorem conjugate_det (h : E → K) (X : Matrix E E K) (hh : ∀ i, h i ≠ 0) :
    (diagonalConjugate h X).det = X.det := by
  have hc := congrArg Matrix.det (diagonal_inverse_product h hh)
  rw [Matrix.det_mul, Matrix.det_one] at hc
  simp only [diagonalConjugate, Matrix.det_mul]
  calc
    _ = X.det * ((diagonal (fun i => (h i)⁻¹)).det * (diagonal h).det) := by ring
    _ = X.det := by rw [hc, mul_one]

/-- All principal minors, including the completed high-order forest minors,
are preserved. The selection need not cover the ambient edge type. -/
theorem conjugate_principal_minor {F : Type*} [Fintype F] [DecidableEq F]
    (f : F → E) (h : E → K) (X : Matrix E E K) (hh : ∀ i, h i ≠ 0) :
    ((diagonalConjugate h X).submatrix f f).det = (X.submatrix f f).det := by
  have hs : (diagonalConjugate h X).submatrix f f =
      diagonalConjugate (h ∘ f) (X.submatrix f f) := by
    ext i k
    simp [Matrix.submatrix, diagonalConjugate_apply]
  rw [hs]
  exact conjugate_det (h ∘ f) _ (fun i => hh (f i))

lemma conjugate_pencil (h δ : E → K) (X : Matrix E E K)
    (hh : ∀ i, h i ≠ 0) :
    1 + diagonal δ * diagonalConjugate h X =
      diagonalConjugate h (1 + diagonal δ * X) := by
  ext i k
  simp only [Matrix.add_apply, Matrix.diagonal_mul, diagonalConjugate_apply]
  by_cases hik : i = k
  · subst k
    simp only [Matrix.one_apply_eq]
    field_simp [hh i]
  · simp only [Matrix.one_apply_ne hik]
    ring

/-- The complete determinant response is invariant under the canonical pair.
This is a field identity; physical applications separately prove denominators
nonzero on their allowed settings. -/
theorem canonical_response (A B : Matrix E E K) (j h δ : E → K)
    (hAB : A = B + vecMulVec j h) (hg : ∀ i, signal j h i ≠ 0) :
    (1 + diagonal δ * B).det / (1 + diagonal δ * A).det =
      (1 + diagonal δ * canonicalB B j h).det /
        (1 + diagonal δ * canonicalA B j h).det := by
  obtain ⟨hB, hA⟩ := canonical_similarity A B j h hAB hg
  have hh := (signal_factors_nonzero j h hg).2
  have hnum : (1 + diagonal δ * B).det =
      (1 + diagonal δ * canonicalB B j h).det := by
    conv_lhs => rw [hB]
    rw [conjugate_pencil h δ _ hh, conjugate_det h _ hh]
  have hden : (1 + diagonal δ * A).det =
      (1 + diagonal δ * canonicalA B j h).det := by
    conv_lhs => rw [hA]
    rw [conjugate_pencil h δ _ hh, conjugate_det h _ hh]
  rw [hnum, hden]

/-- One scalar incidence-cycle equation and all normalized matrix-cycle equations
for each known cycle. This is DRE13's homogeneous stacked system `M(Z)`. -/
def cycleStack {C : Type*} (Z : Matrix E E K) (ν : C → E → K) :
    Matrix (C × (Unit ⊕ E)) E K :=
  fun r e => match r.2 with
    | Sum.inl _ => ν r.1 e
    | Sum.inr i => Z i e * ν r.1 e

omit [DecidableEq E] in
/-- An incidence factorization is sufficient in any finite ambient dimension.
The full exterior can remain inside `Cmat` and `q`; only `U ν=0` is needed. -/
theorem physical_cycle_kernel {H C : Type*} [Fintype H]
    (U : Matrix H E K) (Cmat : Matrix E H K) (q : H → K)
    (B : Matrix E E K) (j h : E → K) (ν : C → E → K)
    (hB : B = Cmat * U) (hh : h = q ᵥ* U)
    (hj : ∀ i, j i ≠ 0) (hhNZ : ∀ i, h i ≠ 0)
    (hcycles : ∀ c, U *ᵥ ν c = 0) :
    cycleStack (normalizedEntries B j h) ν *ᵥ h = 0 := by
  have hdot (c : C) : dotProduct (ν c) h = 0 := by
    rw [hh, dotProduct_comm, ← dotProduct_mulVec, hcycles c, dotProduct_zero]
  have hBν (c : C) : B *ᵥ ν c = 0 := by
    rw [hB, ← Matrix.mulVec_mulVec, hcycles c, Matrix.mulVec_zero]
  ext r
  rcases r with ⟨c, s⟩
  cases s with
  | inl u => exact hdot c
  | inr i =>
    change (∑ e, (B i e / (j i * h e) * ν c e) * h e) = 0
    have hs : (∑ e, (B i e / (j i * h e) * ν c e) * h e) =
        (j i)⁻¹ * (B *ᵥ ν c) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      field_simp [hj i, hhNZ e]
    rw [hs, hBν c]
    simp

/-- A nonzero homogeneous kernel vector forces every full-column square minor
to vanish. Thus a nonzero such minor excludes the entire candidate. -/
theorem nonzero_kernel_minor_zero {R : Type*}
    (M : Matrix R E K) (v : E → K) (hv : v ≠ 0) (hMv : M *ᵥ v = 0)
    (rows : E → R) : (M.submatrix rows id).det = 0 := by
  by_contra hdet
  let N := M.submatrix rows id
  have hNv : N *ᵥ v = 0 := by
    ext i
    exact congrFun hMv (rows i)
  have hunit : IsUnit N.det := isUnit_iff_ne_zero.mpr hdet
  apply hv
  calc
    v = (1 : Matrix E E K) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (N⁻¹ * N) *ᵥ v := by rw [Matrix.nonsing_inv_mul N hunit]
    _ = N⁻¹ *ᵥ (N *ᵥ v) := (Matrix.mulVec_mulVec v N⁻¹ N).symm
    _ = 0 := by rw [hNv, Matrix.mulVec_zero]

omit [DecidableEq E] in
theorem nonzero_kernel_not_injective {R : Type*}
    (M : Matrix R E K) (v : E → K) (hv : v ≠ 0) (hMv : M *ᵥ v = 0) :
    ¬Function.Injective (fun x => M *ᵥ x) := by
  intro hinj
  apply hv
  apply hinj
  change M *ᵥ v = M *ᵥ (0 : E → K)
  rw [hMv, Matrix.mulVec_zero]

/-- Global necessary rank exclusion, independent of ambient dimension.
The anchor edge exists and has nonzero signal; no normalization such as h₀=1
or a positivity claim is assumed. Each physical competitor supplies its own H. -/
theorem physical_cycle_full_minor_zero {H C : Type*} [Fintype H]
    (U : Matrix H E K) (Cmat : Matrix E H K) (q : H → K)
    (B : Matrix E E K) (j h : E → K) (ν : C → E → K)
    (hB : B = Cmat * U) (hh : h = q ᵥ* U)
    (hg : ∀ i, signal j h i ≠ 0) (hcycles : ∀ c, U *ᵥ ν c = 0)
    (anchor : E) (rows : E → C × (Unit ⊕ E)) :
    ((cycleStack (normalizedEntries B j h) ν).submatrix rows id).det = 0 := by
  obtain ⟨hj, hhNZ⟩ := signal_factors_nonzero j h hg
  have hk := physical_cycle_kernel U Cmat q B j h ν hB hh hj hhNZ hcycles
  have hne : h ≠ 0 := by
    intro hz
    exact hhNZ anchor (congrFun hz anchor)
  exact nonzero_kernel_minor_zero _ h hne hk rows

end CXS61.SharedRankOneCycles
