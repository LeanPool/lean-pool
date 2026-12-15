/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.Pi.Units

/-! Principal invertibility for a strictly column diagonally dominant matrix
and its inverse, followed by a real killed-generator applicability bridge. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PrincipalInverse

variable {n m a b K : Type*}
variable [Fintype n] [DecidableEq n] [NormedField K]

/-- Strict column diagonal dominance in the matrix entries' norm. -/
def StrictColDominant (M : Matrix n n K) : Prop :=
  ∀ k, ∑ i ∈ Finset.univ.erase k, ‖M i k‖ < ‖M k k‖

theorem strictColDominant_submatrix
    [Fintype m] [DecidableEq m] (M : Matrix n n K)
    (hM : StrictColDominant M) (f : m → n) (hf : Function.Injective f) :
    StrictColDominant (M.submatrix f f) := by
  intro k
  have hsub : (Finset.univ.erase k).image f ⊆ Finset.univ.erase (f k) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h => hik (hf h)
  have hinj : Set.InjOn f (Finset.univ.erase k) := fun _ _ _ _ h => hf h
  change ∑ i ∈ Finset.univ.erase k, ‖M (f i) (f k)‖ < ‖M (f k) (f k)‖
  calc
    _ = ∑ i ∈ (Finset.univ.erase k).image f, ‖M i (f k)‖ :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ i ∈ Finset.univ.erase (f k), ‖M i (f k)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ < _ := hM (f k)

theorem isUnit_of_strictColDominant (M : Matrix n n K) (hM : StrictColDominant M) :
    IsUnit M := by
  apply M.isUnit_iff_isUnit_det.mpr
  exact isUnit_iff_ne_zero.mpr (det_ne_zero_of_sum_col_lt_diag hM)

theorem isUnit_principal_of_strictColDominant
    [Fintype m] [DecidableEq m] (M : Matrix n n K)
    (hM : StrictColDominant M) (f : m → n) (hf : Function.Injective f) :
    IsUnit (M.submatrix f f) :=
  isUnit_of_strictColDominant _ (strictColDominant_submatrix M hM f hf)

/-- Complementary-block Schur argument: if the full block matrix and its
complementary principal block are invertible, the top-left block of its inverse
is invertible. No symmetry or diagonal-dominance assumption is needed here. -/
theorem isUnit_inverse_block11
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a K) (U : Matrix a b K) (V : Matrix b a K) (D : Matrix b b K)
    (hD : IsUnit D) (hG : IsUnit (fromBlocks A U V D)) :
    IsUnit (fromBlocks A U V D)⁻¹.toBlocks₁₁ := by
  cases hD.nonempty_invertible
  cases hG.nonempty_invertible
  let : Invertible (A - U * ⅟D * V) := invertibleOfFromBlocks₂₂Invertible A U V D
  have hi := invOf_fromBlocks₂₂_eq A U V D
  have hb : (fromBlocks A U V D)⁻¹.toBlocks₁₁ = (A - U * ⅟D * V)⁻¹ := by
    simpa only [invOf_eq_nonsing_inv, toBlocks_fromBlocks₁₁] using
      congrArg Matrix.toBlocks₁₁ hi
  rw [hb]
  exact isUnit_of_invertible _

/-- Every principal block of the inverse is invertible. The complementary
principal block of the original matrix is supplied by strict dominance. -/
theorem isUnit_inverse_principal_of_strictColDominant
    (M : Matrix n n K) (hM : StrictColDominant M)
    (p : n → Prop) [DecidablePred p] :
    IsUnit ((M⁻¹).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n)) := by
  let e := Equiv.sumCompl p
  let H := M.submatrix e e
  have huM := isUnit_of_strictColDominant M hM
  have huH : IsUnit H := (Matrix.isUnit_submatrix_equiv e e).mpr huM
  have huD : IsUnit H.toBlocks₂₂ := by
    change IsUnit (M.submatrix (Subtype.val : {i // ¬p i} → n)
      (Subtype.val : {i // ¬p i} → n))
    exact isUnit_principal_of_strictColDominant M hM Subtype.val Subtype.val_injective
  have hG : IsUnit (fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂) := by
    rw [fromBlocks_toBlocks]
    exact huH
  have hi := isUnit_inverse_block11 H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ huD hG
  rw [fromBlocks_toBlocks] at hi
  have he : H⁻¹.toBlocks₁₁ = (M⁻¹).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n) := by
    dsimp [H]
    rw [inv_submatrix_equiv]
    rfl
  rw [he] at hi
  exact hi

/-- A real matrix with nonnegative diagonal, nonpositive off-diagonal entries,
and positive column sums is strictly column diagonally dominant. -/
theorem strictColDominant_of_signs
    (M : Matrix n n ℝ) (hdiag : ∀ j, 0 ≤ M j j)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, 0 < ∑ i, M i j) : StrictColDominant M := by
  intro j
  have hnorm : ∑ i ∈ Finset.univ.erase j, ‖M i j‖ =
      -(∑ i ∈ Finset.univ.erase j, M i j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.norm_eq_abs, abs_of_nonpos (hoff i j (Finset.mem_erase.mp hi).1)]
  rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (hdiag j),
    Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  linarith [hcol j]

/-- Column-generator convention: `q j i` is the rate from hidden `j` to `i`,
and `r j` is the positive return rate from `j` to the sensor. -/
def killedMatrix (r : n → ℝ) (q : Matrix n n ℝ) : Matrix n n ℝ :=
  fun i j => if i = j then r j + ∑ k ∈ Finset.univ.erase j, q j k else -q j i

theorem killedMatrix_column_sum (r : n → ℝ) (q : Matrix n n ℝ) (j : n) :
    ∑ i, killedMatrix r q i j = r j := by
  rw [← Finset.sum_erase_add Finset.univ (fun i => killedMatrix r q i j) (Finset.mem_univ j)]
  have hoff : ∑ i ∈ Finset.univ.erase j, killedMatrix r q i j =
      -(∑ i ∈ Finset.univ.erase j, q j i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [killedMatrix, ite_eq_right (Finset.mem_erase.mp hi).1]
  rw [hoff]
  simp only [killedMatrix, ite_true]
  linarith

theorem killedMatrix_strictColDominant
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ j, 0 < r j) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    StrictColDominant (killedMatrix r q) := by
  apply strictColDominant_of_signs
  · intro j
    simp only [killedMatrix, ite_true]
    exact add_nonneg (le_of_lt (hr j))
      (Finset.sum_nonneg fun k hk => hq j k (Finset.mem_erase.mp hk).1.symm)
  · intro i j hij
    simp only [killedMatrix, ite_eq_right hij]
    exact neg_nonpos.mpr (hq j i hij.symm)
  · intro j
    rw [killedMatrix_column_sum]
    exact hr j

/-- All principal blocks of the killed matrix and of its inverse are invertible
for positive sensor returns and nonnegative hidden rates. Missing hidden edges
are allowed by setting their rates to zero. -/
theorem killedMatrix_principal_invertibility
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ j, 0 < r j) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (p : n → Prop) [DecidablePred p] :
    IsUnit ((killedMatrix r q).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n)) ∧
    IsUnit (((killedMatrix r q)⁻¹).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n)) := by
  have hdom := killedMatrix_strictColDominant r q hr hq
  exact ⟨isUnit_principal_of_strictColDominant _ hdom Subtype.val Subtype.val_injective,
    isUnit_inverse_principal_of_strictColDominant _ hdom p⟩

/-- Global invertibility of the killed matrix. -/
theorem killedMatrix_isUnit
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ j, 0 < r j) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    IsUnit (killedMatrix r q) :=
  isUnit_of_strictColDominant _ (killedMatrix_strictColDominant r q hr hq)

/-- Row diagonal scaling preserves invertibility of each inverse principal block. -/
theorem isUnit_scaled_inverse_principal_of_strictColDominant
    (M : Matrix n n K) (hM : StrictColDominant M) (d : n → K)
    (hd : ∀ i, d i ≠ 0) (p : n → Prop) [DecidablePred p] :
    IsUnit ((diagonal d * M⁻¹).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n)) := by
  have hD : IsUnit (diagonal (fun i : {i // p i} => d i.val)) := by
    apply isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro i
    exact isUnit_iff_ne_zero.mpr (hd i.val)
  have hI := isUnit_inverse_principal_of_strictColDominant M hM p
  have he : (diagonal d * M⁻¹).submatrix (Subtype.val : {i // p i} → n)
      (Subtype.val : {i // p i} → n) =
      diagonal (fun i : {i // p i} => d i.val) *
        (M⁻¹).submatrix (Subtype.val : {i // p i} → n)
          (Subtype.val : {i // p i} → n) := by
    ext i j
    simp only [submatrix_apply, diagonal_mul]
  rw [he]
  exact hD.mul hI

/-- DRE9's numerator star block `G0 = diag(r) * S⁻¹` has every principal block
invertible when `S` is the killed matrix with positive returns to the sensor. -/
theorem killedMatrix_star_principal_isUnit
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ j, 0 < r j) (hq : ∀ i j, i ≠ j → 0 ≤ q i j)
    (p : n → Prop) [DecidablePred p] :
    IsUnit ((diagonal r * (killedMatrix r q)⁻¹).submatrix
      (Subtype.val : {i // p i} → n) (Subtype.val : {i // p i} → n)) :=
  isUnit_scaled_inverse_principal_of_strictColDominant _
    (killedMatrix_strictColDominant r q hr hq) r (fun i => ne_of_gt (hr i)) p

/-- Global invertibility of DRE9's numerator star block. -/
theorem killedMatrix_star_isUnit
    (r : n → ℝ) (q : Matrix n n ℝ)
    (hr : ∀ j, 0 < r j) (hq : ∀ i j, i ≠ j → 0 ≤ q i j) :
    IsUnit (diagonal r * (killedMatrix r q)⁻¹) := by
  have hD : IsUnit (diagonal r) := by
    apply isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (ne_of_gt (hr i)))
  have hS := killedMatrix_isUnit r q hr hq
  cases hS.nonempty_invertible
  exact hD.mul (isUnit_of_invertible _)



end PrincipalInverse
