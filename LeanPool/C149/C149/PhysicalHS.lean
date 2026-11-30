/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.OverlapLoss
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Hilbert–Schmidt blocks for the physical label decomposition
-/

@[expose] public section

noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
namespace C149.PhysicalHS
variable {k : Type*} [Fintype k] [DecidableEq k]
/-- Physical label space with a helper index on each label. -/
abbrev Q (k : Type*) := k ⊕ k
/-- Column and row indices for Hilbert–Schmidt coordinates. -/
abbrev HS (k : Type*) := Q k × Q k
/-- Two helper-coordinate blocks for a diagonal or off-diagonal sector. -/
abbrev DO (k : Type*) := (k × k) ⊕ (k × k)

/-- Faithful pinched reference, with arbitrary noncommuting helper blocks. -/
def reference (A B : Matrix k k ℂ) : Matrix (Q k) (Q k) ℂ := fromBlocks A 0 0 B
/-- Physical label flip, tensored with the helper identity. -/
def flip : Matrix (Q k) (Q k) ℂ := fromBlocks 0 1 1 0
/-- Column-major Hilbert--Schmidt matrix for `X ↦ P X Q`. -/
def lr (P Q : Matrix (Q k) (Q k) ℂ) : Matrix (HS k) (HS k) ℂ := Qᵀ ⊗ₖ P

omit [DecidableEq k] in
theorem lr_action (P W Z : Matrix (Q k) (Q k) ℂ) :
    lr P W *ᵥ vec Z = vec (P * Z * W) := by
  simpa [lr] using Matrix.kronecker_mulVec_vec P Z Wᵀ

/-- Weighted arithmetic mean of left and right multiplication by the reference. -/
def arithmetic (R : Matrix (Q k) (Q k) ℂ) (t : ℝ) : Matrix (HS k) (HS k) ℂ :=
  (1-t) • lr R 1 + t • lr 1 R

/-- Weighted cross term with the label flip on the opposite multiplication side. -/
def cross (R : Matrix (Q k) (Q k) ℂ) (t : ℝ) : Matrix (HS k) (HS k) ℂ :=
  (1-t) • lr R flip + t • lr flip R

omit [Fintype k] [DecidableEq k] in
theorem reference_posDef [Finite k] {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (reference A B).PosDef := by
  classical
  let := Fintype.ofFinite k
  have hp : (reference A B).PosSemidef := by
    let := hB.isUnit.invertible
    simpa [reference] using (Matrix.PosDef.fromBlocks₂₂ A (0 : Matrix k k ℂ) hB).mpr
      (by simpa using hA.posSemidef)
  exact hp.posDef_iff_isUnit.mpr (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA.isUnit,hB.isUnit⟩)

omit [Fintype k] in
theorem arithmetic_posDef {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (arithmetic R t).PosDef := by
  have hL : (lr R 1).PosDef := by simpa [lr] using (Matrix.PosDef.one.kronecker hR)
  have hRt : (lr 1 R).PosDef := hR.transpose.kronecker Matrix.PosDef.one
  by_cases hz : t = 0
  · simpa [arithmetic,hz] using hL
  · exact (Matrix.PosDef.posSemidef_add (hL.posSemidef.smul (sub_nonneg.mpr ht1))
      (hRt.smul (lt_of_le_of_ne ht (Ne.symm hz))))

omit [Fintype k] in
theorem flip_isHermitian : (flip (k := k)).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [flip,Matrix.conjTranspose_apply, Matrix.one_apply,eq_comm]

theorem flip_square : flip (k := k) * flip = 1 := by
  simp [flip,Matrix.fromBlocks_multiply,← Matrix.fromBlocks_one]

omit [Fintype k] in
/-- `I±F` are positive because they are half of their own Gram matrices. -/
theorem one_add_flip_posSemidef [Finite k] : (1 + flip (k := k)).PosSemidef := by
  let := Fintype.ofFinite k
  have hg := Matrix.posSemidef_conjTranspose_mul_self (1 + flip (k := k))
  have he : (1 + flip (k := k))ᴴ * (1+flip) = (2:ℝ) • (1+flip) := by
    rw [conjTranspose_add,conjTranspose_one,flip_isHermitian]
    simp only [add_mul,mul_add,flip_square,one_mul,mul_one,two_smul]
    abel
  rw [he] at hg
  simpa [smul_smul] using hg.smul (show (0:ℝ) ≤ 1/2 by norm_num)

omit [Fintype k] in
theorem one_sub_flip_posSemidef [Finite k] : (1 - flip (k := k)).PosSemidef := by
  let := Fintype.ofFinite k
  have hg := Matrix.posSemidef_conjTranspose_mul_self (1 - flip (k := k))
  have he : (1 - flip (k := k))ᴴ * (1-flip) = (2:ℝ) • (1-flip) := by
    rw [conjTranspose_sub,conjTranspose_one,flip_isHermitian]
    simp [sub_mul,mul_sub,flip_square,two_smul]
    abel
  rw [he] at hg
  simpa [smul_smul] using hg.smul (show (0:ℝ) ≤ 1/2 by norm_num)

omit [Fintype k] in
theorem arithmetic_add_cross_posSemidef [Finite k] {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (arithmetic R t + cross R t).PosSemidef := by
  have hp := ((one_add_flip_posSemidef.transpose.kronecker hR).smul
      (sub_nonneg.mpr ht1)).add ((hR.transpose.kronecker one_add_flip_posSemidef).smul ht)
  convert hp using 1
  simp only [arithmetic, cross, lr, transpose_add, transpose_one,
    add_kronecker, kronecker_add, smul_add]
  abel

omit [Fintype k] in
theorem arithmetic_sub_cross_posSemidef [Finite k] {R : Matrix (Q k) (Q k) ℂ} (hR : R.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (arithmetic R t - cross R t).PosSemidef := by
  have hp := ((one_sub_flip_posSemidef.transpose.kronecker hR).smul
      (sub_nonneg.mpr ht1)).add ((hR.transpose.kronecker one_sub_flip_posSemidef).smul ht)
  convert hp using 1
  simp only [arithmetic, cross, lr, transpose_one, sub_eq_add_neg, kronecker_add, smul_add]
  ext i j
  simp [kroneckerMap_apply]
  ring

/-- Coordinates for all diagonal and off-diagonal Hilbert--Schmidt entries. -/
def coordinates : DO k ⊕ DO k ≃ HS k where
  toFun
    | .inl (.inl (c,r)) => (.inl c,.inl r)
    | .inl (.inr (c,r)) => (.inr c,.inr r)
    | .inr (.inl (c,r)) => (.inl c,.inr r)
    | .inr (.inr (c,r)) => (.inr c,.inl r)
  invFun
    | (.inl c,.inl r) => .inl (.inl (c,r))
    | (.inr c,.inr r) => .inl (.inr (c,r))
    | (.inl c,.inr r) => .inr (.inl (c,r))
    | (.inr c,.inl r) => .inr (.inr (c,r))
  left_inv := by rintro ((⟨c,r⟩|⟨c,r⟩)|(⟨c,r⟩|⟨c,r⟩)) <;> rfl
  right_inv := by rintro ⟨c|c,r|r⟩ <;> rfl

/-- Embed a diagonal-sector coordinate in the Hilbert–Schmidt index. -/
def diagonalCoordinate (i : DO k) : HS k := coordinates (.inl i)
/-- Embed an off-diagonal-sector coordinate in the Hilbert–Schmidt index. -/
def offCoordinate (i : DO k) : HS k := coordinates (.inr i)

omit [Fintype k] [DecidableEq k] in
theorem diagonalCoordinate_injective : Function.Injective (diagonalCoordinate (k:=k)) :=
  coordinates.injective.comp Sum.inl_injective

omit [Fintype k] [DecidableEq k] in
theorem offCoordinate_injective : Function.Injective (offCoordinate (k:=k)) :=
  coordinates.injective.comp Sum.inr_injective

/-- Restriction of the arithmetic operator to the diagonal sector. -/
def diagonalBlock (A B : Matrix k k ℂ) (t : ℝ) : Matrix (DO k) (DO k) ℂ :=
  (arithmetic (reference A B) t).submatrix diagonalCoordinate diagonalCoordinate

/-- Restriction of the arithmetic operator to the off-diagonal sector. -/
def offBlock (A B : Matrix k k ℂ) (t : ℝ) : Matrix (DO k) (DO k) ℂ :=
  (arithmetic (reference A B) t).submatrix offCoordinate offCoordinate

/-- Cross term from the off-diagonal sector to the diagonal sector. -/
def coupling (A B : Matrix k k ℂ) (t : ℝ) : Matrix (DO k) (DO k) ℂ :=
  (cross (reference A B) t).submatrix diagonalCoordinate offCoordinate

omit [Fintype k] in
theorem arithmetic_preserves (A B : Matrix k k ℂ) (t : ℝ) (i j : DO k) :
    arithmetic (reference A B) t (diagonalCoordinate i) (offCoordinate j) = 0 ∧
    arithmetic (reference A B) t (offCoordinate i) (diagonalCoordinate j) = 0 := by
  rcases i with ⟨c,r⟩|⟨c,r⟩ <;> rcases j with ⟨d,s⟩|⟨d,s⟩ <;>
    simp [arithmetic,reference,lr,diagonalCoordinate,offCoordinate,coordinates,
      kroneckerMap_apply,Matrix.one_apply]

omit [Fintype k] in
theorem cross_interchanges (A B : Matrix k k ℂ) (t : ℝ) (i j : DO k) :
    cross (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j) = 0 ∧
    cross (reference A B) t (offCoordinate i) (offCoordinate j) = 0 := by
  rcases i with ⟨c,r⟩|⟨c,r⟩ <;> rcases j with ⟨d,s⟩|⟨d,s⟩ <;>
    simp [cross,reference,flip,lr,diagonalCoordinate,offCoordinate,coordinates,
      kroneckerMap_apply]

omit [Fintype k] in
theorem cross_isHermitian {R : Matrix (Q k) (Q k) ℂ} (hR : R.IsHermitian) (t : ℝ) :
    (cross R t).IsHermitian := by
  have htR : Rᵀᴴ = Rᵀ := hR.transpose
  have hF : (flip (k:=k))ᴴ = flip := flip_isHermitian
  have htF : (flip (k:=k))ᵀᴴ = flipᵀ := flip_isHermitian.transpose
  change Rᴴ = R at hR
  change (cross R t)ᴴ = cross R t
  simp only [cross,lr,conjTranspose_add,conjTranspose_smul,conjTranspose_kronecker,
    hR,hF,htR,htF,star_trivial]

omit [Fintype k] in
theorem diagonalBlock_posDef [Finite k] {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (diagonalBlock A B t).PosDef :=
  (arithmetic_posDef (reference_posDef hA hB) ht ht1).submatrix diagonalCoordinate_injective

omit [Fintype k] in
theorem offBlock_posDef [Finite k] {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) : (offBlock A B t).PosDef :=
  (arithmetic_posDef (reference_posDef hA hB) ht ht1).submatrix offCoordinate_injective

omit [Fintype k] in
theorem positive_block_identity {A B : Matrix k k ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (t : ℝ) :
    fromBlocks (diagonalBlock A B t) (coupling A B t) (coupling A B t)ᴴ (offBlock A B t) =
      (arithmetic (reference A B) t + cross (reference A B) t).submatrix
        coordinates coordinates := by
  have hR : (reference A B).IsHermitian := by
    change (reference A B)ᴴ = reference A B
    rw [reference,fromBlocks_conjTranspose,hA,hB,conjTranspose_zero]
  have hC := cross_isHermitian hR t
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change arithmetic (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j) =
      arithmetic (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j) +
        cross (reference A B) t (diagonalCoordinate i) (diagonalCoordinate j)
    rw [(cross_interchanges A B t i j).1,add_zero]
  · change cross (reference A B) t (diagonalCoordinate i) (offCoordinate j) =
      arithmetic (reference A B) t (diagonalCoordinate i) (offCoordinate j) +
        cross (reference A B) t (diagonalCoordinate i) (offCoordinate j)
    rw [(arithmetic_preserves A B t i j).1,zero_add]
  · change star (cross (reference A B) t (diagonalCoordinate j) (offCoordinate i)) =
      arithmetic (reference A B) t (offCoordinate i) (diagonalCoordinate j) +
        cross (reference A B) t (offCoordinate i) (diagonalCoordinate j)
    rw [hC.apply,(arithmetic_preserves A B t i j).2,zero_add]
  · change arithmetic (reference A B) t (offCoordinate i) (offCoordinate j) =
      arithmetic (reference A B) t (offCoordinate i) (offCoordinate j) +
        cross (reference A B) t (offCoordinate i) (offCoordinate j)
    rw [(cross_interchanges A B t i j).2,add_zero]

omit [Fintype k] in
theorem physical_block_posSemidef [Finite k] {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (fromBlocks (diagonalBlock A B t) (coupling A B t)
      (coupling A B t)ᴴ (offBlock A B t)).PosSemidef := by
  rw [positive_block_identity hA.isHermitian hB.isHermitian]
  exact (arithmetic_add_cross_posSemidef (reference_posDef hA hB).posSemidef ht ht1).submatrix _

/-- The accepted overlap comparison now has physical hypotheses only: positive
helper blocks and an arithmetic mean parameter in the closed unit interval. -/
theorem physical_overlap_loss_comparison {A B : Matrix k k ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) (hv : v < 1) :
    (c^2*(1-v^2)/(v^2*(1-c^2))) •
      ((diagonalBlock A B t)⁻¹-(1-v^2) •
        ((OverlapLoss.overlapBlock v (diagonalBlock A B t) (offBlock A B t)
          (coupling A B t))⁻¹).toBlocks₁₁) ≤
      (diagonalBlock A B t)⁻¹-(1-c^2) •
        ((OverlapLoss.overlapBlock c (diagonalBlock A B t) (offBlock A B t)
          (coupling A B t))⁻¹).toBlocks₁₁ :=
  OverlapLoss.overlapBlock_loss_comparison (diagonalBlock_posDef hA hB ht ht1)
    (offBlock_posDef hA hB ht ht1) _ (physical_block_posSemidef hA hB ht ht1) hc hcv hv


end C149.PhysicalHS
