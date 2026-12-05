/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic

/-! Actual normalization inverse and physical rank-one transfer difference.
No desired rank-one conclusion is assumed. Invertibility of the killed block
and nonzero scalar normalization denominator are explicit hypotheses. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace CXS61.PhysicalRankOne

variable {K : Type*} [Field K]
variable {H E : Type*} [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E]

/-- The row vector with every entry equal to one. -/
def oneRow : Matrix Unit H K := Matrix.of fun _ _ => 1
/-- A vector viewed as a one-column matrix. -/
def column (a : H → K) : Matrix H Unit K := Matrix.of fun i _ => a i

/-- The return-time factor in the physical transfer formula. -/
noncomputable def returnTime (S : Matrix H H K) : H → K :=
  fun j => ∑ i, S⁻¹ i j

/-- The hidden-state response to the injection vector. -/
noncomputable def injectionSolve (S : Matrix H H K) (a : H → K) : H → K := S⁻¹ *ᵥ a

/-- The scalar normalization factor of the stationary solution. -/
noncomputable def normalizer (S : Matrix H H K) (a : H → K) : K :=
  1 + ∑ i, injectionSolve S a i

/-- The generator block system with a normalization equation in the root row. -/
def normalizationMatrix (S : Matrix H H K) (a : H → K) :
    Matrix (Unit ⊕ H) (Unit ⊕ H) K :=
  fromBlocks 1 oneRow (-(column a)) S

lemma oneRow_inv (S : Matrix H H K) :
    oneRow * S⁻¹ = replicateRow Unit (returnTime S) := by
  ext i j
  simp [oneRow, returnTime, Matrix.mul_apply]

lemma inv_column (S : Matrix H H K) (a : H → K) :
    S⁻¹ * column a = replicateCol Unit (injectionSolve S a) := by
  ext i j
  simp [column, injectionSolve, Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma normalizer_dot (S : Matrix H H K) (a : H → K) :
    normalizer S a = 1 + ∑ i, returnTime S i * a i := by
  simp only [normalizer, returnTime, injectionSolve, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]

lemma normalization_schur (S : Matrix H H K) (a : H → K) :
    (1 : Matrix Unit Unit K) - oneRow * S⁻¹ * (-column a) =
      diagonal (fun _ : Unit => normalizer S a) := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_neg,
    Matrix.neg_apply, sub_neg_eq_add, Matrix.diagonal_apply_eq]
  simp only [Matrix.mul_apply, oneRow, column, Matrix.of_apply, one_mul]
  rw [normalizer_dot]
  rfl

/-- The Schur inverse is derived from the actual normalization matrix. -/
theorem normalization_inverse (S : Matrix H H K) (a : H → K)
    (hS : IsUnit S) (ht : normalizer S a ≠ 0) :
    (normalizationMatrix S a)⁻¹ =
      fromBlocks ((normalizer S a)⁻¹ • (1 : Matrix Unit Unit K))
        (-((normalizer S a)⁻¹ • replicateRow Unit (returnTime S)))
        ((normalizer S a)⁻¹ • replicateCol Unit (injectionSolve S a))
        (S⁻¹ - (normalizer S a)⁻¹ • vecMulVec (injectionSolve S a) (returnTime S)) := by
  cases hS.nonempty_invertible
  have hT : IsUnit ((1 : Matrix Unit Unit K) - oneRow * ⅟S * (-column a)) := by
    rw [Matrix.invOf_eq_nonsing_inv, normalization_schur]
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simpa only [Matrix.det_unique, Matrix.diagonal_apply_eq] using
      (isUnit_iff_ne_zero.mpr ht)
  cases hT.nonempty_invertible
  let : Invertible (fromBlocks (1 : Matrix Unit Unit K) oneRow (-column a) S) :=
    Matrix.fromBlocks₂₂Invertible _ _ _ _
  have hi := Matrix.invOf_fromBlocks₂₂_eq (1 : Matrix Unit Unit K) oneRow (-column a) S
  simp only [Matrix.invOf_eq_nonsing_inv] at hi
  have hTi : ((1 : Matrix Unit Unit K) - oneRow * S⁻¹ * (-column a))⁻¹ =
      (normalizer S a)⁻¹ • (1 : Matrix Unit Unit K) := by
    rw [normalization_schur, Matrix.inv_subsingleton]
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [Ring.inverse_eq_inv]
  rw [hTi] at hi
  rw [normalizationMatrix]
  convert hi using 1
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [Matrix.smul_mul, Matrix.one_mul, oneRow_inv]
  · simp only [Matrix.mul_neg, smul_neg, neg_neg, Matrix.mul_smul,
      Matrix.mul_one, inv_column]
  · simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, inv_column]
    rw [Matrix.mul_assoc, oneRow_inv, ← Matrix.vecMulVec_eq Unit]
    simp only [sub_eq_add_neg, smul_neg]

omit [Fintype E] [DecidableEq E] in
/-- DRE8's full `A-B` identity from the actual normalization inverse.
`Vt=[v0,VH]`, `Ubar=[0;U]`, `C=VH S⁻¹`, and `qᵀ=1ᵀS⁻¹`.
The source sign convention is `w=-(v0+C a)`. -/
theorem transfer_difference_rank_one (S : Matrix H H K) (a : H → K)
    (v0 : E → K) (VH : Matrix E H K) (U : Matrix H E K)
    (hS : IsUnit S) (ht : normalizer S a ≠ 0) :
    fromCols (column v0) VH * (normalizationMatrix S a)⁻¹ *
        fromRows (0 : Matrix Unit E K) U - VH * S⁻¹ * U =
      -(normalizer S a)⁻¹ •
        (vecMulVec (v0 + (VH * S⁻¹) *ᵥ a) (returnTime S) * U) := by
  rw [normalization_inverse S a hS ht, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, zero_add, Matrix.mul_sub,
    Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_vecMulVec]
  have hv : column v0 * replicateRow Unit (returnTime S) =
      vecMulVec v0 (returnTime S) := by
    exact (Matrix.vecMulVec_eq Unit v0 (returnTime S)).symm
  have hx : VH *ᵥ injectionSolve S a = (VH * S⁻¹) *ᵥ a := by
    rw [injectionSolve, Matrix.mulVec_mulVec]
  rw [hv, hx, Matrix.add_vecMulVec]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    smul_add, neg_smul]
  abel

/-- DRE9's source equation (9.2) for the physical root-star rate block. -/
theorem star_difference_rank_one (S : Matrix H H K) (a s : H → K)
    (hS : IsUnit S) (ht : normalizer S a ≠ 0) :
    fromCols (column (fun i => -a i)) (diagonal s) * (normalizationMatrix S a)⁻¹ *
        fromRows (0 : Matrix Unit H K) (1 : Matrix H H K) - diagonal s * S⁻¹ =
      (normalizer S a)⁻¹ •
        vecMulVec ((1 - diagonal s * S⁻¹) *ᵥ a) (returnTime S) := by
  have hh := transfer_difference_rank_one S a (fun i => -a i)
    (diagonal s) (1 : Matrix H H K) hS ht
  simp only [Matrix.mul_one] at hh
  rw [hh, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.add_apply, Pi.sub_apply]
  ring

/-- The transfer matrix formed using the full normalization inverse. -/
noncomputable def transferA (S : Matrix H H K) (a : H → K)
    (v0 : E → K) (VH : Matrix E H K) (U : Matrix H E K) : Matrix E E K :=
  fromCols (column v0) VH * (normalizationMatrix S a)⁻¹ * fromRows (0 : Matrix Unit E K) U

/-- The transfer matrix formed using only the killed-block inverse. -/
noncomputable def transferB (S : Matrix H H K) (VH : Matrix E H K)
    (U : Matrix H E K) : Matrix E E K := VH * S⁻¹ * U

/-- Source's linear injection system from an actual available root-star column.
The root-star columns of U are the identity; the hidden rows of v0 are zero.
No current equations or rank-one response are assumed. -/
theorem injection_system_from_star_column {F : Type*}
    (S : Matrix H H K) (a s : H → K) (DH : Matrix F H K) (Uhidden : Matrix H F K)
    (l : H) (hS : IsUnit S) (ht : normalizer S a ≠ 0)
    (hl : returnTime S l ≠ 0) :
    let v0 : H ⊕ F → K := Sum.elim (fun i => -a i) (fun _ => 0)
    let VH := fromRows (diagonal s) DH
    let U := fromCols (1 : Matrix H H K) Uhidden
    let Δ := transferA S a v0 VH U - transferB S VH U
    let u := (normalizer S a)⁻¹ • a
    (fun i => Δ (Sum.inl i) (Sum.inl l) / returnTime S l) =
      (1 - diagonal s * S⁻¹) *ᵥ u ∧
    (fun e => Δ (Sum.inr e) (Sum.inl l) / returnTime S l) =
      -((DH * S⁻¹) *ᵥ u) := by
  dsimp only
  let v0 : H ⊕ F → K := Sum.elim (fun i => -a i) (fun _ => 0)
  let VH := fromRows (diagonal s) DH
  let U := fromCols (1 : Matrix H H K) Uhidden
  have hd := transfer_difference_rank_one S a v0 VH U hS ht
  have hanchor : (returnTime S ᵥ* U) (Sum.inl l) = returnTime S l := by
    simp [U, Matrix.vecMul, dotProduct, Matrix.one_apply]
  have hrank : transferA S a v0 VH U - transferB S VH U =
      -(normalizer S a)⁻¹ • vecMulVec (v0 + (VH * S⁻¹) *ᵥ a) (returnTime S ᵥ* U) := by
    rw [transferA, transferB, hd, Matrix.vecMulVec_mul]
  constructor
  · ext i
    change (transferA S a v0 VH U - transferB S VH U) (Sum.inl i) (Sum.inl l) /
      returnTime S l = _
    rw [hrank]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hanchor,
      Pi.add_apply, v0, Sum.elim_inl, VH, Matrix.fromRows_mul,
      Matrix.fromRows_mulVec, Sum.elim_inl, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    field_simp [hl]
    ring
  · ext e
    change (transferA S a v0 VH U - transferB S VH U) (Sum.inr e) (Sum.inl l) /
      returnTime S l = _
    rw [hrank]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hanchor,
      Pi.add_apply, v0, Sum.elim_inr, zero_add, VH, Matrix.fromRows_mul,
      Matrix.fromRows_mulVec, Sum.elim_inr, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, Pi.neg_apply]
    field_simp [hl]

end CXS61.PhysicalRankOne
