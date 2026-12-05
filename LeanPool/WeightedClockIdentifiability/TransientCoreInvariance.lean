/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.PhysicalRankOne

/-!
# DRE10 §6 and DRE11 §7: transient exterior block boundary

This is the algebraic boundary step with an arbitrary invertible exterior block,
not merely diagonal transient padding. The full inverse may have a nonzero
upper-right block. Core forcing, injections and controlled rate/incidence
data nevertheless preserve the selected physical transfers and root occupation.

Not proved here: constructing the directed forest from an ambient graph,
realizing these blocks by actual edge rates, expressing the response gaps as
polynomial guards, or transferring nonvanishing to strictly positive rates.
-/

@[expose] public section

namespace CXS6106n.TransientCoreInvariance
open Matrix CXS61.PhysicalRankOne
open scoped BigOperators
noncomputable section

variable {K H X E : Type*} [Field K]
variable [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]

/-- The upper triangular block matrix on the hidden core and exterior coordinates. -/
def boundary (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K) :
    Matrix (H ⊕ X) (H ⊕ X) K := fromBlocks S W 0 T

/-- The root-to-core injections extended by zero on the exterior. -/
def injections (a : H → K) : H ⊕ X → K := Sum.elim a (fun _ => 0)
/-- The core incidence matrix extended by zero rows on the exterior. -/
def incidence (U : Matrix H E K) : Matrix (H ⊕ X) E K := fromRows U 0
/-- The core rate rows extended by zero columns on the exterior. -/
def rateRows (V : Matrix E H K) : Matrix E (H ⊕ X) K := fromCols V 0

theorem boundary_isUnit (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (hS : IsUnit S) (hT : IsUnit T) : IsUnit (boundary S W T) :=
  Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hS,hT⟩

/-- The full upper-right inverse block is retained and need not vanish. -/
theorem boundary_inverse (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (hS : IsUnit S) (hT : IsUnit T) :
    (boundary S W T)⁻¹ = fromBlocks S⁻¹ (-(S⁻¹ * W * T⁻¹)) 0 T⁻¹ := by
  exact Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff S W T ⟨fun _ => hT,fun _ => hS⟩

theorem forced_solve (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (a : H → K) (hS : IsUnit S) (hT : IsUnit T) :
    injectionSolve (boundary S W T) (injections a) =
      Sum.elim (injectionSolve S a) (fun _ => 0) := by
  rw [injectionSolve,boundary_inverse S W T hS hT,Matrix.fromBlocks_mulVec]
  ext i
  cases i <;> simp [injections, injectionSolve, Matrix.mulVec, dotProduct]

/-- The whole full-inverse solve of every selected core column is unchanged. -/
theorem controlled_solve (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (U : Matrix H E K) (hS : IsUnit S) (hT : IsUnit T) :
    (boundary S W T)⁻¹ * incidence U = fromRows (S⁻¹ * U) (0 : Matrix X E K) := by
  rw [boundary_inverse S W T hS hT,incidence,Matrix.fromBlocks_mul_fromRows]
  simp

theorem selected_green_transfer (S : Matrix H H K) (W : Matrix H X K)
    (T : Matrix X X K) (V : Matrix E H K) (U : Matrix H E K)
    (hS : IsUnit S) (hT : IsUnit T) :
    rateRows V * (boundary S W T)⁻¹ * incidence U = V * S⁻¹ * U := by
  rw [Matrix.mul_assoc,controlled_solve S W T U hS hT,rateRows,
    Matrix.fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

theorem selected_injection (S : Matrix H H K) (W : Matrix H X K)
    (T : Matrix X X K) (V : Matrix E H K) (a : H → K)
    (hS : IsUnit S) (hT : IsUnit T) :
    (rateRows V * (boundary S W T)⁻¹) *ᵥ injections a = (V * S⁻¹) *ᵥ a := by
  rw [← Matrix.mulVec_mulVec]
  change rateRows V *ᵥ injectionSolve (boundary S W T) (injections a) = _
  rw [forced_solve S W T a hS hT,rateRows,Matrix.fromCols_mulVec_sumElim]
  simp [injectionSolve,Matrix.mulVec_mulVec]

theorem normalizer_eq (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (a : H → K) (hS : IsUnit S) (hT : IsUnit T) :
    normalizer (boundary S W T) (injections a) = normalizer S a := by
  rw [normalizer,forced_solve S W T a hS hT]
  simp [normalizer,Fintype.sum_sum_type]

/-- Exterior columns of return time may change, but core columns agree. -/
theorem returnTime_core (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (hS : IsUnit S) (hT : IsUnit T) (i : H) :
    returnTime (boundary S W T) (Sum.inl i) = returnTime S i := by
  simp [returnTime,boundary_inverse S W T hS hT,Fintype.sum_sum_type]

theorem selected_return_potential (S : Matrix H H K) (W : Matrix H X K)
    (T : Matrix X X K) (U : Matrix H E K) (hS : IsUnit S) (hT : IsUnit T) :
    returnTime (boundary S W T) ᵥ* incidence U = returnTime S ᵥ* U := by
  ext e
  simp [Matrix.vecMul,dotProduct,incidence,Fintype.sum_sum_type,
    returnTime_core S W T hS hT]

/-- DRE10's row expression `1ᵀ S⁻¹ U` is computed with the full inverse. -/
theorem selected_oneRow_potential (S : Matrix H H K) (W : Matrix H X K)
    (T : Matrix X X K) (U : Matrix H E K) (hS : IsUnit S) (hT : IsUnit T) :
    (oneRow * (boundary S W T)⁻¹) * incidence U = (oneRow * S⁻¹) * U := by
  ext i e
  simp only [oneRow_inv,Matrix.mul_apply,Matrix.replicateRow_apply,incidence,
    Fintype.sum_sum_type,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,
    Matrix.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  simp only [returnTime_core S W T hS hT]

theorem transferB_eq (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (V : Matrix E H K) (U : Matrix H E K) (hS : IsUnit S) (hT : IsUnit T) :
    transferB (boundary S W T) (rateRows V) (incidence U) = transferB S V U :=
  selected_green_transfer S W T V U hS hT

/-- Full normalized transfer equality is derived from the common physical
rank-one formula, not taken as a hypothesis. -/
theorem transferA_eq (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (a : H → K) (v0 : E → K) (V : Matrix E H K) (U : Matrix H E K)
    (hS : IsUnit S) (hT : IsUnit T) (ht : normalizer S a ≠ 0) :
    transferA (boundary S W T) (injections a) v0 (rateRows V) (incidence U) =
      transferA S a v0 V U := by
  have hfullt : normalizer (boundary S W T) (injections a) ≠ 0 := by
    rwa [normalizer_eq S W T a hS hT]
  have hf := transfer_difference_rank_one (boundary S W T) (injections a) v0
    (rateRows V) (incidence U) (boundary_isUnit S W T hS hT) hfullt
  have hc := transfer_difference_rank_one S a v0 V U hS ht
  change transferA (boundary S W T) (injections a) v0 (rateRows V) (incidence U) -
    transferB (boundary S W T) (rateRows V) (incidence U) = _ at hf
  change transferA S a v0 V U - transferB S V U = _ at hc
  have hd : transferA (boundary S W T) (injections a) v0 (rateRows V) (incidence U) -
      transferB (boundary S W T) (rateRows V) (incidence U) =
      transferA S a v0 V U - transferB S V U := by
    rw [hf,hc,normalizer_eq S W T a hS hT,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,
      selected_injection S W T V a hS hT,selected_return_potential S W T U hS hT]
  rw [transferB_eq S W T V U hS hT] at hd
  have hh := congrArg (fun M : Matrix E E K => M + transferB S V U) hd
  simpa only [sub_add_cancel] using hh

/-- The actual normalization matrix is a unit once the core normalizer is
nonzero; block invertibility alone does not supply this scalar condition. -/
theorem normalization_isUnit (S : Matrix H H K) (a : H → K)
    (hS : IsUnit S) (ht : normalizer S a ≠ 0) : IsUnit (normalizationMatrix S a) := by
  cases hS.nonempty_invertible
  unfold normalizationMatrix
  apply Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mpr
  rw [Matrix.invOf_eq_nonsing_inv,normalization_schur]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simpa only [Matrix.det_unique, Matrix.diagonal_apply_eq] using
    (isUnit_iff_ne_zero.mpr ht)

theorem boundary_normalization_isUnit (S : Matrix H H K) (W : Matrix H X K)
    (T : Matrix X X K) (a : H → K) (hS : IsUnit S) (hT : IsUnit T)
    (ht : normalizer S a ≠ 0) : IsUnit (normalizationMatrix (boundary S W T) (injections a)) := by
  apply normalization_isUnit _ _ (boundary_isUnit S W T hS hT)
  rwa [normalizer_eq S W T a hS hT]

/-- Baseline root occupation is the root entry of the actual full
normalization inverse and agrees with the isolated core. -/
theorem root_occupation_eq (S : Matrix H H K) (W : Matrix H X K) (T : Matrix X X K)
    (a : H → K) (hS : IsUnit S) (hT : IsUnit T) (ht : normalizer S a ≠ 0) :
    (normalizationMatrix (boundary S W T) (injections a))⁻¹ (Sum.inl ()) (Sum.inl ()) =
      (normalizationMatrix S a)⁻¹ (Sum.inl ()) (Sum.inl ()) := by
  have hfullt : normalizer (boundary S W T) (injections a) ≠ 0 := by
    rwa [normalizer_eq S W T a hS hT]
  rw [normalization_inverse _ _ (boundary_isUnit S W T hS hT) hfullt,
    normalization_inverse S a hS ht]
  simp [normalizer_eq S W T a hS hT]

end
end CXS6106n.TransientCoreInvariance
