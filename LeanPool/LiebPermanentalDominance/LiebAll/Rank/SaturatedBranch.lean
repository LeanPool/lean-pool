/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedOccupancy
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedOccupancy
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # Branching at a saturated coordinate -/


open Equiv MonoidAlgebra Finset Matrix
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {s d t : ℕ}

theorem branchLift_central_hermitian (ht : t ≤ s) (η : Nat.Partition t) :
    (branchLift ht (centralProj (d := d) η))ᴴ = branchLift ht (centralProj (d := d) η) := by
  simp only [branchLift, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, permTensorMat_conjTranspose, inv_inv, star_inv₀, star_natCast,
    liftCoh_conjTranspose, centralProj_conjTranspose, Matrix.mul_assoc]

theorem branchLift_not_hor (ht : t ≤ s) (η : Nat.Partition t) (γ : Nat.Partition s)
    (hh : ¬ IsHorizStripOver (YoungDiagram.ofPartition η) (YoungDiagram.ofPartition γ)) :
    branchLift ht (centralProj (d := d) η) * centralProj γ = 0 := by
  let P := branchLift ht (centralProj (d := d) η)
  let E := centralProj (d := d+1) γ
  have hP : P * P = P := by
    rw [branchLift_mul ht _ _ (central_perm η), centralProj_mul_self]
  have hE : E * E = E := centralProj_mul_self γ
  have hPE : E * P = P * E := branchLift_comm_tensorAction ht _ _
  have hzero : Matrix.trace (E * P) = 0 := by
    rw [trace_centralProj_mul_branchLift ht η γ _ (central_perm η) (centralProj_mul_self η),
      ite_eq_right hh]
  change P * E = 0
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul,
    branchLift_central_hermitian, centralProj_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc E,
    hP, hPE, Matrix.mul_assoc, hE, ← hPE, hzero]

theorem lastProj_central (ht : t ≤ s) (γ : Nat.Partition s) :
    lastProj d s (s - t) * centralProj γ =
    ∑ η : Nat.Partition t, branchLift ht (centralProj (d := d) η) * centralProj γ := by
  rw [lastProj_eq ht, ← sum_centralProj_eq_one, branchLift_sum, Matrix.sum_mul]

public theorem saturated_support (γ : Nat.Partition s)
    (v : (Fin s → Fin (d + 1)) → ℂ) (hv : centralProj γ *ᵥ v = v)
    (f : Fin s → Fin (d + 1)) (hf : v f ≠ 0) :
    fillContent f (Fin.last d) ≤ (YoungDiagram.ofPartition γ).rowLen 0 := by
  let k := fillContent f (Fin.last d)
  have hk : k ≤ s := by
    simpa [k, fillContent] using card_filter_le (univ : Finset (Fin s)) (fun i => f i = Fin.last d)
  by_contra! hc
  have hz : lastProj d s k * centralProj γ = 0 := by
    rw [show k = s-(s-k) by omega, lastProj_central (Nat.sub_le _ _)]
    refine sum_eq_zero fun η _ => branchLift_not_hor _ η γ fun h => ?_
    have hb := card_le_rowLen_of_isLegalRemoval
      (show IsLegalRemoval (YoungDiagram.ofPartition γ) _ from ⟨_,h,rfl⟩)
    rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h.1),
      ← YoungDiagram.card, ← YoungDiagram.card, YoungDiagram.card_ofPartition,
      YoungDiagram.card_ofPartition] at hb
    omega
  apply hf
  have he : (lastProj d s k *ᵥ v) f = 0 := by
    rw [← hv, Matrix.mulVec_mulVec, hz, Matrix.zero_mulVec, Pi.zero_apply]
  rwa [lastProj_mulVec, ite_eq_left rfl] at he

theorem branchLift_saturated (ht : t ≤ s) (γ : Nat.Partition s)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = s - t)
    (β : Nat.Partition t) (hβ : YoungDiagram.ofPartition β = stripTail (YoungDiagram.ofPartition γ))
    (v : (Fin s → Fin (d + 1)) → ℂ) (hv : centralProj γ *ᵥ v = v) :
    branchLift ht (centralProj (d := d) β) *ᵥ v = lastProj d s (s - t) *ᵥ v := by
  rw [← hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, lastProj_central ht,
    sum_eq_single β _ (by simp)]
  intro η _ hne
  apply branchLift_not_hor
  intro h
  have hc := eq_fullStrip_of_card_eq
    (show IsLegalRemoval (YoungDiagram.ofPartition γ) _ from ⟨_,h,rfl⟩)
    (by rw [card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr h.1), ← YoungDiagram.card,
      ← YoungDiagram.card, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition, hw])
  rw [fullStrip_eq_sdiff_stripTail] at hc
  apply hne
  apply ofPartition_injective
  rw [hβ]
  have hsub := YoungDiagram.cells_subset_iff.mpr h.1
  have hsub' := YoungDiagram.cells_subset_iff.mpr (isHorizStripOver_stripTail
    (YoungDiagram.ofPartition γ)).1
  have he := congrArg ((YoungDiagram.ofPartition γ).cells \ ·) hc
  rw [Finset.sdiff_sdiff_eq_self hsub, Finset.sdiff_sdiff_eq_self hsub'] at he
  exact le_antisymm (YoungDiagram.cells_subset_iff.mpr he.subset)
    (YoungDiagram.cells_subset_iff.mpr he.symm.subset)

end Lieb.Durfee
