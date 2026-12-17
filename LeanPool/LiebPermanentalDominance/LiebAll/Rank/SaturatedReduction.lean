/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedMatching
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedMatching
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedBranch
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.CoherentBranching

/-! # Applying a matching estimate after deleting a saturated row -/


open Equiv MonoidAlgebra Finset Matrix
open Lieb Lieb.SWD Lieb.Durfee.HD7
open scoped ComplexOrder
namespace Lieb.Durfee

variable {s d t : ℕ}

private theorem branch_same (β : Nat.Partition t)
    (u : (Fin t → Fin (d + 1)) → ℂ) (hu : branchLift le_rfl (centralProj (d := d) β) *ᵥ u = u) :
    centralProj β *ᵥ u = u := by
  have hsum : ∑ γ : Nat.Partition t, centralProj γ *ᵥ u = u := by
    rw [← Matrix.sum_mulVec, sum_centralProj_eq_one, Matrix.one_mulVec]
  rw [sum_eq_single β _ (by simp)] at hsum
  · exact hsum
  intro γ _ hne
  rw [← hu, Matrix.mulVec_mulVec, centralProj, branchLift_comm_tensorAction, ← centralProj,
    branchLift_not_hor, Matrix.zero_mulVec]
  intro hh
  apply hne
  apply ofPartition_injective
  refine le_antisymm ?_ hh.1
  apply YoungDiagram.cells_subset_iff.mp
  apply (eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hh.1) ?_).symm.subset
  rw [← YoungDiagram.card, ← YoungDiagram.card, YoungDiagram.card_ofPartition,
    YoungDiagram.card_ofPartition]

private theorem frozen_branch {k : ℕ} (hk : k ≤ s) (β : Nat.Partition (s - k))
    (v : (Fin s → Fin (d + 1)) → ℂ)
    (hv : branchLift (Nat.sub_le s k) (centralProj (d := d) β) *ᵥ v = v)
    (e : Fin (s - k) ⊕ Fin (s - (s - k)) ≃ Fin s) :
    let u := fun f => v (Sum.elim f (fun _ => Fin.last d) ∘ e.symm)
    centralProj β *ᵥ u = u := by
  let π := e.symm.trans (blockEquiv (Nat.sub_le s k))
  let b := permTensorMat π *ᵥ v
  have hb : branchLift (Nat.sub_le s k) (centralProj (d := d) β) *ᵥ b = b := by
    unfold b
    rw [Matrix.mulVec_mulVec, ← branchLift_comm_permTensorMat, ← Matrix.mulVec_mulVec, hv]
  have h := branch_same β _ (branchLift_evalLast le_rfl hk (centralProj β) (central_perm β) b hb)
  have he : (fun f => b (joinTail hk f fun _ => Fin.last d)) =
      (fun f => v (Sum.elim f (fun _ => Fin.last d) ∘ e.symm)) := by
    funext f
    simp only [b, Matrix.mulVec, dotProduct, permTensorMat_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    congr 1
    funext i
    simp [joinTail, joinFin, π]
    rfl
  rwa [he] at h

theorem hiSet_card (f : Fin s → Fin (d + 1)) :
    (hiSet d f).card = fillContent f (Fin.last d) := by
  unfold hiSet fillContent
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_last]
  omega

private theorem pattern_last {k : ℕ} (H : Finset (Fin s)) (hc : H.card = k)
    (e : Fin (s - k) ⊕ Fin (s - (s - k)) ≃ Fin s) (hl : ∀ i, e (Sum.inl i) ∉ H)
    (v : (Fin s → Fin (d + 1)) → ℂ) (hv : ∀ f, v f ≠ 0 → fillContent f (Fin.last d) = k) :
    (fun f => patR d v H (Sum.elim f (fun _ => Fin.last d) ∘ e.symm)) =
      (fun f => v (Sum.elim f (fun _ => Fin.last d) ∘ e.symm)) := by
  funext f
  let F := Sum.elim f (fun _ => Fin.last d) ∘ e.symm
  by_cases h : v F = 0
  · change patR d v H F = v F
    simp [patR, h]
  have hs : H ⊆ hiSet d F := by
    intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    rcases i with i | i
    · exact False.elim (hl i hj)
    simp [F,hiSet]
  have he : H = hiSet d F := eq_of_subset_of_card_le hs (by rw [hiSet_card, hv F h, hc])
  exact ite_eq_left he.symm

public theorem saturated_matching (γ : Nat.Partition s)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 = d + 1) (hds : d + 1 ≤ s)
    (β : Nat.Partition (s - (d + 1))) (hβ : YoungDiagram.ofPartition β =
      stripTail (YoungDiagram.ofPartition γ))
    (v : (Fin s → Fin (d + 1)) → ℂ) (hv : centralProj γ *ᵥ v = v)
    (w : (Fin (d + 1) → Fin (d + 1)) → ℂ) (hw' : ∀ g, w g ≠ 0 → ∀ j, (g j : ℕ) < d)
    (k : ℕ) (C : ℂ) (hcomp : ∀ u : (Fin (s-(d+1)) → Fin (d+1)) → ℂ,
      centralProj β *ᵥ u = u → C * mSumK (d+1) u w ≤ mSumK k u w) :
    C * mSumK (d+1) (lastProj d s (d+1) *ᵥ v) w ≤ mSumK k (lastProj d s (d+1) *ᵥ v) w := by
  let a := lastProj d s (d+1) *ᵥ v
  have ha : ∀ f, a f ≠ 0 → fillContent f (Fin.last d) = d+1 := by
    intro f h
    by_contra he
    exact h (by simp [a, lastProj_mulVec, he])
  have hp : branchLift (Nat.sub_le s (d+1)) (centralProj (d := d) β) *ᵥ a = a := by
    have he := branchLift_saturated (Nat.sub_le s (d+1)) γ
      (hw.trans (Nat.sub_sub_self hds).symm) β hβ v hv
    rw [Nat.sub_sub_self hds] at he
    change _ = a at he
    rw [← he, Matrix.mulVec_mulVec, branchLift_mul _ _ _ (central_perm β), centralProj_mul_self]
  rw [sum_patterns _ _ w hw', sum_patterns k _ w hw', mul_sum]
  refine sum_le_sum fun H _ => ?_
  by_cases hc : H.card = d+1
  · obtain ⟨e,hl,hr⟩ : ∃ e : Fin (s-(d+1)) ⊕ Fin (s-(s-(d+1))) ≃ Fin s,
        (∀ i, e (Sum.inl i) ∉ H) ∧ ∀ j, e (Sum.inr j) ∈ H := by
      rw [← hc]
      exact exists_equiv_split H
    have hhigh : ∀ f, patR d a H f ≠ 0 → ∀ i, f (e (Sum.inr i)) = Fin.last d := by
      intro f h i
      have he : hiSet d f = H := by
        by_contra hn
        exact h (by simp [patR,hn])
      have hi := (mem_filter.mp (show e (Sum.inr i) ∈ hiSet d f by rw [he]; exact hr i)).2
      apply Fin.ext
      rw [Fin.val_last]
      omega
    rw [pattern_moment e _ _ w hw' hhigh, pattern_moment e k _ w hw' hhigh,
      pattern_last H hc e hl a ha]
    exact hcomp _ (frozen_branch hds β a hp e)
  have hz : patR d a H = 0 := by
    funext f
    by_cases hf : a f = 0
    · simp [patR,hf]
    have he : hiSet d f ≠ H := fun h => hc (by rw [← h,hiSet_card,ha f hf])
    simp [patR,he]
  change C * mSumK (d+1) (patR d a H) w ≤ mSumK k (patR d a H) w
  simp [hz,mSumK,mVal]

end Lieb.Durfee
