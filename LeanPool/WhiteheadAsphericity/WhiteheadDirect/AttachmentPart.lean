/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.CyclicTowers.Collar

/-!
# Attaching disks in two groups

When the indices are a disjoint sum, include the second group of closed
disks in the lower space. The first group keeps exactly the same charts.
-/

@[expose] public section

open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
noncomputable section
namespace WhiteheadDirect

variable {X J K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [Finite J] [Finite K] {n : ℕ} (a : Attachment X (J ⊕ K) n)

/-- The subset occupied by the retained part of the attachment. -/
def partSpace : Set X :=
  {x | x ∈ a.lower ∨ ∃ k z, a.chart (.inr k) z = x}

omit [CompactSpace X] [Finite J] in
theorem partSpace_closed : IsClosed (partSpace a) := by
  let d : C((Σ _ : K, Disk n),X) :=
    ⟨fun u => a.chart (.inr u.1) u.2, continuous_sigma fun k => (a.chart (.inr k)).continuous⟩
  have he : partSpace a = a.lower ∪ range d := by
    ext x
    constructor
    · rintro (h|⟨k,z,h⟩)
      · exact .inl h
      · exact .inr ⟨⟨k,z⟩,h⟩
    · rintro (h|⟨⟨k,z⟩,h⟩)
      · exact .inl h
      · exact .inr ⟨k,z,h⟩
  rw [he]
  exact a.closed_lower.union (isCompact_range d.continuous).isClosed

/-- View the attachment as adding just the first group of disks to the
union of the old lower space and all disks of the second group. -/
def attachmentPart : Attachment X J n where
  lower := partSpace a
  closed_lower := partSpace_closed a
  chart j := a.chart (.inl j)
  boundary j z h := .inl (a.boundary (.inl j) z h)
  interior j z hz := by
    rintro (h|⟨k,w,h⟩)
    · exact a.interior (.inl j) z hz h
    rcases (Attachment.disk_norm_le w).lt_or_eq with hw|hw
    · exact Sum.inl_ne_inr (a.disjoint (.inl j) (.inr k) z w hz hw h.symm).1
    · exact a.interior (.inl j) z hz (h ▸ a.boundary (.inr k) w hw)
  disjoint j k z w hz hw h :=
    (a.disjoint (.inl j) (.inl k) z w hz hw h).imp_left Sum.inl.inj
  quotient := by
    let : CompactSpace (partSpace a) := isCompact_iff_compactSpace.mp (partSpace_closed a).isCompact
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,
        continuous_sigma fun j => (a.chart (.inl j)).continuous⟩)
    intro x
    obtain ⟨w|⟨j|k,z⟩,rfl⟩ := a.quotient.surjective x
    · exact ⟨.inl ⟨w.val,.inl w.property⟩,rfl⟩
    · exact ⟨.inr ⟨j,z⟩,rfl⟩
    · exact ⟨.inl ⟨a.chart (.inr k) z,.inr ⟨k,z,rfl⟩⟩,rfl⟩

theorem attachmentPart.mem_lower_iff (x : X) :
    x ∈ (attachmentPart a).lower ↔ x ∈ a.lower ∨ ∃ k z, a.chart (.inr k) z = x := Iff.rfl

theorem attachmentPart.chart (j : J) : (attachmentPart a).chart j = a.chart (.inl j) := rfl

end WhiteheadDirect
