/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionComponents

/-!
# Height strips and separation sets in compact-open extensions

If the pieces converging to a new point lie at heights no greater than that
point's height, all finite-height initial strips stay open. Unions of the tails
at the lower new points give the separation set used to separate the two arms
left after removing an upper-right rectangle in the Nyikos construction.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.DiscreteCompactExtension.Data

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable (D : Data (X := X) (ι := ι)) (hx : X → ℕ) (hj : ι → ℕ)

/-- The height function extended to old and new points. -/
def height : D.Model → ℕ := Sum.elim hx hj ∘ D.pointEquiv.symm

/-- Heights of old points are unchanged. -/
@[simp]
theorem height_old (x : X) : D.height hx hj (D.old x) = hx x := by
  change Sum.elim hx hj (D.pointEquiv.symm (D.pointEquiv (.inl x))) = _
  rw [D.pointEquiv.symm_apply_apply]
  rfl

/-- The new points have their designated heights. -/
@[simp]
theorem height_added (j : ι) : D.height hx hj (D.added j) = hj j := by
  change Sum.elim hx hj (D.pointEquiv.symm (D.pointEquiv (.inr j))) = _
  rw [D.pointEquiv.symm_apply_apply]
  rfl

/-- A tail stays at or below the height of its new point. -/
theorem height_le_of_mem_tail
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j)
    {j : ι} {m : ℕ} {z : D.Model} (hz : z ∈ D.tail j m) :
    D.height hx hj z ≤ hj j := by
  rcases (D.mem_tail_iff j m z).1 hz with rfl | ⟨n, _, x, rfl⟩
  · rw [D.height_added]
  · rw [D.height_old]
    exact hpiece j n x.val x.property

/-- Finite-height initial strips remain open. -/
theorem isOpen_height_lt (hopen : ∀ k, IsOpen {x | hx x < k})
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j) (k : ℕ) :
    IsOpen {z | D.height hx hj z < k} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨w, rfl⟩ := D.bijective_pointMap.surjective z
  rcases w with x | j
  · have hxo : IsOpen (D.old '' {y | hx y < k}) :=
      D.isOpenEmbedding_old.isOpenMap _ (hopen k)
    apply mem_of_superset (hxo.mem_nhds (mem_image_of_mem _ ?_))
    · rintro _ ⟨y, hy, rfl⟩
      simpa only [mem_ofPred_eq, D.height_old] using hy
    · simpa only [Sum.elim_inl, mem_ofPred_eq, D.height_old] using hz
  · have hjk : hj j < k := by
      simpa only [Sum.elim_inr, mem_ofPred_eq, D.height_added] using hz
    exact mem_of_superset ((D.isOpen_tail j 0).mem_nhds (D.added_mem_tail j 0))
      (fun _ h ↦ (D.height_le_of_mem_tail hx hj hpiece h).trans_lt hjk)

/-- Removing the new points at and above height `k` leaves an open set. -/
def lowerArms (k : ℕ) : Set D.Model :=
  range D.old ∪ ⋃ j ∈ {j | hj j < k}, range (D.component j)

/-- The deleted-rectangle domain is open. -/
theorem isOpen_lowerArms (k : ℕ) : IsOpen (D.lowerArms hj k) :=
  D.isOpenEmbedding_old.isOpen_range.union
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (D.isOpenEmbedding_component j).isOpen_range)

/-- An old point always belongs to the deleted-rectangle domain. -/
theorem old_mem_lowerArms (k : ℕ) (x : X) : D.old x ∈ D.lowerArms hj k :=
  Or.inl (mem_range_self x)

/-- A new point belongs to that domain exactly when it lies below the cut. -/
theorem added_mem_lowerArms_iff (k : ℕ) (j : ι) :
    D.added j ∈ D.lowerArms hj k ↔ hj j < k := by
  constructor
  · rintro (h | h)
    · obtain ⟨x, he⟩ := h
      exact (D.old_ne_added x j he).elim
    · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 h
      have hij : i = j := D.component_index_unique hz (mem_range_self OnePoint.infty)
      exact hij ▸ hi
  · intro h
    exact Or.inr (mem_iUnion₂.2 ⟨j, h, mem_range_self OnePoint.infty⟩)

/-- The separation set left after removing the selected tails of the lower new points. -/
def separator (k : ℕ) : Set D.Model :=
  D.lowerArms hj k \ ⋃ j ∈ {j | hj j < k}, D.tail j k

/-- The separation set is open in the full extension. -/
theorem isOpen_separator (k : ℕ) : IsOpen (D.separator hj k) :=
  (D.isOpen_lowerArms hj k).sdiff
    (D.isClopen_biUnion_tails (fun _ ↦ k) {j | hj j < k}).isClosed

/-- The separation set contains only old points. -/
theorem separator_subset_old (k : ℕ) : D.separator hj k ⊆ range D.old := by
  intro z hz
  obtain ⟨w, rfl⟩ := D.bijective_pointMap.surjective z
  rcases w with x | j
  · exact mem_range_self x
  · exact False.elim (hz.2 (mem_iUnion₂.2 ⟨j,
      (D.added_mem_lowerArms_iff hj k j).1 hz.1, D.added_mem_tail j k⟩))

/-- Every old point above the height cut belongs to the separation set. -/
theorem old_mem_separator_of_le
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j)
    (k : ℕ) {x : X} (hkx : k ≤ hx x) : D.old x ∈ D.separator hj k := by
  refine ⟨D.old_mem_lowerArms hj k x, ?_⟩
  intro h
  obtain ⟨j, hjk, hxt⟩ := mem_iUnion₂.1 h
  have h := D.height_le_of_mem_tail hx hj hpiece hxt
  rw [D.height_old] at h
  exact (not_lt_of_ge hkx) (h.trans_lt hjk)

/-- Within a finite-height strip the separation set is the complement of the selected tails. -/
theorem separator_trace (k : ℕ) :
    {z : {z | D.height hx hj z < k} | z.val ∈ D.separator hj k} =
      ((Subtype.val : {z | D.height hx hj z < k} → D.Model) ⁻¹'
        (⋃ j ∈ {j | hj j < k}, D.tail j k))ᶜ := by
  ext z
  change (z.val ∈ D.lowerArms hj k ∧
    z.val ∉ (⋃ j ∈ {j | hj j < k}, D.tail j k)) ↔
    z.val ∉ (⋃ j ∈ {j | hj j < k}, D.tail j k)
  have hzA : z.val ∈ D.lowerArms hj k := by
    obtain ⟨w, hw⟩ := D.bijective_pointMap.surjective z.val
    rcases w with x | j
    · rw [← hw]
      exact D.old_mem_lowerArms hj k x
    · rw [← hw, Sum.elim_inr, D.added_mem_lowerArms_iff]
      simpa only [← hw, Sum.elim_inr, mem_ofPred_eq, D.height_added] using z.property
  exact and_iff_right hzA

/-- The separation set has clopen trace in every finite-height strip. -/
theorem isClopen_separator_trace (k : ℕ) :
    IsClopen {z : {z | D.height hx hj z < k} | z.val ∈ D.separator hj k} := by
  rw [D.separator_trace hx hj]
  exact ((D.isClopen_biUnion_tails (fun _ ↦ k) {j | hj j < k}).preimage
    continuous_subtype_val).compl

end TopologyByExample.DiscreteCompactExtension.Data
