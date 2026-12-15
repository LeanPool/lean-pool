/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionHeight

/-!
# Preserving clopen traces in finite-height strips

Earlier separation sets need not stay closed in the whole extension. It suffices
to preserve their closed traces below a height cut. Only sequences whose new
points lie below that cut require eventual avoidance of the old separation set.
This is the invariant used for the Nyikos sets `W` and `G`.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.DiscreteCompactExtension.Data

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable (D : Data (X := X) (ι := ι)) (hx : X → ℕ) (hj : ι → ℕ)

/-- The complement of an old separation set remains open below the cut if all
    new points below that cut have tails avoiding it. -/
theorem isOpen_height_sdiff_old_image {F : Set X} {k : ℕ}
    (hcompl : IsOpen {x | hx x < k ∧ x ∉ F})
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j)
    (havoid : ∀ j, hj j < k → ∃ m, ∀ n, m ≤ n → Disjoint F (D.piece (j, n))) :
    IsOpen {z | D.height hx hj z < k ∧ z ∉ D.old '' F} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hzF⟩
  obtain ⟨w, rfl⟩ := D.bijective_pointMap.surjective z
  rcases w with x | j
  · have hxk : hx x < k := by
      simpa only [Sum.elim_inl, D.height_old] using hz
    have hxF : x ∉ F := fun h ↦ hzF (mem_image_of_mem D.old h)
    have hV := D.isOpenEmbedding_old.isOpenMap _ hcompl
    refine mem_of_superset (hV.mem_nhds (mem_image_of_mem _ ⟨hxk, hxF⟩)) ?_
    rintro _ ⟨y, ⟨hyk, hyF⟩, rfl⟩
    exact ⟨by simpa only [D.height_old] using hyk,
      fun h ↦ hyF ((D.old_mem_image F y).1 h)⟩
  · have hjk : hj j < k := by
      simpa only [Sum.elim_inr, D.height_added] using hz
    obtain ⟨m, hm⟩ := havoid j hjk
    refine mem_of_superset ((D.isOpen_tail j m).mem_nhds (D.added_mem_tail j m)) ?_
    intro z hz
    refine ⟨(D.height_le_of_mem_tail hx hj hpiece hz).trans_lt hjk, ?_⟩
    rintro ⟨x, hxF, rfl⟩
    obtain ⟨n, hn, hxK⟩ := (D.old_mem_tail_iff j m x).1 hz
    exact disjoint_left.1 (hm n hn) hxF hxK

/-- Closed traces below a cut are preserved by eventual avoidance at the lower new points. -/
theorem isClosed_old_trace_of_eventually_disjoint {F : Set X} {k : ℕ}
    (hcompl : IsOpen {x | hx x < k ∧ x ∉ F})
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j)
    (havoid : ∀ j, hj j < k → ∃ m, ∀ n, m ≤ n → Disjoint F (D.piece (j, n))) :
    IsClosed {z : {z | D.height hx hj z < k} | z.val ∈ D.old '' F} := by
  rw [← isOpen_compl_iff]
  have h := (D.isOpen_height_sdiff_old_image hx hj hcompl hpiece havoid).preimage
    (continuous_subtype_val : Continuous (Subtype.val : {z | D.height hx hj z < k} → D.Model))
  convert h using 1
  ext z
  simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage]
  exact (and_iff_right z.property).symm

/-- Open separation sets retain clopen finite-height traces under the same condition. -/
theorem isClopen_old_trace_of_eventually_disjoint {F : Set X} {k : ℕ}
    (hFo : IsOpen F) (hcompl : IsOpen {x | hx x < k ∧ x ∉ F})
    (hpiece : ∀ j n x, x ∈ D.piece (j, n) → hx x ≤ hj j)
    (havoid : ∀ j, hj j < k → ∃ m, ∀ n, m ≤ n → Disjoint F (D.piece (j, n))) :
    IsClopen {z : {z | D.height hx hj z < k} | z.val ∈ D.old '' F} :=
  ⟨D.isClosed_old_trace_of_eventually_disjoint hx hj hcompl hpiece havoid,
    (D.isOpenEmbedding_old.isOpenMap _ hFo).preimage continuous_subtype_val⟩

end TopologyByExample.DiscreteCompactExtension.Data
