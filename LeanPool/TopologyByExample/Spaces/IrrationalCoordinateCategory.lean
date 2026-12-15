/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.IrrationalCoordinateArcs

/-!
# Compactness and category of the irrational-coordinate plane

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace
namespace TopologyByExample.IrrationalCoordinatePlane

/-- The irrational-coordinate plane is dense in the real plane. -/
theorem dense_set : Dense irrationalCoordinateSet := by
  have h : Dense ({x : ℝ | Irrational x} ×ˢ (univ : Set ℝ)) :=
    dense_irrational.prod dense_univ
  have hsub : ({x : ℝ | Irrational x} ×ˢ (univ : Set ℝ)) ⊆ irrationalCoordinateSet := by
    intro p hp
    exact Or.inl hp.1
  exact Dense.mono hsub h

/-- The rational pairs are also dense in the real plane. -/
theorem dense_compl : Dense irrationalCoordinateSetᶜ := by
  apply (Rat.denseRange_cast.prodMap Rat.denseRange_cast).mono
  rintro p ⟨⟨a, b⟩, rfl⟩ hp
  rcases hp with hp | hp
  · exact a.not_irrational hp
  · exact b.not_irrational hp

/-- No compact subset contains a neighbourhood of any point. -/
theorem not_mem_nhds_of_isCompact {K : Set IrrationalCoordinatePlane}
    (hK : IsCompact K) (x : IrrationalCoordinatePlane) : K ∉ 𝓝 x := by
  intro hx
  obtain ⟨t, ht, htK⟩ := (mem_nhds_subtype _ _ _).mp hx
  obtain ⟨U, hUt, hU, hxU⟩ := mem_nhds_iff.mp ht
  have hc : IsClosed (Subtype.val '' K : Set (ℝ × ℝ)) :=
    (hK.image continuous_subtype_val).isClosed
  have hsub : U ⊆ Subtype.val '' K := by
    calc
      U ⊆ closure (U ∩ irrationalCoordinateSet) := dense_set.open_subset_closure_inter hU
      _ ⊆ Subtype.val '' K := closure_minimal (fun y hy ↦
        ⟨⟨y, hy.2⟩, htK (hUt hy.1), rfl⟩) hc
  obtain ⟨y, hyU, hyC⟩ := dense_compl.inter_open_nonempty U hU ⟨x.val, hxU⟩
  obtain ⟨z, _, hz⟩ := hsub hyU
  exact hyC (hz ▸ z.property)

/-- Every compact subset has empty interior. -/
theorem interior_compact_eq_empty {K : Set IrrationalCoordinatePlane} (hK : IsCompact K) :
    interior K = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact not_mem_nhds_of_isCompact hK x (mem_interior_iff_mem_nhds.mp hx)

/-- The space is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace : ¬ WeaklyLocallyCompactSpace IrrationalCoordinatePlane := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty IrrationalCoordinatePlane)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  exact not_mem_nhds_of_isCompact hK x hx

/-- The space is of second category. -/
theorem not_isMeagre_univ : ¬ IsMeagre (univ : Set IrrationalCoordinatePlane) :=
  not_isMeagre_of_isOpen isOpen_univ univ_nonempty

/-- The space is not a countable union of compact subsets. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace IrrationalCoordinatePlane := by
  intro h
  obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering
    (X := IrrationalCoordinatePlane)
  apply not_isMeagre_univ
  rw [← hcover]
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  change interior (closure (K n)) = ∅
  rw [(hK n).isClosed.closure_eq]
  exact interior_compact_eq_empty (hK n)

end TopologyByExample.IrrationalCoordinatePlane
