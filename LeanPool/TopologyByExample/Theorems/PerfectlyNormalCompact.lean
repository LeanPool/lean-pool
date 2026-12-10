/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClosedSetCollapse
public import Mathlib.Topology.Separation.GDelta
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Perfect normality of compact products and their closed images

A compact perfectly normal space has sigma-compact open subsets. A countable
base in one factor then makes all open subsets of its product with a compact
perfectly normal space sigma compact. Closed continuous images retain this
property and hence perfect normality.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample.SuslinCantorCone

variable {X : Type*} {Y : Type*} {Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Opens of a compact perfectly normal space are countable unions of compact sets. -/
theorem isSigmaCompact_open [CompactSpace X] [PerfectlyNormalSpace X]
    {U : Set X} (hU : IsOpen U) : IsSigmaCompact U := by
  obtain ⟨V, hV, he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have he' : U = ⋃ n, (V n)ᶜ := by
    rw [← compl_compl U, he, compl_iInter]
  rw [he']
  exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (hV n).isClosed_compl.isCompact

/-- A product of sigma-compact subsets is sigma compact. -/
theorem isSigmaCompact_prod {s : Set X} {t : Set Y}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ×ˢ t) := by
  obtain ⟨K, hK, rfl⟩ := hs
  obtain ⟨L, hL, rfl⟩ := ht
  rw [← iUnion_prod]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦ (hK p.1).prod (hL p.2)

/-- A countable base in one factor controls all open subsets of a compact product. -/
theorem isSigmaCompact_open_prod [CompactSpace X] [PerfectlyNormalSpace X]
    [SecondCountableTopology X] [CompactSpace Y] [PerfectlyNormalSpace Y]
    {U : Set (X × Y)} (hU : IsOpen U) : IsSigmaCompact U := by
  let B := countableBasis X
  let V (b : Set X) : Set Y := ⋃₀ {v : Set Y | IsOpen v ∧ b ×ˢ v ⊆ U}
  have hV (b : Set X) : IsOpen (V b) := isOpen_sUnion fun _ hv ↦ hv.1
  have hsub (b : Set X) : b ×ˢ V b ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, v, ⟨_, hv⟩, hy⟩
    exact hv ⟨hx, hy⟩
  have he : U = ⋃ b ∈ B, b ×ˢ V b := by
    apply Subset.antisymm
    · rintro ⟨x, y⟩ hxy
      obtain ⟨s, t, hs, ht, hx, hy, hst⟩ := isOpen_prod_iff.mp hU x y hxy
      obtain ⟨b, hb, hxb, hbs⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hs
      exact mem_iUnion₂.mpr ⟨b, hb, hxb, t, ⟨ht, (prod_mono hbs Subset.rfl).trans hst⟩, hy⟩
    · exact iUnion₂_subset fun b _ ↦ hsub b
  rw [he]
  apply isSigmaCompact_biUnion (countable_countableBasis X)
  intro b hb
  exact isSigmaCompact_prod (isSigmaCompact_open
    ((isBasis_countableBasis X).isOpen hb)) (isSigmaCompact_open (hV b))

/-- In a normal Hausdorff space, sigma-compact opens give perfect normality. -/
theorem perfectlyNormalSpace_of_sigmaCompact_opens [NormalSpace X] [T2Space X]
    (h : ∀ U : Set X, IsOpen U → IsSigmaCompact U) : PerfectlyNormalSpace X where
  closed_gdelta F hF := by
    obtain ⟨K, hK, he⟩ := h Fᶜ hF.isOpen_compl
    have he' : F = ⋂ n, (K n)ᶜ := by
      rw [← compl_compl F, ← he, compl_iUnion]
    rw [he']
    exact .iInter fun n ↦ (hK n).isClosed.isOpen_compl.isGδ

/-- Compact products are perfectly normal when one factor has a countable base. -/
theorem perfectlyNormalSpace_prod [CompactSpace X] [T2Space X] [PerfectlyNormalSpace X]
    [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [PerfectlyNormalSpace Y] :
    PerfectlyNormalSpace (X × Y) :=
  perfectlyNormalSpace_of_sigmaCompact_opens fun _ hU ↦ isSigmaCompact_open_prod hU

/-- A continuous surjection from a compact perfectly normal space onto a Hausdorff
space has a perfectly normal target. -/
theorem perfectlyNormalSpace_image [CompactSpace X] [PerfectlyNormalSpace X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f) : PerfectlyNormalSpace Y := by
  let : CompactSpace Y := hs.compactSpace hf
  apply perfectlyNormalSpace_of_sigmaCompact_opens
  intro U hU
  simpa only [image_preimage_eq U hs] using
    (isSigmaCompact_open (hU.preimage hf)).image hf

end TopologyByExample.SuslinCantorCone
