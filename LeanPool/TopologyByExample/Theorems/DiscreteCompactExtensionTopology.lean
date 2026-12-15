/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionPreservation
public import LeanPool.TopologyByExample.Theorems.CompactOpenRefinement

/-!
# The compact-open extension on the original carrier

The sum-space construction is transported to the disjoint union of the original
carrier and its designated new points. The original inclusion is open, and the
construction preserves Hausdorffness, local compactness and first countability.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.DiscreteCompactExtension.Data

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable (D : Data (X := X) (ι := ι))

/-- First countability is preserved by adjoining the new sequence limits. -/
theorem firstCountable_model [FirstCountableTopology X] : FirstCountableTopology D.Model := by
  constructor
  intro z
  obtain ⟨x, rfl⟩ := D.bijective_pointMap.surjective z
  rcases x with x | j
  · change IsCountablyGenerated (𝓝 (D.old x))
    rw [← D.isOpenEmbedding_old.map_nhds_eq]
    infer_instance
  · exact (D.hasBasis_nhds_added j).isCountablyGenerated

/-- Each point still has a compact neighbourhood. -/
theorem weaklyLocallyCompact_model [WeaklyLocallyCompactSpace X] :
    WeaklyLocallyCompactSpace D.Model := by
  constructor
  intro z
  obtain ⟨x, rfl⟩ := D.bijective_pointMap.surjective z
  rcases x with x | j
  · obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
    exact ⟨D.old '' K, hKc.image D.isOpenEmbedding_old.continuous,
      D.isOpenEmbedding_old.image_mem_nhds.2 hKx⟩
  · exact ⟨D.tail j 0, D.isCompact_tail j 0,
      (D.isOpen_tail j 0).mem_nhds (D.added_mem_tail j 0)⟩

/-- Hausdorffness is preserved by the extension. -/
theorem t2Space_model [T2Space X] : T2Space D.Model := by
  let (j : ι) : WeaklyLocallyCompactSpace (Σ n, D.piece (j, n)) :=
    weaklyLocallyCompactSpace_sigma _
  infer_instance

/-- Local compactness is preserved for Hausdorff original spaces. -/
theorem locallyCompact_model [T2Space X] [WeaklyLocallyCompactSpace X] :
    LocallyCompactSpace D.Model := by
  let := D.t2Space_model
  let := D.weaklyLocallyCompact_model
  infer_instance

/-- Compact clopen local bases are preserved by the extension. -/
theorem zeroDimensional_model [T2Space X] [WeaklyLocallyCompactSpace X]
    [ZeroDimensionalSpace X] : ZeroDimensionalSpace D.Model := by
  let := D.t2Space_model
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro z
  rw [hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨x, rfl⟩ := D.bijective_pointMap.surjective z
    rcases x with x | j
    · change U ∈ 𝓝 (D.old x) at hU
      obtain ⟨K, hK, hKU⟩ := ((nhds_basis_compact_isClopen x).map D.old).mem_iff.1
        ((D.isOpenEmbedding_old.map_nhds_eq x).symm ▸ hU)
      exact ⟨D.old '' K, ⟨⟨(hK.1.image D.isOpenEmbedding_old.continuous).isClosed,
        D.isOpenEmbedding_old.isOpenMap _ hK.2.1.isOpen⟩,
        mem_image_of_mem _ hK.2.2⟩, hKU⟩
    · obtain ⟨m, _, hm⟩ := (D.hasBasis_nhds_added j).mem_iff.1 hU
      exact ⟨D.tail j m, ⟨D.isClopen_tail j m, D.added_mem_tail j m⟩, hm⟩
  · rintro ⟨K, ⟨hKo, hxK⟩, hKU⟩
    exact mem_of_superset (hKo.isOpen.mem_nhds hxK) hKU

/-- The extension on the actual carrier consisting of old and designated new points. -/
def Extension (_D : Data (X := X) (ι := ι)) := X ⊕ ι

instance : TopologicalSpace D.Extension :=
  TopologicalSpace.induced D.pointEquiv inferInstance

/-- The carrier topology is identified with the explicit compactified-sum model. -/
def modelHomeomorph : D.Extension ≃ₜ D.Model :=
  (show D.Extension ≃ D.Model from D.pointEquiv).toHomeomorphOfIsInducing ⟨rfl⟩

/-- The old-point inclusion into the actual carrier. -/
def oldInclusion : X → D.Extension := Sum.inl

/-- The designated new point in the actual carrier. -/
def newPoint : ι → D.Extension := Sum.inr

/-- The model sends an old carrier point to its original-space image. -/
@[simp]
theorem modelHomeomorph_old (x : X) : D.modelHomeomorph (D.oldInclusion x) = D.old x := rfl

/-- The model sends a new carrier point to the corresponding sequence limit. -/
@[simp]
theorem modelHomeomorph_new (j : ι) : D.modelHomeomorph (D.newPoint j) = D.added j := rfl

/-- The old-point inclusion carries exactly the original topology and is open. -/
theorem isOpenEmbedding_oldInclusion : IsOpenEmbedding D.oldInclusion :=
  D.modelHomeomorph.isOpenEmbedding.of_comp D.oldInclusion D.isOpenEmbedding_old

/-- The original-carrier extension remains first countable. -/
instance [FirstCountableTopology X] : FirstCountableTopology D.Extension := by
  let := D.firstCountable_model
  exact D.modelHomeomorph.isEmbedding.firstCountableTopology

/-- The original-carrier extension remains Hausdorff. -/
instance [T2Space X] : T2Space D.Extension := by
  let := D.t2Space_model
  exact D.modelHomeomorph.isEmbedding.t2Space

/-- The original-carrier extension remains locally compact. -/
instance [T2Space X] [WeaklyLocallyCompactSpace X] : LocallyCompactSpace D.Extension := by
  let := D.locallyCompact_model
  exact D.modelHomeomorph.isOpenEmbedding.locallyCompactSpace

/-- The original-carrier extension retains a clopen basis. -/
instance [T2Space X] [WeaklyLocallyCompactSpace X] [ZeroDimensionalSpace X] :
    ZeroDimensionalSpace D.Extension := by
  let := D.zeroDimensional_model
  apply ZeroDimensionalSpace.of_hasBasis
  intro x
  refine ⟨Set D.Model, (fun U ↦ IsClopen U ∧ D.modelHomeomorph x ∈ U),
    (fun U ↦ D.modelHomeomorph ⁻¹' U), (fun U hU ↦ hU.1.preimage
      D.modelHomeomorph.continuous), ?_⟩
  rw [D.modelHomeomorph.isInducing.nhds_eq_comap]
  exact (nhds_basis_isClopen (D.modelHomeomorph x)).comap _

end TopologyByExample.DiscreteCompactExtension.Data
