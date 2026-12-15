/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerPlaneQuotient
public import LeanPool.TopologyByExample.Theorems.Composants

/-!
# An actual planar indecomposable continuum with a literal Cantor strip

Binary inverse-branch coding is onto the tent inverse limit. Its quotient
property descends the explicit polygonal-arch parametrization to a closed
plane embedding. The resulting homeomorphism proves that the compact plane
carrier is nondegenerate, connected and indecomposable, while retaining its
exact rectangular Cantor strip.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample

/-- Indecomposability of compact connected covers is preserved by a homeomorphism. -/
theorem IndecomposableSpace.of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IndecomposableSpace X) (e : X ≃ₜ Y) :
    IndecomposableSpace Y := by
  intro A B hAc hA hBc hB hcover
  have hcov : e ⁻¹' A ∪ e ⁻¹' B = univ := by rw [← preimage_union, hcover, preimage_univ]
  rcases hX _ _ (e.isCompact_preimage.mpr hAc) (e.isPreconnected_preimage.mpr hA)
      (e.isCompact_preimage.mpr hBc) (e.isPreconnected_preimage.mpr hB) hcov with h | h
  · left
    exact eq_univ_of_forall fun y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      exact show x ∈ e ⁻¹' A from h ▸ mem_univ x
  · right
    exact eq_univ_of_forall fun y ↦ by
      obtain ⟨x, rfl⟩ := e.surjective y
      exact show x ∈ e ⁻¹' B from h ▸ mem_univ x

namespace BucketHandle

/-- Every actual inverse-limit point has a binary inverse-branch code. -/
theorem surjective_binaryCoding : Function.Surjective binaryCoding := by
  intro x
  let s : ℕ → Bool := fun n ↦ decide (1 / 2 < (x.val (n + 1) : ℝ))
  have hcoord (n : ℕ) : binaryCoordinate n (s, x.val 0) = x.val n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (if s n then rightBranch (binaryCoordinate n (s, x.val 0))
        else leftBranch (binaryCoordinate n (s, x.val 0))) = _
      rw [ih, ← x.property n]
      exact branch_selected (x.val (n + 1))
  exact ⟨(s, x.val 0), Subtype.ext (funext hcoord)⟩

/-- Compact binary coding is a quotient map onto the actual tent inverse limit. -/
theorem isQuotientMap_binaryCoding : IsQuotientMap binaryCoding :=
  IsQuotientMap.of_surjective_continuous surjective_binaryCoding binaryCoding.continuous

end BucketHandle

namespace MillerPlane

open BucketHandle

/-- A chosen binary code for each point of the inverse limit. -/
def codeSection (x : BucketHandle.Space) : (ℕ → Bool) × I := (surjective_binaryCoding x).choose

/-- The chosen code represents exactly its specified inverse-limit point. -/
theorem binaryCoding_codeSection (x : BucketHandle.Space) : binaryCoding (codeSection x) = x :=
  (surjective_binaryCoding x).choose_spec

/-- The descended actual plane map from the tent inverse limit. -/
def embeddingMap (x : BucketHandle.Space) : ℝ × ℝ := parameterMap (codeSection x)

/-- Descending the parametrization retains every original plane value. -/
theorem embeddingMap_binaryCoding (p : (ℕ → Bool) × I) :
    embeddingMap (binaryCoding p) = parameterMap p :=
  parameterMap_eq_of_binaryCoding_eq (binaryCoding_codeSection (binaryCoding p))

/-- The descended plane map is continuous by the actual quotient property. -/
theorem continuous_embeddingMap : Continuous embeddingMap := by
  apply isQuotientMap_binaryCoding.continuous_iff.mpr
  have he : embeddingMap ∘ binaryCoding = parameterMap := funext embeddingMap_binaryCoding
  rw [he]
  exact parameterMap.continuous

/-- The exact fibre theorem makes the descended map injective. -/
theorem injective_embeddingMap : Function.Injective embeddingMap := by
  intro x y he
  have h := binaryCoding_eq_of_parameterMap_eq he
  simpa only [binaryCoding_codeSection] using h

/-- The descended map has exactly the explicit compact plane carrier as range. -/
theorem range_embeddingMap : range embeddingMap = carrier := by
  apply Subset.antisymm
  · rintro z ⟨x, rfl⟩
    exact ⟨codeSection x, rfl⟩
  · rintro z ⟨p, rfl⟩
    exact ⟨binaryCoding p, embeddingMap_binaryCoding p⟩

/-- The tent inverse limit is actually embedded as a closed subset of the plane. -/
theorem isClosedEmbedding_embeddingMap : IsClosedEmbedding embeddingMap :=
  continuous_embeddingMap.isClosedEmbedding injective_embeddingMap

/-- The explicit planar carrier is homeomorphic to the actual tent inverse limit. -/
def carrierHomeomorph : BucketHandle.Space ≃ₜ carrier :=
  isClosedEmbedding_embeddingMap.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr range_embeddingMap)

instance : CompactSpace carrier := carrierHomeomorph.compactSpace

instance : Nontrivial carrier := carrierHomeomorph.symm.toEquiv.nontrivial

instance : ConnectedSpace carrier :=
  carrierHomeomorph.surjective.connectedSpace carrierHomeomorph.continuous

/-- The actual plane carrier is a connected compact subset. -/
theorem isConnected_carrier : IsConnected carrier :=
  isConnected_iff_connectedSpace.mpr inferInstance

/-- The actual plane carrier is indecomposable. -/
theorem indecomposable_carrier : IndecomposableSpace carrier :=
  BucketHandle.indecomposable.of_homeomorph carrierHomeomorph

end MillerPlane
end TopologyByExample
