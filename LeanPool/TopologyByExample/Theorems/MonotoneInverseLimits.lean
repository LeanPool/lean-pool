/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HereditarilyUnicoherentSubcontinua

/-!
# Monotone inverse limits without onto bonding maps

The actual coordinate images are compact connected subspaces. Hereditary
unicoherence preserves connected fibers when bonding maps are restricted to
these images. Passing to this onto system proves local connectedness of the
original limit without imposing surjectivity on the original maps.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.SequentialInverseLimit

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable (f : ∀ n, C(X (n + 1), X n))

/-- The bonding maps preserve the actual coordinate images of the inverse limit. -/
theorem mapsTo_projection_ranges (n : ℕ) :
    MapsTo (f n) (range (projection f (n + 1))) (range (projection f n)) := by
  rintro y ⟨x, rfl⟩
  exact ⟨x, (bonding_projection f n x).symm⟩

/-- Bonding maps restricted to the actual coordinate images are onto. -/
theorem surjective_restrict_projection_ranges (n : ℕ) :
    Function.Surjective
      (restrictBonding f (fun n ↦ range (projection f n)) (mapsTo_projection_ranges f) n) := by
  rintro ⟨y, x, rfl⟩
  exact ⟨⟨projection f (n + 1) x, ⟨x, rfl⟩⟩, Subtype.ext (bonding_projection f n x)⟩

/-- Restricting to the actual coordinate images loses no point of the inverse limit. -/
theorem surjective_restrictInclusion_projection_ranges :
    Function.Surjective
      (restrictInclusion f (fun n ↦ range (projection f n)) (mapsTo_projection_ranges f)) := by
  apply Set.range_eq_univ.mp
  rw [range_restrictInclusion]
  exact eq_univ_of_forall fun x n ↦ ⟨x, rfl⟩

variable [∀ n, CompactSpace (X n)] [∀ n, T2Space (X n)]
variable [∀ n, ConnectedSpace (X n)]

/-- Every actual coordinate image of a compact continuum inverse sequence is a continuum. -/
theorem isConnected_projection_range (n : ℕ) : IsConnected (range (projection f n)) :=
  isConnected_range (projection f n).continuous

/-- Monotonicity survives restriction to actual coordinate images when the factors are HUC. -/
theorem hasConnectedFibers_restrict_projection_ranges
    (hX : ∀ n, HereditarilyUnicoherentSpace (X n))
    (hconn : ∀ n, HasConnectedFibers (f n)) (n : ℕ) :
    HasConnectedFibers
      (restrictBonding f (fun n ↦ range (projection f n)) (mapsTo_projection_ranges f) n) := by
  intro y
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val ''
      (restrictBonding f (fun n ↦ range (projection f n))
        (mapsTo_projection_ranges f) n ⁻¹' {y}) =
      f n ⁻¹' {y.val} ∩ range (projection f (n + 1)) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨congrArg Subtype.val (mem_singleton_iff.mp ha), a.property⟩
    · rintro ⟨hz, hr⟩
      exact ⟨⟨z, hr⟩, Subtype.ext (mem_singleton_iff.mp hz), rfl⟩
  rw [he]
  exact hX (n + 1) _ _ ((isClosed_singleton.preimage (f n).continuous).isCompact)
    (hconn n y.val) (isCompact_range (projection f (n + 1)).continuous)
    (isConnected_projection_range f (n + 1)).isPreconnected

/-- Non-onto monotone inverse sequences of locally connected HUC continua are locally connected. -/
theorem locallyConnectedSpace_of_monotone_nononto [∀ n, LocallyConnectedSpace (X n)]
    (hX : ∀ n, HereditarilyUnicoherentSpace (X n))
    (hconn : ∀ n, HasConnectedFibers (f n)) : LocallyConnectedSpace (Limit f) := by
  let S : (n : ℕ) → Set (X n) := fun n ↦ range (projection f n)
  let g := restrictBonding f S (mapsTo_projection_ranges f)
  let : ∀ n, CompactSpace (S n) := fun n ↦
    isCompact_iff_compactSpace.mp (isCompact_range (projection f n).continuous)
  let : ∀ n, ConnectedSpace (S n) := fun n ↦
    isConnected_iff_connectedSpace.mp (isConnected_projection_range f n)
  let : ∀ n, LocallyConnectedSpace (S n) := fun n ↦
    (hX n).locallyConnectedSpace_subtype (isCompact_range (projection f n).continuous)
      (isConnected_projection_range f n).isPreconnected
  let : LocallyConnectedSpace (Limit (X := fun n ↦ S n) g) :=
    locallyConnectedSpace_of_monotone (X := fun n ↦ S n) g
      (surjective_restrict_projection_ranges f)
      (hasConnectedFibers_restrict_projection_ranges f hX hconn)
  let j := restrictInclusion f S (mapsTo_projection_ranges f)
  exact (j.continuous.isClosedMap.isQuotientMap j.continuous
    (surjective_restrictInclusion_projection_ranges f)).isCoinducing.locallyConnectedSpace

/-- A monotone inverse limit preserves the locally connected HUC continuum structure
without onto maps. -/
theorem huc_continuum_monotone_limit [∀ n, LocallyConnectedSpace (X n)]
    (hX : ∀ n, HereditarilyUnicoherentSpace (X n))
    (hconn : ∀ n, HasConnectedFibers (f n)) :
    CompactSpace (Limit f) ∧ ConnectedSpace (Limit f) ∧
      LocallyConnectedSpace (Limit f) ∧ HereditarilyUnicoherentSpace (Limit f) :=
  ⟨inferInstance, inferInstance, locallyConnectedSpace_of_monotone_nononto f hX hconn,
    hereditarilyUnicoherentSpace f hX⟩

end TopologyByExample.SequentialInverseLimit
