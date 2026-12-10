/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendriteRetractions
public import LeanPool.TopologyByExample.Theorems.ArcAttachmentMaps

/-!
# Identifying finite hull extensions with actual interval attachments

Adjoining a point outside a closed connected subset adds exactly the arc
from its first-point gate. The resulting union is homeomorphic to the actual
interval-attachment carrier. This homeomorphism fixes the old subset and
intertwines the first-point retraction with the coordinate projection.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable [LocallyPathConnectedSpace X] [ArcConnectedSpace X]
variable (hX : NoSimpleClosedCurve X) (K : Set X) (hK : IsClosed K) (hne : K.Nonempty)
variable (y : X) (hy : y ∉ K)

/-- The chosen first-point gate, regarded as a point of the old subset. -/
def gatePoint : K := ⟨gateMap K hK hne y, (gateMap_isGate hK hne y).1⟩

omit [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X] in
include hy in
/-- A point outside the target differs from its gate. -/
theorem gatePoint_ne : (gatePoint K hK hne y).val ≠ y := by
  intro he
  exact hy (he ▸ (gatePoint K hK hne y).property)

/-- An actual injective path along the newly added gate arc. -/
def gateArc : Path (gatePoint K hK hne y).val y :=
  (ArcConnectedSpace.exists_injective_path _ _ (gatePoint_ne K hK hne y hy)).choose

omit [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X] in
/-- The new gate arc is injective. -/
theorem injective_gateArc : Function.Injective (gateArc K hK hne y hy) :=
  (ArcConnectedSpace.exists_injective_path _ _ (gatePoint_ne K hK hne y hy)).choose_spec

omit [CompactSpace X] in
include hX in
/-- The path parametrizes exactly the intrinsic arc from the gate to the new point. -/
theorem range_gateArc : range (gateArc K hK hne y hy) = arcHull (gatePoint K hK hne y).val y :=
  range_eq_arcHull hX _ (injective_gateArc K hK hne y hy)

omit [CompactSpace X] in
include hX in
/-- The new arc meets the old connected target only at its gate. -/
theorem gateArc_inter_target : range (gateArc K hK hne y hy) ∩ K =
    {(gatePoint K hK hne y).val} := by
  rw [range_gateArc hX, arcHull_comm]
  exact (gateMap_isGate hK hne y).2

/-- Glue the old subset and its new gate arc into the original space. -/
def gateAttachmentMap : C(ArcAttachment.Space (gatePoint K hK hne y), X) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact ArcAttachment.extend (gatePoint K hK hne y) ⟨Subtype.val, continuous_subtype_val⟩
    (gateArc K hK hne y hy).toContinuousMap (gateArc K hK hne y hy).source

omit [LocallyPathConnectedSpace X] in
/-- The gate attachment map fixes the old subset exactly. -/
theorem gateAttachmentMap_base (x : K) :
    gateAttachmentMap K hK hne y hy (ArcAttachment.base (gatePoint K hK hne y) x) = x.val :=
  ArcAttachment.extensionFun_base _ _ _ _

omit [LocallyPathConnectedSpace X] in
/-- The gate attachment map follows its prescribed new arc. -/
theorem gateAttachmentMap_arm (t : I) :
    gateAttachmentMap K hK hne y hy (ArcAttachment.arm (gatePoint K hK hne y) t) =
      gateArc K hK hne y hy t :=
  ArcAttachment.extensionFun_arm _ _ _ (gateArc K hK hne y hy).source t

include hX in
/-- The old subset and its gate arc are embedded without new identifications. -/
theorem injective_gateAttachmentMap : Function.Injective (gateAttachmentMap K hK hne y hy) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  apply ArcAttachment.injective_extend _ _ _ (gateArc K hK hne y hy).source Subtype.val_injective
    (injective_gateArc K hK hne y hy)
  change range (Subtype.val : K → X) ∩ range (gateArc K hK hne y hy) ⊆ _
  rw [Subtype.range_val, inter_comm, gateArc_inter_target hX]
  exact subset_rfl

/-- The actual enlarged continuum obtained by adding the gate arc. -/
def gateAttachmentCarrier : Set X := K ∪ arcHull (gatePoint K hK hne y).val y

include hX in
/-- The map's range is exactly the enlarged continuum. -/
theorem range_gateAttachmentMap : range (gateAttachmentMap K hK hne y hy) =
    gateAttachmentCarrier K hK hne y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  rw [gateAttachmentMap, ArcAttachment.range_extend]
  change range (Subtype.val : K → X) ∪ range (gateArc K hK hne y hy) = _
  rw [Subtype.range_val, range_gateArc hX]
  rfl

/-- The actual homeomorphism from an interval attachment to the enlarged subcontinuum. -/
def gateAttachmentHomeomorph :
    ArcAttachment.Space (gatePoint K hK hne y) ≃ₜ gateAttachmentCarrier K hK hne y := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact ((gateAttachmentMap K hK hne y hy).continuous.isClosedEmbedding
    (injective_gateAttachmentMap hX K hK hne y hy)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_gateAttachmentMap hX K hK hne y hy))

/-- The homeomorphism fixes the old subset pointwise in the ambient space. -/
theorem gateAttachmentHomeomorph_base (x : K) :
    (gateAttachmentHomeomorph hX K hK hne y hy
      (ArcAttachment.base (gatePoint K hK hne y) x)).val = x.val :=
  gateAttachmentMap_base K hK hne y hy x

/-- The new endpoint is sent to the adjoined point. -/
theorem gateAttachmentHomeomorph_tip :
    (gateAttachmentHomeomorph hX K hK hne y hy
      (ArcAttachment.arm (gatePoint K hK hne y) 1)).val = y := by
  change gateAttachmentMap K hK hne y hy (ArcAttachment.arm (gatePoint K hK hne y) 1) = y
  rw [gateAttachmentMap_arm]
  exact (gateArc K hK hne y hy).target

include hX in
/-- The first-point retraction corresponds exactly to the attachment projection. -/
theorem gateMap_gateAttachmentMap (hconn : IsPreconnected K)
    (z : ArcAttachment.Space (gatePoint K hK hne y)) :
    gateMap K hK hne (gateAttachmentMap K hK hne y hy z) =
      (ArcAttachment.projection (gatePoint K hK hne y) z).val := by
  have hz : z ∈ range (ArcAttachment.base (gatePoint K hK hne y)) ∪
      range (ArcAttachment.arm (gatePoint K hK hne y)) :=
    ArcAttachment.range_base_union_range_arm (gatePoint K hK hne y) ▸ mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨t, rfl⟩
  · rw [gateAttachmentMap_base]
    exact gateMap_eq_self hX hK hne hconn x.property
  · rw [gateAttachmentMap_arm]
    apply gateMap_eq_of_gate hX hK hne hconn
    apply IsGate.of_mem_arcHull hX (gateMap_isGate hK hne y)
    change gateArc K hK hne y hy t ∈ arcHull y (gatePoint K hK hne y).val
    rw [← arcHull_comm (gatePoint K hK hne y).val y, ← range_gateArc hX]
    exact mem_range_self t

end TopologyByExample.DendriteTheory
