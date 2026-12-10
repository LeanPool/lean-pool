/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DendritePrefixTrees

/-!
# Exact attachment coordinates for a new prefix hull

A nonredundant step of the prefix construction is homeomorphic to attaching
one interval at its predetermined first-point gate. The homeomorphism fixes
the old hull, parametrizes the new arc, and identifies the old retraction
with the attachment projection.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]
variable [ArcConnectedSpace X] (hX : NoSimpleClosedCurve X) (a : X) (d : ℕ → X)
variable (n : ℕ) (hn : d n ∉ prefixCarrier a d n)

/-- The new source arc, with its actual injective parametrization. -/
def prefixArc : Path (prefixGate hX a d n).val (d n) :=
  gateArc (prefixCarrier a d n) (isCompact_prefixCarrier hX a d n).isClosed
    ⟨a, root_mem_prefixCarrier a d n⟩ (d n) hn

omit [CompactSpace X] in
/-- The new source parametrization is injective. -/
theorem injective_prefixArc : Function.Injective (prefixArc hX a d n hn) :=
  injective_gateArc _ _ _ _ hn

/-- A nonredundant prefix step is an actual single-interval attachment. -/
def prefixAttachmentHomeomorph :
    ArcAttachment.Space (prefixGate hX a d n) ≃ₜ PrefixStage a d (n + 1) :=
  (gateAttachmentHomeomorph hX (prefixCarrier a d n)
    (isCompact_prefixCarrier hX a d n).isClosed ⟨a, root_mem_prefixCarrier a d n⟩
      (d n) hn).trans (Homeomorph.setCongr (prefixCarrier_succ_gate hX a d n).symm)

/-- The attachment homeomorphism fixes every point of the old hull. -/
theorem prefixAttachmentHomeomorph_base (x : PrefixStage a d n) :
    (prefixAttachmentHomeomorph hX a d n hn
      (ArcAttachment.base (prefixGate hX a d n) x)).val = x.val :=
  gateAttachmentHomeomorph_base hX _ _ _ _ hn x

/-- The new arm follows its source gate arc exactly. -/
theorem prefixAttachmentHomeomorph_arm (t : I) :
    (prefixAttachmentHomeomorph hX a d n hn
      (ArcAttachment.arm (prefixGate hX a d n) t)).val = prefixArc hX a d n hn t :=
  gateAttachmentMap_arm _ _ _ _ hn t

/-- The old first-point retraction is precisely the attachment projection. -/
theorem prefixCoordinate_attachment (z : ArcAttachment.Space (prefixGate hX a d n)) :
    prefixCoordinate hX a d n (prefixAttachmentHomeomorph hX a d n hn z).val =
      ArcAttachment.projection (prefixGate hX a d n) z := by
  apply Subtype.ext
  exact gateMap_gateAttachmentMap hX _ _ _ _ hn (isPreconnected_prefixCarrier hX a d n) z

end TopologyByExample.DendriteTheory
