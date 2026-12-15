/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SpaceLocalDiffeomorphism

/-!
# Compact-core surgery

Suppose we have a core (`axis` in local model coordinates via `tube`) inside
a closed manifold. Change the gluing of its tubular neighborhood by a
diffeomorphism `twist` on the punctured neighborhood.
-/

namespace ExoticFourSphere

@[expose] public section

open Set
open Yamabe.Manifolds

namespace Yamabe.Surgery

/-- Data for surgery: an embedded neighborhood of the core and
the desired new gluing map (extended arbitrarily at the core). -/
structure TorusSurgery (X Z : Type) where
  /-- Zone of `TorusSurgery`, of type `Set Z`. -/
  zone : Set Z
  /-- Axis of `TorusSurgery`, of type `Set Z`. -/
  axis : Set Z
  /-- Tube of `TorusSurgery`, of type `Z → X`. -/
  tube : Z → X
  /-- Twist of `TorusSurgery`, of type `Z → Z`. -/
  twist : Z → Z

namespace TorusSurgery

variable {X Z Y : Type}

/-- The locus being operated on. -/
def core (S : TorusSurgery X Z) : Set X := S.tube '' S.axis

variable [TopologicalSpace X] [Space X] [TopologicalSpace Z] [Space Z]
  [TopologicalSpace Y] [Space Y]

/--
The surgery conditions with `zone_open`, `axis_compact`, `axis_sub`, `tube_injective`,
`tube_localDiffeomorphismAt`.
-/
structure SurgeryConditions (S : TorusSurgery X Z) : Prop where
  zone_open : IsOpen S.zone
  axis_compact : IsCompact S.axis
  axis_sub : S.axis ⊆ S.zone
  tube_injective : InjOn S.tube S.zone
  tube_localDiffeomorphismAt : ∀ z ∈ S.zone, LocalDiffeomorphismAt ⊤ S.tube z
  twist_bij : BijOn S.twist S.zone S.zone
  twist_axis : BijOn S.twist S.axis S.axis
  twist_localDiffeomorphismAt : ∀ z ∈ S.zone \ S.axis, LocalDiffeomorphismAt ⊤ S.twist z
  stable : ∃ K ⊆ S.zone, IsCompact K ∧ S.axis ⊆ interior K ∧ BijOn S.twist K K

/-- Postcondition characterizing the new smooth structure. -/
structure IsSurgeryMarking (S : TorusSurgery X Z) (mark : X ≃ Y) : Prop where
  mark_localDiffeomorphismAt : ∀ x ∉ S.core, LocalDiffeomorphismAt ⊤ mark x
  new_localDiffeomorphismAt : ∀ z ∈ S.zone, LocalDiffeomorphismAt ⊤ (mark ∘ S.tube ∘ S.twist) z

/-- Result of surgery bundled with its marking (identifies all points away
from the core). The output venue is a closed smooth manifold. -/
structure Operation (S : TorusSurgery X Z) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Manifold of `Operation`, of type `MeasuredManifold.{0} E`. -/
  manifold : MeasuredManifold.{0} E
  compact : CompactSpace manifold
  boundaryless : Boundaryless manifold
  /-- Mark of `Operation`, of type `X ≃ manifold`. -/
  mark : X ≃ manifold
  isMarking : S.IsSurgeryMarking mark

attribute [instance] Operation.compact Operation.boundaryless

end TorusSurgery
end Yamabe.Surgery

end

end ExoticFourSphere
