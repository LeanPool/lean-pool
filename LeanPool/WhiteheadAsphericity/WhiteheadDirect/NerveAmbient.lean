/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.NervePlan
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PlanMark

/-!
# Restricting triangle relators to the image of a colouring

The relator traverses the sides ab, bc, ca, in that order. The group
product is written in reverse order. Inclusion of the image letters
therefore recovers the corresponding triangle of the whole nerve.
-/

@[expose] public section

open Set
namespace WhiteheadDirect.Nerve
universe u

variable {X Y : Type*} {I B : Type} [LinearOrder B]

/-- The free-group relation joining the two successive sides to the direct side of a triangular
overlap. -/
def relation (U : B → Set Y) (j : Face U id) : FreeGroup (Edge U id) :=
  (FreeGroup.of j.ac)⁻¹ * (FreeGroup.of j.bc * FreeGroup.of j.ab)

namespace Coloring

variable [Finite I] {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)

theorem read (j : C.J) :
    FreeGroup.map (Subtype.val : C.L → Edge U id) (C.plan.relator j) = relation U j.val := by
  change FreeGroup.map _ ((FreeGroup.of (C.ac j))⁻¹ *
    (FreeGroup.of (C.bc j) * (FreeGroup.of (C.ab j) * 1))) = _
  rw [mul_one, map_mul, map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
  rfl

theorem ambient (amb : Ambient.{u} (relation U)) : Ambient.{u} C.plan.relator := by
  let F := (Set.finite_range C.face).toFinset
  let L' := (Set.finite_range C.edge).toFinset
  let e : C.J ≃ ↥F := Equiv.subtypeEquivRight (by intro j; simp [F])
  let a : C.L ≃ ↥L' := Equiv.subtypeEquivRight (by intro l; simp [L'])
  exact amb.on_indices F L' e a C.read

end Coloring
end WhiteheadDirect.Nerve
