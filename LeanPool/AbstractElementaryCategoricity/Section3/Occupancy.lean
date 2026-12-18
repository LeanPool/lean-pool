/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section3.StrictSlot

/-! # Occupancy -/

@[expose] public section

namespace AEC
section

universe u v


/-- A strict slot is occupied when it is nonempty. -/
def Occupied {α : Type u} [LinearOrder α] (lower upper : Set α) : Prop :=
  (strictSlot lower upper).Nonempty

/-- Strict slots over a sequence are occupied in the same pattern. -/
def SameSlotOccupancy {ι α : Type v} [LinearOrder α] (xs ys : ι → α) : Prop :=
  ∀ (lower upper : Set ι),
    (∀ i ∈ lower, ∀ j ∈ upper, xs i < xs j) →
    (∀ i ∈ lower, ∀ j ∈ upper, ys i < ys j) →
    (Occupied (Set.image xs lower) (Set.image xs upper) ↔
      Occupied (Set.image ys lower) (Set.image ys upper))

end
end AEC
