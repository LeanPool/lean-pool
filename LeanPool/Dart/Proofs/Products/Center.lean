/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic

/-! # Center of a product ring

`centerPiRingEquiv`: center(∏ Rᵢ) ≃ ∏ center(Rᵢ); products/MP10.
-/

@[expose] public section

namespace DartLean

/-- **The center of a (dependent) product ring is the product of the centers of the factors.**

Pulled out of `DartLean/Slop/RingProperties/P5/Meta.lean`, where it was first used to show the
center of a product of semisimple rings is semisimple — but the statement and proof are generic
ring theory, no semisimplicity involved, so it's reusable for any `MP5`/`MP6` (products) argument
that routes through `MP10` (center). -/
def centerPiRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] :
    ↥(Subring.center (∀ i, R i)) ≃+* ∀ i, ↥(Subring.center (R i)) where
  toFun x i := ⟨x.val i, by
    have hx : (x.val : ∀ i, R i) ∈ Set.center (∀ i, R i) := x.property
    rw [Set.center_pi] at hx
    exact hx i (Set.mem_univ i)⟩
  invFun y := ⟨fun i => (y i).val, by
    change (fun i => (y i).val : ∀ i, R i) ∈ Set.center (∀ i, R i)
    rw [Set.center_pi]
    exact fun i _ => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end DartLean
