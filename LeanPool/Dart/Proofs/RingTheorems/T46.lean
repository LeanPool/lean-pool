/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P13.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def

/-! # Database of Ring Theory logic entry 000046 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000046`: a unit regular ring is co-Hopfian (on both sides).

`P13 R` is unit regularity, `∀ x, ∃ u : Rˣ, x = x * u * x` (a `SymmetricRingProperty`).
`P83` is co-Hopfian-ness, a plain `RingProperty`, so the conclusion is `P83.left R`:
`∀ x, (∀ y, y * x = 0 → y = 0) → IsUnit x`.  Since `P13` is symmetric, instantiating this
theorem at `Rᵐᵒᵖ` gives `P83.right R` too, which is DART's "on the left and right".

Proof: pick a unit `u` with `x = x * u * x`.  Then `(x * u - 1) * x = x * u * x - x = 0`, so
the vanishing-left-annihilator hypothesis gives `x * u = 1`; multiplying on the right by `u⁻¹`
shows `x = ↑u⁻¹`, which is a unit.
-/
@[dart_ring_theorem]
theorem T46 : P13 R → P83.left R ∧ P83.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P13, P83]
  intro hur x hx
  obtain ⟨u, hu⟩ := hur x
  have h1 : (x * (u : R) - 1) * x = 0 := by
    rw [sub_mul, one_mul, ← hu, sub_self]
  have h2 : x * (u : R) = 1 := by
    have := hx _ h1
    rwa [sub_eq_zero] at this
  exact ⟨u⁻¹, Units.inv_eq_of_mul_eq_one_left h2⟩

end DartLean
