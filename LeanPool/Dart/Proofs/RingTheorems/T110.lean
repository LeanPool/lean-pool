/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P83.Def
public import LeanPool.Dart.RingProperties.P41.Def

/-! # Database of Ring Theory logic entry 000110 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000110`: "ring is co-Hopfian on the left or right ===> ring is Dedekind finite".

Stated here, per this repo's left-handed convention, as `P83.left R → P41 R`; the right-handed
instance follows by instantiating at `Rᵐᵒᵖ` (`P41` is symmetric).

Proof: if `a * b = 1`, then `a` has zero left annihilator (`y * a = 0 ⟹ y = y * a * b = 0`),
so co-Hopfianness makes `a` a unit; a unit with a right inverse `b` has `b = a⁻¹`, hence
`b * a = 1`. -/
@[dart_ring_theorem]
theorem T110 : P83.left R ∨ P83.right R → P41 R := by
  refine SymmetricRingProperty.of_left_or_right_imp (fun R _ ↦ ?_)
  dsimp [P83, P41]
  intro h
  constructor
  intro a b hab
  -- `a` has zero left annihilator.
  have ha : ∀ y : R, y * a = 0 → y = 0 := by
    intro y hy
    calc y = y * (a * b) := by rw [hab, mul_one]
      _ = (y * a) * b := by rw [mul_assoc]
      _ = 0 := by rw [hy, zero_mul]
  obtain ⟨u, hu⟩ := h a ha
  -- `b` is the inverse of the unit `u = a`.
  have hb : b = (↑u⁻¹ : R) := by
    calc b = (↑u⁻¹ * a) * b := by rw [← hu, u.inv_mul, one_mul]
      _ = ↑u⁻¹ * (a * b) := by rw [mul_assoc]
      _ = (↑u⁻¹ : R) := by rw [hab, mul_one]
  rw [hb, ← hu]
  exact u.inv_mul

end DartLean
