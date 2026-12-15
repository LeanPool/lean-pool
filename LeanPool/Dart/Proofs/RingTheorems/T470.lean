/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P27.Def
public import LeanPool.Dart.Proofs.RingProperties.P157.Def

/-! # Database of Ring Theory logic entry 000470 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- The left half of `T470`: a ring of (left) stable range 1 has the (left) unique generator
property.

Suppose `R a = R b`.  Then `a = s * b` and `b = t * a` for some `s t : R`, so
`(1 - t * s) * b = b - t * (s * b) = b - t * a = 0`.  Stable range 1 applied to the relation
`t * s + (1 - t * s) = 1` produces `y` with `u := s + y * (1 - t * s)` a unit, and
`u * b = s * b + y * ((1 - t * s) * b) = a + 0 = a`. -/
private theorem ugp_of_stableRangeOne (h : P27 R) : P157.left R := by
  intro a b hab
  obtain ⟨s, hs⟩ : ∃ s : R, a = s * b := by
    have : a ∈ {x : R | ∃ r : R, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
    exact this
  obtain ⟨t, ht⟩ : ∃ t : R, b = t * a := by
    have : b ∈ {x : R | ∃ r : R, x = r * a} := hab ▸ ⟨1, (one_mul b).symm⟩
    exact this
  have hzero : (1 - t * s) * b = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← hs, ← ht, sub_self]
  obtain ⟨y, hy⟩ := h s (1 - t * s) t (by noncomm_ring)
  refine ⟨s + y * (1 - t * s), hy, ?_⟩
  rw [add_mul, mul_assoc, hzero, mul_zero, add_zero, ← hs]

/-- DART `LOG_000470`: "ring is stable range 1 ===> ring is UGP ring on the left and right".

`P27` (stable range 1) is a `SymmetricRingProperty` — Vaserstein's theorem, proved in its
`Def.lean` — while `P157` (UGP) is a plain `RingProperty`, so DART's side code 1 ("on the left and
right") is spelled `P157.left R ∧ P157.right R`.  The right half is obtained by applying the left
half to `Rᵐᵒᵖ`, using `P27.symmetric`.

The statement holds vacuously for the zero ring. -/
@[dart_ring_theorem]
theorem T470 : P27 R → P157.left R ∧ P157.right R := by
  intro h
  exact ⟨ugp_of_stableRangeOne h, ugp_of_stableRangeOne (P27.symmetric h)⟩

end DartLean
