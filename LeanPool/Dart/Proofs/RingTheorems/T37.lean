/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P10.Def
public import LeanPool.Dart.Proofs.RingProperties.P12.Def
public import LeanPool.Dart.Proofs.RingProperties.P14.Def
public import LeanPool.Dart.Proofs.Annihilators.Singular

/-! # Database of Ring Theory logic entry 000037 -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000037` (variety 1, equivalence):
"ring is strongly regular ↔ ring is reduced AND ring is von Neumann regular".

`P12` ("strongly regular") is formalized in this repo *as* the conjunction of von Neumann
regularity (`∀ a, ∃ x, a = a * x * a`, i.e. `P14`) and `IsReduced` (i.e. `P10`), so the
equivalence DART asserts holds here by definitional unfolding plus commutativity of `∧`.
Taken alone it therefore carries no mathematical content beyond `P12`'s choice of definition.

The substantive check that DART's rule is *correct* — i.e. that this definition of `P12`
agrees with the standard textbook one, `∀ a, ∃ x, a = a ^ 2 * x` — is
`T37_strongly_regular_iff` below, which is proved in both directions. -/
@[dart_ring_theorem]
theorem T37 : P12 R ↔ P10 R ∧ P14 R := by
  dsimp [P10, P12, P14]
  exact and_comm

/-- The substantive content of DART's `LOG_000037`: the textbook definition of a **strongly
regular** ring, `∀ a, ∃ x, a = a ^ 2 * x` (every element lies in `a ^ 2 * R`), is equivalent to
`P12` as formalized here, i.e. to "reduced and von Neumann regular".

Forward: `a = a ^ 2 * x` gives `a * (1 - a * x) = 0`; taking `a` with `a ^ 2 = 0` forces `a = 0`,
so `R` is reduced, and then `(1 - a * x) * a = 0` (reducedness swaps a zero product), i.e.
`a = a * x * a`.

Backward: from `a = a * y * a`, the element `e := a * y` is idempotent, hence central since `R`
is reduced, so `a = (a * y) * a = a * (a * y) = a ^ 2 * y`. -/
theorem T37_strongly_regular_iff : (∀ a : R, ∃ x : R, a = a ^ 2 * x) ↔ P12 R := by
  dsimp [P12]
  constructor
  · intro h
    have hred : IsReduced R := by
      refine (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun a ha ↦ ?_
      obtain ⟨x, hx⟩ := h a
      rw [ha, zero_mul] at hx
      exact hx
    refine ⟨fun a ↦ ?_, hred⟩
    obtain ⟨x, hx⟩ := h a
    have h0 : a * (1 - a * x) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← hx, sub_self]
    have h1 := DartLean.IsReduced.mul_eq_zero_comm ‹_› h0
    rw [sub_mul, one_mul] at h1
    exact ⟨x, sub_eq_zero.mp h1⟩
  · rintro ⟨hreg, hred⟩ a
    obtain ⟨y, hy⟩ := hreg a
    have he : (a * y) * (a * y) = a * y := by
      rw [mul_assoc, ← mul_assoc y a y, ← mul_assoc a (y * a) y, ← mul_assoc a y a, ← hy]
    refine ⟨y, ?_⟩
    calc a = a * y * a := hy
      _ = a * (a * y) := by rw [IsIdempotentElem.mul_comm_of_isReduced he a]
      _ = a ^ 2 * y := by rw [← mul_assoc, ← sq]

end DartLean
