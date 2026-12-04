/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P32.Def
public import LeanPool.Dart.RingProperties.P84.Def

/-! # Database of Ring Theory logic entry 000112 -/

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000112`: a **left duo** ring is semicommutative.

`P84.left R` says every left ideal of `R` is two-sided. Given `a b : R` with `a * b = 0` and any
`x : R`, apply this to the principal left ideal `Ideal.span {a} = R * a`: it contains `a`, so
being two-sided it contains `a * x`, i.e. `a * x = s * a` for some `s : R`. Hence
`a * x * b = s * (a * b) = 0`. -/
theorem T112_of_left (h : P84.left R) : P32 R := by
  dsimp [P84, P32] at h ⊢
  intro a b hab x
  have hI : (Ideal.span {a}).IsTwoSided := h _
  have hmem : a * x ∈ Ideal.span ({a} : Set R) :=
    Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
  rw [Ideal.mem_span_singleton'] at hmem
  obtain ⟨s, hs⟩ := hmem
  rw [← hs, mul_assoc, hab, mul_zero]

/-- DART `LOG_000112`: *"ring is duo on the left or right ===> ring is semicommutative."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000084` (duo) — not the `L&R` conjunction.
DART marks `PROP_000084` `symmetric: false` (left duo and right duo genuinely differ), so `P84`
is a plain `RingProperty` and the hypothesis is spelled `P84.left R ∨ P84.right R`.

The conclusion `PROP_000032` (semicommutative) *is* symmetric — `P32 : SymmetricRingProperty` —
which is what lets the disjunction collapse: the left branch is `T112_of_left`, and the right
branch is `T112_of_left` instantiated at `Rᵐᵒᵖ` (`P84.right R` is by definition `P84.left Rᵐᵒᵖ`),
transported back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T112 : (P84.left R ∨ P84.right R) → P32 R := by
  rintro (h | h)
  · exact T112_of_left h
  · exact (P32.symmetric_iff R).mpr (T112_of_left (R := Rᵐᵒᵖ) h)

end DartLean
