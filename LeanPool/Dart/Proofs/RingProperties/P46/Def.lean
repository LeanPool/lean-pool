/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty

/-! # Database of Ring Theory property 000046 -/

@[expose] public section

namespace DartLean

/-- DART's `PROP_000046`, "π-regular": for every `a` there exist `x` and a natural number
`n > 0` such that `a ^ n * x * a ^ n = a ^ n`, i.e. some positive power of `a` is
von Neumann regular (`P14` is the `n = 1` special case).

The defining formula is palindromic in `a ^ n` — it privileges neither side — so this is a
`SymmetricRingProperty`: transporting a witness to `Rᵐᵒᵖ` is `MulOpposite.op x` with the same
`n`, since `(op a) ^ n = op (a ^ n)` and reversing the product `a ^ n * x * a ^ n` gives back
`a ^ n * x * a ^ n`. -/
@[dart_property]
def P46 : SymmetricRingProperty where
  toPred R := ∀ a : R, ∃ (x : R) (n : ℕ), 0 < n ∧ a ^ n * x * a ^ n = a ^ n
  well_defined {R S} _ _ φ h := by
    intro b
    obtain ⟨x, n, hn, hx⟩ := h (φ.symm b)
    refine ⟨φ x, n, hn, ?_⟩
    have := congrArg φ hx
    simpa using this
  symmetric {R} _ h := by
    intro a
    obtain ⟨x, n, hn, hx⟩ := h a.unop
    refine ⟨MulOpposite.op x, n, hn, ?_⟩
    apply MulOpposite.unop_injective
    simpa [mul_assoc] using hx

section

universe v w

/-- `P46` (π-regular) is invariant under `ULift`. -/
theorem P46.ulift_iff : RingPropertyULifts.{v, w} P46 P46 := fun {R : Type v} [Ring R] => by
  constructor
  · intro h b
    obtain ⟨x, n, hn, hx⟩ := h (ULift.ringEquiv.symm b)
    refine ⟨ULift.ringEquiv x, n, hn, ?_⟩
    have := congrArg ULift.ringEquiv hx
    simp only [map_mul, map_pow] at this
    exact this
  · intro h b
    obtain ⟨x, n, hn, hx⟩ := h (ULift.ringEquiv b)
    refine ⟨ULift.ringEquiv.symm x, n, hn, ?_⟩
    have := congrArg ULift.ringEquiv.symm hx
    simp only [map_mul, map_pow] at this
    exact this

end

end DartLean
