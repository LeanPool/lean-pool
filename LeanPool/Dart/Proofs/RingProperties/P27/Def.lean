/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Tactic.NoncommRing

/-! # Database of Ring Theory property 000027 -/

@[expose] public section

namespace DartLean

/-- Vaserstein's theorem (1971): left stable range 1 implies right stable range 1.

Given `a * x + b = 1`, apply the left condition to the trivial relation
`x * a + (1 - x * a) = 1` to obtain `y` with `u := a + y * (1 - x * a)` a unit. Then the *same*
`y` witnesses the right condition: `v := a + (1 - a * x) * y` is a unit, with explicit two-sided
inverse `x + (1 - x * a) * u⁻¹ * (1 - y * x)`. This rests on four identities valid in every ring
(writing `b = 1 - a * x`, `b' = 1 - x * a`, `c = 1 - y * x`, `d = 1 - x * y`):

* `v * x = 1 - b * c` and `x * v = 1 - b' * d`;
* `v * b' = b * u` and `c * v = u * d`.

Then `v * (x + b' * u⁻¹ * c) = v * x + (v * b') * (u⁻¹ * c) = (1 - b * c) + b * (u * u⁻¹) * c = 1`,
and `(x + b' * u⁻¹ * c) * v = x * v + (b' * u⁻¹) * (c * v) = (1 - b' * d) + b' * (u⁻¹ * u) * d = 1`.

(Cf. Vaserstein, "Stable rank of rings and dimensionality of topological spaces", Funct. Anal.
Appl. 5 (1971); Lam, *A First Course in Noncommutative Rings*, §20.) -/
private theorem stableRangeOne_right_of_left {R : Type*} [Ring R]
    (h : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b))
    (a b x : R) (hx : a * x + b = 1) : ∃ y : R, IsUnit (a + b * y) := by
  obtain ⟨y, hy⟩ := h a (1 - x * a) x (by noncomm_ring)
  obtain ⟨U, hU⟩ := hy
  have hw1 : (a + y * (1 - x * a)) * ↑U⁻¹ = 1 := by rw [← hU]; exact U.mul_inv
  have hw2 : (↑U⁻¹ : R) * (a + y * (1 - x * a)) = 1 := by rw [← hU]; exact U.inv_mul
  have hb : b = 1 - a * x := by rw [← hx]; noncomm_ring
  subst hb
  have key1 : (a + (1 - a * x) * y) * (1 - x * a)
      = (1 - a * x) * (a + y * (1 - x * a)) := by noncomm_ring
  have key2 : (1 - y * x) * (a + (1 - a * x) * y)
      = (a + y * (1 - x * a)) * (1 - x * y) := by noncomm_ring
  refine ⟨y, ⟨⟨a + (1 - a * x) * y, x + (1 - x * a) * ↑U⁻¹ * (1 - y * x), ?_, ?_⟩, rfl⟩⟩
  · calc (a + (1 - a * x) * y) * (x + (1 - x * a) * ↑U⁻¹ * (1 - y * x))
        = (a + (1 - a * x) * y) * x
            + ((a + (1 - a * x) * y) * (1 - x * a)) * (↑U⁻¹ * (1 - y * x)) := by noncomm_ring
      _ = (a + (1 - a * x) * y) * x
            + ((1 - a * x) * (a + y * (1 - x * a))) * (↑U⁻¹ * (1 - y * x)) := by rw [key1]
      _ = (a + (1 - a * x) * y) * x
            + (1 - a * x) * (((a + y * (1 - x * a)) * ↑U⁻¹) * (1 - y * x)) := by noncomm_ring
      _ = (a + (1 - a * x) * y) * x + (1 - a * x) * (1 * (1 - y * x)) := by rw [hw1]
      _ = 1 := by noncomm_ring
  · calc (x + (1 - x * a) * ↑U⁻¹ * (1 - y * x)) * (a + (1 - a * x) * y)
        = x * (a + (1 - a * x) * y)
            + ((1 - x * a) * ↑U⁻¹) * ((1 - y * x) * (a + (1 - a * x) * y)) := by noncomm_ring
      _ = x * (a + (1 - a * x) * y)
            + ((1 - x * a) * ↑U⁻¹) * ((a + y * (1 - x * a)) * (1 - x * y)) := by rw [key2]
      _ = x * (a + (1 - a * x) * y)
            + (1 - x * a) * ((↑U⁻¹ * (a + y * (1 - x * a))) * (1 - x * y)) := by noncomm_ring
      _ = x * (a + (1 - a * x) * y) + (1 - x * a) * (1 * (1 - x * y)) := by rw [hw2]
      _ = 1 := by noncomm_ring

/-- DART's `PROP_000027`, "stable range 1": if `x * a + b = 1` then there is a `y` such that
`a + y * b` is a unit.

We formalize DART's text literally. Note that this is a *one-sided* statement as written (the
coefficient `x` multiplies `a` on the left, and the correcting coefficient `y` multiplies `b` on
the left), so per this project's convention it is a plain `RingProperty` applied to `R` directly.

Stable range 1 is a classical left/right symmetric condition, matching DART's `symmetric = true`.
This is a genuine theorem of Vaserstein rather than a formal `Rᵐᵒᵖ` unfolding; the `symmetric`
field is discharged by `stableRangeOne_right_of_left` above. -/
@[dart_property]
def P27 : SymmetricRingProperty where
  toPred R := ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)
  well_defined {R S} _ _ φ h := by
    intro a b x hx
    have hx' : φ.symm x * φ.symm a + φ.symm b = 1 := by
      have := congrArg φ.symm hx
      simpa using this
    obtain ⟨y, hy⟩ := h (φ.symm a) (φ.symm b) (φ.symm x) hx'
    refine ⟨φ y, ?_⟩
    have := hy.map φ
    simpa using this
  symmetric {R} _ h := by
    intro a b x hx
    have hx' : a.unop * x.unop + b.unop = 1 := by
      have := congrArg MulOpposite.unop hx
      simpa using this
    obtain ⟨y, hy⟩ := stableRangeOne_right_of_left h a.unop b.unop x.unop hx'
    refine ⟨MulOpposite.op y, ?_⟩
    simpa using hy.op

section

universe v w

private theorem P27.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b x : R, x * a + b = 1 → ∃ y : R, IsUnit (a + y * b)) :
    ∀ a b x : S, x * a + b = 1 → ∃ y : S, IsUnit (a + y * b) := by
  intro a b x hx
  have hx' : φ.symm x * φ.symm a + φ.symm b = 1 := by
    have := congrArg φ.symm hx
    simpa using this
  obtain ⟨y, hy⟩ := h (φ.symm a) (φ.symm b) (φ.symm x) hx'
  refine ⟨φ y, ?_⟩
  have := hy.map φ
  simpa using this

/-- `P27` ("stable range 1") is invariant under `ULift`. -/
theorem P27.ulift_iff : RingPropertyULifts.{v, w} P27 P27 := fun {R : Type v} [Ring R] =>
  ⟨P27.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P27.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
