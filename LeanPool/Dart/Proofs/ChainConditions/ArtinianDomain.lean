/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Artinian.Module

/-! # A left Artinian domain is a division ring

`isUnit_of_isArtinianRing_of_isDomain`: in a left Artinian ring with no zero divisors every
nonzero element is a unit.  Mathlib has the *commutative* statement
(`IsArtinianRing.isField_of_isDomain`) but not this one, and the noncommutative version is what
DART's noncommutative domains need in order to record `PROP_000063` (Artinian) as **false**.

The proof is the standard one: the descending chain of left ideals `Rx ⊇ Rx² ⊇ ⋯` stabilises, so
`xᴺ = r·xᴺ⁺¹ = (rx)·xᴺ`, hence `(1 - rx)·xᴺ = 0`; `xᴺ ≠ 0` in a domain, so `rx = 1`, and then
`(xr - 1)x = 0` gives `xr = 1` as well.
-/

@[expose] public section

namespace DartLean



/-- The descending chain of left ideals `R·xⁿ`. -/
private def powIdealChain {R : Type*} [Ring R] (x : R) : ℕ →o (Submodule R R)ᵒᵈ where
  toFun n := OrderDual.toDual (Ideal.span {x ^ n} : Ideal R)
  monotone' := by
    intro a b hab
    refine OrderDual.toDual_le_toDual.mpr ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_span_singleton.mpr ⟨x ^ (b - a), ?_⟩
    rw [smul_eq_mul, ← pow_add]
    congr 1
    omega

/-- **A left Artinian domain is a division ring**: every nonzero element is a unit. -/
theorem isUnit_of_isArtinianRing_of_isDomain {R : Type*} [Ring R] [IsDomain R]
    [IsArtinianRing R] {x : R} (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (powIdealChain x)
  have hstep : (Ideal.span {x ^ N} : Ideal R) = Ideal.span {x ^ (N + 1)} :=
    hN (N + 1) (Nat.le_succ _)
  have hmem : x ^ N ∈ (Ideal.span {x ^ (N + 1)} : Ideal R) := by
    rw [← hstep]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hr' : r * x ^ (N + 1) = x ^ N := by simpa using hr
  have h1 : r * x * x ^ N = x ^ N := by rw [mul_assoc, ← pow_succ']; exact hr'
  have key : (1 - r * x) * x ^ N = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  have hxN : x ^ N ≠ 0 := pow_ne_zero N hx
  have hrx : r * x = 1 := by
    rcases mul_eq_zero.mp key with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h hxN
  have h2 : (x * r - 1) * x = 0 := by rw [sub_mul, one_mul, mul_assoc, hrx, mul_one, sub_self]
  have hxr : x * r = 1 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hx
  exact ⟨⟨x, r, hxr, hrx⟩, rfl⟩

/-- A domain with a nonzero non-unit is not left Artinian. -/
theorem not_isArtinianRing_of_isDomain {R : Type*} [Ring R] [IsDomain R] {x : R} (hx : x ≠ 0)
    (hu : ¬ IsUnit x) : ¬ IsArtinianRing R := fun _ =>
  hu (isUnit_of_isArtinianRing_of_isDomain hx)

end DartLean
