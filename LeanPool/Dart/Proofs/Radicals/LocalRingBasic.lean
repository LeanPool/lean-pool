/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Radicals.JacobsonIdempotent
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Jacobson.Radical

/-! # Basic noncommutative local-ring toolkit

Mathlib's `IsLocalRing` API for the nonunits/Jacobson radical is largely restricted to
`CommSemiring` (`IsLocalRing.maximalIdeal`, `IsLocalRing.ringJacobson_eq_maximalIdeal`, ...).
This file collects the noncommutative replacements that several `RingTheorems/T_<n>` files used to
reprove independently (`T71`, `T95`, `T96`, `T97`, `T280`, `T567`): idempotents of a local
ring are trivial (from `IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`), hence a local
ring is Dedekind-finite, hence every nonunit lies in `Ring.jacobson R`, and the nonunits form the
unique maximal left ideal. -/

@[expose] public section



namespace IsLocalRing

variable {R : Type*} [Ring R] [IsLocalRing R]

/-- A local ring is Dedekind-finite: a left inverse is automatically a two-sided inverse. -/
theorem isUnit_of_mul_eq_one_left {x s : R} (h : s * x = 1) : IsUnit x := by
  have he : (x * s) * (x * s) = x * s := by
    calc (x * s) * (x * s) = x * (s * x) * s := by noncomm_ring
      _ = x * s := by rw [h]; noncomm_ring
  rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he with h0 | h1
  · exfalso
    have hx : x = 0 := by
      calc x = x * (s * x) := by rw [h, mul_one]
        _ = (x * s) * x := by noncomm_ring
        _ = 0 := by rw [h0, zero_mul]
    rw [hx, mul_zero] at h
    exact zero_ne_one h
  · exact ⟨⟨x, s, h1, h⟩, rfl⟩

/-- A local ring is Dedekind-finite: a right inverse is automatically a two-sided inverse. -/
theorem isUnit_of_mul_eq_one_right {x s : R} (h : x * s = 1) : IsUnit x := by
  obtain ⟨u, hu⟩ := isUnit_of_mul_eq_one_left h
  have hxu : x * (u : R) = 1 := by rw [hu]; exact h
  have hx : x = ((u⁻¹ : Rˣ) : R) := by
    calc x = x * (u : R) * ((u⁻¹ : Rˣ) : R) := by rw [mul_assoc, u.mul_inv, mul_one]
      _ = ((u⁻¹ : Rˣ) : R) := by rw [hxu, one_mul]
  exact hx ▸ u⁻¹.isUnit

/-- In a local ring, a product is a unit only if its right factor is. -/
theorem isUnit_right_of_isUnit_mul {a b : R} (h : IsUnit (a * b)) : IsUnit b := by
  obtain ⟨u, hu⟩ := h
  refine isUnit_of_mul_eq_one_left (s := ((u⁻¹ : Rˣ) : R) * a) ?_
  rw [mul_assoc, ← hu]
  exact u.inv_mul

/-- In a local ring, a product is a unit only if its left factor is. -/
theorem isUnit_left_of_isUnit_mul {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h
  refine isUnit_of_mul_eq_one_right (s := b * ((u⁻¹ : Rˣ) : R)) ?_
  rw [← mul_assoc, ← hu]
  exact u.mul_inv

/-- In a local ring every nonunit lies in the Jacobson radical (the two are in fact equal).
Uses the left-right symmetric characterization `DartLean.mem_jacobson_iff_isUnit`. -/
theorem mem_jacobson_of_not_isUnit {x : R} (hx : ¬ IsUnit x) : x ∈ Ring.jacobson R := by
  rw [DartLean.mem_jacobson_iff_isUnit]
  intro y z
  have hyxz : ¬ IsUnit (y * x * z) := fun h =>
    hx (isUnit_right_of_isUnit_mul (isUnit_left_of_isUnit_mul h))
  have hsum : -(y * x * z) + (1 + y * x * z) = 1 := by noncomm_ring
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu | hu
  · exact absurd (IsUnit.neg_iff _ |>.mp hu) hyxz
  · exact hu

variable (R) in
/-- The nonunits of a local ring form a **left** ideal.

Mathlib only has this for `CommSemiring` (`IsLocalRing.maximalIdeal`); in the noncommutative case
`IsLocalRing.nonunitsAddSubmonoid` supplies `0 ∈` and closure under addition, and
`isUnit_right_of_isUnit_mul` supplies closure under left multiplication. -/
def nonunitsIdeal : Ideal R where
  __ := IsLocalRing.nonunitsAddSubmonoid R
  smul_mem' c x hx := by
    simp only [smul_eq_mul] at hx ⊢
    exact fun h => hx (isUnit_right_of_isUnit_mul h)

theorem mem_nonunitsIdeal {x : R} : x ∈ nonunitsIdeal R ↔ ¬ IsUnit x := Iff.rfl

/-- In a local ring, the nonunits are a *proper* left ideal (they do not contain `1`). -/
theorem nonunitsIdeal_ne_top : nonunitsIdeal R ≠ ⊤ := fun hc =>
  (mem_nonunitsIdeal.mp (hc ▸ Submodule.mem_top)) isUnit_one

/-- A local ring has exactly one maximal left ideal, namely the nonunits. -/
theorem eq_nonunitsIdeal_of_isMaximal {I : Ideal R} (hI : I.IsMaximal) : I = nonunitsIdeal R := by
  refine hI.eq_of_le nonunitsIdeal_ne_top fun y hy => mem_nonunitsIdeal.mpr fun hyu => ?_
  exact hI.ne_top (I.eq_top_of_isUnit_mem hy hyu)

theorem isUnit_or_mem_jacobson (a : R) : IsUnit a ∨ a ∈ Ring.jacobson R := by
  by_cases h : IsUnit a
  · exact Or.inl h
  · exact Or.inr (mem_jacobson_of_not_isUnit h)

/-- In a local ring the Jacobson radical is a maximal left ideal. -/
theorem isCoatom_jacobson : IsCoatom (Ring.jacobson R) := by
  refine ⟨(Ring.jacobson_lt_top R).ne, fun N hN => ?_⟩
  obtain ⟨a, haN, haJ⟩ := IsConcreteLE.exists_of_lt hN
  exact Ideal.eq_top_of_isUnit_mem _ haN ((isUnit_or_mem_jacobson a).resolve_right haJ)

end IsLocalRing
