/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.Jacobson.Basic

/-! # Quasi-regularity of the Jacobson radical

`1 - j` is a unit for every `j` in the (noncommutative) Jacobson radical `Ring.jacobson R`.
Mathlib only has this for the commutative `Ideal.jacobson`; here it is read off TauCeti's
`mem_jacobson_iff_isUnit_one_add_mul_left`. -/

@[expose] public section



namespace DartLean

/-- Quasi-regularity of the Jacobson radical (any ring): `1 - j` is a unit for `j ∈ J(R)`. -/
theorem isUnit_one_sub_of_mem_jacobson {R : Type*} [Ring R] {j : R}
    (hj : j ∈ Ring.jacobson R) : IsUnit (1 - j) := by
  simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hj (-1)

end DartLean
