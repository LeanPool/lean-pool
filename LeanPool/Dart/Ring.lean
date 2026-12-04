/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.Ring.Defs
public import LeanPool.Dart.Attributes -- shake: keep

/-! # Ring -/

@[expose] public section

namespace DartLean

/-- The set of elements invertible in the ring. -/
abbrev units (R) [Ring R] : Set R := { x : R | IsUnit x }
/-- The complement of Mathlib's two-sided non-zero-divisors. In a commutative ring
this is DaRT's subset 9, the elements with a nonzero right annihilator. The definition
extends that subset to arbitrary rings by allowing a nonzero annihilator on either side. -/
abbrev zeroDivisors (R) [Ring R] : Set R := { r : R | r ∉ nonZeroDivisors R }
/-- The set of elements whose squares equal themselves. -/
abbrev idempotents (R) [Ring R] : Set R := { r : R | IsIdempotentElem r }
/-- The set of elements with a vanishing positive power. -/
abbrev nilpotents (R) [Ring R] : Set R := { r : R | IsNilpotent r }

end DartLean
