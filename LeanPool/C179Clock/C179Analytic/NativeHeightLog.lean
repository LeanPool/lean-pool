/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightCosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! # Native Height Log

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179Analytic

open scoped UpperHalfPlane

noncomputable section

/-- The principal branch at a genuinely separated positive real height. -/
def b1NativeHeightLog (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  Complex.log (b1NativeHeightCosh x p z + (b1NativeHeightCosh x p z ^ 2 - 1) ^ (1/2 : ℂ))

end
end C179Analytic
