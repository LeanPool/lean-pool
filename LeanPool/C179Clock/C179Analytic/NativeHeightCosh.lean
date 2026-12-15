/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-! # Native Height Cosh

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179Analytic

open scoped UpperHalfPlane

noncomputable section

/-- The rational complex height coordinate of the actual cosine of hyperbolic
distance with real coordinate x and one fixed native site p. -/
def b1NativeHeightCosh (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  (((x - p.re : ℝ) : ℂ)^2 + z^2 + (p.im : ℂ)^2)/(2*z*(p.im : ℂ))

end
end C179Analytic
