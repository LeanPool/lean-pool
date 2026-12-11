/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ProjectiveComputation

/-! # Centered test for retaining quadrature cells -/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.CenteredProjective

open FixedPoint ProjectiveExpressions

/-- Lower enclosure from the midpoint value minus a bound on the first-order variation. -/
def variationLower (p : ℕ) (half mid ds dt : Interval) : ℤ :=
  (mid.sub (Interval.mul p half ⟨ds.absMax + dt.absMax, ds.absMax + dt.absMax⟩)).lo

/-- Decide if the usual interval test or the centered test certifies an active spatial cell. -/
def retained (p : ℕ) (half : Interval) (mid : Values Interval) (js jt : Values Jet) : Bool :=
  ProjectiveCell.retained js ||
    (decide (0 < variationLower p half mid.G js.G.d jt.G.d) &&
      decide (0 < variationLower p half mid.D js.D.d jt.D.d))

end BlaschkeLebesgue.Certificates.CenteredProjective
