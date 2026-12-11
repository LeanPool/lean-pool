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

/-! # Point quadrature with a centered test for retaining cells -/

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

/-- Accumulate a lower integral bound for one cell using the centered activity check. -/
def lower (p : ℕ) (par : Params Interval) (U V Um Vm half area : Interval) : Option ℤ :=
  (valuesJet p (par.map (Jet.const p)) (Jet.var p U) (Jet.const p V)).bind fun js ↦
    (valuesJet p (par.map (Jet.const p)) (Jet.const p U) (Jet.var p V)).bind fun jt ↦
      (valuesInterval p par Um Vm).map fun mid ↦
        if retained p half mid js jt then ProjectiveCell.contribution p half area mid.V js.V.dd
          jt.V.dd else 0

/-- Run the centered bound on the cell at spatial grid indices `i, j`. -/
def cell (p n : ℕ) (par : Params Interval) (i j : ℕ) : Option ℤ :=
  lower p par (ProjectivePointIntegral.span p n i) (ProjectivePointIntegral.span p n j)
    (ProjectivePointIntegral.midpoint p n i) (ProjectivePointIntegral.midpoint p n j)
    (ProjectivePointIntegral.halfWidth p n) (ProjectivePointIntegral.area p n)

/-- Sum the centered cell contributions over a full square grid. -/
def grid (p n : ℕ) (par : Params Interval) : Option ℤ :=
  ProjectivePointIntegral.sumRange n fun i ↦ ProjectivePointIntegral.sumRange n fun j ↦ cell p n
      par i j

/-- Prepare parameter intervals and compute a centered quadrature bound. -/
def check (p n : ℕ) (a b : Interval) : Option ℤ :=
  (paramsInterval p a b).bind fun par ↦ grid p n par

/-- A skipped square contributes the lower bound zero, for any proposed mask. -/
def maskedCell (p n : ℕ) (masks : Array ℕ) (par : Params Interval) (i j : ℕ) : Option ℤ :=
  if (masks[i]?.getD 0).testBit j then cell p n par i j else some 0

/-- Compute a centered quadrature bound using only the cells specified by the row masks. -/
def maskedCheck (p n : ℕ) (masks : Array ℕ) (a b : Interval) : Option ℤ :=
  (paramsInterval p a b).bind fun par ↦ ProjectivePointIntegral.sumRange n fun i ↦
    ProjectivePointIntegral.sumRange n fun j ↦ maskedCell p n masks par i j

end BlaschkeLebesgue.Certificates.CenteredProjective
