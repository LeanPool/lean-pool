/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ExpressionComputation

/-!
# Executable projective quadrature checks

These definitions are the same operations used by the analytic soundness
proofs. Finite kernel proofs can import this file without importing those
proofs, the real integrals, or the geometry library.
-/

@[expose] public section

namespace BlaschkeLebesgue.Certificates.ProjectiveCell

open FixedPoint ProjectiveExpressions

/-- The midpoint error coefficient `h^2 / 6` for a cell of half-width `h`. -/
def correction (p : ℕ) (half : Interval) : Interval :=
  Interval.div p (Interval.sq p half) (Interval.integer p 6)

/-- The midpoint value corrected by the enclosed second spatial derivatives. -/
def correctedValue (p : ℕ) (half mid ds dt : Interval) : Interval :=
  let M : Interval := ⟨ds.absMax + dt.absMax, ds.absMax + dt.absMax⟩
  mid.sub (Interval.mul p (correction p half) M)

/-- A lower dyadic cell integral from the corrected value and the enclosed area. -/
def contribution (p : ℕ) (half area mid ds dt : Interval) : ℤ :=
  let v := correctedValue p half mid ds dt
  (Interval.mul p (Interval.pos ⟨v.lo, v.lo⟩) area).lo

/-- Classify a spatial cell as active from positivity of both unclamped factors. -/
def retained (v : Values Jet) : Bool := v.G.v.positiveCheck && v.D.v.positiveCheck

/-- Compute one spatial cell's midpoint lower bound when the activity test succeeds. -/
def lower (p : ℕ) (par : Params Interval) (U V Um Vm half area : Interval) : Option ℤ :=
  (valuesJet p (par.map (Jet.const p)) (Jet.var p U) (Jet.const p V)).bind fun js ↦
  if retained js then
    (valuesJet p (par.map (Jet.const p)) (Jet.const p U) (Jet.var p V)).bind fun jt ↦
      (valuesInterval p par Um Vm).map fun mid ↦ contribution p half area mid.V js.V.dd jt.V.dd
  else some 0

end BlaschkeLebesgue.Certificates.ProjectiveCell

namespace BlaschkeLebesgue.Certificates.ProjectivePointIntegral

open FixedPoint ProjectiveExpressions

/-- Sum integer contributions over a finite range, with failure if any input is unavailable. -/
def sumRange : ℕ → (ℕ → Option ℤ) → Option ℤ
  | 0, _ => some 0
  | n + 1, f => (sumRange n f).bind fun s ↦ (f n).map fun v ↦ s + v

/-- Enclose the i-th endpoint of the uniform subdivision of the unit interval. -/
def point (p n i : ℕ) : Interval := Interval.rational p (i : ℤ) (n : ℤ)
/-- Outward enclosure of an entire spatial grid interval. -/
def span (p n i : ℕ) : Interval := Interval.span (point p n i) (point p n (i + 1))
/-- Outward enclosure of a grid interval's midpoint. -/
def midpoint (p n i : ℕ) : Interval := Interval.rational p (2 * (i : ℤ) + 1) (2 * (n : ℤ))
/-- Enclosure of the half-width of a uniform grid cell. -/
def halfWidth (p n : ℕ) : Interval := Interval.rational p 1 (2 * (n : ℤ))
/-- Enclosure of the area of a uniform square grid cell. -/
def area (p n : ℕ) : Interval := Interval.rational p 1 ((n : ℤ) * n)

/-- Run the lower bound on the grid cell with indices `i, j`. -/
def cell (p n : ℕ) (par : Params Interval) (i j : ℕ) : Option ℤ :=
  ProjectiveCell.lower p par (span p n i) (span p n j) (midpoint p n i) (midpoint p n j)
    (halfWidth p n) (area p n)

/-- Sum all fixed-point lower bounds over the square quadrature grid. -/
def grid (p n : ℕ) (par : Params Interval) : Option ℤ := sumRange n fun i ↦ sumRange n fun j ↦ cell
    p n par i j

/-- Compute a lower integral bound from two deficit intervals. -/
def check (p n : ℕ) (a b : Interval) : Option ℤ :=
  (paramsInterval p a b).bind fun par ↦ grid p n par

end BlaschkeLebesgue.Certificates.ProjectivePointIntegral

namespace BlaschkeLebesgue.Certificates.ProjectiveGradientCell

open FixedPoint ProjectiveExpressions

/-- Certify that at least one activity factor is nonpositive throughout the cell. -/
def inactive (v : Values Jet) : Bool := decide (v.G.v.hi ≤ 0 ∨ v.D.v.hi ≤ 0)
/-- Certify that both activity factors are positive throughout the cell. -/
def active (v : Values Jet) : Bool := v.G.v.positiveCheck && v.D.v.positiveCheck

/-- Enclose the cell's parameter derivative, allowing zero where activity is uncertain. -/
def slope (p : ℕ) (par : Params Jet) (U V : Interval) : Option Interval :=
  (valuesJet p par (Jet.const p U) (Jet.const p V)).map fun v ↦
    if inactive v then Interval.integer p 0
    else if active v then v.V.d else v.V.d.hullzero

end BlaschkeLebesgue.Certificates.ProjectiveGradientCell

namespace BlaschkeLebesgue.Certificates.ProjectiveGradientIntegral

open FixedPoint ProjectiveExpressions

/-- Sum interval contributions over a finite range, propagating a failed computation. -/
def sumRange : ℕ → (ℕ → Option Interval) → Option Interval
  | 0, _ => some ⟨0, 0⟩
  | n + 1, f => (sumRange n f).bind fun s ↦ (f n).map (Interval.add s)

/-- Bound the integrated parameter derivative on the grid cell with indices `i, j`. -/
def cell (p n : ℕ) (par : Params Jet) (i j : ℕ) : Option Interval :=
  (ProjectiveGradientCell.slope p par (ProjectivePointIntegral.span p n i)
      (ProjectivePointIntegral.span p n j)).map
    fun I ↦ Interval.mul p (ProjectivePointIntegral.area p n) I

/-- Sum the integrated derivative enclosures over the spatial grid. -/
def grid (p n : ℕ) (par : Params Jet) : Option Interval :=
  sumRange n fun i ↦ sumRange n fun j ↦ cell p n par i j

/-- Enclose the integral's parameter slopes along the chosen axis. -/
def check (p n : ℕ) (dir : Bool) (A B : Interval) : Option Interval :=
  (parameterJets p dir A B).bind fun par ↦ grid p n par

end BlaschkeLebesgue.Certificates.ProjectiveGradientIntegral
