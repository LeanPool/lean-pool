/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.Threshold
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PGMeasure.OneScale

/-!
# P Part 5: the explicit budget constants (`bpP:p5:budget#constant`)

`kamMeasureConstant` is the constant `c_n` of `bpP:p3:two-scale-kam`, `pgMeasureUpper1/2` the
data-only upper bounds of the two P4 measure constants, and `pgBudget` the explicit data-only sum
`C_b` of `bpP:p5:budget`, chosen before `r` and `mu`.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace KAM.Planetary

variable {a b : ℕ}

/-- Dimension-dependent constant in the measure estimate for the KAM complement. -/
def kamMeasureConstant (n : ℕ) : ℝ := 1+(1+2^n)*(1+(4/3:ℝ)^n)

/-- Upper bound for the first part of the excluded action set. -/
def pgMeasureUpper1 (d : PGData a b) : ℝ :=
  let p := pgAnalytic d
  let t := pgTau a b
  (pgInverseL d)^(a+b)/((volume d.V).toReal/2) *
    max (4*(2*pgInverseR d)^(a-1)*latticeS (a+b) t)
      (4*b^2*p.LB*(2*pgInverseR d)^a *
        (2*3^(a+b-1)/(t+1-(a+b:ℕ))) *
        (4*p.LN*pgInverseL d)^(t+1-(a+b:ℕ)))

/-- Upper bound for the second part of the excluded action set. -/
def pgMeasureUpper2 (d : PGData a b) : ℝ :=
  b*(pgAnalytic d).LB*latticeS b (pgTau a b+1)

/-- Total quantitative allowance for the loss of actions. -/
def pgBudget (d : PGData a b) : ℝ :=
  4^(b+1)*2*Real.pi*(pgScales d).k0 *
    (5*pgMeasureUpper1 d+4*pgMeasureUpper2 d) +
    8*(pgBoundaryA d+(pgAnalytic d).Cdio*pgCgamma d)/
      (volume d.V).toReal + b*(pgScales d).k1/16

end KAM.Planetary

end
