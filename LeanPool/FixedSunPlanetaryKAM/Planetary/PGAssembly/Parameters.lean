/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PGAssembly.Scales
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PGMeasure.Setting
public import LeanPool.FixedSunPlanetaryKAM.Planetary.Hamiltonian.Diophantine

/-!
# P Part 5: the geometric parameters (`bpP:p5:params`, `bpP:p5:kset`)

`PGParameters` collects the explicit parameters of `bpP:p5:params`; `params` evaluates them at
`(r, mu)` from the data-only scales `pgScales`. `checkedCore` is the Diophantine part of the inner
core, `pgActionDomain` the joined action domain, `pgD0` the early parameter set of `bpP:p5:kset`
(defined here, after `pgActionDomain`, on which it depends) and `admissible` the range of `(r, mu)`.
-/

@[expose] public noncomputable section

namespace KAM.Planetary

variable {a b : ℕ}

/-- All entries are explicit functions of r,mu and data-only chosen constants. -/
structure PGParameters where
  /-- Compact core of fast actions used to choose the quantitative parameters. -/
  Kbar : ℝ
  /-- Width of the parameter neighbourhood selected for the KAM construction. -/
  t : ℝ
  /-- The first of the bounds used in the parameter choice. -/
  l1 : ℝ
  /-- The second of the bounds used in the parameter choice. -/
  l2 : ℝ
  /-- Upper bound used for the second scale in the parameter choice. -/
  l2top : ℝ
  /-- The bound combining the scales in the KAM parameter choice. -/
  ell : ℝ
  /-- Action width chosen for the quantitative KAM theorem. -/
  rho : ℝ
  /-- Scale for the small-divisor constants. -/
  gammaBar : ℝ
  /-- Available action width before the quantitative shrinkage. -/
  rhoBar : ℝ
  /-- Small-divisor constant for the fast frequency scale. -/
  gamma1 : ℝ
  /-- Small-divisor constant for the slow frequency scale. -/
  gamma2 : ℝ
  /-- Action radius remaining after the two-scale cutoff estimate. -/
  rhoHat : ℝ
  /-- Normalized error ratio in the KAM smallness condition. -/
  Ehat : ℝ
  /-- Radius used in the containment estimate for the selected actions. -/
  rK : ℝ

/-- The quantitative constants assembled for the two-scale iteration. -/
def params (d : PGData a b) (r mu : ℝ) : PGParameters :=
  let s := pgScales d
  let p := pgAnalytic d
  let Kbar := 30/pgWidth d*Real.log (1/r)
  let l1 := s.k1*r^(5/2:ℝ)
  let gammaBar := s.G*max (Real.sqrt (p.LP*mu)*Kbar^(pgTau a b+1/2)*r^(-5/2:ℝ))
    (r^(5/2:ℝ)*Kbar^(pgTau a b+1))
  let rhoHat := min (s.k0*r^(5/2:ℝ)/(3*kamC1 d*(pgK0 d s)^(pgTau a b+1))) (l1/2)
  let Ehat := (kamC1 d)^2*r^5/rhoHat^2
  ⟨Kbar,Real.sqrt r,l1,r^2/2,r^2/2-2*l1,r^2/2-3*l1,l1/2,gammaBar,
    gammaBar/(2*p.M0*Kbar^(pgTau a b+1)),s.k0*r^(5/2:ℝ),mu*s.k0*r^(5/2:ℝ),rhoHat,Ehat,
    32*Ehat*rhoHat⟩

/-- Compact core restricted to the conditions used in the parameter estimates. -/
def checkedCore (d : PGData a b) (r mu : ℝ) : Set (Fin a → ℝ) :=
  innerCore d.V (Real.sqrt r) ∩
    {I | KAM.IsDiophantine (params d r mu).gammaBar (pgTau a b) (fastFrequency d.H0 I)}

/-- Action domain supplying the inputs to the properly degenerate iteration. -/
def pgActionDomain (d : PGData a b) (r mu : ℝ) : Set (Fin (a+b) → ℝ) :=
  joinedActions (checkedCore d r mu) (actionShell b (params d r mu).l1 (params d r mu).l2top)

/- Owner: KAM/Planetary/PGAssembly/Parameters.lean; after pgActionDomain. -/
/-- Initial selected action domain in the quantitative construction. -/
def pgD0 (d : PGData a b) (r mu : ℝ) : Set (Fin (a+b) → ℝ) :=
  {J ∈ pgActionDomain d r mu | ((2*Real.pi)⁻¹ • freq d.H0 d.P0 d.Omega d.beta mu J) ∈
    twoScaleDiophantine a b (params d r mu).gamma1 (params d r mu).gamma2 (pgTau a b)}

/-- The parameter inequalities required to apply the quantitative KAM theorem. -/
def admissible (d : PGData a b) (R r mu : ℝ) : Prop :=
  0 < r ∧ r < R ∧ 0 < mu ∧ mu < d.mu0 ∧ mu < r^6/(Real.log (1/r))^(2*pgTau a b+2)

end KAM.Planetary

end
