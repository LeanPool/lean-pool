/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.ExteriorConditions
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GuardedSolutions
public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.Compatibility

/-!
The exterior and cap boundary conditions are combined in a single transmission problem.
-/

namespace ExoticFourSphere

namespace Yamabe.Localization.Seam.PairEstimates

open Manifolds Monopole TorusCap Gauge TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge
open Filter Topology
open scoped Yamabe.NormedInstances

@[expose] public section

noncomputable section

/-- Fixed data in a family of guarded tests. A cap is always included,
even for Solo (insert a dummy solution). -/
structure PairedProblem where
  /-- S of `PairedProblem`, of type `CountTransfer`. -/
  s : CountTransfer
  /-- E of `PairedProblem`, of type `FramedBundle s.exterior Tor3 SpinGaugeGroup`. -/
  e : FramedBundle s.exterior Tor3 SpinGaugeGroup
  /-- P of `PairedProblem`, of type `Slope`. -/
  p : Slope
  /-- The `φ` component of `PairedProblem`, with type `TorusAngles`. -/
  φ : TorusAngles
  /-- The positive size parameter of the paired problem. -/
  ρ : ℝ
  pos : 0 < ρ
  compatible : s.Compatible
  clampOK : OrbitDistanceControl s
  fact : Fact (e.bundle.Regular ⊤)
  sector : s.Sector e
  label : φ ∈ p.labels

-- Constant cap spaces
/-- Abbreviation for `(1 : Bundle DiskBundle SpinGaugeGroup)`. -/
abbrev trivialCapBundle := (1 : Bundle DiskBundle SpinGaugeGroup)
/-- Abbreviation for `ConfigurationSpace trivialCapBundle (gaugeOrder + 1)`. -/
abbrev CapConfigurations := ConfigurationSpace trivialCapBundle (gaugeOrder + 1)
/-- Abbreviation for `SobolevGaugeGroup trivialCapBundle (gaugeOrder + 2)`. -/
abbrev CapGaugeGroup := SobolevGaugeGroup trivialCapBundle (gaugeOrder + 2)
/-- The cap act is `(configurationAction trivialCapBundle (gaugeOrder + 1)).act`. -/
abbrev capAct : CapGaugeGroup → CapConfigurations → CapConfigurations :=
    (configurationAction trivialCapBundle (gaugeOrder + 1)).act

namespace PairedProblem

variable (P : PairedProblem)

-- Should only trigger on projections.
attribute [instance] PairedProblem.fact

/-- Abbreviation for `ConfigurationSpace P.e.bundle (gaugeOrder + 1)`. -/
abbrev ExteriorSpace := ConfigurationSpace P.e.bundle (gaugeOrder + 1)
/-- Abbreviation for `SobolevGaugeGroup P.e.bundle (gaugeOrder + 2)`. -/
abbrev ExteriorGaugeGroup := SobolevGaugeGroup P.e.bundle (gaugeOrder + 2)
/-- The act e is `(configurationAction P.e.bundle (gaugeOrder + 1)).act`. -/
abbrev actE : P.ExteriorGaugeGroup → P.ExteriorSpace → P.ExteriorSpace :=
    (configurationAction P.e.bundle (gaugeOrder + 1)).act

/-- Abbreviation for `P.s.exteriorCollar`. -/
abbrev tubeE := P.s.exteriorCollar
/-- Abbreviation for `DiskBundle.tube P.p`. -/
abbrev tubeC := DiskBundle.tube P.p
/-- Abbreviation for `DiskBundle.framedSpinBundle P.p P.φ`. -/
abbrev cap := DiskBundle.framedSpinBundle P.p P.φ
/-- Abbreviation for `DiskBundle.equation P.p`. -/
abbrev qC := DiskBundle.equation P.p

/-- The condition `∀ z, g (P.tubeE.centralSlice z) = 1`. -/
def dirE (g : P.ExteriorGaugeGroup) : Prop := ∀ z, g (P.tubeE.centralSlice z) = 1
/-- The condition `∀ z, k (P.tubeC.centralSlice z) = 1`. -/
def dirC (k : CapGaugeGroup) : Prop := ∀ z, k (P.tubeC.centralSlice z) = 1

/-- Clamp defined by `P.s.clamp P.e.bundle (configuration x)`. -/
def clamp (x : P.ExteriorSpace) : ℝ := P.s.clamp P.e.bundle (configuration x)
/-- Exterior size defined by `tubeSize P.tubeE P.e θ (configuration x)`. -/
def exteriorSize (θ : TorusAngles) (x : P.ExteriorSpace) : ℝ :=
    tubeSize P.tubeE P.e θ (configuration x)
/-- Cap size defined by `tubeSize P.tubeC P.cap P.φ (configuration y)`. -/
def capSize (y : CapConfigurations) : ℝ := tubeSize P.tubeC P.cap P.φ (configuration y)

/-- The tangential configuration trace induced on the seam by an exterior configuration. -/
def exteriorTrace (x : P.ExteriorSpace) : TangentialTrace :=
    TangentialTrace.coeTrace.symm (configurationTrace P.tubeE P.e (gaugeOrder + 1) x)
/-- The boundary trace of a cap configuration as a tangential trace. -/
def capTrace (y : CapConfigurations) : TangentialTrace :=
    TangentialTrace.coeTrace.symm (configurationTrace P.tubeC P.cap (gaugeOrder + 1) y)

/--
The solves exterior condition `monopoleMap P.e.bundle P.s.exteriorEquation gaugeOrder x = 0`.
-/
def solvesExterior (x : P.ExteriorSpace) : Prop :=
    monopoleMap P.e.bundle P.s.exteriorEquation gaugeOrder x = 0
/-- Solves cap defined by `monopoleMap trivialCapBundle P.qC gaugeOrder y = 0`. -/
def solvesCap (y : CapConfigurations) : Prop := monopoleMap trivialCapBundle P.qC gaugeOrder y = 0

/-- Paired Sobolev solutions of transmission (`tx = true`) or supported
(`tx = false`) test, in **closed** guards. -/
structure Solves (tx : Bool) (θ : TorusAngles) (h : ℝ) (x : P.ExteriorSpace)
    (y : CapConfigurations) : Prop where
  memAlcove : θ ∈ Chambers.alcove
  parameterRange : h ∈ Set.Icc 0 1
  solvesExterior : P.solvesExterior x
  solvesCap : P.solvesCap y
  test : TraceTest tx P.φ θ h (P.exteriorTrace x) (P.capTrace y)
  clamp : P.clamp x ≤ 0
  exteriorSize : P.exteriorSize θ x ≤ P.ρ
  capSize : P.capSize y ≤ P.ρ

/-- Smooth in the given gauge. -/
def SmoothPair (x : P.ExteriorSpace) (y : CapConfigurations) : Prop :=
  P.e.bundle.SmoothConfig ⊤ (configuration x) ∧ trivialCapBundle.SmoothConfig ⊤ (configuration y)

/-- Desired improvement of closed guards, freeness and proximity. -/
structure StrictBounds (ε : ℝ) (tx : Bool) (θ : TorusAngles) (x : P.ExteriorSpace)
    (y : CapConfigurations) : Prop where
  clamp : P.clamp x < 0
  exteriorSize : P.exteriorSize θ x < P.ρ
  capSize : P.capSize y < P.ρ
  free : ∀ g, P.actE g x = x → g = 1
  near : tx = true → NearCap P.p P.φ ε (P.exteriorTrace x) (P.capTrace y) y

end PairedProblem
end
end

end Yamabe.Localization.Seam.PairEstimates

end ExoticFourSphere
