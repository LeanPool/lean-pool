/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.Restriction
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Product
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Domain

/-!
# Boundary: Collar Restriction Definitions
-/

namespace ExoticFourSphere

@[expose] public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

open Gauge Sobolev

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]
venues L EL
include EL
variable [CompactSpace L] [DimensionLEFour EL]
venues R ER
include ER
variable [CompactSpace R] [DimensionLEFour ER]

variable (g : Glue L R X Tor3) (b : BundleGluing L R X Tor3 SpinGaugeGroup)

/-- Left restriction defined by `⟨g.left, b.identifyLeft⟩`. -/
def leftRestriction : Restriction b.left.bundle b.whole.bundle := ⟨g.left, b.identifyLeft⟩
/-- Right restriction defined by `⟨g.right, b.identifyRight⟩`. -/
def rightRestriction : Restriction b.right.bundle b.whole.bundle := ⟨g.right, b.identifyRight⟩

variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact
  (b.whole.bundle.Regular ⊤)]
variable (m : ℕ) [HighOrder m]

/--
Configuration splitting defined by
`((leftRestriction g b).pullbackConfig m).prod ((rightRestriction g b).pullbackConfig m)`.
-/
def configurationSplitting :
    ConfigurationSpace b.whole.bundle m →ᴬ[ℝ] ConfigurationSpace b.left.bundle m ×
      ConfigurationSpace b.right.bundle m :=
  ((leftRestriction g b).pullbackConfig m).prod ((rightRestriction g b).pullbackConfig m)

/-- Variation splitting defined by `(configurationSplitting g b m).contLinear`. -/
def variationSplitting : ConfigurationSpace b.whole.bundle m →L[ℝ] ConfigurationSpace
  b.left.bundle m × ConfigurationSpace b.right.bundle m :=
  (configurationSplitting g b m).contLinear

/--
Output splitting defined by
`((leftRestriction g b).pullbackOutput m).prod ((rightRestriction g b).pullbackOutput m)`.
-/
def outputSplitting : OutputSpace b.whole.bundle m →L[ℝ] OutputSpace b.left.bundle m ×
  OutputSpace b.right.bundle m :=
  ((leftRestriction g b).pullbackOutput m).prod ((rightRestriction g b).pullbackOutput m)

/--
Gauge splitting defined by
`((leftRestriction g b).pullbackGauge m).prod ((rightRestriction g b).pullbackGauge m)`.
-/
def gaugeSplitting : SobolevGaugeGroup b.whole.bundle m →G SobolevGaugeGroup b.left.bundle m ×
  SobolevGaugeGroup b.right.bundle m :=
  ((leftRestriction g b).pullbackGauge m).prod ((rightRestriction g b).pullbackGauge m)

/-- Lie splitting defined by `(gaugeSplitting g b m).dLie`. -/
def lieSplitting : b.whole.bundle.gaugeAlgebraBundle.SobolevSections m →L[ℝ]
  b.left.bundle.gaugeAlgebraBundle.SobolevSections m ×
  b.right.bundle.gaugeAlgebraBundle.SobolevSections m :=
  (gaugeSplitting g b m).dLie

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
