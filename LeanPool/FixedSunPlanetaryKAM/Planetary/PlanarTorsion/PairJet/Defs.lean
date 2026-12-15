/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.OrbitJet.Analytic
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairCoefficients
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Setting

/-!
# Planar quartic torsion: the actual pair average and its jet (definitions)

Blueprint P, Part 11b (`bpP:p11b:pair-jet`): `p11cPairAverage` is the double radian mean of the
inverse distance of the two planets (the first one scaled by `a = a₁/a₂`), and `p11cPairJet` the
displayed degree-four jet.
-/

@[expose] public noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ContDiff Topology
namespace KAM.Planetary

/-- Angle average of the pairwise interaction. -/
def p11cPairAverage (a : ℝ) (z : Phase 2) : ℝ :=
  (2 * π) ^ (-2 : ℤ) * ∫ l : Fin 2 → ℝ in Set.pi univ (fun _ => Icc (0 : ℝ) (2 * π)),
    ‖(a : ℂ) * p11cOrbit (l 0) ![z.1 0, z.2 0] - p11cOrbit (l 1) ![z.1 1, z.2 1]‖⁻¹

/-- Quartic part of the pairwise interaction calculated using truncated jets. -/
def p11cPairJet (a : ℝ) (z : Phase 2) : ℝ :=
  p11cLaplace (1 / 2) 0 a + p11cPairCoeffs a 0 * (p11cSlowLength z) ^ 2 +
    p11cPairCoeffs a 1 * p11cPairDot z + p11cQuartic (fun i => p11cPairCoeffs a (i.castAdd 2 +
        2)) z

end KAM.Planetary

end
