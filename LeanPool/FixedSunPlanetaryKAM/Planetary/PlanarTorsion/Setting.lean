/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.Poincare.Product
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.SecularAverage

/-!
# Planar quartic torsion: the setting

Blueprint P, Part 11b (`bpP:p11b:sec-set#data`): the physical data `PlanarData` of the planar
three-body problem, the action/axis dictionary, the two physical perturbations pulled back by the
Poincaré product chart (`p11cHatFix`, `p11cHatMov`), their secular averages in the frozen
`(φ, q; I, p)` coordinates, and the slow-length and quartic adapters on `Phase 2`.  The generic
homogeneous-part helper `p11cHomogeneousPart` is placed here.
-/

@[expose] public noncomputable section

open Set Metric Real Function

namespace KAM.Planetary

open KAM KAM.Kepler

/-- Physical data of the planar problem: gravitational constant, central mass, planet masses. -/
structure PlanarData where
  /-- Newtonian gravitational constant. -/
  G : ℝ
  /-- Mass of the central body. -/
  m0 : ℝ
  /-- Mass of each planet. -/
  m : Fin 2 → ℝ

/-- Positivity and separation conditions on the data for the planar torsion calculation. -/
def PlanarData.Valid (p : PlanarData) : Prop := 0 < p.G ∧ 0 < p.m0 ∧ ∀ i, 0 < p.m i
/-- Kepler force parameter determined by the central mass. -/
def PlanarData.kappa (p : PlanarData) : ℝ := p.G * p.m0
/-- Semimajor axes associated with the given fast actions. -/
def p11cAxes : Set (Fin 2 → ℝ) := {a | 0 < a 0 ∧ a 0 < a 1}
/-- Fast actions used as the parameter of the secular normal form. -/
def PlanarData.actions (p : PlanarData) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => p.m i * sqrt (p.kappa * a i)
/-- Prescribed semimajor axes of the reference configuration. -/
def PlanarData.axes (p : PlanarData) (I : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => I i ^ 2 / (p.m i ^ 2 * p.kappa)

/-- Normalized perturbation for the fixed-center Newtonian system. -/
def p11cHatFix (p : PlanarData) : Phase (2 + 2) → ℝ := fFix p.G p.m ∘ poincareProd p.m p.kappa
/-- Normalized perturbation for the moving-center Newtonian system. -/
def p11cHatMov (p : PlanarData) : Phase (2 + 2) → ℝ :=
  fMov p.G p.m0 p.m ∘ poincareProd p.m p.kappa

/-- Average of the indicated perturbation over the fast angles. -/
def p11cSecular (P : Phase (2 + 2) → ℝ) (I : Fin 2 → ℝ) (z : Phase 2) : ℝ :=
  secularAverage (fun _ => P) 0 I z.2 z.1

/-- Length of a slow position–momentum vector. -/
def p11cSlowLength (z : Phase 2) : ℝ := sqrt (∑ i, (z.1 i ^ 2 + z.2 i ^ 2))
/-- Bilinear pairing of the coordinates of the selected pair. -/
def p11cPairDot (z : Phase 2) : ℝ := z.1 0 * z.1 1 + z.2 0 * z.2 1
/-- Quartic part of the averaged secular Hamiltonian. -/
def p11cQuartic (c : Fin 6 → ℝ) (z : Phase 2) : ℝ :=
  let A := z.1 0 ^ 2 + z.2 0 ^ 2
  let B := z.1 1 ^ 2 + z.2 1 ^ 2
  let D := p11cPairDot z
  c 0 * A ^ 2 + c 1 * B ^ 2 + c 2 * A * B + c 3 * D ^ 2 + c 4 * A * D + c 5 * B * D

/-- Extract the homogeneous term of the specified degree. -/
def p11cHomogeneousPart (j : ℕ) (f : Phase 2 → ℝ) (z : Phase 2) : ℝ :=
  iteratedFDeriv ℝ j f 0 (fun _ => z) / (j.factorial : ℝ)

end KAM.Planetary
