/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.Setting
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorField
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.OscillatorAction

/-!
# Planar quartic torsion: quartic families, rotations and characters (definitions)

Blueprint P, Part 11b (`bpP:p11b:sec-bnf#data`, `bpP:p11b:char`): the finite quartic families
`QuarticFamily`, the rotation action `p11cRotation`, the character `p11cCharacter` and the
average `p11cAverage`, the non-resonance predicate `p11cNR4`, the oscillator part
  `p11cOscillatorHamiltonian` and
the bracket `p11cBracket`.  These are the signed definitions.
-/

@[expose] public noncomputable section

open Set Metric Real MeasureTheory Function
open scoped ContDiff Topology

namespace KAM.Planetary

open KAM KAM.Kepler

/-- Coordinate monomial with the supplied exponents in the slow quartic polynomial. -/
def p11cMonomial (a : Fin 4 → ℕ) (z : Phase 2) : ℝ :=
  z.1 0 ^ a 0 * z.2 0 ^ a 1 * z.1 1 ^ a 2 * z.2 1 ^ a 3

/-- Family of quartic polynomials whose coefficients depend on the fast actions. -/
structure QuarticFamily (O : Set (Fin 2 → ℝ)) where
  /-- Coefficient of the indicated monomial in the quartic family. -/
  coeff : (Fin 4 → ℕ) → (Fin 2 → ℝ) → ℝ
  analytic : ∀ a, AnalyticOnNhd ℝ (coeff a) O

/-- Evaluate the quartic family at the given fast actions and slow phase point. -/
def QuarticFamily.eval {O : Set (Fin 2 → ℝ)} (F : QuarticFamily O) (I : Fin 2 → ℝ) (z : Phase 2) : ℝ
    :=
  ∑ a ∈ (Finset.univ : Finset (Fin 4 → Fin 5)).filter (fun a => ∑ i, (a i).val = 4),
    F.coeff (fun i => (a i).val) I * p11cMonomial (fun i => (a i).val) z

/-- Independent rotations of the two slow position–momentum planes. -/
def p11cRotation (theta : Fin 2 → ℝ) (z : Phase 2) : Phase 2 :=
  (fun j => cos (theta j) * z.1 j + sin (theta j) * z.2 j,
   fun j => -sin (theta j) * z.1 j + cos (theta j) * z.2 j)
/-- Fourier coefficient of the rotated Hamiltonian at the prescribed integer mode. -/
def p11cCharacter (F : (Fin 2 → ℝ) → Phase 2 → ℝ) (k : Fin 2 → ℤ) (I : Fin 2 → ℝ) (z : Phase 2) : ℂ
    :=
  (2 * π : ℂ) ^ (-2 : ℤ) * ∫ theta : Fin 2 → ℝ in Set.pi univ (fun _ => Icc (0 : ℝ) (2 * π)),
    Complex.exp (-Complex.I * (∑ j, (k j : ℂ) * theta j)) * (F I (p11cRotation theta z) : ℂ)
/-- Average the slow polynomial over the two rotation angles. -/
def p11cAverage (F : (Fin 2 → ℝ) → Phase 2 → ℝ) (I : Fin 2 → ℝ) (z : Phase 2) : ℝ :=
  (p11cCharacter F 0 I z).re

/-- Nonvanishing of all nonzero slow-mode divisors of absolute degree at most four. -/
def p11cNR4 (O : Set (Fin 2 → ℝ)) (freq : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  ∀ I ∈ O, ∀ k : Fin 2 → ℤ, k ≠ 0 → (∑ i, |(k i : ℝ)|) ≤ 4 → ∑ i, (k i : ℝ) * freq I i ≠ 0

/-- Quadratic oscillator Hamiltonian with frequencies depending on the fast actions. -/
def p11cOscillatorHamiltonian (freq : (Fin 2 → ℝ) → Fin 2 → ℝ) (I : Fin 2 → ℝ) (z : Phase 2) : ℝ :=
  ∑ j, freq I j * oscillatorAction z.2 z.1 j

/-- The canonical Poisson bracket in the coordinates used by the quartic calculation. -/
def p11cBracket (F G : Phase 2 → ℝ) (z : Phase 2) : ℝ :=
  fderiv ℝ F z (hamiltonianVectorField G z)

end KAM.Planetary

end
