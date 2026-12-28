/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerDerivation at
27c3d0b032cb0b7c6a372ef8279217545df042cf. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Shared definitions required by SCHRODINGER-001 through SCHRODINGER-012. -/

@[expose] public section

namespace SchrodingerFormal

noncomputable section


/-- Reference axial amplitude used in the mass-shell comparison. -/
def c40Chi0 : ℝ := 19

/-- Magnitude of the axial regulator in the mass-shell comparison. -/
def c40NativeRestMass (chi : ℝ) : ℝ := |chi|

/-- Onsite squared mass for a real axial regulator. -/
def c40OnsiteMassSquared (chi : ℝ) : ℝ := chi ^ 2

/-- Squared energy relation for the free mass-shell comparison. -/
def c40DiracMassShell (chi energy momentum : ℝ) : Prop :=
  energy ^ 2 = c40NativeRestMass chi ^ 2 + momentum ^ 2

/-- Nonnegative energy root of the free mass-shell relation. -/
def relativisticEnergy (mass momentum : ℝ) : ℝ :=
  Real.sqrt (mass ^ 2 + momentum ^ 2)

/-- Relativistic energy measured relative to the mode's rest energy. -/
def restPhaseRemovedEnergy (mass momentum : ℝ) : ℝ :=
  relativisticEnergy mass momentum - mass

/-- Quadratic momentum energy with the given positive mass. -/
def schrodingerEnergy (mass momentum : ℝ) : ℝ :=
  momentum ^ 2 / (2 * mass)

/-- Exact difference between the rest-shifted and quadratic free energies. -/
def schrodingerRemainder (mass momentum : ℝ) : ℝ :=
  -(momentum ^ 4) /
    (2 * mass * (relativisticEnergy mass momentum + mass) ^ 2)

/-- Quadratic reference-mass energy shifted by the effective potential. -/
def potentialSchrodingerEnergy (referenceMass potential momentum : ℝ) : ℝ :=
  potential + schrodingerEnergy referenceMass momentum

/-- Mass-shift and relativistic corrections to the potential Fourier energy. -/
def fullSchrodingerRemainder
    (referenceMass potential momentum : ℝ) : ℝ :=
  -(momentum ^ 2 * potential) /
      (2 * referenceMass * (referenceMass + potential)) +
    schrodingerRemainder (referenceMass + potential) momentum

/-- Fourier frequency relation for the quadratic energy with potential. -/
def potentialSchrodingerFourierSymbol
    (referenceMass potential momentum frequency : ℝ) : Prop :=
  frequency = potentialSchrodingerEnergy referenceMass potential momentum

/-- Fourier frequency relation for the free quadratic energy. -/
def freeSchrodingerFourierSymbol (mass momentum frequency : ℝ) : Prop :=
  frequency = schrodingerEnergy mass momentum

/-- Difference between the local and reference axial rest masses. -/
def c40ChiDerivedPotential (chi referenceChi : ℝ) : ℝ :=
  c40NativeRestMass chi - c40NativeRestMass referenceChi

/-- Local mass-shell energy measured relative to the reference rest mass. -/
def chiRestShiftedEnergy (chi referenceChi momentum : ℝ) : ℝ :=
  relativisticEnergy (c40NativeRestMass chi) momentum -
    c40NativeRestMass referenceChi

/-- Onsite squared mass agrees with the square of the axial rest mass. -/
def SchrodingerStage01 : Prop :=
  ∀ chi : ℝ, c40NativeRestMass chi ^ 2 = c40OnsiteMassSquared chi

/-- Free mass shell written with the native onsite squared mass. -/
def SchrodingerStage02 : Prop :=
  ∀ (chi energy momentum : ℝ),
    c40DiracMassShell chi energy momentum →
      energy ^ 2 = c40OnsiteMassSquared chi + momentum ^ 2

/-- Identification of the nonnegative branch of the energy root. -/
def SchrodingerStage03 : Prop :=
  ∀ (mass momentum energy : ℝ),
    0 ≤ mass → 0 ≤ energy →
      energy ^ 2 = mass ^ 2 + momentum ^ 2 →
        energy = relativisticEnergy mass momentum

/-- Rest-phase subtraction and its inverse energy shift. -/
def SchrodingerStage04 : Prop :=
  ∀ (mass momentum : ℝ),
    restPhaseRemovedEnergy mass momentum + mass =
      relativisticEnergy mass momentum

/-- Rationalized expression for the positive-mass rest-shifted energy. -/
def SchrodingerStage05 : Prop :=
  ∀ (mass momentum : ℝ), 0 < mass →
    restPhaseRemovedEnergy mass momentum =
      momentum ^ 2 / (relativisticEnergy mass momentum + mass)

/-- Quadratic free energy expansion with a quartic remainder bound. -/
def SchrodingerStage06 : Prop :=
  ∀ (mass momentum : ℝ), 0 < mass →
    restPhaseRemovedEnergy mass momentum =
      schrodingerEnergy mass momentum + schrodingerRemainder mass momentum ∧
    |schrodingerRemainder mass momentum| ≤ momentum ^ 4 / (8 * mass ^ 3)

/-- Quadratic free energy satisfies the free Fourier relation. -/
def SchrodingerStage07 : Prop :=
  ∀ (mass momentum : ℝ), 0 < mass →
    freeSchrodingerFourierSymbol mass momentum
      (schrodingerEnergy mass momentum)

/-- Local rest mass decomposes into the reference mass and its axial shift. -/
def SchrodingerStage09 : Prop :=
  ∀ (chi referenceChi : ℝ),
    c40NativeRestMass chi =
      c40NativeRestMass referenceChi + c40ChiDerivedPotential chi referenceChi

/-- Local energy relative to the reference expressed using the axial shift. -/
def SchrodingerStage10 : Prop :=
  ∀ (chi referenceChi momentum : ℝ),
    chiRestShiftedEnergy chi referenceChi momentum =
      c40ChiDerivedPotential chi referenceChi +
        restPhaseRemovedEnergy
          (c40NativeRestMass referenceChi +
            c40ChiDerivedPotential chi referenceChi) momentum

/-- Rationalized energy identity at the potential-shifted mass. -/
def SchrodingerStage11 : Prop :=
  ∀ (referenceMass potential momentum : ℝ),
    0 < referenceMass → 0 < referenceMass + potential →
      relativisticEnergy (referenceMass + potential) momentum - referenceMass =
        potential + momentum ^ 2 /
          (relativisticEnergy (referenceMass + potential) momentum +
            (referenceMass + potential))

/-- Potential energy expansion with the explicit combined remainder. -/
def SchrodingerStage12 : Prop :=
  ∀ (referenceMass potential momentum : ℝ),
    0 < referenceMass → 0 < referenceMass + potential →
      relativisticEnergy (referenceMass + potential) momentum - referenceMass =
        potentialSchrodingerEnergy referenceMass potential momentum +
          fullSchrodingerRemainder referenceMass potential momentum

/-- Potential energy satisfies the shifted Fourier frequency relation. -/
def SchrodingerStage13 : Prop :=
  ∀ (referenceMass potential momentum : ℝ),
    0 < referenceMass → 0 < referenceMass + potential →
      potentialSchrodingerFourierSymbol referenceMass potential momentum
        (potentialSchrodingerEnergy referenceMass potential momentum)

end
end SchrodingerFormal
