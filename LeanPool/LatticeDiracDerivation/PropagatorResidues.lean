/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit 4235b8fa94d3e362d08a57a2dd18d89496fd3a2f.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.CovariantSpinSums
public import LeanPool.LatticeDiracDerivation.FreePropagator

/-!
# propagator poles, projectors, and spin sums

The free-spinor resolvent is decomposed into the positive- and negative-energy
projectors proved in the free-fermion result.  Its pole numerators are therefore not new states:
they are exactly the same spectral sectors.  The positive covariant spin sum
is also tied to the positive projector after the standard beta conversion.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The free resolvent decomposed into its positive- and negative-energy poles. -/
def covariantSpinorSpectralResolvent
    (spectralEnergy : ℂ) (mass px py pz energy : ℝ)
    (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    freeFermionPositiveProjector mass px py pz energy z component /
        (spectralEnergy - (energy : ℂ)) +
      freeFermionNegativeProjector mass px py pz energy z component /
        (spectralEnergy + (energy : ℂ))

theorem covariant_spinor_resolvent_spectral_decomposition
    (spectralEnergy : ℂ) (mass px py pz energy : ℝ)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (henergy : energy ≠ 0)
    (hplus : spectralEnergy + (energy : ℂ) ≠ 0)
    (hminus : spectralEnergy - (energy : ℂ) ≠ 0)
    (z : CubicalCell4) :
    freeSpinorFreeResolvent spectralEnergy (mass : ℂ)
        (px : ℂ) (py : ℂ) (pz : ℂ) z =
      covariantSpinorSpectralResolvent spectralEnergy mass px py pz energy z := by
  have hshellC : (energy : ℂ) ^ 2 =
      (mass : ℂ) ^ 2 + (px : ℂ) ^ 2 + (py : ℂ) ^ 2 + (pz : ℂ) ^ 2 := by
    exact_mod_cast hshell
  have hquad : spectralEnergy ^ 2 - (energy : ℂ) ^ 2 ≠ 0 := by
    intro hzero
    have hfactor :
        (spectralEnergy - (energy : ℂ)) *
          (spectralEnergy + (energy : ℂ)) = 0 := by
      linear_combination hzero
    exact (mul_ne_zero hminus hplus) hfactor
  funext component
  simp only [freeSpinorFreeResolvent, covariantSpinorSpectralResolvent,
    freeFermionPositiveProjector, freeFermionSpectralProjector, one_div,
    Complex.ofReal_inv, freeFermionContinuumHamiltonian,
    freeFermionNegativeProjector, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one]
  rw [← hshellC]
  field_simp [henergy, hplus, hminus, hquad]
  ring

/-- The positive-energy pole numerator, identified with its spectral projector. -/
abbrev covariantSpinorPositivePoleNumerator
    (mass px py pz energy : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  freeFermionPositiveProjector mass px py pz energy z

/-- The negative-energy pole numerator, identified with its spectral projector. -/
abbrev covariantSpinorNegativePoleNumerator
    (mass px py pz energy : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  freeFermionNegativeProjector mass px py pz energy z

theorem covariant_spinor_positive_pole_is_projector
    (mass px py pz energy : ℝ) (z : CubicalCell4) :
    covariantSpinorPositivePoleNumerator mass px py pz energy z =
      freeFermionPositiveProjector mass px py pz energy z := rfl

theorem covariant_spinor_negative_pole_is_projector
    (mass px py pz energy : ℝ) (z : CubicalCell4) :
    covariantSpinorNegativePoleNumerator mass px py pz energy z =
      freeFermionNegativeProjector mass px py pz energy z := rfl

theorem covariant_spinor_positive_spin_sum_is_projector_beta
    (mass energy px py pz : ℝ) (henergy : energy ≠ 0) :
    covariantSpinorPositiveCovariantNumerator mass energy px py pz =
      fun row column =>
        (energy : ℂ) * covariantSpinorOperatorEntry
          (fun z => freeFermionPositiveProjector mass px py pz energy
            (cubicalStandardBeta z)) row column := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    simp [covariantSpinorPositiveCovariantNumerator, covariantSpinorOperatorEntry,
      covariantSpinorMomentumSlash, covariantSpinorCovariantMomentum, covariantSpinorGamma,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      freeFermionPositiveProjector, freeFermionSpectralProjector,
      freeFermionContinuumHamiltonian, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, standardCell4Basis,
      Fin.sum_univ_four] <;>
    field_simp [henergy]

/-- Certificate relating propagator residues, projectors, and covariant spin sums. -/
structure CovariantSpinorPropagatorResidueCertificate : Prop where
  decomposition : ∀ (spectralEnergy : ℂ) (mass px py pz energy : ℝ),
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
    energy ≠ 0 →
    spectralEnergy + (energy : ℂ) ≠ 0 →
    spectralEnergy - (energy : ℂ) ≠ 0 → ∀ z,
      freeSpinorFreeResolvent spectralEnergy (mass : ℂ)
          (px : ℂ) (py : ℂ) (pz : ℂ) z =
        covariantSpinorSpectralResolvent spectralEnergy mass px py pz energy z
  positivePole : ∀ (mass px py pz energy : ℝ),
    ∀ z,
      covariantSpinorPositivePoleNumerator mass px py pz energy z =
        freeFermionPositiveProjector mass px py pz energy z
  negativePole : ∀ (mass px py pz energy : ℝ),
    ∀ z,
      covariantSpinorNegativePoleNumerator mass px py pz energy z =
        freeFermionNegativeProjector mass px py pz energy z
  spinSumProjector : ∀ (mass energy px py pz : ℝ),
    energy ≠ 0 →
      covariantSpinorPositiveCovariantNumerator mass energy px py pz =
        fun row column =>
          (energy : ℂ) * covariantSpinorOperatorEntry
            (fun z => freeFermionPositiveProjector mass px py pz energy
              (cubicalStandardBeta z)) row column

theorem covariant_spinor_propagator_residues : CovariantSpinorPropagatorResidueCertificate where
  decomposition := covariant_spinor_resolvent_spectral_decomposition
  positivePole := covariant_spinor_positive_pole_is_projector
  negativePole := covariant_spinor_negative_pole_is_projector
  spinSumProjector := covariant_spinor_positive_spin_sum_is_projector_beta

end
end LeanDirac
