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

public import LeanPool.LatticeDiracDerivation.CovariantObservableFramework

/-!
# antiparticle residue closure

the covariant-spinor result connected the positive spin sum to the positive spectral projector.
This stage proves the corresponding negative-branch statement, including the
momentum reversal required by the antiparticle convention.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

theorem covariant_observable_antiparticle_spin_sum_is_negative_projector_beta
    (mass energy px py pz : ℝ) (henergy : energy ≠ 0) :
    covariantSpinorAntiparticleCovariantNumerator mass energy px py pz =
      fun row column =>
        (energy : ℂ) * covariantSpinorOperatorEntry
          (fun z => freeFermionNegativeProjector mass (-px) (-py) (-pz) energy
            (cubicalStandardBeta z)) row column := by
  funext row column
  fin_cases row <;> fin_cases column <;>
    simp [covariantSpinorAntiparticleCovariantNumerator, covariantSpinorOperatorEntry,
      covariantSpinorMomentumSlash, covariantSpinorCovariantMomentum, covariantSpinorGamma,
      cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      freeFermionNegativeProjector, freeFermionSpectralProjector,
      freeFermionContinuumHamiltonian, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, standardCell4Basis,
      Fin.sum_univ_four] <;>
    field_simp [henergy] <;> ring

theorem covariant_observable_antiparticle_spin_sum_is_negative_pole
    (mass energy px py pz : ℝ)
    (hpositive : 0 < energy + mass)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (henergy : energy ≠ 0) :
    covariantSpinorAntiparticleSpinSum mass energy px py pz =
      fun row column =>
        (energy : ℂ) * covariantSpinorOperatorEntry
          (fun z => covariantSpinorNegativePoleNumerator mass (-px) (-py) (-pz) energy
            (cubicalStandardBeta z)) row column := by
  rw [covariant_spinor_antiparticle_covariant_spin_sum mass energy px py pz hpositive hshell]
  exact covariant_observable_antiparticle_spin_sum_is_negative_projector_beta
    mass energy px py pz henergy

/-- Certificate relating negative-branch spin sums to the spectral projector
and pole numerator. -/
structure AntiparticleResidueClosureCertificate : Prop where
  numeratorProjector : ∀ mass energy px py pz,
    energy ≠ 0 →
      covariantSpinorAntiparticleCovariantNumerator mass energy px py pz =
        fun row column =>
          (energy : ℂ) * covariantSpinorOperatorEntry
            (fun z => freeFermionNegativeProjector mass (-px) (-py) (-pz) energy
              (cubicalStandardBeta z)) row column
  spinSumPole : ∀ mass energy px py pz,
    0 < energy + mass →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 →
    energy ≠ 0 →
      covariantSpinorAntiparticleSpinSum mass energy px py pz =
        fun row column =>
          (energy : ℂ) * covariantSpinorOperatorEntry
            (fun z => covariantSpinorNegativePoleNumerator mass (-px) (-py) (-pz) energy
              (cubicalStandardBeta z)) row column

theorem covariant_observable_antiparticle_residue_closure :
    AntiparticleResidueClosureCertificate where
  numeratorProjector := covariant_observable_antiparticle_spin_sum_is_negative_projector_beta
  spinSumPole := covariant_observable_antiparticle_spin_sum_is_negative_pole

end
end LeanDirac
