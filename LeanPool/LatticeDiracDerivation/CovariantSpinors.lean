/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteFreeSpinor
public import LeanPool.LatticeDiracDerivation.CanonicalSpectralReadout
public import LeanPool.LatticeDiracDerivation.CovariantFreeDirac

/-!
# covariant operators and native-derived spinors

The gamma operators below are definitions in terms of the already-derived
cubical alpha/beta operators. The branch spinors are the normalized-frequency
embeddings from the action-to-Dirac result, evaluated on the two native channels; no textbook
spinor or independent Dirac matrix is inserted.
-/

@[expose] public section


namespace LeanDirac

noncomputable section
open Complex BigOperators

abbrev CovariantSpinorFourMomentum := Fin 4 → ℝ

def covariantSpinorContravariantMomentum
    (energy px py pz : ℝ) : CovariantSpinorFourMomentum
  | 0 => energy
  | 1 => px
  | 2 => py
  | _ => pz

def covariantSpinorCovariantMomentum
    (energy px py pz : ℝ) : CovariantSpinorFourMomentum
  | 0 => energy
  | 1 => -px
  | 2 => -py
  | _ => -pz

def covariantSpinorGamma (mu : Fin 4) (z : CubicalCell4) : CubicalCell4 :=
  match mu with
  | 0 => cubicalGammaTime z
  | 1 => cubicalGammaSpace 0 z
  | 2 => cubicalGammaSpace 1 z
  | _ => cubicalGammaSpace 2 z

def covariantSpinorMomentumSlash
    (energy px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    ∑ mu : Fin 4,
      (covariantSpinorCovariantMomentum energy px py pz mu : ℂ) *
        covariantSpinorGamma mu z component

def covariantSpinorDiracResidual
    (mass energy px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    covariantSpinorMomentumSlash energy px py pz z component -
      (mass : ℂ) * z component

def covariantSpinorAntiparticleResidual
    (mass energy px py pz : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    covariantSpinorMomentumSlash energy px py pz z component +
      (mass : ℂ) * z component

def covariantSpinorDiracAdjointComponent (z : CubicalCell4) (component : Fin 4) : ℂ :=
  star (cubicalStandardBeta z component)

def covariantSpinorDiracBilinear
    (left : CubicalCell4)
    (operator : CubicalCell4 → CubicalCell4)
    (right : CubicalCell4) : ℂ :=
  ∑ component : Fin 4,
    covariantSpinorDiracAdjointComponent left component * operator right component

def covariantSpinorTwoChannelBasis (spin : Fin 2) : UniformCell2 :=
  fun component => if component = spin then 1 else 0

def covariantSpinorPositiveSpinor
    (mass energy px py pz : ℝ) (spin : Fin 2) : CubicalCell4 :=
  normalizedPositiveFrequencyEmbedding mass energy px py pz
    (covariantSpinorTwoChannelBasis spin)

/-- Negative-energy branch at the same Hamiltonian momentum. -/
def covariantSpinorNegativeBranchSpinor
    (mass energy px py pz : ℝ) (spin : Fin 2) : CubicalCell4 :=
  normalizedNegativeFrequencyEmbedding mass energy px py pz
    (covariantSpinorTwoChannelBasis spin)

/-- Antiparticle momentum convention.  Reversing the spatial argument of the
negative-frequency embedding gives the conventional covariant `v(p)` sign. -/
def covariantSpinorAntiparticleSpinor
    (mass energy px py pz : ℝ) (spin : Fin 2) : CubicalCell4 :=
  normalizedNegativeFrequencyEmbedding mass energy (-px) (-py) (-pz)
    (covariantSpinorTwoChannelBasis spin)

theorem covariant_spinor_dirac_residual_is_hamiltonian_residual
    (mass energy px py pz : ℝ) (z : CubicalCell4) :
    covariantSpinorDiracResidual mass energy px py pz z =
      cubicalStandardBeta (fun component =>
        (energy : ℂ) * z component -
          cubicalStandardHamiltonian (mass : ℂ)
            (px : ℂ) (py : ℂ) (pz : ℂ) z component) := by
  funext component
  fin_cases component <;>
    simp [covariantSpinorDiracResidual, covariantSpinorMomentumSlash,
      covariantSpinorCovariantMomentum,
      covariantSpinorGamma, cubicalGammaTime, cubicalGammaSpace, cubicalAlpha,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      Fin.sum_univ_four] <;> ring

theorem covariant_spinor_positive_spinor_covariant_equation
    (mass energy px py pz : ℝ)
    (hdenom : energy + mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (spin : Fin 2) :
    covariantSpinorDiracResidual mass energy px py pz
        (covariantSpinorPositiveSpinor mass energy px py pz spin) = 0 := by
  rw [covariant_spinor_dirac_residual_is_hamiltonian_residual]
  unfold covariantSpinorPositiveSpinor
  rw [normalized_positive_frequency_is_energy_eigenstate
    mass energy px py pz hdenom hshell (covariantSpinorTwoChannelBasis spin)]
  funext component
  fin_cases component <;> simp [cubicalStandardBeta]

theorem covariant_spinor_antiparticle_spinor_covariant_equation
    (mass energy px py pz : ℝ)
    (hdenom : energy + mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2)
    (spin : Fin 2) :
    covariantSpinorAntiparticleResidual mass energy px py pz
        (covariantSpinorAntiparticleSpinor mass energy px py pz spin) = 0 := by
  let z := covariantSpinorAntiparticleSpinor mass energy px py pz spin
  have hnegative := normalized_negative_frequency_is_energy_eigenstate
    mass energy (-px) (-py) (-pz) hdenom (by nlinarith [hshell])
      (covariantSpinorTwoChannelBasis spin)
  have hnegative' :
      cubicalStandardHamiltonian (mass : ℂ)
          ((-px : ℝ) : ℂ) ((-py : ℝ) : ℂ) ((-pz : ℝ) : ℂ) z =
        fun component => -(energy : ℂ) * z component := by
    simpa [z, covariantSpinorAntiparticleSpinor] using hnegative
  have hbeta :
      cubicalStandardBeta
          (covariantSpinorAntiparticleResidual mass energy px py pz z) = 0 := by
    funext component
    have hcomponent := congrFun hnegative' component
    fin_cases component <;>
      simp [covariantSpinorAntiparticleResidual, covariantSpinorMomentumSlash,
        covariantSpinorCovariantMomentum, covariantSpinorGamma, cubicalGammaTime,
        cubicalGammaSpace, cubicalAlpha,
        cubicalStandardHamiltonian, cubicalStandardSpatial,
        cubicalStandardBeta, cubicalStandardAlphaX,
        cubicalStandardAlphaY, cubicalStandardAlphaZ,
        Fin.sum_univ_four] at hcomponent ⊢ <;>
      linear_combination hcomponent
  funext component
  have hcomponent := congrFun hbeta component
  fin_cases component <;>
    simpa [cubicalStandardBeta, z] using hcomponent

structure CovariantSpinorCertificate : Prop where
  positiveEquation : ∀ mass energy px py pz,
    energy + mass ≠ 0 →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ spin,
      covariantSpinorDiracResidual mass energy px py pz
          (covariantSpinorPositiveSpinor mass energy px py pz spin) = 0
  negativeEquation : ∀ mass energy px py pz,
    energy + mass ≠ 0 →
    energy ^ 2 = mass ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2 → ∀ spin,
      covariantSpinorAntiparticleResidual mass energy px py pz
          (covariantSpinorAntiparticleSpinor mass energy px py pz spin) = 0

theorem covariant_spinor_covariant_spinors : CovariantSpinorCertificate where
  positiveEquation := covariant_spinor_positive_spinor_covariant_equation
  negativeEquation := covariant_spinor_antiparticle_spinor_covariant_equation

end
end LeanDirac
