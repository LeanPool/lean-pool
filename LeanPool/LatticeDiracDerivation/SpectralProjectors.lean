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

public import LeanPool.LatticeDiracDerivation.GlobalSpectrum

/-!
# spectral projectors

The projectors in this file are constructed only from the previously derived
Hamiltonian. The hypotheses on `energy` say that it is a nonzero square root of
the already-derived dispersion relation; no branch or physical scale is
inserted.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- The signed spectral projector built from the continuum Hamiltonian and on-shell energy. -/
def freeFermionSpectralProjector
    (sign : ℝ) (mass px py pz energy : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (1 / 2 : ℂ) *
      (z component + (sign / energy : ℝ) *
        freeFermionContinuumHamiltonian mass px py pz z component)

/-- The positive-energy spectral projector. -/
def freeFermionPositiveProjector := freeFermionSpectralProjector 1
/-- The negative-energy spectral projector. -/
def freeFermionNegativeProjector := freeFermionSpectralProjector (-1)

theorem free_fermion_projectors_complete
    (mass px py pz energy : ℝ) (z : CubicalCell4) :
    (fun component =>
      freeFermionPositiveProjector mass px py pz energy z component +
        freeFermionNegativeProjector mass px py pz energy z component) = z := by
  funext component
  simp [freeFermionPositiveProjector, freeFermionNegativeProjector, freeFermionSpectralProjector]
  ring

private theorem free_fermion_hamiltonian_of_spectral_projector
    (sign mass px py pz energy : ℝ) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionSpectralProjector sign mass px py pz energy z) =
      fun component =>
        (1 / 2 : ℂ) *
          (freeFermionContinuumHamiltonian mass px py pz z component +
            (sign / energy : ℝ) *
              freeFermionContinuumHamiltonian mass px py pz
                (freeFermionContinuumHamiltonian mass px py pz z) component) := by
  funext component
  fin_cases component <;>
    simp [freeFermionSpectralProjector, freeFermionContinuumHamiltonian,
      cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;> ring

theorem free_fermion_spectral_projector_idempotent
    (sign mass px py pz energy : ℝ)
    (hsign : sign ^ 2 = 1)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionSpectralProjector sign mass px py pz energy
        (freeFermionSpectralProjector sign mass px py pz energy z) =
      freeFermionSpectralProjector sign mass px py pz energy z := by
  have hsq := free_fermion_continuum_hamiltonian_square mass px py pz z
  funext component
  have hsqc := congrFun hsq component
  have hlinear := congrFun
    (free_fermion_hamiltonian_of_spectral_projector
      sign mass px py pz energy z) component
  simp only [freeFermionSpectralProjector]
  rw [hlinear, hsqc]
  have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
  have henergyC : (energy : ℂ) ^ 2 = (freeFermionContinuumEnergySq mass px py pz : ℂ) := by
    exact_mod_cast henergy
  have hneC : (energy : ℂ) ≠ 0 := by exact_mod_cast hne
  have hdiv : ((sign / energy : ℝ) : ℂ) = (sign : ℂ) / (energy : ℂ) := by
    norm_num
  rw [hdiv]
  field_simp [hneC]
  ring_nf at hsignC henergyC ⊢
  rw [hsignC, henergyC]
  ring

theorem free_fermion_positive_projector_idempotent
    (mass px py pz energy : ℝ)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionPositiveProjector mass px py pz energy
        (freeFermionPositiveProjector mass px py pz energy z) =
      freeFermionPositiveProjector mass px py pz energy z := by
  exact free_fermion_spectral_projector_idempotent 1 mass px py pz energy (by norm_num)
    henergy hne z

theorem free_fermion_negative_projector_idempotent
    (mass px py pz energy : ℝ)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionNegativeProjector mass px py pz energy
        (freeFermionNegativeProjector mass px py pz energy z) =
      freeFermionNegativeProjector mass px py pz energy z := by
  exact free_fermion_spectral_projector_idempotent (-1) mass px py pz energy (by norm_num)
    henergy hne z

theorem free_fermion_projectors_orthogonal
    (mass px py pz energy : ℝ)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionPositiveProjector mass px py pz energy
        (freeFermionNegativeProjector mass px py pz energy z) = 0 := by
  have hsq := free_fermion_continuum_hamiltonian_square mass px py pz z
  funext component
  have hsqc := congrFun hsq component
  have hlinear :
      freeFermionContinuumHamiltonian mass px py pz
          (freeFermionNegativeProjector mass px py pz energy z) component =
        (1 / 2 : ℂ) *
          (freeFermionContinuumHamiltonian mass px py pz z component -
            (1 / energy : ℝ) *
              freeFermionContinuumHamiltonian mass px py pz
                (freeFermionContinuumHamiltonian mass px py pz z) component) := by
    change freeFermionContinuumHamiltonian mass px py pz
        (freeFermionSpectralProjector (-1) mass px py pz energy z) component = _
    rw [congrFun (free_fermion_hamiltonian_of_spectral_projector
      (-1) mass px py pz energy z) component]
    push_cast
    ring
  simp only [freeFermionPositiveProjector, freeFermionNegativeProjector,
    freeFermionSpectralProjector]
  have hlinear' := hlinear
  simp only [freeFermionNegativeProjector] at hlinear'
  rw [hlinear', hsqc]
  simp only [Pi.zero_apply]
  have henergyC : (energy : ℂ) ^ 2 = (freeFermionContinuumEnergySq mass px py pz : ℂ) := by
    exact_mod_cast henergy
  have hneC : (energy : ℂ) ≠ 0 := by exact_mod_cast hne
  have honeDiv : ((1 / energy : ℝ) : ℂ) = (1 : ℂ) / (energy : ℂ) := by
    norm_num
  have hnegDiv : (((-1) / energy : ℝ) : ℂ) = (-1 : ℂ) / (energy : ℂ) := by
    norm_num
  rw [honeDiv, hnegDiv]
  field_simp [hneC]
  ring_nf at henergyC ⊢
  rw [henergyC]
  ring

theorem free_fermion_spectral_projector_is_eigenbranch
    (sign mass px py pz energy : ℝ)
    (hsign : sign ^ 2 = 1)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionSpectralProjector sign mass px py pz energy z) =
      fun component =>
        ((sign * energy : ℝ) : ℂ) *
          freeFermionSpectralProjector sign mass px py pz energy z component := by
  have hsq := free_fermion_continuum_hamiltonian_square mass px py pz z
  funext component
  have hsqc := congrFun hsq component
  have hlinear := congrFun
    (free_fermion_hamiltonian_of_spectral_projector
      sign mass px py pz energy z) component
  rw [hlinear, hsqc]
  simp only [freeFermionSpectralProjector]
  have hsignC : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hsign
  have henergyC : (energy : ℂ) ^ 2 =
      (freeFermionContinuumEnergySq mass px py pz : ℂ) := by
    exact_mod_cast henergy
  have hneC : (energy : ℂ) ≠ 0 := by exact_mod_cast hne
  have hdiv : ((sign / energy : ℝ) : ℂ) =
      (sign : ℂ) / (energy : ℂ) := by norm_num
  rw [hdiv]
  push_cast
  field_simp [hneC]
  have hsignMul : (sign : ℂ) * (sign : ℂ) = 1 := by
    simpa [pow_two] using hsignC
  have henergyMul : (energy : ℂ) * (energy : ℂ) =
      (freeFermionContinuumEnergySq mass px py pz : ℂ) := by
    simpa [pow_two] using henergyC
  rw [← henergyMul]
  ring_nf
  rw [hsignC]
  ring

theorem free_fermion_positive_projector_is_positive_branch
    (mass px py pz energy : ℝ)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionPositiveProjector mass px py pz energy z) =
      fun component =>
        (energy : ℂ) *
          freeFermionPositiveProjector mass px py pz energy z component := by
  simpa [freeFermionPositiveProjector] using
    free_fermion_spectral_projector_is_eigenbranch
      1 mass px py pz energy (by norm_num) henergy hne z

theorem free_fermion_negative_projector_is_negative_branch
    (mass px py pz energy : ℝ)
    (henergy : energy ^ 2 = freeFermionContinuumEnergySq mass px py pz)
    (hne : energy ≠ 0) (z : CubicalCell4) :
    freeFermionContinuumHamiltonian mass px py pz
        (freeFermionNegativeProjector mass px py pz energy z) =
      fun component =>
        (-energy : ℂ) *
          freeFermionNegativeProjector mass px py pz energy z component := by
  simpa [freeFermionNegativeProjector] using
    free_fermion_spectral_projector_is_eigenbranch
      (-1) mass px py pz energy (by norm_num) henergy hne z

/-- The unit complex phase associated with a real angle. -/
def freeFermionUnitPhase (angle : ℝ) : ℂ :=
  (Real.cos angle : ℂ) - Complex.I * (Real.sin angle : ℂ)

theorem free_fermion_unit_phase_norm_sq (angle : ℝ) :
    Complex.normSq (freeFermionUnitPhase angle) = 1 := by
  simp [freeFermionUnitPhase, Complex.normSq, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  simpa [pow_two] using Real.cos_sq_add_sin_sq angle

/-- Time evolution restricted to a chosen signed energy branch. -/
def freeFermionBranchEvolution
    (sign mass px py pz energy time : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    freeFermionUnitPhase (sign * energy * time) *
      freeFermionSpectralProjector sign mass px py pz energy z component

theorem free_fermion_branch_evolution_preserves_projected_density
    (sign mass px py pz energy time : ℝ) (z : CubicalCell4) :
    cubicalCell4Density
        (freeFermionBranchEvolution sign mass px py pz energy time z) =
      cubicalCell4Density
        (freeFermionSpectralProjector sign mass px py pz energy z) := by
  simp [cubicalCell4Density, freeFermionBranchEvolution,
    Complex.normSq_mul, free_fermion_unit_phase_norm_sq]

theorem free_fermion_projected_density_nonnegative
    (sign mass px py pz energy : ℝ) (z : CubicalCell4) :
    0 ≤ cubicalCell4Density
      (freeFermionSpectralProjector sign mass px py pz energy z) := by
  unfold cubicalCell4Density
  exact Finset.sum_nonneg (fun component _ => Complex.normSq_nonneg _)

/-- Certificate collecting the spectral-projector and branch-evolution laws. -/
structure FreeFermionSpectralProjectorCertificate : Prop where
  complete : ∀ mass px py pz energy z,
    (fun component =>
      freeFermionPositiveProjector mass px py pz energy z component +
        freeFermionNegativeProjector mass px py pz energy z component) = z
  positiveIdempotent : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionPositiveProjector mass px py pz energy
          (freeFermionPositiveProjector mass px py pz energy z) =
        freeFermionPositiveProjector mass px py pz energy z
  negativeIdempotent : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionNegativeProjector mass px py pz energy
          (freeFermionNegativeProjector mass px py pz energy z) =
        freeFermionNegativeProjector mass px py pz energy z
  orthogonal : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionPositiveProjector mass px py pz energy
          (freeFermionNegativeProjector mass px py pz energy z) = 0
  positiveInvariant : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionContinuumHamiltonian mass px py pz
          (freeFermionPositiveProjector mass px py pz energy z) =
        fun component => (energy : ℂ) *
          freeFermionPositiveProjector mass px py pz energy z component
  negativeInvariant : ∀ mass px py pz energy,
    energy ^ 2 = freeFermionContinuumEnergySq mass px py pz → energy ≠ 0 → ∀ z,
      freeFermionContinuumHamiltonian mass px py pz
          (freeFermionNegativeProjector mass px py pz energy z) =
        fun component => (-energy : ℂ) *
          freeFermionNegativeProjector mass px py pz energy z component
  projectedDensityNonnegative : ∀ sign mass px py pz energy z,
    0 ≤ cubicalCell4Density
      (freeFermionSpectralProjector sign mass px py pz energy z)
  branchEvolutionPreservesDensity : ∀ sign mass px py pz energy time z,
    cubicalCell4Density
        (freeFermionBranchEvolution sign mass px py pz energy time z) =
      cubicalCell4Density
        (freeFermionSpectralProjector sign mass px py pz energy z)

theorem free_fermion_spectral_projectors : FreeFermionSpectralProjectorCertificate where
  complete := free_fermion_projectors_complete
  positiveIdempotent := free_fermion_positive_projector_idempotent
  negativeIdempotent := free_fermion_negative_projector_idempotent
  orthogonal := free_fermion_projectors_orthogonal
  positiveInvariant := free_fermion_positive_projector_is_positive_branch
  negativeInvariant := free_fermion_negative_projector_is_negative_branch
  projectedDensityNonnegative := free_fermion_projected_density_nonnegative
  branchEvolutionPreservesDensity :=
    free_fermion_branch_evolution_preserves_projected_density

end

end LeanDirac
