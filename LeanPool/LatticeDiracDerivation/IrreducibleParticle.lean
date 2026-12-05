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

public import LeanPool.LatticeDiracDerivation.CopyClassification

/-!
# massive spin-one-half sector

The cubical Lorentz/spin certificate already derives the unique nonzero half scale,
the little-group algebra, finite rotations, and the rest Pauli--Lubanski
Casimir. This module combines it with the global branch projectors and the
two-copy classification without promoting the result to a physical electron.
-/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Two-component positive-energy spin state at rest. -/
abbrev FreeFermionRestSpinor2 := Fin 2 → ℂ

/--
Embeds a two-component rest-spin state into the positive-energy half of a
four-component amplitude.
-/
def freeFermionRestPositiveEmbed (z : FreeFermionRestSpinor2) : CubicalCell4
  | 0 => z 0
  | 1 => z 1
  | _ => 0

/-- Reads the positive-energy two-component rest-spin block from a four-component amplitude. -/
def freeFermionRestPositiveRead (z : CubicalCell4) : FreeFermionRestSpinor2
  | 0 => z 0
  | _ => z 1

/-- Restriction of the derived cubical spin generator to the positive-energy rest sector. -/
def freeFermionRestSpin (axis : Fin 3) (z : FreeFermionRestSpinor2) : FreeFermionRestSpinor2 :=
  freeFermionRestPositiveRead (standardCubicalSpin axis (freeFermionRestPositiveEmbed z))

/-- Action of a two-by-two complex matrix on the positive-energy rest-spin sector. -/
def freeFermionSpin2MatrixAction
    (a b c d : ℂ) (z : FreeFermionRestSpinor2) : FreeFermionRestSpinor2
  | 0 => a * z 0 + b * z 1
  | _ => c * z 0 + d * z 1

/-- First standard basis state of the two-component rest-spin sector. -/
def freeFermionSpin2Basis0 : FreeFermionRestSpinor2
  | 0 => 1
  | _ => 0

/-- Second standard basis state of the two-component rest-spin sector. -/
def freeFermionSpin2Basis1 : FreeFermionRestSpinor2
  | 0 => 0
  | _ => 1

theorem free_fermion_positive_rest_projector_fixes_spinor
    (mass : ℝ) (hmass : 0 < mass) (z : FreeFermionRestSpinor2) :
    freeFermionPositiveProjector mass 0 0 0 mass (freeFermionRestPositiveEmbed z) =
      freeFermionRestPositiveEmbed z := by
  funext component
  fin_cases component <;>
    simp [freeFermionPositiveProjector, freeFermionSpectralProjector,
      freeFermionContinuumHamiltonian, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta,
      cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, freeFermionRestPositiveEmbed, ne_of_gt hmass] <;> ring

theorem free_fermion_rest_spin_commutant_is_scalar
    (a b c d : ℂ)
    (hcommute : ∀ axis z,
      freeFermionSpin2MatrixAction a b c d (freeFermionRestSpin axis z) =
        freeFermionRestSpin axis (freeFermionSpin2MatrixAction a b c d z)) :
    b = 0 ∧ c = 0 ∧ a = d := by
  have hz1 := congrFun (hcommute (2 : Fin 3) freeFermionSpin2Basis1) 0
  have hx0 := congrFun (hcommute (0 : Fin 3) freeFermionSpin2Basis0) 1
  have hx1 := congrFun (hcommute (0 : Fin 3) freeFermionSpin2Basis1) 0
  simp only [freeFermionSpin2MatrixAction, Fin.isValue,
    freeFermionRestSpin, freeFermionRestPositiveRead, standardCubicalSpin,
    native_cubical_spin_scale_eq_half, one_div, Complex.ofReal_inv,
    Complex.ofReal_ofNat, standardCubicalPlaneBivector,
    standardCubicalGamma, cubicalStandardAlphaY, cubicalStandardAlphaX,
    freeFermionRestPositiveEmbed, freeFermionSpin2Basis0, mul_neg,
    mul_one, neg_neg, neg_mul, Complex.I_mul_I, neg_zero, mul_zero,
    add_zero, neg_inj, freeFermionSpin2Basis1, zero_add,
    cubicalStandardAlphaZ] at hx0 hx1 hz1
  have hII (x : ℂ) : Complex.I * (Complex.I * x) = -x := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  constructor
  · rw [hII b] at hx1
    field_simp at hx1
    exact CharZero.eq_neg_self_iff.mp hx1
  constructor
  · rw [hII c] at hx0
    field_simp at hx0
    exact CharZero.eq_neg_self_iff.mp hx0
  · rw [hII d] at hz1
    field_simp at hz1
    simpa using hz1

/-- Certificate for the massive two-state rest-spin representation and its scalar commutant. -/
structure IrreducibleParticleCertificate : Prop where
  projectors : FreeFermionSpectralProjectorCertificate
  copies : CopyClassificationCertificate
  lorentzSpin : LorentzSpinHalfCertificate
  restCasimir : ∀ mass z,
    cubicalPauliLubanskiSquare mass (fun _ => 0) z =
      fun component => -(3 / 4 : ℂ) * mass ^ 2 * z component
  uniqueHalfScale : ∃! scale : ℝ, admissibleCubicalSpinScale scale
  positiveRestProjectorIsTwoState : ∀ mass, 0 < mass → ∀ z,
    freeFermionPositiveProjector mass 0 0 0 mass (freeFermionRestPositiveEmbed z) =
      freeFermionRestPositiveEmbed z
  restLittleGroupCommutantScalar : ∀ a b c d,
    (∀ axis z,
      freeFermionSpin2MatrixAction a b c d (freeFermionRestSpin axis z) =
        freeFermionRestSpin axis (freeFermionSpin2MatrixAction a b c d z)) →
      b = 0 ∧ c = 0 ∧ a = d
  fullTheoryCopyMultiplicity : CopyClassificationCertificate

theorem free_fermion_irreducible_particle_sector :
    IrreducibleParticleCertificate where
  projectors := free_fermion_spectral_projectors
  copies := free_fermion_copy_classification
  lorentzSpin := lorentz_spin_half_from_native_action
  restCasimir := rest_pauli_lubanski_spin_half
  uniqueHalfScale := exists_unique_admissible_cubical_spin_scale
  positiveRestProjectorIsTwoState := free_fermion_positive_rest_projector_fixes_spinor
  restLittleGroupCommutantScalar := free_fermion_rest_spin_commutant_is_scalar
  fullTheoryCopyMultiplicity := free_fermion_copy_classification

end
end LeanDirac
