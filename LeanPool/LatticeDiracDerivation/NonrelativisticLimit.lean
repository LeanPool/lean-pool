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

public import LeanPool.LatticeDiracDerivation.SpectralProjectors

/-! # exact low-momentum energy reduction -/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Euclidean squared magnitude of the three-component momentum. -/
def freeFermionMomentumSq (px py pz : ℝ) : ℝ := px ^ 2 + py ^ 2 + pz ^ 2

theorem free_fermion_rest_energy_subtraction_exact
    (mass energy px py pz : ℝ)
    (hshell : energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz)
    (hden : energy + mass ≠ 0) :
    energy - mass = freeFermionMomentumSq px py pz / (energy + mass) := by
  field_simp [hden]
  nlinarith

theorem free_fermion_nonrelativistic_first_correction_exact
    (mass energy px py pz : ℝ)
    (hmass : mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz)
    (hden : energy + mass ≠ 0) :
    energy - mass - freeFermionMomentumSq px py pz / (2 * mass) =
      -(freeFermionMomentumSq px py pz) ^ 2 /
        (2 * mass * (energy + mass) ^ 2) := by
  have hlead := free_fermion_rest_energy_subtraction_exact mass energy px py pz hshell hden
  rw [hlead]
  field_simp [hmass, hden]
  nlinarith [hshell]

/-- On the positive-energy branch the lower two coordinates are not an
independent input.  They are fixed exactly by the momentum response of the
upper two coordinates.  This is the algebraic elimination used in the free
Schrodinger limit. -/
theorem free_fermion_positive_lower_component_elimination
    (mass energy px py pz : ℝ) (_hden : energy + mass ≠ 0)
    (q : UniformCell2) :
    cubicalCell4LowerHalf
        (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
      fun component =>
        ((energy + mass : ℝ) : ℂ)⁻¹ *
          positivePauliSpatial px py pz
            (cubicalCell4Upper
              (normalizedPositiveFrequencyEmbedding
                mass energy px py pz q)) component := by
  funext component
  fin_cases component <;>
    simp [cubicalCell4LowerHalf, cubicalCell4Upper,
      normalizedPositiveFrequencyEmbedding, positiveFrequencyRatio,
      positivePauliSpatial] <;>
    field_simp

/-- After the rest oscillation is removed, the upper component obeys the
exact free kinetic-energy multiplier.  The usual `p ^ 2/(2m)` multiplier and
its complete relativistic correction are the two terms on the right. -/
theorem free_fermion_free_schrodinger_multiplier_with_exact_remainder
    (mass energy px py pz : ℝ)
    (hmass : mass ≠ 0)
    (hshell : energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz)
    (hden : energy + mass ≠ 0) :
    energy - mass =
      freeFermionMomentumSq px py pz / (2 * mass) -
        (freeFermionMomentumSq px py pz) ^ 2 /
          (2 * mass * (energy + mass) ^ 2) := by
  have h := free_fermion_nonrelativistic_first_correction_exact
    mass energy px py pz hmass hshell hden
  linear_combination h

/-- Certificate for the controlled low-momentum expansion of the positive-energy branch. -/
structure NonrelativisticLimitCertificate : Prop where
  exactRestSubtraction : ∀ mass energy px py pz,
    energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz →
      energy + mass ≠ 0 →
      energy - mass = freeFermionMomentumSq px py pz / (energy + mass)
  firstCorrection : ∀ mass energy px py pz,
    mass ≠ 0 →
    energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz →
    energy + mass ≠ 0 →
    energy - mass - freeFermionMomentumSq px py pz / (2 * mass) =
      -(freeFermionMomentumSq px py pz) ^ 2 /
        (2 * mass * (energy + mass) ^ 2)
  lowerComponentElimination : ∀ mass energy px py pz,
    energy + mass ≠ 0 → ∀ q,
      cubicalCell4LowerHalf
          (normalizedPositiveFrequencyEmbedding mass energy px py pz q) =
        fun component =>
          ((energy + mass : ℝ) : ℂ)⁻¹ *
            positivePauliSpatial px py pz
              (cubicalCell4Upper
                (normalizedPositiveFrequencyEmbedding
                  mass energy px py pz q)) component
  freeSchrodingerMultiplier : ∀ mass energy px py pz,
    mass ≠ 0 →
    energy ^ 2 = mass ^ 2 + freeFermionMomentumSq px py pz →
    energy + mass ≠ 0 →
    energy - mass =
      freeFermionMomentumSq px py pz / (2 * mass) -
        (freeFermionMomentumSq px py pz) ^ 2 /
          (2 * mass * (energy + mass) ^ 2)

theorem free_fermion_nonrelativistic_limit : NonrelativisticLimitCertificate where
  exactRestSubtraction := free_fermion_rest_energy_subtraction_exact
  firstCorrection := free_fermion_nonrelativistic_first_correction_exact
  lowerComponentElimination := free_fermion_positive_lower_component_elimination
  freeSchrodingerMultiplier :=
    free_fermion_free_schrodinger_multiplier_with_exact_remainder

end
end LeanDirac
