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

public import LeanPool.LatticeDiracDerivation.ContinuumOperatorConvergence
public import LeanPool.LatticeDiracDerivation.BrillouinZoneAudit

/-! # explicit finite-C19 artifact -/

@[expose] public section


namespace LeanDirac

noncomputable section

/-- Difference between the exact C19 transport symbol and its quadratic continuum approximation. -/
def freeFermionSpatialArtifact (momentum : LatticeMomentum) : ℝ :=
  c19TransportSymbol momentum - c19QuadraticSymbol momentum

theorem free_fermion_spatial_artifact_is_c19_remainder (momentum : LatticeMomentum) :
    freeFermionSpatialArtifact momentum = c19SpatialRemainder momentum := by
  rw [freeFermionSpatialArtifact, c19_symbol_exact_quadratic_plus_remainder]
  ring

theorem free_fermion_spatial_artifact_bound
    (momentum : LatticeMomentum) (radius : ℝ) (hradius : 0 ≤ radius)
    (hmomentum : ∀ axis, |momentum axis| ≤ radius)
    (hsmall : 2 * radius ≤ 1) :
    |freeFermionSpatialArtifact momentum| ≤ 40 * radius ^ 4 := by
  rw [free_fermion_spatial_artifact_is_c19_remainder]
  exact c19_spatial_remainder_bound momentum radius hradius hmomentum hsmall

/-- Geometry-only fourth moment of the C19 bond phases. -/
def freeFermionC19FourthPhaseMoment (momentum : LatticeMomentum) : ℝ :=
  ∑ direction,
    c19Weight direction * c19PhaseAngle momentum direction ^ 4

private theorem sum_fin_three_real (f : Fin 3 → ℝ) :
    ∑ index, f index = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem sum_fin_eighteen_real (f : Fin 18 → ℝ) :
    ∑ index, f index =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 +
      f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem c19_phase_angle_expand (momentum : LatticeMomentum)
    (direction : C19Neighbor) :
    c19PhaseAngle momentum direction =
      momentum 0 * (c19Coord 0 direction : ℝ) +
      momentum 1 * (c19Coord 1 direction : ℝ) +
      momentum 2 * (c19Coord 2 direction : ℝ) := by
  rw [c19PhaseAngle, sum_fin_three_real]

/-- The leading (quartic) spatial correction is rotationally isotropic. -/
theorem free_fermion_c19_fourth_phase_moment_isotropic (momentum : LatticeMomentum) :
    freeFermionC19FourthPhaseMoment momentum =
      12 * (momentum 0 ^ 2 + momentum 1 ^ 2 + momentum 2 ^ 2) ^ 2 := by
  rw [freeFermionC19FourthPhaseMoment, sum_fin_eighteen_real]
  simp only [c19Weight, c19_phase_angle_expand, c19Coord]
  norm_num
  ring

/-- Geometry-only sixth moment, used to locate the first directional split. -/
def freeFermionC19SixthPhaseMoment (momentum : LatticeMomentum) : ℝ :=
  ∑ direction,
    c19Weight direction * c19PhaseAngle momentum direction ^ 6

/-- Momentum of fixed magnitude directed along one lattice axis. -/
def freeFermionAxisMomentum (r : ℝ) : LatticeMomentum
  | 0 => r
  | _ => 0

/-- Momentum of fixed magnitude directed along a face diagonal. -/
def freeFermionFaceDiagonalMomentum (r : ℝ) : LatticeMomentum
  | 0 => r
  | 1 => r
  | _ => 0

theorem free_fermion_c19_sixth_axis_moment (r : ℝ) :
    freeFermionC19SixthPhaseMoment (freeFermionAxisMomentum r) = 12 * r ^ 6 := by
  simp [freeFermionC19SixthPhaseMoment, freeFermionAxisMomentum, c19Weight,
    c19PhaseAngle, c19Coord, Fin.sum_univ_succ]
  ring

theorem free_fermion_c19_sixth_face_diagonal_moment (r : ℝ) :
    freeFermionC19SixthPhaseMoment (freeFermionFaceDiagonalMomentum r) = 144 * r ^ 6 := by
  simp [freeFermionC19SixthPhaseMoment, freeFermionFaceDiagonalMomentum, c19Weight,
    c19PhaseAngle, c19Coord, Fin.sum_univ_succ]
  ring

/-- Equal-norm axis and face-diagonal directions agree through fourth order
but split at sixth order.  The explicit integer witness avoids a numerical
or fitted anisotropy claim. -/
theorem free_fermion_c19_sixth_order_anisotropy_witness :
    freeFermionC19SixthPhaseMoment (freeFermionAxisMomentum (Real.sqrt 2)) = 96 ∧
    freeFermionC19SixthPhaseMoment (freeFermionFaceDiagonalMomentum 1) = 144 ∧
    (Real.sqrt 2) ^ 2 = 2 * (1 : ℝ) ^ 2 := by
  have hsqrt : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · rw [free_fermion_c19_sixth_axis_moment]
    rw [show (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 by ring, hsqrt]
    norm_num
  constructor
  · rw [free_fermion_c19_sixth_face_diagonal_moment]
    norm_num
  rw [hsqrt]
  norm_num

/-- Certificate quantifying the finite-spacing C19 dispersion artifact and anisotropy controls. -/
structure FreeFermionLatticeArtifactCertificate : Prop where
  exactArtifact : ∀ momentum,
    freeFermionSpatialArtifact momentum = c19SpatialRemainder momentum
  fourthOrderEnvelope : ∀ momentum radius,
    0 ≤ radius → (∀ axis, |momentum axis| ≤ radius) →
      2 * radius ≤ 1 → |freeFermionSpatialArtifact momentum| ≤ 40 * radius ^ 4
  artifactZeroAtRest : freeFermionSpatialArtifact (fun _ => 0) = 0
  leadingFourthMomentIsotropic : ∀ momentum,
    freeFermionC19FourthPhaseMoment momentum =
      12 * (momentum 0 ^ 2 + momentum 1 ^ 2 + momentum 2 ^ 2) ^ 2
  sixthAxisMoment : ∀ r,
    freeFermionC19SixthPhaseMoment (freeFermionAxisMomentum r) = 12 * r ^ 6
  sixthFaceDiagonalMoment : ∀ r,
    freeFermionC19SixthPhaseMoment (freeFermionFaceDiagonalMomentum r) = 144 * r ^ 6

theorem free_fermion_lattice_artifacts : FreeFermionLatticeArtifactCertificate where
  exactArtifact := free_fermion_spatial_artifact_is_c19_remainder
  fourthOrderEnvelope := free_fermion_spatial_artifact_bound
  artifactZeroAtRest := by
    rw [free_fermion_spatial_artifact_is_c19_remainder]
    exact c19_spatial_remainder_zero_at_origin
  leadingFourthMomentIsotropic := free_fermion_c19_fourth_phase_moment_isotropic
  sixthAxisMoment := free_fermion_c19_sixth_axis_moment
  sixthFaceDiagonalMoment := free_fermion_c19_sixth_face_diagonal_moment

end
end LeanDirac
