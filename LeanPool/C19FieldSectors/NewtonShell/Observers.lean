/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed LeanGravityDerivation Newton shell extension. -/
module

public import LeanPool.C19FieldSectors.NewtonShell.Theorem

/-! # Explicit interior and exterior detectors -/

@[expose] public section

namespace LeanEinstein.Stage2.NewtonShell

noncomputable section

open Filter Topology
open scoped Stage2

/-- Cartesian coordinates for the checks. Both diagonal checks use multiple
coordinate directions and are distinct from the shell center. -/
def xyz (x y z : ℝ) : PhysicalSpace := WithLp.toLp 2 ![x, y, z]

theorem xyz_norm_sq (x y z : ℝ) : ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [xyz, Real.norm_eq_abs]

theorem xyz_half_norm : ‖xyz (1 / 2) 0 0‖ = (1 / 2 : ℝ) := by
  have h := xyz_norm_sq (1 / 2) 0 0
  have hn := norm_nonneg (xyz (1 / 2) 0 0)
  norm_num at h
  nlinarith

theorem xyz_diagonal_inside : ‖xyz (-1 / 5) (3 / 10) 0‖ < 1 := by
  have h := xyz_norm_sq (-1 / 5) (3 / 10) 0
  have hn := norm_nonneg (xyz (-1 / 5) (3 / 10) 0)
  norm_num at h
  by_contra! hh
  have hsq := sq_le_sq' (by linarith : -‖xyz (-1 / 5) (3 / 10) 0‖ ≤ 1) hh
  nlinarith

theorem xyz_diagonal_inside_nonzero : xyz (-1 / 5) (3 / 10) 0 ≠ 0 := by
  intro h
  have hs := xyz_norm_sq (-1 / 5) (3 / 10) 0
  rw [h] at hs
  norm_num at hs

theorem xyz_exterior_axis_norm : ‖xyz 0 2 0‖ = (2 : ℝ) := by
  have h := xyz_norm_sq 0 2 0
  have hn := norm_nonneg (xyz 0 2 0)
  norm_num at h
  nlinarith

theorem xyz_exterior_diagonal_norm : ‖xyz 1 2 2‖ = (3 : ℝ) := by
  have h := xyz_norm_sq 1 2 2
  have hn := norm_nonneg (xyz 1 2 2)
  norm_num at h
  nlinarith

/-- A concrete sequence of meshes with fixed unit shell radius. -/
def witnessMesh (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem witnessMesh_pos (n : ℕ) : 0 < witnessMesh n := by
  unfold witnessMesh
  positivity

theorem witnessMesh_limit : Tendsto witnessMesh atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_add_atTop_nat 1))
  apply h.congr'
  exact Eventually.of_forall fun n => by simp [witnessMesh]

/-- Center control and two off-center clocks at distinct radii and directions. -/
theorem interior_observations (t : ℕ) :
    Tendsto (fun n => readShell 1 witnessMesh t n (xyz (1 / 2) 0 0) -
      readShell 1 witnessMesh t n 0) atTop (𝓝 0) ∧
    Tendsto (fun n => readShell 1 witnessMesh t n (xyz (-1 / 5) (3 / 10) 0) -
      readShell 1 witnessMesh t n 0) atTop (𝓝 0) := by
  have pair := interior_pair witnessMesh witnessMesh_pos witnessMesh_limit t (R := 1)
    (by norm_num)
  have hzero : ‖(0 : PhysicalSpace)‖ < 1 := by norm_num
  exact ⟨pair _ _ (by rw [xyz_half_norm]; norm_num) hzero,
    pair _ _ xyz_diagonal_inside hzero⟩

/-- The shell and point comparison at two non-axis-equivalent fixed sites. -/
theorem exterior_observations (t : ℕ) :
    Tendsto (fun n => readShell 1 witnessMesh t n (xyz 0 2 0) -
      readPoint witnessMesh t n (xyz 0 2 0)) atTop (𝓝 0) ∧
    Tendsto (fun n => readShell 1 witnessMesh t n (xyz 1 2 2) -
      readPoint witnessMesh t n (xyz 1 2 2)) atTop (𝓝 0) := by
  have exterior := exterior_match witnessMesh witnessMesh_pos witnessMesh_limit t (R := 1)
    (by norm_num)
  exact ⟨exterior _ (by rw [xyz_exterior_axis_norm]; norm_num),
    exterior _ (by rw [xyz_exterior_diagonal_norm]; norm_num)⟩

/-- An exterior discrimination check. The shell's limiting clock dent changes
by the ratio 3:2 between the two detectors, despite the constant cavity dent. -/
theorem exterior_radius_ratio (t : ℕ) :
    Tendsto (fun n => 2 * readShell 1 witnessMesh t n (xyz 0 2 0) -
      3 * readShell 1 witnessMesh t n (xyz 1 2 2)) atTop (𝓝 0) := by
  have first := clock_limit witnessMesh witnessMesh_pos witnessMesh_limit t
    (R := 1) (by norm_num) (xyz 0 2 0) (by rw [xyz_exterior_axis_norm]; norm_num)
  have second := clock_limit witnessMesh witnessMesh_pos witnessMesh_limit t
    (R := 1) (by norm_num) (xyz 1 2 2) (by rw [xyz_exterior_diagonal_norm]; norm_num)
  rw [xyz_exterior_axis_norm, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at first
  rw [xyz_exterior_diagonal_norm, max_eq_left (by norm_num : (1 : ℝ) ≤ 3)] at second
  convert (first.const_mul 2).sub (second.const_mul 3) using 2
  ring

end

end LeanEinstein.Stage2.NewtonShell
