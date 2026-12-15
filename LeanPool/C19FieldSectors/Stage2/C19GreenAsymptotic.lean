/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage2.C19GreenLimit
public import LeanPool.C19FieldSectors.Stage2.C19GreenSymmetry

/-! # C19Green Asymptotic -/

@[expose] public section

namespace LeanEinstein

noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology MeasureTheory Set

private def largestCoordinate (i : CubicSite) : ℕ :=
  max (i 0).natAbs (max (i 1).natAbs (i 2).natAbs)

private theorem c19_abs_coordinate_cast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs]

private theorem largest_coordinate_bounds (i : CubicSite) (a : Fin 3) :
    |(i a : ℝ)| ≤ (largestCoordinate i : ℝ) := by
  rw [c19_abs_coordinate_cast]
  exact_mod_cast (show (i a).natAbs ≤ largestCoordinate i by
    fin_cases a
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _))

private theorem c19_radius_formula (i : CubicSite) :
    latticeRadius i = Real.sqrt ((i 0 : ℝ)^2+(i 1 : ℝ)^2+(i 2 : ℝ)^2) := by
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs]

private theorem c19_radius_le_largest (i : CubicSite) :
    latticeRadius i ≤ 2*(largestCoordinate i : ℝ) := by
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (largest_coordinate_bounds i 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (largest_coordinate_bounds i 1) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (largest_coordinate_bounds i 2) 2
  rw [sq_abs] at h0 h1 h2
  have hs : (latticeRadius i)^2 = (i 0 : ℝ)^2+(i 1 : ℝ)^2+(i 2 : ℝ)^2 := by
    rw [c19_radius_formula,Real.sq_sqrt (by positivity)]
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  nlinarith only [h0,h1,h2,hs,sq_nonneg (largestCoordinate i : ℝ)]

private theorem c19_largest_tendsto : Tendsto largestCoordinate cofinite atTop := by
  rw [tendsto_atTop]
  intro n
  filter_upwards [(tendsto_atTop.1 lattice_radius_tendsto) (2*(n : ℝ))] with i hi
  have h := c19_radius_le_largest i
  have hh : (n:ℝ) ≤ (largestCoordinate i : ℝ) := by linarith
  exact_mod_cast hh

private theorem c19_axis_to_normal (i : CubicSite) : ∃ j : CubicSite,
    (j 2).natAbs = largestCoordinate i ∧ latticeRadius j = latticeRadius i ∧
      c19SliceKernel j = c19SliceKernel i := by
  by_cases h0 : max (i 1).natAbs (i 2).natAbs ≤ (i 0).natAbs
  · refine ⟨c19SwapSite 0 i, ?_, c19_swap_radius 0 i, c19_slice_kernel_swap 0 i⟩
    rw [c19_swap_normal,largestCoordinate,max_eq_left h0]
    rfl
  have h : (i 0).natAbs ≤ max (i 1).natAbs (i 2).natAbs := (lt_of_not_ge h0).le
  by_cases h1 : (i 2).natAbs ≤ (i 1).natAbs
  · refine ⟨c19SwapSite 1 i, ?_, c19_swap_radius 1 i, c19_slice_kernel_swap 1 i⟩
    rw [c19_swap_normal,largestCoordinate,max_eq_right h,max_eq_left h1]
    rfl
  refine ⟨i, ?_, rfl,rfl⟩
  rw [largestCoordinate,max_eq_right h,max_eq_right (lt_of_not_ge h1).le]

private theorem c19_slice_relative_radius (i : CubicSite) (n : ℕ) (hn : 0 < n)
    (hi : (i 2).natAbs = n) :
    (n : ℝ)*Real.sqrt (1+((i 0 : ℝ)/(n : ℝ))^2+((i 1 : ℝ)/(n : ℝ))^2) =
      latticeRadius i := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hz : (i 2 : ℝ)^2 = (n : ℝ)^2 := by
    rw [← sq_abs (i 2 : ℝ),c19_abs_coordinate_cast,hi]
  have he : (n : ℝ)^2*(1+((i 0 : ℝ)/(n : ℝ))^2+((i 1 : ℝ)/(n : ℝ))^2) =
      (i 0 : ℝ)^2+(i 1 : ℝ)^2+(i 2 : ℝ)^2 := by
    rw [hz]
    field_simp [hN.ne']
    ring
  calc
    _ = √((n : ℝ)^2*(1+((i 0 : ℝ)/(n : ℝ))^2+((i 1 : ℝ)/(n : ℝ))^2)) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le]
    _ = _ := by rw [he, c19_radius_formula]

/-- Unit-source C19 Green asymptotic on the entire infinite lattice. -/
theorem c19_slice_kernel_asymptotic :
    Tendsto (fun i => latticeRadius i*c19SliceKernel i) cofinite (𝓝 (1/(4*Real.pi))) := by
  let error (n : ℕ) := ((2*Real.pi)^2)⁻¹ * ∫ p, |c19RescaledSlice n p-poissonSlice p|
  have hErr : Tendsto error atTop (𝓝 0) := by
    simpa [error] using c19_rescaled_slice_l1.const_mul (((2*Real.pi)^2)⁻¹)
  have hb : ∀ᶠ i in cofinite,
      ‖latticeRadius i*c19SliceKernel i-1/(4*Real.pi)‖ ≤ 2*error (largestCoordinate i) := by
    filter_upwards [c19_largest_tendsto.eventually (eventually_gt_atTop (0:ℕ))] with i hi
    let n := largestCoordinate i
    have hN : 0 < (n : ℝ) := by exact_mod_cast hi
    obtain ⟨j,hj,hr,hk⟩ := c19_axis_to_normal i
    let s := Real.sqrt (1+((j 0 : ℝ)/(n : ℝ))^2+((j 1 : ℝ)/(n : ℝ))^2)
    have hPos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hRadius : (n : ℝ)*s = latticeRadius i :=
      (c19_slice_relative_radius j n hi hj).trans hr
    have hUpper : s ≤ 2 := by
      have h := c19_radius_le_largest i
      rw [← hRadius] at h
      exact le_of_mul_le_mul_left (by simpa [mul_comm] using h) hN
    have h := c19_slice_kernel_uniform_error j n hi hj
    change |(n : ℝ)*c19SliceKernel j-1/(4*Real.pi*s)| ≤ error n at h
    have hNonneg : 0 ≤ error n := (abs_nonneg _).trans h
    rw [Real.norm_eq_abs,← hk,← hRadius]
    have he : (n : ℝ)*s*c19SliceKernel j-1/(4*Real.pi) =
        s*((n : ℝ)*c19SliceKernel j-1/(4*Real.pi*s)) := by
      field_simp [hPos.ne',Real.pi_pos.ne']
    rw [he,abs_mul,abs_of_nonneg hPos.le]
    exact (mul_le_mul_of_nonneg_left h hPos.le).trans
      (mul_le_mul_of_nonneg_right hUpper hNonneg)
  have hZero : Tendsto (fun i => latticeRadius i*c19SliceKernel i-1/(4*Real.pi)) cofinite
      (𝓝 0) := by
    refine squeeze_zero_norm' hb ?_
    simpa using (hErr.comp c19_largest_tendsto).const_mul (2:ℝ)
  simpa using hZero.add_const (1/(4*Real.pi))

theorem c19_slice_kernel_inverse_distance_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ i, |c19SliceKernel i| ≤ M/(1+latticeRadius i) := by
  let C : ℝ := |1/(4*Real.pi)|+1
  have hNear := Metric.tendsto_nhds.1 c19_slice_kernel_asymptotic 1 (by norm_num)
  have hb : ∀ᶠ i in cofinite, (1+latticeRadius i)*|c19SliceKernel i| ≤ 2*C := by
    filter_upwards [hNear,(tendsto_atTop.1 lattice_radius_tendsto) 1] with i hi hr
    have hRaw : |latticeRadius i*c19SliceKernel i| ≤ C := by
      rw [dist_eq_norm,Real.norm_eq_abs] at hi
      have h := abs_add_le (latticeRadius i*c19SliceKernel i-1/(4*Real.pi)) (1/(4*Real.pi))
      rw [sub_add_cancel] at h
      dsimp [C]
      linarith only [h,hi]
    rw [abs_mul,abs_of_nonneg (lattice_radius_nonnegative i)] at hRaw
    nlinarith only [hRaw,mul_le_mul_of_nonneg_right hr (abs_nonneg (c19SliceKernel i))]
  classical
  have hf : {i | ¬ ((1+latticeRadius i)*|c19SliceKernel i| ≤ 2*C)}.Finite :=
    eventually_cofinite.1 hb
  let t := hf.toFinset
  let A (i : CubicSite) := (1+latticeRadius i)*|c19SliceKernel i|
  let M := 2*C + ∑ i ∈ t, A i
  have hA (i : CubicSite) : 0 ≤ A i := by
    unfold A
    positivity [lattice_radius_nonnegative i]
  have hM₀ : 0 ≤ M := by
    unfold M C
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hA j)
  refine ⟨M,hM₀,fun i => ?_⟩
  apply (le_div_iff₀ (by positivity [lattice_radius_nonnegative i])).2
  rw [mul_comm]
  change A i ≤ M
  by_cases hi : i ∈ t
  · exact (Finset.single_le_sum (fun j _ => hA j) hi).trans
      (le_add_of_nonneg_left (by unfold C; positivity))
  · have he : A i ≤ 2*C := by
      by_contra hc
      exact hi (hf.mem_toFinset.mpr hc)
    exact he.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hA j))

end
end LeanEinstein
