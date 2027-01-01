/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.Gradient
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-! # Independent Newtonian kernel target of the native clock response

The point-source preparation, native derivative, and mesh limit are unchanged.
TauCeti defines the continuum kernel via the volume of the Euclidean unit
ball and proves its three-dimensional formula independently of this model.
We identify the actual measured native clock response with that kernel.
This is not yet a proof that an arbitrary material body obeys Newton's law. -/

@[expose] public section

noncomputable section
namespace LeanNewton

open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction
open Filter Topology
open scoped LeanEinstein.Stage2 Laplacian

/-- The three-dimensional real Euclidean space for the independent Newtonian kernel. -/
abbrev NewtonSpace := EuclideanSpace ℝ (Fin 3)

/-- The external comparison is normalized by the source derivative
and the native stencil coefficient, not a fitted free parameter. -/
def independentClockTarget (x : NewtonSpace) : ℝ :=
  sourceMass / (12 * D) * TauCeti.newtonianKernel 3 x

theorem independent_clock_formula (x : NewtonSpace) (hx : x ≠ 0) :
    independentClockTarget x = (coupling * sourceMass) / ‖x‖ := by
  have hD := background_interior.2.1
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [independentClockTarget, TauCeti.newtonianKernel_three, coupling]
  field_simp [hD.ne', hp, hn]

theorem independent_clock_positive (x : NewtonSpace) (hx : x ≠ 0) :
    0 < independentClockTarget x := by
  rw [independent_clock_formula x hx]
  exact div_pos (mul_pos coupling_pos (source_calibration 0).2)
    (norm_pos_iff.mpr hx)

/-- The actual discrete point-source derivative readout converges to the
independently normalized TauCeti kernel at every nonzero continuum radius.
The radius convergence hypothesis is geometric, not an assumption about
the native field or the imported target. -/
theorem native_point_readout_to_independent_kernel (n : ℕ)
    (a : ℕ → ℝ) (offset : ℕ → Site)
    (positive : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    (x : NewtonSpace) (hx : x ≠ 0)
    (sep : Tendsto (fun j => a j * latticeRadius (offset j)) atTop (𝓝 ‖x‖)) :
    Tendsto (fun j => reading n (a j) (offset j)) atTop (𝓝 (independentClockTarget x)) := by
  rw [independent_clock_formula x hx]
  have h := continuum_point n a offset positive mesh (norm_pos_iff.mpr hx) sep
  convert h using 2
  · rfl
  · unfold coupling sourceMass
    have hD := background_interior.2.1
    field_simp [hD.ne', Real.pi_ne_zero, norm_ne_zero_iff.mpr hx]

/-- Positive axial evaluation of the independent spatial kernel. -/
def independentAxis (r : ℝ) : NewtonSpace := EuclideanSpace.single (0 : Fin 3) r

theorem independent_axis_norm (r : ℝ) (hr : 0 < r) :
    ‖independentAxis r‖ = r := by
  simp [independentAxis, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]

theorem independent_axis_ne_zero (r : ℝ) (hr : 0 < r) :
    independentAxis r ≠ 0 := by
  intro h
  have hn := independent_axis_norm r hr
  rw [h, norm_zero] at hn
  linarith

theorem independent_axis_clock_formula (r : ℝ) (hr : 0 < r) :
    independentClockTarget (independentAxis r) = (coupling * sourceMass) / r := by
  rw [independent_clock_formula _ (independent_axis_ne_zero r hr),
    independent_axis_norm r hr]

/-- Continuum divided differences are derived from the two-point native
clock contrast and an independently defined target at both endpoints. -/
theorem independent_kernel_contrast_eq (r b : ℝ) (hr : 0 < r) (hb : 0 < b) :
    (independentClockTarget (independentAxis (r + b)) -
      independentClockTarget (independentAxis r)) / b =
      -(coupling * sourceMass) / (r * (r + b)) := by
  rw [independent_axis_clock_formula _ (add_pos hr hb),
    independent_axis_clock_formula _ hr]
  field_simp [hr.ne', hb.ne', (add_pos hr hb).ne']; ring

theorem native_clock_contrast_to_independent_kernel (n : ℕ)
    (a : ℕ → ℝ) (inner outer : ℕ → Site)
    (positive : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hin : Tendsto (fun j => a j * latticeRadius (inner j)) atTop (𝓝 r))
    (hout : Tendsto (fun j => a j * latticeRadius (outer j)) atTop (𝓝 (r + b))) :
    Tendsto (fun j => (reading n (a j) (outer j) - reading n (a j) (inner j)) / b)
      atTop (𝓝 ((independentClockTarget (independentAxis (r + b)) -
        independentClockTarget (independentAxis r)) / b)) := by
  rw [independent_kernel_contrast_eq r b hr hb]
  exact contrast n a inner outer positive mesh hr hb hin hout

/-- Independent-kernel contrast has the attractive inverse-square sign in
the second, short-baseline limit. This is a clock gradient, not an
unconditional material acceleration theorem. -/
theorem independent_clock_short_baseline_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun b : ℝ => (independentClockTarget (independentAxis (r + b)) -
      independentClockTarget (independentAxis r)) / b) (𝓝[>] 0)
      (𝓝 (-(coupling * sourceMass) / r ^ 2)) ∧
      -(coupling * sourceMass) / r ^ 2 < 0 := by
  refine ⟨?_, (radial_limit hr).2⟩
  apply (radial_limit hr).1.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (independent_kernel_contrast_eq r b hr hb).symm

/-- Construct a nonzero native refinement sequence on the first lattice
axis. At every positive index its physical radius is exactly one. -/
def unitAxisOffset (j : ℕ) : Site := fun i => if i = 0 then (j : ℤ) + 1 else 0

/-- A strictly refining spacing sequence for the unit-axis native witness. -/
def unitAxisSpacing (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

theorem unit_axis_spacing_positive (j : ℕ) : 0 < unitAxisSpacing j := by
  unfold unitAxisSpacing
  positivity

theorem unit_axis_spacing_mesh :
    Tendsto unitAxisSpacing atTop (𝓝 0) := by
  have hn : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hn.eventually_gt_atTop b] with j hj
    linarith
  unfold unitAxisSpacing
  exact tendsto_inv_atTop_zero.comp ht

theorem unit_axis_offset_radius (j : ℕ) :
    latticeRadius (unitAxisOffset j) = (j : ℝ) + 1 := by
  have h : WithLp.toLp 2 (fun i : Fin 3 => ((unitAxisOffset j i) : ℝ)) =
      (EuclideanSpace.single (0 : Fin 3) ((j : ℝ) + 1) : NewtonSpace) := by
    apply PiLp.ext
    intro i
    by_cases hi : i = 0
    · subst i
      simp [unitAxisOffset, EuclideanSpace.single]
    · simp [unitAxisOffset, hi, EuclideanSpace.single]
  rw [latticeRadius, h]
  simp [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]

theorem unit_axis_exact_radius (j : ℕ) :
    unitAxisSpacing j * latticeRadius (unitAxisOffset j) = 1 := by
  rw [unitAxisSpacing, unit_axis_offset_radius]
  exact inv_mul_cancel₀ (by positivity : (j : ℝ) + 1 ≠ 0)

/-- Concrete nontrivial positive-source witness. The native prepared field
provides a nonzero continuum response at the external unit point; the
kernel does not merely re-label a locally defined target. -/
theorem unit_axis_native_independent_witness (n : ℕ) :
    0 < independentClockTarget (independentAxis 1) ∧
    Tendsto (fun j => reading n (unitAxisSpacing j) (unitAxisOffset j))
      atTop (𝓝 (independentClockTarget (independentAxis 1))) := by
  have hn := independent_axis_ne_zero 1 (by norm_num)
  refine ⟨independent_clock_positive _ hn, ?_⟩
  apply native_point_readout_to_independent_kernel n unitAxisSpacing unitAxisOffset
    unit_axis_spacing_positive unit_axis_spacing_mesh (independentAxis 1) hn
  rw [independent_axis_norm 1 (by norm_num)]
  simpa only [unit_axis_exact_radius] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))

end LeanNewton
end
