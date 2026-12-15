/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq10OriginalPlaneApertureEnergy
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! # Eq14 Near Full Spatial Mesh Geometry -/

public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- The closed side-h cube counterpart of the original native half-open cell. -/
@[expose] def eq14ClosedPhysicalMeshCell {d : ℕ} (h : ℝ) (k : Fin d → ℤ) :
    Set (PhysicalSpace d) :=
  (WithLp.ofLp : PhysicalSpace d → Fin d → ℝ) ⁻¹'
    univ.pi (fun i => Icc ((k i : ℝ) * h-h / 2) ((k i : ℝ) * h + h / 2))

/-- Explicit original centered-grid cell of a physical point, at any
positive real mesh, with all boundary ties retained by the half-open rule. -/
@[expose] def eq14PhysicalMeshFloor {d : ℕ} (h : ℝ) (x : PhysicalSpace d) : Fin d → ℤ :=
  fun i => ⌊x.ofLp i / h + (1 : ℝ) / 2⌋

theorem eq14_native_mesh_floor_mem {d : ℕ} {h : ℝ} (hh : 0 < h) (x : PhysicalSpace d) :
    x ∈ frequencyCell h (eq14PhysicalMeshFloor h x) := by
  intro i _
  let a := x.ofLp i / h + (1 : ℝ) / 2
  let k : ℤ := ⌊a⌋
  have h1 : (k : ℝ) ≤ a := Int.floor_le a
  have h2 : a < (k : ℝ) + 1 := Int.lt_floor_add_one a
  have h1' : (k : ℝ) - (1 : ℝ) / 2 ≤ x.ofLp i / h := by dsimp [a] at h1; linarith only [h1]
  have h2' : x.ofLp i / h < (k : ℝ) + (1 : ℝ) / 2 := by dsimp [a] at h2; linarith only [h2]
  change (k : ℝ) * h-h / 2 ≤ x.ofLp i ∧ x.ofLp i < (k : ℝ) * h + h / 2
  constructor
  · have h' := (le_div_iff₀ hh).mp h1'
    linarith only [h']
  · have h' := (div_lt_iff₀ hh).mp h2'
    linarith only [h']

theorem eq14_native_mesh_subset_closed {d : ℕ} (h : ℝ) (k : Fin d → ℤ) :
    frequencyCell h k ⊆ eq14ClosedPhysicalMeshCell h k := by
  intro x hx i hi
  exact ⟨(hx i hi).1, (hx i hi).2.le⟩

/-- Every closed native mesh cube has actual Euclidean diameter at most
sqrt(d) h, not a sup-norm bound in place of Euclidean interior containment. -/
theorem eq14_closed_native_mesh_dist_le {d : ℕ} {h : ℝ} (hh : 0 ≤ h) {k : Fin d → ℤ}
    {x y : PhysicalSpace d} (hx : x ∈ eq14ClosedPhysicalMeshCell h k)
    (hy : y ∈ eq14ClosedPhysicalMeshCell h k) :
    dist y x ≤ Real.sqrt (d : ℝ) * h := by
  have hv (i : Fin d) : |(y-x).ofLp i| ≤ h := by
    have hx' := hx i (mem_univ i)
    have hy' := hy i (mem_univ i)
    change (k i : ℝ) * h-h / 2 ≤ x.ofLp i ∧ x.ofLp i ≤ (k i : ℝ) * h + h / 2 at hx'
    change (k i : ℝ) * h-h / 2 ≤ y.ofLp i ∧ y.ofLp i ≤ (k i : ℝ) * h + h / 2 at hy'
    change |y.ofLp i - x.ofLp i| ≤ h
    exact abs_le.mpr ⟨by linarith only [hy'.1, hx'.2], by linarith only [hy'.2, hx'.1]⟩
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hh)).mp
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc
    _ ≤ ∑ _i : Fin d, h^2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A sufficiently fine exact physical mesh cell and its actual closed cube
sit in a prescribed open neighborhood of any given interior point. -/
theorem eq14_native_centered_mesh_closed_subset_ball {d : ℕ} {h r : ℝ} (hh : 0 < h)
    (x : PhysicalSpace d) (hr : Real.sqrt (d : ℝ) * h < r) :
    x ∈ frequencyCell h (eq14PhysicalMeshFloor h x) ∧
      eq14ClosedPhysicalMeshCell h (eq14PhysicalMeshFloor h x) ⊆ Metric.ball x r := by
  have hx := eq14_native_mesh_floor_mem hh x
  refine ⟨hx, fun y hy => ?_⟩
  exact (eq14_closed_native_mesh_dist_le hh.le (eq14_native_mesh_subset_closed _ _ hx)
    hy).trans_lt hr

end C181Broader
