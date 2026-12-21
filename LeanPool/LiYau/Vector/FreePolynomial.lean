/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.FreeMoment

/-! # First and second order terms in the projection -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace FreeTwo
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
local notation "D" => Axis ι
local notation "X" => (Axis ι → ℝ)
local notation "J" => 𝓘(ℝ,Axis ι → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The degree-one term defined by the horizontal coordinates and the vectors `v`. -/
def first (v : ι → E) (x : X) := ∑ i, coord i x • v i

/-- The degree-two term defined by the free moments and the coefficients `w`. -/
def second (w : ι → ι → E) (x : X) := ∑ i, ∑ j, moment i j x • w i j

theorem smooth_first (v : ι → E) : ContDiff ℝ ∞ (first v) := by
  unfold first
  exact ContDiff.sum fun i _ => (coord i).contDiff.smul contDiff_const

theorem smooth_second (w : ι → ι → E) : ContDiff ℝ ∞ (second w) := by
  unfold second
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (smooth_moment i j).smul contDiff_const

theorem first_frame (v : ι → E) (k : ι) (x : X) :
    fderiv ℝ (first v) x (frame k x) = v k := by
  unfold first
  rw [fderiv_fun_sum (fun i _ => by fun_prop)]
  simp [fderiv_smul_const,show ∀ l, coord l (frame k x) = unit k l from fun _ => rfl,unit]

theorem second_frame (w : ι → ι → E) (k : ι) (x : X) :
    fderiv ℝ (second w) x (frame k x) = first (fun i => w i k) x := by
  have g (i j : ι) := (smooth_moment i j).differentiable (by simp) x
  have q (i j : ι) : DifferentiableAt ℝ (fun y => moment i j y • w i j) x :=
    (g i j).smul (differentiableAt_const _)
  unfold second first
  rw [fderiv_fun_sum (fun i _ => DifferentiableAt.fun_sum fun j _ => q i j)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (fun j _ => q i j)]
  simp [fun j => fderiv_smul_const (g i j) (w i j),moment_frame,unit]

end FreeTwo

end
end LiYau.VectorForm
