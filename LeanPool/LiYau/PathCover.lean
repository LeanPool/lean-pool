/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import LeanPool.LiYau.PathBarrier

/-! # Quantitative local coverage with derivative control only inside the target -/

@[expose] public section

open Set Filter Topology
open scoped ContDiff
namespace LiYau.Horizontal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Metric
variable {ρ t M : ℝ} {f : ℝ → E}

variable {F : E → E}

theorem image_guard (p : 0 < ρ) (c : ContinuousOn F (closedBall 0 (ρ / 4))) (k : F 0 = 0)
    (d : ∀ x, ‖x‖ ≤ ρ / 4 → ‖F x‖ < ρ → DifferentiableAt ℝ F x ∧
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    {x : E} (i : x ∈ closedBall 0 (ρ / 4)) : ‖F x‖ < ρ := by
  let g := fun t : ℝ => t • x
  have b : ‖x‖ ≤ ρ/4 := by simpa using i
  have a : MapsTo g (Icc 0 1) (closedBall 0 (ρ/4)) := by
    intro t h
    simp only [mem_closedBall,dist_zero_right,g,norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans b
  have h : ‖(F ∘ g) 0‖ + ρ/2*1 < ρ := by simp [g,k,p]
  have z := path_barrier zero_le_one (by positivity : 0 ≤ ρ/2)
    (c.comp (continuous_id.smul continuous_const).continuousOn a) h (by
      intro t ht j
      obtain ⟨l,u⟩ := d (g t) (by simpa using a (Ioo_subset_Icc_self ht)) j
      have q : HasDerivAt g x t := by simpa [g] using (hasDerivAt_id' t).smul_const x
      refine ⟨_,l.hasFDerivAt.comp_hasDerivAt t q,?_⟩
      have y := ((fderiv ℝ F (g t) - ContinuousLinearMap.id ℝ E).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right u (norm_nonneg _))
      change ‖fderiv ℝ F (g t) x - x‖ ≤ _ at y
      exact (norm_le_norm_sub_add _ x).trans (by linarith))
  simpa [g] using z.trans_lt h

theorem image_cover [FiniteDimensional ℝ E] (p : 0 < ρ)
    (c : ContinuousOn F (closedBall 0 (ρ / 4))) (k : F 0 = 0)
    (d : ∀ x, ‖x‖ ≤ ρ / 4 → ‖F x‖ < ρ → DifferentiableAt ℝ F x ∧
      ‖fderiv ℝ F x - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    closedBall 0 (ρ/8) ⊆ F '' closedBall 0 (ρ/4) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let S := closedBall (0:E) (ρ/4)
  have a (x) (i : x ∈ S) := d x (by simpa [S] using i) (image_guard p c k d i)
  have j (x y) (i : x ∈ S) (l : y ∈ S) :
      ‖F y - F x - (y-x)‖ ≤ 1/2 * ‖y-x‖ :=
    (convex_closedBall (0:E) (ρ/4)).norm_image_sub_le_of_norm_fderiv_le'
      (φ:=ContinuousLinearMap.id ℝ E) (fun u b => (a u b).1) (fun u b => (a u b).2) i l
  intro z hz
  have b : ‖z‖ ≤ ρ/8 := by simpa using hz
  have o : (0:E) ∈ S := mem_closedBall_self (by positivity)
  obtain ⟨x,i,u⟩ := (isCompact_closedBall (0:E) (ρ/4)).exists_isMinOn ⟨0,o⟩
    (c.sub (continuousOn_const (c:=z))).norm
  let y := z - (F x - x)
  have l : y ∈ S := by
    have q := j 0 x o i
    rw [k,sub_zero,sub_zero] at q
    have r : ‖x‖ ≤ ρ/4 := by simpa using i
    unfold S
    rw [mem_closedBall,dist_zero_right]
    exact (norm_sub_le _ _).trans (by linarith)
  have m : ‖F x - z‖ ≤ ‖F y - z‖ := u l
  have e := j x y i l
  rw [show F y - F x - (y-x) = F y - z by unfold y; abel,
      show y-x = -(F x-z) by unfold y; abel,norm_neg] at e
  exact ⟨x,i,sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))⟩

end
end LiYau.Horizontal
