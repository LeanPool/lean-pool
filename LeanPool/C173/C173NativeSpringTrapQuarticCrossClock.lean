/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedActionHessian
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Trap Quartic Cross Clock -/

public section
noncomputable section
open Matrix
open scoped BigOperators
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call47

/-- The exact B5 mixed trap/quartic action is the one-clock quartic
power on the physical path, with the original negative factor. This
uses the same signed cross action as the mixed log word. -/
theorem native_spring_trap_quartic_cross_one_clock
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H) (T : ℝ) :
    nativeGraphActionCross G hH p T (0, 0, 1) (1, 0, 0) =
      -(∫ t in 0..H, ∑ i : ι, (extendPath hH p t i) ^ 4)/(2 * T) := by
  have h₁ : harmonicGraphMatrix G 1 0 = 1 := by simp [harmonicGraphMatrix]
  have h₀ : harmonicGraphMatrix G 0 0 = 0 := by simp [harmonicGraphMatrix]
  have a (x : ι → ℝ) (i : ι) :
      mixedDirectionalForce (harmonicGraphMatrix G 1 0) 0 x i = x i := by
    rw [h₁]
    simp only [mixedDirectionalForce, zero_mul, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Matrix.one_apply_ne hj.symm, zero_mul]
    · simp
  have u (x : ι → ℝ) (i : ι) :
      mixedDirectionalForce (harmonicGraphMatrix G 0 0) 1 x i = (x i) ^ 3 := by
    rw [h₀]
    simp only [mixedDirectionalForce, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      one_mul, zero_add]
  unfold nativeGraphActionCross
  simp only [a, u]
  apply congrArg (fun z : ℝ => -z/(2 * T))
  apply intervalIntegral.integral_congr
  intro t _
  apply Finset.sum_congr rfl
  intro i _
  ring

end C173.SpringBridge
