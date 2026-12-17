/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Entropy.Variance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Root mean square bounds with an unresolved conditional variance -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

/-- The same nonnegative variance on both sides can only reduce a positive
difference of root mean square errors. -/
theorem sqrt_add_residual {a b r δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) (h : √a ≤ √b + δ) : √(a + r) ≤ √(b + r) + δ := by
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt ha, add_sq, Real.sq_sqrt hb] at hs
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (add_nonneg hb hr)]
  have hsr := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := b) hr)
  linarith only [hs, mul_le_mul_of_nonneg_right hsr hδ]

variable {B D V Ω : Type*} [Fintype B] [Fintype D] [Fintype V] [Fintype Ω]

/-- If a target varies on the fibres of the message label, adding its
within-fibre variance preserves the estimate with coefficient one. -/
theorem transfer_residual_bound {p : B → Ω → ℝ} {w : B → V → D → ℝ}
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    {a : B → V → D → Ω → ℝ} {z : B → V → Ω → ℝ} {δ r : ℝ}
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse p w y z) ≤ √(rowMse p w y a) + δ) (y : B → V → Ω → ℝ) :
    √(mse p w y z + r) ≤ √(rowMse p w y a + r) + δ := by
  refine sqrt_add_residual ?_ ?_ hr hδ (h y)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hp b i) (rowMass_nonneg (hw b v))) (sq_nonneg _)
  · exact sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
      mul_nonneg (hp b i) (sum_nonneg fun d _ => mul_nonneg (hw b v d) (sq_nonneg _))

end Chowla.Entropy
