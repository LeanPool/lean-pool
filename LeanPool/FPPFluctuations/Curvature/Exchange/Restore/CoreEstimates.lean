/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.LocalEstimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! Applying the compactness bounds to each ordinary part of the old core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Each of the three reduced costs is bounded by the core budget plus the two lower-bound
allowances. This step uses the short test at the smaller compactness parameter. -/
theorem restore_old_core_budgets {L : ℕ} (μ : PtNorm 1) (t r B K T : ℝ)
    (O : Vertex 1) (ω : Config 1)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {a b c : ℤ} {x₀ x₁ x₂ x₃ x₄ x₅ : Vertex 1}
    (p₁ : (latticeGraph 1).Walk x₀ x₁) (p₂ : (latticeGraph 1).Walk x₂ x₃)
    (p₃ : (latticeGraph 1).Walk x₄ x₅)
    (h₁ : IsLayeredWalk L a b p₁) (h₂ : IsLayeredWalk L b (b + 1) p₂)
    (h₃ : IsLayeredWalk L (b + 1) c p₃) :
    let Q := scaleR μ r t
    let InSq := fun x : Vertex 1 => |scaledU O r x| ≤ B ∧ |scaledY μ t O r x| ≤ B
    InSq x₀ → InSq x₁ → InSq x₂ → InSq x₃ → InSq x₄ → InSq x₅ →
    (∀ i j : ℤ, ∀ u v : Vertex 1, ∀ p : (latticeGraph 1).Walk u v, IsLayeredWalk L i j p →
      InSq u → InSq v → -(K * Q) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω p) →
    kernelCost μ t ω p₁ + kernelCost μ t ω p₂ + kernelCost μ t ω p₃ ≤ T * Q →
    reducedCost μ t (deriv (slopeCost μ) t) ω p₁ ≤ (T + 2 * K) * Q ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p₂ ≤ (T + 2 * K) * Q ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p₃ ≤ (T + 2 * K) * Q := by
  intro Q InSq hx₀ hx₁ hx₂ hx₃ hx₄ hx₅ htest hbudget
  simp only [sep_kernelCost_eq_reducedCost μ t ω _ htangent] at hbudget
  have h := restore_three_cost_budgets hbudget (htest _ _ _ _ _ h₁ hx₀ hx₁)
    (htest _ _ _ _ _ h₂ hx₂ hx₃) (htest _ _ _ _ _ h₃ hx₄ hx₅)
  have he : T * Q + 2 * (K * Q) = (T + 2 * K) * Q := by ring
  rw [he] at h
  exact h

/-- The gap between two visits on a core piece can be controlled on the common short scale. -/
theorem restore_short_motion_of_piece {L : ℕ} {r : ℝ}
    (U Y : Vertex 1 → ℝ) {x y v w : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hv : v ∈ p.support) (hw : w ∈ p.support)
    {A s δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hs : 0 ≤ s + (L : ℝ) / r) (hsδ : s + (L : ℝ) / r ≤ 2 * δ)
    (htime : |U w - U v| ≤ s)
    (hmotion : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
      |U (p.getVert j) - U (p.getVert i)| ≤ s →
      |Y (p.getVert j) - Y (p.getVert i)| ≤ A * (s + (L : ℝ) / r) ^ (1 / 20 : ℝ)) :
    |Y w - Y v| ≤ A * ((2 : ℝ) ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ)) :=
  (restore_motion_between_support p U Y hv hw htime hmotion).trans
    (mul_le_mul_of_nonneg_left (restore_short_error_rate hδ hs (by norm_num) hsδ) hA)

end FPPCurvature
