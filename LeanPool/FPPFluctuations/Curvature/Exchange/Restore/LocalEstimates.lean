/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Local cost and motion estimates for the ordinary pieces of the option core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Subtract the lower bounds for the other two pieces from the total core budget. -/
theorem restore_three_cost_budgets {a b c T K : ℝ} (h : a + b + c ≤ T)
    (ha : -K ≤ a) (hb : -K ≤ b) (hc : -K ≤ c) :
    a ≤ T + 2 * K ∧ b ≤ T + 2 * K ∧ c ≤ T + 2 * K :=
  ⟨by linarith only [h, hb, hc], by linarith only [h, ha, hc], by linarith only [h, ha, hb]⟩

/-- Evaluate a walk's index-based motion estimate at any two specified visits. -/
theorem restore_motion_between_support {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (U Y : Vertex 1 → ℝ) {v w : Vertex 1} (hv : v ∈ p.support) (hw : w ∈ p.support)
    {s E : ℝ} (htime : |U w - U v| ≤ s)
    (hmotion : ∀ i j : ℕ, i ≤ p.length → j ≤ p.length →
      |U (p.getVert j) - U (p.getVert i)| ≤ s → |Y (p.getVert j) - Y (p.getVert i)| ≤ E) :
    |Y w - Y v| ≤ E := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  exact hmotion i j hi hj htime

/-- Use a common ratio for the lower bound on each discarded subwalk, whose gap may be zero. -/
theorem restore_discarded_piece_bound {μ : PtNorm 1} {t r : ℝ} {L : ℕ} {a b : ℤ}
    {O x y : Vertex 1} {ω : Config 1} (p : (latticeGraph 1).Walk x y)
    (hp : IsLayeredWalk L a b p) (hQ : 0 ≤ scaleR μ r t)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    {B K v δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hv : 0 ≤ v + (L : ℝ) / r)
    (hsmall : v + (L : ℝ) / r ≤ 2 * δ)
    (hv₁ : v ≤ 1) (htime : |scaledU O r y - scaledU O r x| ≤ v)
    (hx : |scaledU O r x| ≤ B ∧ |scaledY μ t O r x| ≤ B)
    (hy : |scaledU O r y| ≤ B ∧ |scaledY μ t O r y| ≤ B)
    (hshort : ∀ (i j : ℤ) (u w : Vertex 1) (q : (latticeGraph 1).Walk u w),
      IsLayeredWalk L i j q →
      (|scaledU O r u| ≤ B ∧ |scaledY μ t O r u| ≤ B) →
      (|scaledU O r w| ≤ B ∧ |scaledY μ t O r w| ≤ B) →
      -(K * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω q ∧
        ∀ s : ℝ, s ≤ 1 → |scaledU O r w - scaledU O r u| ≤ s →
          -(K * (s + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
            reducedCost μ t (deriv (slopeCost μ) t) ω q) :
    -(K * ((2 : ℝ) ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ)) * scaleR μ r t) ≤
      kernelCost μ t ω p := by
  rw [sep_kernelCost_eq_reducedCost μ t ω p htangent]
  have hr := restore_short_error_rate hδ hv (by norm_num : (0 : ℝ) ≤ 2) hsmall
  exact (neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hK) hQ)).trans
    ((hshort a b x y p hp hx hy).2 v hv₁ htime)

end FPPCurvature
