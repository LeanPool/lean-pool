/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Budget
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Costs
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Comparison
import Mathlib.Tactic.Linarith

/-! The exterior comparison and the old core budget in the pasted field. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped BigOperators

/-- Use the exterior bounds and row floors to price the pasted core and bound its cost. -/
theorem restore_pasted_core_comparison
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z : PairSample} {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)}
    {e f : Bool} (ω aux field : Config 1) (J : Cls) {κ : OptionKind}
    (W : OptionWalk (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m
      (pairSite o ō e).1 κ)
    {l : Fin 2} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hd : IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f ω W l
      a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (hQ : 0 < scaleR μ r t) (penalty outerErr joinErr K : ℝ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let Me := levelMin μ t L pe J (primaryField (sampleOf e z))
    let c₀ := witC0 μ t L pe oe (sampleOf e z) (πw e)
    let Q := scaleR μ r t
    Me ≠ ⊥ → Me ≠ ⊤ →
    optionValue μ t L d pe J ω aux W ≤ Me + (((-(∑ j, S j) + 1) * Q : ℝ) : EReal) →
    witX μ t L pe oe (sampleOf e z) (πw e) (clsOf l) (scaledCut L r oe (-2)) +
      penalty - outerErr ≤ optPrefix μ t L d pe J ω W a₀ - (Me.toReal - c₀) →
    witZ μ t L pe oe (sampleOf e z) (πw e) .A (scaledCut L r oe 2) -
      outerErr ≤ optSuffix μ t L d pe ω W b₃ - c₀ →
    -joinErr ≤ segmentReduced μ t ω W.pre b₀ a₁ + segmentReduced μ t ω W.post b₂ a₃ →
    -(K * Q) ≤ witX μ t L pf of (sampleOf f z) (πw f) (clsOf l) (scaledCut L r of (-1 / 2)) →
    -(K * Q) ≤ witZ μ t L pf of (sampleOf f z) (πw f) .A (scaledCut L r of (1 / 2)) →
    kernelCost μ t ω (W.pre.drop b₁) = kernelCost μ t field (W.pre.drop b₁) →
    kernelCost μ t (κ.field L t d oe.1 ω aux) W.mid = kernelCost μ t field W.mid →
    kernelCost μ t ω (W.post.take a₂) = kernelCost μ t field (W.post.take a₂) →
    0 ≤ penalty → outerErr ≤ Q → 4 * εv ≤ 2 → joinErr ≤ Q →
    let core := kernelCost μ t field (W.pre.drop b₁) + kernelCost μ t field W.mid +
      kernelCost μ t field (W.post.take a₂)
    optionValue μ t L d pe J ω aux W = ((optionValue μ t L d pe J ω aux W).toReal : EReal) ∧
    core ≤ (6 + 2 * K) * Q ∧
    Me.toReal + penalty - ((∑ j, S j) * Q + (2 * outerErr + 4 * εv * Q + joinErr)) +
      witX μ t L pf of (sampleOf f z) (πw f) (clsOf l) (scaledCut L r of (-1 / 2)) +
      witZ μ t L pf of (sampleOf f z) (πw f) .A (scaledCut L r of (1 / 2)) + core ≤
      (optionValue μ t L d pe J ω aux W).toReal := by
  intro L d pe pf oe of Me c₀ Q hbot htop hcomp hpre hpost hjoin hx hz hpreEq hmidEq hpostEq
    hpenalty herr hε hjoinBound core
  have hstart := outside_option_start_mem μ t pe J ω aux W
    (EReal.add_lt_top htop (EReal.coe_ne_top _)).ne hcomp
  have hbudget := restore_frame_core_budget ω aux J W hd htangent hQ penalty outerErr joinErr
    (K * Q) hstart hbot htop hcomp hpre hpost hjoin hx hz
  have hfloor := restore_frame_option_lower ω aux J W hd htangent hQ penalty outerErr joinErr
    hstart hpre hpost hjoin
  have hfinite := restore_optionValue_eq_sum μ t J ω aux W hstart htangent
    hd.2.2.1.1.le hd.1 hd.2.2.2.1.1.le hd.2.2.2.2.1.1.le hd.2.1 hd.2.2.2.2.2.1.le
  refine ⟨?_, ?_, ?_⟩
  · rw [hfinite, EReal.toReal_coe]
  · rw [hpreEq, hmidEq, hpostEq] at hbudget
    change core ≤ Q - penalty + 2 * outerErr + 4 * εv * Q + joinErr + 2 * (K * Q) at hbudget
    rw [add_mul, two_mul]
    linarith only [hbudget, hpenalty, herr, mul_le_mul_of_nonneg_right hε hQ.le, hjoinBound]
  · rw [hpreEq, hmidEq, hpostEq, hfinite, EReal.coe_le_coe_iff] at hfloor
    rw [hfinite, EReal.toReal_coe]
    exact hfloor

end FPPCurvature
