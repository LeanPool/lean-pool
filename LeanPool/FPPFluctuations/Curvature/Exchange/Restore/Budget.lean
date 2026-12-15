/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Costs
import Mathlib.Tactic.Linarith

/-! The competitive option bound controls the unpriced core after subtracting the row gains. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped BigOperators

/-- The ceiling on the option cost and the row and exterior floors bound the cost of the old
core. Bounds for the two original witness offsets enter in physical units. -/
theorem restore_frame_core_budget
    {μ : PtNorm 1} {t : ℝ} {k : ℕ} {h₀ : ℝ} {pr : LayerProblem} {r : ℕ} {o ō : Site}
    {πw : (g : Bool) → Cls → FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) g).m}
    {z : PairSample} {S : Fin 4 → ℝ} {Hs εv : ℝ} {box : Fin 4 → Set (Vertex 1)}
    {e f : Bool} (ω aux : Config 1) (J : Cls) {κ : OptionKind}
    (W : OptionWalk (k ^ 19) (respShift μ k t) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m
      (pairSite o ō e).1 κ)
    {l : Fin 2} {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hd : IsFrameDecomposition μ t k h₀ pr r o ō πw z S Hs εv box e f ω W l
      a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (hQ : 0 < scaleR μ r t) (penalty outerErr joinErr anchorBound : ℝ) :
    let L := k ^ 19
    let d := respShift μ k t
    let pe := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let pf := pairProblem pr (refProblem μ t (h₀ / 100) k) f
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let Me := levelMin μ t L pe J (primaryField (sampleOf e z))
    let c₀ := witC0 μ t L pe oe (sampleOf e z) (πw e)
    let Q := scaleR μ r t
    W.y₀ ∈ pe.grp J →
    Me ≠ ⊥ → Me ≠ ⊤ →
    optionValue μ t L d pe J ω aux W ≤ Me + (((-(∑ j, S j) + 1) * Q : ℝ) : EReal) →
    witX μ t L pe oe (sampleOf e z) (πw e) (clsOf l) (scaledCut L r oe (-2)) +
      penalty - outerErr ≤ optPrefix μ t L d pe J ω W a₀ - (Me.toReal - c₀) →
    witZ μ t L pe oe (sampleOf e z) (πw e) .A (scaledCut L r oe 2) -
      outerErr ≤ optSuffix μ t L d pe ω W b₃ - c₀ →
    -joinErr ≤ segmentReduced μ t ω W.pre b₀ a₁ + segmentReduced μ t ω W.post b₂ a₃ →
    -anchorBound ≤ witX μ t L pf of (sampleOf f z) (πw f) (clsOf l) (scaledCut L r of (-1 / 2)) →
    -anchorBound ≤ witZ μ t L pf of (sampleOf f z) (πw f) .A (scaledCut L r of (1 / 2)) →
    kernelCost μ t ω (W.pre.drop b₁) + kernelCost μ t (κ.field L t d oe.1 ω aux) W.mid +
      kernelCost μ t ω (W.post.take a₂) ≤ Q - penalty + 2 * outerErr + 4 * εv * Q + joinErr +
        2 * anchorBound := by
  dsimp only
  intro hstart hbot htop hcomp hpre hpost hjoin hx hz
  have hc := restore_frame_option_lower ω aux J W hd htangent hQ penalty outerErr joinErr
    hstart hpre hpost hjoin
  have h := hc.trans hcomp
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  simp only [EReal.toReal_coe, add_mul, neg_mul, one_mul] at h
  linarith only [h, hx, hz]

end FPPCurvature
