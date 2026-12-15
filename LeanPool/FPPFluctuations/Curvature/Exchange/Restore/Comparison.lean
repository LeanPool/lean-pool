/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Splice
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! The final comparison once the adjusted core has been joined to the original witnesses. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Adding the two witness tails preserves the restored core's edges and central cut sites.
The y:key inequality then follows by combining the core's cost increase with the option's
priced lower bound. -/
theorem restore_comparison_of_core {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) {a n c b : ℤ}
    (ha : 0 ≤ a) (han : a ≤ n) (hnc : n ≤ c) (hcb : c ≤ b) (hb : b ≤ pr.m)
    (hstart : (π J).y₀ ∈ pr.grp J)
    (hbot : levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (q : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π J).walk))
      (cutSite L b (walkCutHeight L b (π .A).walk))) (hq : IsLayeredWalk L a b q)
    (U Y : Vertex 1 → ℝ) (D : ℝ)
    (hJ : ∀ x ∈ (π J).walk.support, |U x| ≤ 8 → |Y x| ≤ D)
    (hA : ∀ x ∈ (π .A).walk.support, |U x| ≤ 8 → |Y x| ≤ D)
    (hD : ∀ x ∈ q.support, |Y x| ≤ D)
    (Me V oldCore gain penalty errOuter errCore : ℝ)
    (hcost : kernelCost μ t (primaryField ω) q ≤ oldCore + errCore)
    (hV : Me + penalty - (gain + errOuter) + witX μ t L pr o ω π J a +
      witZ μ t L pr o ω π .A b + oldCore ≤ V) :
    ∃ R : FullWalk L pr.m,
      (∀ x, a ≤ layerOf L x → layerOf L x < b → (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet q)) ∧
      (∀ x ∈ R.walk.support, |U x| ≤ 8 → |Y x| ≤ D) ∧
      walkCutHeight L n R.walk = walkCutHeight L n q ∧
      cutPoint L c R.walk = cutPoint L c q ∧
      fullValue μ t L pr J (primaryField ω) R + (Me : EReal) +
        ((penalty - (errOuter + errCore) : ℝ) : EReal) ≤
          levelMin μ t L pr J (primaryField ω) + (V : EReal) + (gain : EReal) := by
  obtain ⟨R, hs, he, hc, hR⟩ :=
    restore_splice_witnesses hL μ t pr J o ω π ha (han.trans (hnc.trans hcb)) hb hstart hbot htop q
    hq
  refine ⟨R, he, ?_, ?_, hc c (han.trans hnc) hcb, ?_⟩
  · intro x hx hu
    rcases hs x hx with hh | hh | hh
    · exact hJ x hh hu
    · exact hD x hh
    · exact hA x hh hu
  · exact congrArg (fun v : Vertex 1 => v.2 0) (hc n han (hnc.trans hcb))
  · rw [hR, ← EReal.coe_toReal htop hbot]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith only [hV, hcost]

end FPPCurvature
