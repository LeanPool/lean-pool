/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks

/-! The combined initial price and the change to the problem's tilt (pl:4310, 4344). -/

@[expose] public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- Both initial groups keep their given prices, with unavailable starts priced at infinity. -/
noncomputable def lateCombinedPrice (pr : LayerProblem) (y : ℤ) : EReal :=
  if y ∈ pr.grp .A then (pr.price .A y : EReal)
  else if y ∈ pr.grp .B then (pr.price .B y : EReal) else ⊤

theorem late_combinedPrice_eq (pr : LayerProblem) (hdisj : Disjoint (pr.grp .A) (pr.grp .B))
    (J : Cls) {y : ℤ} (hy : y ∈ pr.grp J) :
    lateCombinedPrice pr y = (pr.price J y : EReal) := by
  classical
  cases J with
  | A => simp [lateCombinedPrice, hy]
  | B =>
    have hn : y ∉ pr.grp .A := fun ha => Finset.disjoint_left.mp hdisj ha hy
    simp [lateCombinedPrice, hy, hn]

theorem late_combinedPrice_top (pr : LayerProblem) {y : ℤ}
    (hyA : y ∉ pr.grp .A) (hyB : y ∉ pr.grp .B) :
    lateCombinedPrice pr y = ⊤ := by classical exact by simp [lateCombinedPrice, hyA, hyB]

/-- The constant shift of the ordinary cost upon reducing at the slope with derivative `pr.q`. -/
noncomputable def lateTiltConstant (μ : PtNorm 1) (t tq : ℝ) (L m : ℕ) : ℝ :=
  (m : ℝ) * L * (dualSlopeCost μ (deriv (slopeCost μ) t) -
    (slopeCost μ tq - deriv (slopeCost μ) tq * tq))

theorem late_combined_cost (μ : PtNorm 1) (t tq : ℝ) (L : ℕ) (pr : LayerProblem)
    (htq : deriv (slopeCost μ) tq = pr.q) (hdisj : Disjoint (pr.grp .A) (pr.grp .B))
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) (hy : W.y₀ ∈ pr.grp J) :
    pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω W.walk =
      fullValue μ t L pr J ω W + (lateTiltConstant μ t tq L pr.m : EReal) := by
  classical
  rw [pricedCost, late_combinedPrice_eq pr hdisj J hy, late_fullValue_eq, ite_eq_left hy, add_zero]
  simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    zero_mul, sub_zero, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, lateTiltConstant]
  rw [htq]
  ring

theorem late_combinedValue_lower (μ : PtNorm 1) (t tq : ℝ) (L : ℕ) (pr : LayerProblem)
    (htq : deriv (slopeCost μ) tq = pr.q) (hdisj : Disjoint (pr.grp .A) (pr.grp .B)) (ω : Config 1)
      :
    min (levelMin μ t L pr .A ω) (levelMin μ t L pr .B ω) +
        (lateTiltConstant μ t tq L pr.m : EReal) ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω := by
  refine le_iInf fun a => le_iInf fun b => le_iInf₂ fun p hp => ?_
  let W : FullWalk L pr.m := ⟨a, b, p, hp⟩
  have hh (J : Cls) (hy : a ∈ pr.grp J) :
      min (levelMin μ t L pr .A ω) (levelMin μ t L pr .B ω) +
          (lateTiltConstant μ t tq L pr.m : EReal) ≤
        pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω p := by
    rw [show p = W.walk from rfl, late_combined_cost μ t tq L pr htq hdisj J ω W hy]
    apply add_le_add_left
    exact (show min (levelMin μ t L pr .A ω) (levelMin μ t L pr .B ω) ≤
      levelMin μ t L pr J ω by
        cases J
        · exact min_le_left _ _
        · exact min_le_right _ _).trans
      (late_levelMin_le_fullValue μ t pr J ω W)
  by_cases ha : a ∈ pr.grp .A
  · exact hh .A ha
  by_cases hb : a ∈ pr.grp .B
  · exact hh .B hb
  · rw [pricedCost, late_combinedPrice_top pr ha hb, EReal.top_add_coe, add_zero]
    exact le_top

theorem late_le_combinedValue_add (μ : PtNorm 1) (t tq : ℝ) (L : ℕ) (pr : LayerProblem)
    (htq : deriv (slopeCost μ) tq = pr.q) (hdisj : Disjoint (pr.grp .A) (pr.grp .B))
    (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) (hy : W.y₀ ∈ pr.grp J)
    (hfin : ∀ J : Cls, ∃ M : ℝ, levelMin μ t L pr J ω = (M : EReal))
    (s : ℝ) (hcost : fullValue μ t L pr J ω W ≤ levelMin μ t L pr J ω + (s : EReal)) :
    pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω W.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω +
        ((|levelGap μ t L pr ω| + s : ℝ) : EReal) := by
  rw [late_combined_cost μ t tq L pr htq hdisj J ω W hy]
  refine (add_le_add_left hcost _).trans ?_
  refine le_trans ?_ (add_le_add_left (late_combinedValue_lower μ t tq L pr htq hdisj ω) _)
  obtain ⟨a, ha⟩ := hfin .A
  obtain ⟨b, hb⟩ := hfin .B
  have hmin : min (a : EReal) (b : EReal) = ((min a b : ℝ) : EReal) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
    · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  have hau := le_abs_self (a - b)
  have hbu := neg_abs_le (a - b)
  rcases le_total a b with h | h
  · cases J <;> simp only [levelGap, ha, hb, EReal.toReal_coe, hmin, ← EReal.coe_add,
      EReal.coe_le_coe_iff, min_eq_left h] <;> linarith only [hau, hbu, h]
  · cases J <;> simp only [levelGap, ha, hb, EReal.toReal_coe, hmin, ← EReal.coe_add,
      EReal.coe_le_coe_iff, min_eq_right h] <;> linarith only [hau, hbu, h]

end FPPCurvature
