/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Late.EncounterValue
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks

/-! Changing the reference slope in the two separately priced strip problems. -/

public section

open MeasureTheory Set

namespace FPPCurvature

open CurvatureVariance FPPLattice

open Classical in
/-- The initial prices of one class after reducing at its tilt. -/
@[expose] noncomputable def goodClassPrice (pr : LayerProblem) (J : Cls) (a : ℤ) : EReal :=
  if a ∈ pr.grp J then (pr.price J a : EReal) else ⊤

theorem good_class_cost (μ : PtNorm 1) (t tq : ℝ) (L : ℕ) (pr : LayerProblem)
    (htq : deriv (slopeCost μ) tq = pr.q) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m) :
    pricedCost μ tq L 0 pr.m (goodClassPrice pr J) (fun _ => 0) ω W.walk =
      fullValue μ t L pr J ω W + (lateTiltConstant μ t tq L pr.m : EReal) := by
  classical
  by_cases h : W.y₀ ∈ pr.grp J
  · rw [pricedCost, goodClassPrice, late_fullValue_eq, ite_eq_left h, ite_eq_left h, add_zero]
    simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, lateTiltConstant]
    rw [htq]
    ring
  · simp only [pricedCost, goodClassPrice, late_fullValue_eq, ite_eq_right h,
      EReal.top_add_coe, add_zero]

theorem good_class_near (μ : PtNorm 1) (t tq : ℝ) (L : ℕ) (pr : LayerProblem)
    (htq : deriv (slopeCost μ) tq = pr.q) (J : Cls) (ω : Config 1) (W : FullWalk L pr.m)
    (s M : ℝ) (hM : levelMin μ t L pr J ω = (M : EReal))
    (hval : fullValue μ t L pr J ω W ≤ ((M + s : ℝ) : EReal)) :
    pricedCost μ tq L 0 pr.m (goodClassPrice pr J) (fun _ => 0) ω W.walk ≤
      layeredValue μ tq L 0 pr.m (goodClassPrice pr J) (fun _ => 0) ω + (s : EReal) := by
  let c := lateTiltConstant μ t tq L pr.m
  have hmin : ((M + c : ℝ) : EReal) ≤
      layeredValue μ tq L 0 pr.m (goodClassPrice pr J) (fun _ => 0) ω := by
    refine le_iInf fun a => le_iInf fun b => le_iInf₂ fun p hp => ?_
    let V : FullWalk L pr.m := ⟨a, b, p, hp⟩
    change _ ≤ pricedCost μ tq L 0 pr.m (goodClassPrice pr J) (fun _ => 0) ω V.walk
    rw [good_class_cost μ t tq L pr htq]
    rw [EReal.coe_add, ← hM]
    exact add_le_add (late_levelMin_le_fullValue μ t pr J ω V) le_rfl
  calc
    _ = fullValue μ t L pr J ω W + (c : EReal) := good_class_cost μ t tq L pr htq J ω W
    _ ≤ ((M + s : ℝ) : EReal) + (c : EReal) := add_le_add hval le_rfl
    _ = ((M + c : ℝ) : EReal) + (s : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      ring
    _ ≤ _ := add_le_add hmin le_rfl

private theorem good_encounter_cost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (pr : LayerProblem)
    (J : Fin 2) (ω : Config 1) (W : FullWalk L pr.m) :
    pricedCost μ t L 0 pr.m (problemInitPrice μ t pr J) (problemFinalPrice μ t pr J) ω W.walk =
      fullValue μ t L pr (problemCls J) ω W + (lateTiltConstant μ t t L pr.m : EReal) := by
  classical
  by_cases h : W.y₀ ∈ pr.grp (problemCls J)
  · rw [pricedCost, problemInitPrice, problemFinalPrice, late_fullValue_eq, ite_eq_left h,
      ite_eq_left h]
    simp only [reducedCost, tangentLine, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      zero_mul, sub_zero, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ← EReal.coe_add,
      EReal.coe_eq_coe_iff, lateTiltConstant]
    ring
  · simp only [pricedCost, problemInitPrice, problemFinalPrice, late_fullValue_eq, ite_eq_right h,
      EReal.top_add_coe]

theorem good_walk_of_encounter (μ : PtNorm 1) (t : ℝ) (L : ℕ) (hL : 1 ≤ L) (pr : LayerProblem)
    (ω : RSample) (i : ℕ) (hi : i ≤ pr.m) (y : ℤ) (A R : ℝ) (J : Fin 2) (M : ℝ)
    (hM : levelMin μ t L pr (problemCls J) (primaryField ω) = (M : EReal))
    (hLex : ∃ V : FullWalk L pr.m, IsLexOptimal μ t L pr (problemCls J) ω V)
    (he : IsEncounter μ t L 0 pr.m (problemInitPrice μ t pr) (problemFinalPrice μ t pr)
      A R i y (primaryField ω)) :
    ∃ W : FullWalk L pr.m,
      fullValue μ t L pr (problemCls J) (primaryField ω) W ≤
        ((M + A * scaleR μ L t : ℝ) : EReal) ∧
      |((walkCutHeight L i W.walk - y : ℤ) : ℝ)| ≤ A * scaleW μ L t := by
  obtain ⟨a, b, z, p, q, hall, _⟩ := he
  obtain ⟨hp, hq, _, _, hval, hnear, _⟩ := hall J
  obtain ⟨V, hV⟩ := hLex
  let W : FullWalk L pr.m := ⟨a J, b J, (p J).append (q J),
    IsLayeredWalk.append (Int.natCast_nonneg _) (by exact_mod_cast hi) hp hq⟩
  refine ⟨W, ?_, ?_⟩
  · change pricedCost μ t L 0 pr.m _ _ (primaryField ω) W.walk ≤ _ at hval
    rw [good_encounter_cost, late_classValue_eq_at_lex μ t L pr J ω V hV, hM, ← EReal.coe_add,
      ← EReal.coe_add] at hval
    have hstart : W.y₀ ∈ pr.grp (problemCls J) := by
      classical
      by_contra hn
      rw [late_fullValue_eq, ite_eq_right hn, EReal.top_add_coe] at hval
      exact EReal.coe_ne_top _ (top_le_iff.mp hval)
    rw [late_fullValue_eq, ite_eq_left hstart, ← EReal.coe_add, EReal.coe_le_coe_iff] at hval
    rw [late_fullValue_eq, ite_eq_left hstart, EReal.coe_le_coe_iff]
    linarith only [hval]
  · change |((walkCutHeight L i ((p J).append (q J)) - y : ℤ) : ℝ)| ≤ _
    rw [walkCutHeight_eq_of_append hL _ _ hp hq]
    simpa only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self,
      Int.cast_zero, mul_zero, sub_zero] using hnear

end FPPCurvature
