/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Runs.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Defects of a low-cost walk

The excess length above the endpoint distance is twice the number of backward
steps when the endpoint lies northeast of the start. The cost above the base
charge bounds the number of expensive forward steps. Together these estimates
give the deterministic defect budget used with Jacquet's equation (1.21).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance CurvatureVariance.Infra.FPP CurvatureVariance.Infra.Percolation
open SimpleGraph SimpleGraph.Walk

namespace FPPCurvature.Oriented

private theorem level_eq_sub_one_of_backward_adj {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) (hs : ¬ IsOrientedStep x y) :
    level y = level x - 1 := by
  obtain ⟨d, rfl⟩ := exists_eq_add_unitStep4_of_adj h
  fin_cases d
  · exact (hs (Or.inl (Prod.ext rfl (by simp [unitStep4])))).elim
  · exact (hs (Or.inr (Prod.ext (by simp [unitStep4]) rfl))).elim
  · change x.1 + -1 + (x.2 0 + 0) = x.1 + x.2 0 - 1
    omega
  · change x.1 + 0 + (x.2 0 + -1) = x.1 + x.2 0 - 1
    omega

private noncomputable def backwardCount {x v : Vertex 1}
    (γ : (latticeGraph 1).Walk x v) : ℕ := by
  classical
  exact (γ.darts.filter fun d => ¬ IsOrientedStep d.fst d.snd).length

private theorem backwardCount_cons_of_forward {x y v : Vertex 1}
    (h : (latticeGraph 1).Adj x y) (γ : (latticeGraph 1).Walk y v)
    (hs : IsOrientedStep x y) :
    backwardCount (.cons h γ) = backwardCount γ := by
  classical
  simp only [backwardCount, darts_cons]
  rw [List.filter_cons_of_neg]
  change ¬ (decide (¬ IsOrientedStep x y) = true)
  simpa only [decide_eq_true_eq, not_not] using hs

private theorem backwardCount_cons_of_backward {x y v : Vertex 1}
    (h : (latticeGraph 1).Adj x y) (γ : (latticeGraph 1).Walk y v)
    (hs : ¬ IsOrientedStep x y) :
    backwardCount (.cons h γ) = backwardCount γ + 1 := by
  classical
  simp only [backwardCount, darts_cons]
  rw [List.filter_cons_of_pos]
  · simp only [List.length_cons]
  · exact decide_eq_true hs

private theorem level_diff_eq_length_sub_twice_backwardCount {x v : Vertex 1}
    (γ : (latticeGraph 1).Walk x v) :
    level v - level x = (γ.length : ℤ) - 2 * (backwardCount γ : ℤ) := by
  induction γ with
  | nil => simp only [sub_self, length_nil, backwardCount, darts_nil, List.filter_nil,
      List.length_nil, Nat.cast_zero, mul_zero]
  | @cons x y v h γ ih =>
    rw [length_cons]
    by_cases hs : IsOrientedStep x y
    · rw [backwardCount_cons_of_forward h γ hs]
      have hlevel := level_of_isOrientedStep hs
      omega
    · rw [backwardCount_cons_of_backward h γ hs]
      have hlevel := level_eq_sub_one_of_backward_adj h hs
      omega

private theorem level_diff_eq_l1Dist_of_coords_le {x v : Vertex 1}
    (hxv : x.1 ≤ v.1 ∧ x.2 0 ≤ v.2 0) : level v - level x = (l1Dist x v : ℤ) := by
  rw [l1Dist_comm, l1Dist_eq, Fin.sum_univ_one, abs_of_nonneg (sub_nonneg.mpr hxv.1),
    abs_of_nonneg (sub_nonneg.mpr hxv.2)]
  unfold level
  omega

private theorem oriented_mul_length_le_walkCost {τ : ℝ} {ω : Config 1}
    (hω : ∀ e, τ ≤ (ω e : ℝ)) {x v : Vertex 1} (γ : (latticeGraph 1).Walk x v) :
    τ * (γ.length : ℝ) ≤ (walkCost ω γ : ℝ) := by
  induction γ with
  | nil =>
    simp only [length_nil, Nat.cast_zero, mul_zero]
    exact NNReal.zero_le_coe
  | @cons x y v h γ ih =>
    rw [length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons, NNReal.coe_add, mul_add, mul_one]
    rw [add_comm (τ * (γ.length : ℝ))]
    exact add_le_add (hω ⟨s(x, y), h⟩) ih

-- Moving the backward-step term to the right charges the surcharge only for expensive forward
-- steps.
private theorem oriented_defect_cost_budget {τ ε : ℝ} {ω : Config 1}
    (hω : ∀ e, τ ≤ (ω e : ℝ)) {x v : Vertex 1} (γ : (latticeGraph 1).Walk x v) :
    τ * (γ.length : ℝ) + ε * (defectCount (fun e => (ω e : ℝ) ≤ τ + ε) γ : ℝ) ≤
      (walkCost ω γ : ℝ) + ε * (backwardCount γ : ℝ) := by
  induction γ with
  | nil =>
    simp only [length_nil, defectCount_nil, backwardCount, darts_nil, List.filter_nil,
      List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact NNReal.zero_le_coe
  | @cons x y v h γ ih =>
    let good : Edge 1 → Prop := fun e => (ω e : ℝ) ≤ τ + ε
    let e : Edge 1 := ⟨s(x, y), h⟩
    have hweight := hω e
    change τ * ((.cons h γ : (latticeGraph 1).Walk x v).length : ℝ) +
      ε * (defectCount good (.cons h γ) : ℝ) ≤
        (walkCost ω (.cons h γ) : ℝ) + ε * (backwardCount (.cons h γ) : ℝ)
    rw [length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons, NNReal.coe_add]
    change τ * ((γ.length : ℝ) + 1) + ε * (defectCount good (.cons h γ) : ℝ) ≤
      (ω e : ℝ) + (walkCost ω γ : ℝ) + ε * (backwardCount (.cons h γ) : ℝ)
    by_cases hs : IsOrientedStep x y
    · rw [backwardCount_cons_of_forward h γ hs]
      by_cases hg : good e
      · rw [defectCount_cons_of_good good h γ ⟨hs, hg⟩]
        linarith only [ih, hweight]
      · rw [defectCount_cons_of_defect good h γ (fun hgood => hg hgood.2),
          Nat.cast_add, Nat.cast_one]
        have hhigh : τ + ε < (ω e : ℝ) := lt_of_not_ge hg
        linarith only [ih, hhigh]
    · rw [backwardCount_cons_of_backward h γ hs,
        defectCount_cons_of_defect good h γ (fun hgood => hs hgood.1),
        Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      linarith only [ih, hweight]

/-- A low-cost walk heading northeast has a bounded number of defects. -/
theorem defectCount_le_of_walkCost_le {τ ε δ : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (_hδ : 0 ≤ δ)
    {ω : Config 1} (hω : ∀ e, τ ≤ (ω e : ℝ)) {x v : Vertex 1} (hxv : x.1 ≤ v.1 ∧ x.2 0 ≤ v.2 0)
    (γ : (latticeGraph 1).Walk x v)
    (hcost : (walkCost ω γ : ℝ) ≤ (τ + δ) * (l1Dist x v : ℝ)) :
    (defectCount (fun e => (ω e : ℝ) ≤ τ + ε) γ : ℝ) ≤
      δ * (1 / (2 * τ) + 1 / ε) * (l1Dist x v : ℝ) := by
  have hbalance := level_diff_eq_length_sub_twice_backwardCount γ
  rw [level_diff_eq_l1Dist_of_coords_le hxv] at hbalance
  have hlength_nat : 2 * backwardCount γ + l1Dist x v = γ.length := by omega
  have hlength : 2 * (backwardCount γ : ℝ) + (l1Dist x v : ℝ) = (γ.length : ℝ) := by
    exact_mod_cast hlength_nat
  have hbase := oriented_mul_length_le_walkCost hω γ
  have hbudget := oriented_defect_cost_budget (ε := ε) hω γ
  have hback : (backwardCount γ : ℝ) ≤ δ * (l1Dist x v : ℝ) / (2 * τ) := by
    apply (le_div_iff₀ (mul_pos zero_lt_two hτ)).2
    have hlength_cost := congrArg (τ * ·) hlength
    linarith only [hlength_cost, hbase, hcost]
  have hforward : (defectCount (fun e => (ω e : ℝ) ≤ τ + ε) γ : ℝ) -
      (backwardCount γ : ℝ) ≤ δ * (l1Dist x v : ℝ) / ε := by
    apply (le_div_iff₀ hε).2
    have hdist : (l1Dist x v : ℝ) ≤ (γ.length : ℝ) := by exact_mod_cast l1Dist_le_length γ
    have hbase_dist := mul_le_mul_of_nonneg_left hdist hτ.le
    linarith only [hbudget, hcost, hbase_dist]
  calc
    _ ≤ δ * (l1Dist x v : ℝ) / (2 * τ) + δ * (l1Dist x v : ℝ) / ε :=
      by linarith only [hback, hforward]
    _ = _ := by simp only [div_eq_mul_inv]; ring

end FPPCurvature.Oriented
