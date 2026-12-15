/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.CoarseCaps
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The three joining gaps after all four row caps, and cancellation of the four row gains. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped BigOperators

/-- All three joining gaps are box-free, including the central piece across both transitions. -/
theorem hit_three_joining_gaps_box_free {L d m i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d m i κ) (box : Fin 4 → Set (Vertex 1)) (l u : Fin 4 → ℕ)
    (hu₀ : u 0 ≤ W.pre.length) (hl₁ : l 1 ≤ W.pre.length) (hu₁ : u 1 ≤ W.pre.length)
    (hl₂ : l 2 ≤ W.post.length) (hu₂ : u 2 ≤ W.post.length) (hl₃ : l 3 ≤ W.post.length)
    (hrow : ∀ j, l j ≤ u j) (ho₀ : u 0 ≤ l 1) (ho₁ : u 2 ≤ l 3)
    (hvisits : ∀ j n, HitOptionPosition.VisitsAt W (box j) n →
      (HitOptionPosition.ofRow j (l j)).index W ≤ n ∧ n < (HitOptionPosition.ofRow j (u j)).index
        W) :
    (HitOptionPosition.pre (u 0)).NoVisitBetween W box (.pre (l 1)) ∧
    (HitOptionPosition.pre (u 1)).NoVisitBetween W box (.post (l 2)) ∧
    (HitOptionPosition.post (u 2)).NoVisitBetween W box (.post (l 3)) := by
  have cases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  have h0 : (0 : Fin 4) < 2 := by decide
  have h1 : (1 : Fin 4) < 2 := by decide
  have h2 : ¬ (2 : Fin 4) < 2 := by decide
  have h3 : ¬ (3 : Fin 4) < 2 := by decide
  have hr₁ := hrow 1
  have hr₂ := hrow 2
  have hno (n : ℕ) (j : Fin 4) (hv : HitOptionPosition.VisitsAt W (box j) n) :
      (l 0 ≤ n ∧ n < u 0) ∨ (l 1 ≤ n ∧ n < u 1) ∨
      ((HitOptionPosition.post (l 2)).index W ≤ n ∧ n < (HitOptionPosition.post (u 2)).index W) ∨
      ((HitOptionPosition.post (l 3)).index W ≤ n ∧ n < (HitOptionPosition.post (u 3)).index W) :=
        by
    have hh := hvisits j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa only [HitOptionPosition.ofRow, ite_eq_left h0,
      HitOptionPosition.index] using hh)
    · exact Or.inr (Or.inl (by simpa only [HitOptionPosition.ofRow, ite_eq_left h1,
      HitOptionPosition.index] using hh))
    · exact Or.inr (Or.inr (Or.inl (by simpa only [HitOptionPosition.ofRow, ite_eq_right h2] using
      hh)))
    · exact Or.inr (Or.inr (Or.inr (by simpa only [HitOptionPosition.ofRow, ite_eq_right h3] using
      hh)))
  refine ⟨HitOptionPosition.noVisitBetween_of_noVisitingDart W box (.pre (u 0)) (.pre (l 1)) hu₀
    hl₁ ho₀ ?_,
    HitOptionPosition.noVisitBetween_of_noVisitingDart W box (.pre (u 1)) (.post (l 2)) hu₁ hl₂
      (by simp only [HitOptionPosition.index]; omega) ?_,
    HitOptionPosition.noVisitBetween_of_noVisitingDart W box (.post (u 2)) (.post (l 3)) hu₂ hl₃
      (by simp only [HitOptionPosition.index]; omega) ?_⟩
  all_goals
    intro j n hlo hhi hv
    have hh := hno n j hv
    simp only [HitOptionPosition.index] at hlo hhi hh
    rcases hh with h | h | h | h <;> omega

/-- With the refined floors, the cost of each joining gap is bounded by the residual budget.
Only the endpoint bounds and the channel offsets enter the coefficient of the scale. -/
theorem hit_three_joining_gaps_caps {L d : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) {i : ℕ}
    (W : OptionWalk L d pr.m i κ) (ω aux : Config 1)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (hy : W.y₀ ∈ pr.grp J) (l u : Fin 4 → ℕ)
    (ha : ∀ j, l j ≤ u j) (ho₀ : u 0 ≤ l 1) (ho₁ : u 2 ≤ l 3)
    (S : Fin 4 → ℝ) (Q A E M c₀ : ℝ)
    (hbudget : optionValue μ t L d pr J ω aux W ≤ ((M + (-(∑ j, S j) + 1) * Q : ℝ) : EReal))
    (hrow : ∀ j, (-S j - A) * Q ≤
      (HitOptionPosition.ofRow j (u j)).cost μ t W ω aux - (HitOptionPosition.ofRow j (l j)).cost μ
      t W ω aux)
    (hpre : -E * Q ≤ optPrefix μ t L d pr J ω W (l 0) - M + c₀)
    (hpost : -E * Q ≤ optSuffix μ t L d pr ω W (u 3) - c₀)
    (hgap₀ : -E * Q ≤ (HitOptionPosition.pre (l 1)).cost μ t W ω aux -
      (HitOptionPosition.pre (u 0)).cost μ t W ω aux)
    (hgap₁ : -E * Q ≤ (HitOptionPosition.post (l 2)).cost μ t W ω aux -
      (HitOptionPosition.pre (u 1)).cost μ t W ω aux)
    (hgap₂ : -E * Q ≤ (HitOptionPosition.post (l 3)).cost μ t W ω aux -
      (HitOptionPosition.post (u 2)).cost μ t W ω aux) :
    segmentReduced μ t ω W.pre (u 0) (l 1) ≤ (1 + 4 * A + 4 * E) * Q ∧
    kernelCost μ t ω (W.pre.drop (u 1)) + kernelCost μ t (κ.field L t d i ω aux) W.mid +
      kernelCost μ t ω (W.post.take (l 2)) ≤ (1 + 4 * A + 4 * E) * Q ∧
    segmentReduced μ t ω W.post (u 2) (l 3) ≤ (1 + 4 * A + 4 * E) * Q := by
  have h0 : (0 : Fin 4) < 2 := by decide
  have h1 : (1 : Fin 4) < 2 := by decide
  have h2 : ¬ (2 : Fin 4) < 2 := by decide
  have h3 : ¬ (3 : Fin 4) < 2 := by decide
  have hr₀ := hrow 0
  have hr₁ := hrow 1
  have hr₂ := hrow 2
  have hr₃ := hrow 3
  simp only [HitOptionPosition.ofRow, ite_eq_left h0] at hr₀
  simp only [HitOptionPosition.ofRow, ite_eq_left h1] at hr₁
  simp only [HitOptionPosition.ofRow, ite_eq_right h2] at hr₂
  simp only [HitOptionPosition.ofRow, ite_eq_right h3] at hr₃
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ (ha 0)).1] at hr₀
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ (ha 1)).1] at hr₁
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ (ha 2)).2.2] at hr₂
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ (ha 3)).2.2] at hr₃
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ ho₀).1] at hgap₀
  rw [(HitOptionPosition.cost_sub_across_pieces μ t W ω aux (u 1) (l 2)).2.2] at hgap₁
  rw [(HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent _ _ ho₁).2.2] at hgap₂
  rw [hit_option_row_budget μ t L d htangent pr J ω aux W hy
    (ha 0) ho₀ (ha 1) (ha 2) ho₁ (ha 3), EReal.coe_le_coe_iff, Fin.sum_univ_four] at hbudget
  have hpre' : -E * Q ≤ (optPrefix μ t L d pr J ω W (l 0) + c₀) - M := by linarith only [hpre]
  exact hit_gap_upper_of_row_budget hr₀ hr₁ hr₂ hr₃ hpre' hpost hgap₀ hgap₁ hgap₂
    (by linarith only [hbudget])

end FPPCurvature
