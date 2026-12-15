/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.GapVisits
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.PhysicalBudget
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Sum the floors of the at most five complementary pieces in the marked interval. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice
open scoped BigOperators

/-- An absent row contributes a zero-length interval. At every gap between the ordered row
intervals the no-visit condition follows directly from containment of the visiting darts.
Adding the gap and exterior floors forces all four rows and gives their cost caps. -/
theorem hit_four_gap_caps {L d m i : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t : ℝ) (W : OptionWalk L d m i κ) (ω aux : Config 1)
    (box : Fin 4 → Set (Vertex 1)) (InSq : Vertex 1 → Prop)
    (visited : Finset (Fin 4)) (gain : Fin 4 → ℝ)
    (p q : HitOptionPosition) (a b : Fin 4 → HitOptionPosition)
    (hs : p.InSupport W) (ht : q.InSupport W) (ha : ∀ j, (a j).InSupport W)
    (hb : ∀ j, (b j).InSupport W)
    (hsq : InSq (p.vertex W)) (htq : InSq (q.vertex W)) (haq : ∀ j, InSq ((a j).vertex W))
    (hbq : ∀ j, InSq ((b j).vertex W))
    (hfirst : p.index W ≤ (a 0).index W) (hlast : (b 3).index W ≤ q.index W)
    (hrow : ∀ j, (a j).index W ≤ (b j).index W)
    (hgap₀ : (b 0).index W ≤ (a 1).index W)
    (hgap₁ : (b 1).index W ≤ (a 2).index W)
    (hgap₂ : (b 2).index W ≤ (a 3).index W)
    (hvisit : ∀ j n, HitOptionPosition.VisitsAt W (box j) n → (a j).index W ≤ n ∧ n < (b j).index W)
    (hempty : ∀ j ∉ visited, a j = b j)
    (A E B H Q before after : ℝ) (hH : 0 < H) (hA : 0 ≤ A) (hQ : 0 < Q)
    (hHlarge : 2 * E + 5 * B + 4 * A + 1 ≤ H) (hgain : ∀ j, 10 * H ≤ gain j)
    (hbefore : -E * Q ≤ before) (hafter : -E * Q ≤ after)
    (hfloor : ∀ (x y : HitOptionPosition), x.InSupport W → x.index W ≤ y.index W →
      x.NoVisitBetween W box y → InSq (x.vertex W) → InSq (y.vertex W) →
      -B * Q ≤ y.cost μ t W ω aux - x.cost μ t W ω aux)
    (hcost : ∀ j ∈ visited, (-gain j - A) * Q ≤ (b j).cost μ t W ω aux - (a j).cost μ t W ω aux)
    (hbudget : before + (q.cost μ t W ω aux - p.cost μ t W ω aux) + after ≤
      (-(∑ j, gain j) + 1) * Q) :
    visited = Finset.univ ∧
      ∀ j, (b j).cost μ t W ω aux - (a j).cost μ t W ω aux ≤ (-gain j + H) * Q := by
  let c := fun j : HitOptionPosition => j.cost μ t W ω aux
  let row := fun j : Fin 4 => c (b j) - c (a j)
  let rest := before + (c (a 0) - c p) + (c (a 1) - c (b 0)) + (c (a 2) - c (b 1)) +
    (c (a 3) - c (b 2)) + (c q - c (b 3)) + after
  have hr₀ := hrow 0
  have hr₁ := hrow 1
  have hr₂ := hrow 2
  have hr₃ := hrow 3
  have gap (x y : HitOptionPosition) (hx : x.InSupport W) (hy : y.InSupport W)
      (hxq : InSq (x.vertex W)) (hyq : InSq (y.vertex W))
      (hxy : x.index W ≤ y.index W)
      (hno : ∀ j n, x.index W ≤ n → n < y.index W → ¬ HitOptionPosition.VisitsAt W (box j) n) :
      -B * Q ≤ c y - c x :=
    hfloor x y hx hxy (HitOptionPosition.noVisitBetween_of_noVisitingDart W box x y hx hy hxy hno)
    hxq hyq
  have cases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  have hg₀ := gap p (a 0) hs (ha 0) hsq (haq 0) hfirst (by
    intro j n _hn₀ hn₁ hv
    obtain ⟨hl, _⟩ := hvisit j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl <;> omega)
  have hg₁ := gap (b 0) (a 1) (hb 0) (ha 1) (hbq 0) (haq 1) hgap₀ (by
    intro j n hn₀ hn₁ hv
    obtain ⟨hl, hh⟩ := hvisit j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl <;> omega)
  have hg₂ := gap (b 1) (a 2) (hb 1) (ha 2) (hbq 1) (haq 2) hgap₁ (by
    intro j n hn₀ hn₁ hv
    obtain ⟨hl, hh⟩ := hvisit j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl <;> omega)
  have hg₃ := gap (b 2) (a 3) (hb 2) (ha 3) (hbq 2) (haq 3) hgap₂ (by
    intro j n hn₀ hn₁ hv
    obtain ⟨hl, hh⟩ := hvisit j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl <;> omega)
  have hg₄ := gap (b 3) q (hb 3) ht (hbq 3) htq hlast (by
    intro j n hn₀ _hn₁ hv
    obtain ⟨_, hh⟩ := hvisit j n hv
    rcases cases4 j with rfl | rfl | rfl | rfl <;> omega)
  have hrest : -(2 * E + 5 * B) * Q ≤ rest := by
    dsimp only [rest]
    linarith only [hbefore, hafter, hg₀, hg₁, hg₂, hg₃, hg₄]
  have hsum : ∑ j ∈ visited, row j = ∑ j, row j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    dsimp only [row]
    rw [hempty j hj, sub_self]
  have hcostBudget : rest + ∑ j ∈ visited, row j ≤ (-(∑ j, gain j) + 1) * Q := by
    rw [hsum, Fin.sum_univ_four]
    dsimp only [rest, row]
    change before + (c q - c p) + after ≤ _ at hbudget
    linarith only [hbudget]
  exact hit_all_rows_and_physical_caps visited gain row rest A (2 * E + 5 * B) H Q
    hH hA hHlarge hQ hgain hrest hcost hcostBudget

end FPPCurvature
