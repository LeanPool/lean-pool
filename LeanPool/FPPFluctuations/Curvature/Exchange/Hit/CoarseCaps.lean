/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.SelectRows
public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ExtremalCosts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.FourGapBudget
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Force every row and bound the cost of each interval with the coarse exterior and gap floors. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped BigOperators

/-- Subtract the exterior costs at the extremal marks. Between the marks, the row floors and the
floors of the box-free gaps force a nonempty interval in each row, with the cap from pl:4819. -/
theorem hit_row_caps_at_marks {L d : ℕ} {κ : OptionKind}
    (μ : PtNorm 1) (t r ε H : ℝ) (pr : LayerProblem) (o : Site) (s : ℕ)
    (hL : (L : ℝ) ≠ 0) (hs : 0 < s) (hr : r = 2 * s * L)
    (J : Cls) (W : OptionWalk L d pr.m o.1 κ) (ω aux : Config 1)
    (hy : W.y₀ ∈ pr.grp J)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v)
    (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
    (hbox : ∀ j, edgesWithin L (box j) ⊆
      layerBand L (rowCut L r o j) (rowCut L r o j + rowLayers L r j))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (hrows : RowsPrescribed μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω)
    (central InSq : Vertex 1 → Prop)
    (hmark : (∃ j, VisitsBox L (box j) W.pre ∨ VisitsBox L (box j) W.mid ∨ VisitsBox L (box j)
    W.post) ∨
      ∃ v, (v ∈ W.pre.support ∨ v ∈ W.mid.support ∨ v ∈ W.post.support) ∧ central v)
    (hsq : ∀ p : HitOptionPosition, p.IsMarked W box central → InSq (p.vertex W))
    (A E B M c₀ : ℝ) (hH : 0 < H) (hA : 0 ≤ A) (hQ : 0 < scaleR μ r t)
    (hlarge : 2 * E + 5 * B + 4 * A + 1 ≤ H) (hgain : ∀ j, 10 * H ≤ S j)
    (hX₁ : ∀ l : Fin 2, -A ≤ -x₁ (clsOf l) / scaleR μ r t - ε)
    (hX₂ : ∀ l : Fin 2, -A ≤ x₂ (clsOf l) / scaleR μ r t - ε)
    (hZ₃ : -A ≤ z₃ / scaleR μ r t - ε)
    (hZ₄ : -A ≤ -z₄ / scaleR μ r t - ε)
    (hExterior : ∀ p q : HitOptionPosition, p.IsMarked W box central → q.IsMarked W box central →
      (∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) →
      -E * scaleR μ r t ≤ pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
        p.cost μ t W ω aux - M + c₀ ∧
      -E * scaleR μ r t ≤ HitOptionPosition.totalCost μ t W ω aux - q.cost μ t W ω aux -
        (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀)
    (hgap : ∀ p q : HitOptionPosition, p.InSupport W → p.index W ≤ q.index W → p.NoVisitBetween W
    box q →
      InSq (p.vertex W) → InSq (q.vertex W) →
      -B * scaleR μ r t ≤ q.cost μ t W ω aux - p.cost μ t W ω aux)
    (hcomp : optionValue μ t L d pr J ω aux W ≤
      ((M + (-(∑ j, S j) + 1) * scaleR μ r t : ℝ) : EReal)) :
    ∃ (p q : HitOptionPosition) (l u : Fin 4 → ℕ),
      p.IsMarked W box central ∧ q.IsMarked W box central ∧
      (∀ n, hitOptionMark W box central n → p.index W ≤ n ∧ n ≤ q.index W) ∧
      (∀ j n, HitOptionPosition.VisitsAt W (box j) n →
        (HitOptionPosition.ofRow j (l j)).index W ≤ n ∧ n < (HitOptionPosition.ofRow j (u j)).index
        W) ∧
      (∀ j, p.index W ≤ (HitOptionPosition.ofRow j (l j)).index W ∧
        (HitOptionPosition.ofRow j (u j)).index W ≤ q.index W) ∧
      (∀ j, (-S j - A) * scaleR μ r t ≤ (HitOptionPosition.ofRow j (u j)).cost μ t W ω aux -
        (HitOptionPosition.ofRow j (l j)).cost μ t W ω aux) ∧
      u 0 ≤ l 1 ∧ u 2 ≤ l 3 ∧ ∀ j, l j < u j ∧
      if j < 2 then HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r j)
        W.pre (l j) (u j) ∧ segmentReduced μ t ω W.pre (l j) (u j) ≤ (-S j + H) * scaleR μ r t
      else HitVisitInterval L (box j) (rowCut L r o j) (rowCut L r o j + rowLayers L r j)
        W.post (l j) (u j) ∧ segmentReduced μ t ω W.post (l j) (u j) ≤ (-S j + H) * scaleR μ r t :=
        by
  obtain ⟨a₀, b₃, ha₀, hb₃, _, hext⟩ := hit_option_first_last_marks W box central hmark
  obtain ⟨p, hp, hpmark⟩ := HitOptionPosition.exists_position_of_mark W box central ha₀
  obtain ⟨q, hq, hqmark⟩ := HitOptionPosition.exists_position_of_mark W box central hb₃
  have hext' n (hn : hitOptionMark W box central n) : p.index W ≤ n ∧ n ≤ q.index W := by
    rw [hp, hq]
    exact hext n hn
  obtain ⟨V, a, b, l, u, hrow, hempty, hmarked, hspan, hnext, hvisits⟩ :=
    HitOptionPosition.select_row_intervals o r s hL hs hr W box central hbox p q hpmark hqmark hext'
  let before := pr.price J W.y₀ + (pr.q - deriv (slopeCost μ) t) * (W.y₀ : ℝ) +
    p.cost μ t W ω aux - M + c₀
  let after := HitOptionPosition.totalCost μ t W ω aux - q.cost μ t W ω aux -
    (pr.q - deriv (slopeCost μ) t) * (W.y₃ : ℝ) - c₀
  have hbudget : before + (q.cost μ t W ω aux - p.cost μ t W ω aux) + after ≤
      (-(∑ j, S j) + 1) * scaleR μ r t := by
    rw [HitOptionPosition.hit_optionValue_coe μ t J ω aux W hy, EReal.coe_le_coe_iff] at hcomp
    dsimp only [before, after, HitOptionPosition.totalCost]
    linarith only [hcomp]
  obtain ⟨hBefore, hAfter⟩ := hExterior p q hpmark hqmark hext'
  have cases4 (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  have hfloor (j : Fin 4) (hj : j ∈ V) :
      (-S j - A) * scaleR μ r t ≤ (b j).cost μ t W ω aux - (a j).cost μ t W ω aux := by
    obtain ⟨ha, hb, hlt, hw⟩ := hrow j hj
    have hc := HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent (l j) (u j) hlt.le
    obtain ⟨hr₀, hr₁, hr₂, hr₃⟩ := hrows
    have hHA : -A ≤ H := by linarith only [hH, hA]
    rw [ha, hb]
    rcases cases4 j with rfl | rfl | rfl | rfl
    · have h0 : (0 : Fin 4) < 2 := by decide
      rw [ite_eq_left h0] at hw
      simp only [HitOptionPosition.ofRow, ite_eq_left h0]
      rw [hc.1]
      exact HitVisitInterval.cost_floor μ t r 1 (S 0) H ε L _ _ _ _ _ _ ω hr₀ hQ hHA hX₁ W.pre
        hw hlt
    · have h1 : (1 : Fin 4) < 2 := by decide
      rw [ite_eq_left h1] at hw
      simp only [HitOptionPosition.ofRow, ite_eq_left h1]
      rw [hc.1]
      exact HitVisitInterval.cost_floor μ t r (1 / 2) (S 1) H ε L _ _ _ _ _ _ ω hr₁ hQ hHA hX₂ W.pre
        hw hlt
    · have h2 : ¬ (2 : Fin 4) < 2 := by decide
      rw [ite_eq_right h2] at hw
      simp only [HitOptionPosition.ofRow, ite_eq_right h2]
      rw [hc.2.2]
      exact HitVisitInterval.cost_floor μ t r (1 / 2) (S 2) H ε L _ _ _ _ _ _ ω hr₂ hQ hHA
        (fun _ => hZ₃) W.post hw hlt
    · have h3 : ¬ (3 : Fin 4) < 2 := by decide
      rw [ite_eq_right h3] at hw
      simp only [HitOptionPosition.ofRow, ite_eq_right h3]
      rw [hc.2.2]
      exact HitVisitInterval.cost_floor μ t r 1 (S 3) H ε L _ _ _ _ _ _ ω hr₃ hQ hHA
        (fun _ => hZ₄) W.post hw hlt
  obtain ⟨hV, hcap⟩ := hit_four_gap_caps μ t W ω aux box InSq V S p q a b
    (HitOptionPosition.inSupport_of_marked W box central p hpmark)
    (HitOptionPosition.inSupport_of_marked W box central q hqmark)
    (fun j => HitOptionPosition.inSupport_of_marked W box central (a j) (hmarked j).1)
    (fun j => HitOptionPosition.inSupport_of_marked W box central (b j) (hmarked j).2)
    (hsq p hpmark) (hsq q hqmark) (fun j => hsq _ (hmarked j).1) (fun j => hsq _ (hmarked j).2)
    (hspan 0).1 (hspan 3).2.2 (fun j => (hspan j).2.1)
    (hnext 0 1 rfl) (hnext 1 2 rfl) (hnext 2 3 rfl) hvisits hempty A E B H _ before after
    hH hA hQ hlarge hgain hBefore hAfter hgap hfloor hbudget
  have hmem j : j ∈ V := hV ▸ Finset.mem_univ j
  have ho₀ := hnext 0 1 rfl
  have ho₁ := hnext 2 3 rfl
  have h0 : (0 : Fin 4) < 2 := by decide
  have h1 : (1 : Fin 4) < 2 := by decide
  have h2 : ¬ (2 : Fin 4) < 2 := by decide
  have h3 : ¬ (3 : Fin 4) < 2 := by decide
  rw [(hrow 0 (hmem 0)).2.1, (hrow 1 (hmem 1)).1] at ho₀
  simp only [HitOptionPosition.ofRow, ite_eq_left h0, ite_eq_left h1, HitOptionPosition.index]
    at ho₀
  rw [(hrow 2 (hmem 2)).2.1, (hrow 3 (hmem 3)).1] at ho₁
  simp only [HitOptionPosition.ofRow, ite_eq_right h2, ite_eq_right h3, HitOptionPosition.index,
    Nat.add_le_add_iff_left] at ho₁
  have start_eq j := (hrow j (hmem j)).1
  have end_eq j := (hrow j (hmem j)).2.1
  refine ⟨p, q, l, u, hpmark, hqmark, hext', ?_, ?_, ?_, ho₀, ho₁, fun j => ?_⟩
  · intro j n hn
    rw [← start_eq j, ← end_eq j]
    exact hvisits j n hn
  · intro j
    rw [← start_eq j, ← end_eq j]
    exact ⟨(hspan j).1, (hspan j).2.2⟩
  · intro j
    rw [← start_eq j, ← end_eq j]
    exact hfloor j (hmem j)
  · obtain ⟨ha, hb, hlt, hw⟩ := hrow j (hmem j)
    have hc := HitOptionPosition.cost_sub_same_piece μ t W ω aux htangent (l j) (u j) hlt.le
    have hh := hcap j
    rw [ha, hb] at hh
    refine ⟨hlt, ?_⟩
    by_cases hj : j < 2
    · simp only [HitOptionPosition.ofRow, ite_eq_left hj] at hh
      rw [hc.1] at hh
      rw [ite_eq_left hj] at hw ⊢
      exact ⟨hw, hh⟩
    · simp only [HitOptionPosition.ofRow, ite_eq_right hj] at hh
      rw [hc.2.2] at hh
      rw [ite_eq_right hj] at hw ⊢
      exact ⟨hw, hh⟩

end FPPCurvature
