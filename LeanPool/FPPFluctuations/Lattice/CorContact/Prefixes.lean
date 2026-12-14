/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorContact.Costs
import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Strict types persist on minimizing prefixes and order their starts. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corArrival_lt_corArrival_of_mem_support (k N : ℤ) (ω : Config 1)
    {I J : Finset ℤ} (G H : ℤ → ℝ) (c d : ℝ) {i : ℤ} (hi : i ∈ I) {x : Vertex 1}
    (γ : (latticeGraph 1).Walk (corVtx k 0 i) x) (hγ : corWalkIn (corStripEdges k 0 N) γ)
    (hmin : ((G i + c : ℝ) : EReal) + ((walkCost ω γ : ℝ≥0∞) : EReal) = corArrival k N (↑I) G c ω x)
    (hx : corArrival k N (↑I) G c ω x < corArrival k N (↑J) H d ω x)
    {y : Vertex 1} (hy : y ∈ γ.support) : corArrival k N (↑I) G c ω y < corArrival k N (↑J) H d ω y
      := by
  classical
  by_contra! h
  let pre := γ.takeUntil y hy
  let post := γ.dropUntil y hy
  have hpre : corWalkIn (corStripEdges k 0 N) pre := fun d hd =>
    hγ d (γ.darts_takeUntil_subset_darts hy hd)
  have hpost : corWalkIn (corStripEdges k 0 N) post := fun d hd =>
    hγ d (γ.darts_dropUntil_subset_darts hy hd)
  have hcost : walkCost ω pre + walkCost ω post = walkCost ω γ := by
    rw [← walkCost_append]
    exact congrArg (walkCost ω) (γ.take_spec hy)
  refine hx.not_ge ?_
  calc
    corArrival k N (↑J) H d ω x ≤ corArrival k N (↑J) H d ω y + (corTime k 0 N ω y x : EReal) :=
      corArrival_le_add _ _ _ _ _ _ _ _
    _ ≤ corArrival k N (↑I) G c ω y + ((walkCost ω post : ℝ≥0∞) : EReal) :=
      add_le_add h (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hpost))
    _ ≤ ((G i + c : ℝ) : EReal) + ((walkCost ω pre : ℝ≥0∞) : EReal) +
        ((walkCost ω post : ℝ≥0∞) : EReal) :=
      add_le_add_left ((corArrival_le_offer k N ω G c hi y).trans
        (add_le_add_right
          (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hpre)) _)) _
    _ = _ := by rw [add_assoc, ← EReal.coe_ennreal_add, ← ENNReal.coe_add, hcost, hmin]


private theorem cor_contact_start_time_self (k N : ℤ) (ω : Config 1) (i : ℤ) :
    corTime k 0 N ω (corVtx k 0 i) (corVtx k 0 i) = 0 :=
  le_antisymm ((corTimeIn_le_walkCost ω (corWalkIn.nil _ _)).trans_eq (by simp [walkCost])) bot_le

theorem corOrderedOffers_lt_of_strict_starts {k N : ℤ} {S T : Finset ℤ}
    {G H : ℤ → ℝ} {w c : ℝ} (hST : corOrderedOffers S T G H w) (ω : Config 1)
    {i j : ℤ} (hi : i ∈ S) (hj : j ∈ T)
    (h₁ : corArrival k N (↑S) G 0 ω (corVtx k 0 i) <
      corArrival k N (↑T) H c ω (corVtx k 0 i))
    (h₂ : corArrival k N (↑T) H c ω (corVtx k 0 j) <
      corArrival k N (↑S) G 0 ω (corVtx k 0 j))
    (hGi : corArrival k N (↑S) G 0 ω (corVtx k 0 i) = (G i : EReal))
    (hHj : corArrival k N (↑T) H c ω (corVtx k 0 j) = ((H j + c : ℝ) : EReal)) : i < j := by
  rcases hST with ⟨_, _, _, _, rfl, _, _, hmono⟩ | ⟨s, t, hst, rfl, rfl⟩
  · have h₁' := h₁.trans_le (corArrival_le_offer k N ω H c hi (corVtx k 0 i))
    have h₂' := h₂.trans_le (corArrival_le_offer k N ω G 0 hj (corVtx k 0 j))
    rw [hGi, cor_contact_start_time_self, EReal.coe_ennreal_zero, add_zero,
      EReal.coe_lt_coe_iff] at h₁'
    rw [hHj, cor_contact_start_time_self, EReal.coe_ennreal_zero, add_zero, add_zero,
      EReal.coe_lt_coe_iff] at h₂'
    exact (hmono.lt_iff_lt hi hj).mp (by linarith only [h₁', h₂'])
  · rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]
    exact hst

theorem corArrival_eq_start_offer_of_eq_walkCost {k N : ℤ} (ω : Config 1)
    {I : Finset ℤ} (G : ℤ → ℝ) (c : ℝ) {i : ℤ} (hi : i ∈ I) {x : Vertex 1}
    (γ : (latticeGraph 1).Walk (corVtx k 0 i) x) (hγ : corWalkIn (corStripEdges k 0 N) γ)
    (hm : ((G i + c : ℝ) : EReal) + (walkCost ω γ : EReal) =
      corArrival k N (↑I) G c ω x) :
    corArrival k N (↑I) G c ω (corVtx k 0 i) = ((G i + c : ℝ) : EReal) := by
  have ht := corArrival_le_offer k N ω G c hi (corVtx k 0 i)
  rw [cor_contact_start_time_self, EReal.coe_ennreal_zero, add_zero] at ht
  apply le_antisymm ht
  have ha := corArrival_le_add k N ω I G c (corVtx k 0 i) x
  have hd := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (corTimeIn_le_walkCost ω hγ)
  have hc := ha.trans (add_le_add_right hd (corArrival k N (↑I) G c ω (corVtx k 0 i)))
  rw [← hm, EReal.coe_nnreal_eq_coe_real] at hc
  by_contra! h
  exact (not_lt_of_ge hc)
    (EReal.add_lt_add_right_coe h _)

end FPPLattice
