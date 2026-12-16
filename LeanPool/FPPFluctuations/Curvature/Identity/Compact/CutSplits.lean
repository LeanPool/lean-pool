/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.Linarith

/-! Splitting near-minimizers at two cuts and replacing a cut portion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Two ordered transitions split a layered walk into three consecutive pieces. -/
theorem compact_two_cut_split {L : ℕ} (hL : 1 ≤ L) {i j k l : ℤ}
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) {x y : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i x) (cutSite L l y)) (hπ : IsLayeredWalk L i l π) :
    ∃ (p : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j (walkCutHeight L j π)))
      (q : (latticeGraph 1).Walk (cutSite L j (walkCutHeight L j π))
        (cutSite L k (walkCutHeight L k π)))
      (r : (latticeGraph 1).Walk (cutSite L k (walkCutHeight L k π)) (cutSite L l y)),
      π = (p.append q).append r ∧ IsLayeredWalk L i j p ∧
        IsLayeredWalk L j k q ∧ IsLayeredWalk L k l r := by
  obtain ⟨pq, r, hr, hpq, hrl⟩ := exists_append_walkCutHeight hL (hij.trans hjk) hkl π hπ
  obtain ⟨p, q, hh, hp, hq⟩ := exists_append_walkCutHeight hL hij hjk pq hpq
  have he : walkCutHeight L j π = walkCutHeight L j pq := by
    conv_lhs => rw [hr, hh, ← Walk.append_assoc]
    exact walkCutHeight_eq_of_append hL _ _ hp (hq.append hjk hkl hrl)
  rw [he]
  refine ⟨p, q, r, ?_, hp, hq, hrl⟩
  conv_lhs => rw [hr, hh]

/-- Every cut portion of a walk within tolerance of its infimum has the same tolerance. -/
theorem compact_cut_portion_upper {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {i j k l : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    {x y z w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j y))
    (q : (latticeGraph 1).Walk (cutSite L j y) (cutSite L k z))
    (r : (latticeGraph 1).Walk (cutSite L k z) (cutSite L l w))
    (hp : IsLayeredWalk L i j p) (hr : IsLayeredWalk L k l r)
    {S Sq b : ℝ} (hS : cutReduced μ t L ω i l x w = (S : EReal))
    (hSq : cutReduced μ t L ω j k y z = (Sq : EReal))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω ((p.append q).append r) ≤ S + b) :
    reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ Sq + b := by
  by_contra! h
  let δ := (reducedCost μ t (deriv (slopeCost μ) t) ω q - (Sq + b)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨q', hq', hqcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hSq hδ
  have hfull := compact_cutReduced_le_walk μ t ω ((p.append q').append r)
    ((hp.append hij hjk hq').append (hij.trans hjk) hkl hr)
  rw [hS, EReal.coe_le_coe_iff, reducedCost_append, reducedCost_append] at hfull
  rw [reducedCost_append, reducedCost_append] at hcost
  dsimp [δ] at hqcost
  linarith only [h, hfull, hcost, hqcost]

/-- Attaching the same remaining portion to a replacement compares the two full cut costs. -/
theorem compact_replace_prefix {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    {x x' y z : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j y))
    (q : (latticeGraph 1).Walk (cutSite L j y) (cutSite L k z))
    (hq : IsLayeredWalk L j k q)
    {S S' P' b : ℝ} (hS' : cutReduced μ t L ω i k x' z = (S' : EReal))
    (hP' : cutReduced μ t L ω i j x' y = (P' : EReal))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω (p.append q) ≤ S + b) :
    S' - S ≤ P' - reducedCost μ t (deriv (slopeCost μ) t) ω p + b := by
  by_contra! h
  let δ := ((S' - S) - (P' - reducedCost μ t (deriv (slopeCost μ) t) ω p + b)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨p', hp', hpcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hP' hδ
  have hfull := compact_cutReduced_le_walk μ t ω (p'.append q) (hp'.append hij hjk hq)
  rw [hS', EReal.coe_le_coe_iff, reducedCost_append] at hfull
  rw [reducedCost_append] at hcost
  dsimp [δ] at hpcost
  linarith only [h, hfull, hcost, hpcost]

/-- The suffix version uses the original prefix as the competitor's first part. -/
theorem compact_replace_suffix {μ : PtNorm 1} {t : ℝ} {ω : Config 1}
    {L : ℕ} {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k)
    {x y z z' : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i x) (cutSite L j y))
    (q : (latticeGraph 1).Walk (cutSite L j y) (cutSite L k z))
    (hp : IsLayeredWalk L i j p)
    {S S' Q' b : ℝ} (hS' : cutReduced μ t L ω i k x z' = (S' : EReal))
    (hQ' : cutReduced μ t L ω j k y z' = (Q' : EReal))
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω (p.append q) ≤ S + b) :
    S' - S ≤ Q' - reducedCost μ t (deriv (slopeCost μ) t) ω q + b := by
  by_contra! h
  let δ := ((S' - S) - (Q' - reducedCost μ t (deriv (slopeCost μ) t) ω q + b)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨q', hq', hqcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hQ' hδ
  have hfull := compact_cutReduced_le_walk μ t ω (p.append q') (hp.append hij hjk hq')
  rw [hS', EReal.coe_le_coe_iff, reducedCost_append] at hfull
  rw [reducedCost_append] at hcost
  dsimp [δ] at hqcost
  linarith only [h, hfull, hcost, hqcost]

end FPPCurvature
