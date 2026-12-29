/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The band test depends only on the edge weights in the wider band. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP SimpleGraph Set

private theorem approach_segment_edges {L : ℕ} {i j : ℤ} {R : Set (Vertex 1)}
    {u v : Vertex 1} {π : (latticeGraph 1).Walk u v} (hπ : IsSegmentIn L i j R π) :
    walkEdgeSet π ⊆ regionEdges L i j R := by
  intro e he
  change e.val ∈ π.darts.map Dart.edge at he
  obtain ⟨d, hd, he⟩ := List.mem_map.mp he
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext he
  obtain ⟨hn, hlo, hhi⟩ := hedge ▸ hπ.1.1 d hd
  refine ⟨hn, hlo, hhi, fun x hx => hπ.2 x ?_⟩
  exact Walk.mem_support_of_mem_edges (List.mem_map.mpr ⟨d, hd, he⟩) hx

private theorem approach_bandRegion_one_subset_three (μ : PtNorm 1) (t : ℝ)
    (L ρ b : ℕ) (κ y : ℤ) :
    bandRegion μ t L ρ b κ y 1 ⊆ bandRegion μ t L ρ b κ y 3 := by
  intro x hx
  obtain ⟨hlo, hhi, hw⟩ := hx
  have hscale : 0 ≤ scaleW μ (ρ * L) t := sq_nonneg _
  exact ⟨hlo, hhi, hw.trans (mul_le_mul_of_nonneg_right (by norm_num) hscale)⟩

private theorem approach_makeGood_transfer (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h Hmax M₀ : ℝ) (ω ω' : Config 1)
    (hω : ∀ e ∈ bandEdges μ t L ρ b κ y 3, ω e = ω' e)
    (hgood : MakeGood μ t L ρ b κ y h Hmax M₀ ω) :
    MakeGood μ t L ρ b κ y h Hmax M₀ ω' := by
  have hcost {u v : Vertex 1} {π : (latticeGraph 1).Walk u v}
      (hπ : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) π) :
      reducedCost μ t (deriv (slopeCost μ) t) ω π =
        reducedCost μ t (deriv (slopeCost μ) t) ω' π := by
    have hc : walkCost ω π = walkCost ω' π :=
      walkCost_congr ω π fun e he => hω e (approach_segment_edges hπ he)
    simp only [reducedCost, hc]
  obtain ⟨⟨⟨u, v, p, hp, hs⟩, hupper⟩, hdisjoint, hcross⟩ := hgood
  refine ⟨⟨⟨u, v, p, hp, ?_⟩, ?_⟩, ?_, ?_⟩
  · have hp' : IsSegmentIn L κ (κ + b) (bandRegion μ t L ρ b κ y 3) p :=
      ⟨hp.1, fun x hx => approach_bandRegion_one_subset_three μ t L ρ b κ y (hp.2 x hx)⟩
    rwa [← hcost hp']
  · intro x z π hπ
    rw [← hcost hπ]
    exact hupper x z π hπ
  · rintro ⟨x, z, x', z', π, π', hπ, hπ', hd, hs, hs'⟩
    apply hdisjoint
    exact ⟨x, z, x', z', π, π', hπ, hπ', hd, hcost hπ ▸ hs, hcost hπ' ▸ hs'⟩
  · intro x z π hπ hends
    rw [← hcost hπ]
    exact hcross x z π hπ hends

theorem isDeterminedOutside_makeGood (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ)
    (h Hmax M₀ : ℝ) :
    IsDeterminedOutside (bandEdges μ t L ρ b κ y 3)ᶜ {ω | MakeGood μ t L ρ b κ y h Hmax M₀ ω} := by
  intro ω ω' he
  have hω : ∀ e ∈ bandEdges μ t L ρ b κ y 3, ω e = ω' e :=
    fun e h => he e (fun hc => hc h)
  exact ⟨approach_makeGood_transfer μ t L ρ b κ y h Hmax M₀ ω ω' hω,
    approach_makeGood_transfer μ t L ρ b κ y h Hmax M₀ ω' ω (fun e h => (hω e h).symm)⟩

end FPPCurvature
