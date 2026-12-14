/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.EndpointRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cost of replacing a short cut-to-cut piece at an endpoint. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The cut tests bound the replacement cost minus the cost of the old piece. -/
theorem compact_replacement_cost_gap
    {μ : PtNorm 1} {t r H c u ε T K CP p γ A : ℝ} {L : ℕ} {a b : ℤ}
    {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ}
    (hL : 2 ≤ L) (hr : 0 < r) (hQ : 0 < scaleR μ r t)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hK : 0 ≤ K) (hCP : 0 ≤ CP)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hγp : γ * p ≤ 1 / 20)
    (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    {i j y w y' w' : ℤ} (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b)
    (π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w)) (hπ : IsLayeredWalk L i j π) :
    let l := ((j : ℝ) - i) * L
    let x := l / r
    let old := lineOffset t 0 (cutSite L j w - cutSite L i y)
    let new := lineOffset t 0 (cutSite L j w' - cutSite L i y')
    l ≤ H * r → l ≤ r → 0 < scaleR μ l t →
    scaleR μ l t ≤ K * x ^ (1 / 10 : ℝ) * scaleR μ r t →
    (∀ v : ℝ, 0 ≤ profileK μ t l v ∧
      profileK μ t l v ≤ CP * (1 + |v| / scaleW μ l t) ^ p * scaleR μ l t) →
    E l (cutSite L i y) (cutSite L j w) ≤ T * (1 + 1 / x) ^ γ * scaleR μ l t →
    E l (cutSite L i y') (cutSite L j w') ≤ T * (1 + 1 / x) ^ γ * scaleR μ l t →
    |new| ≤ u * l →
    |old| / scaleW μ l t ≤ A * (1 + 1 / x) ^ γ →
    |new - old| ≤ scaleW μ l t →
    ∃ S' : ℝ, cutReduced μ t L ω i j y' w' = (S' : EReal) ∧
      S' - reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
        (((1 + ε) * CP * (2 + A) ^ p + 2 * T) * K * (2 : ℝ) ^ (γ * p)) *
          x ^ (1 / 20 : ℝ) * scaleR μ r t := by
  dsimp only
  intro hlH hlr hq hscale hProfile hE hE' hnew hspeed hmove
  let l := ((j : ℝ) - i) * L
  let x := l / r
  let old := lineOffset t 0 (cutSite L j w - cutSite L i y)
  let new := lineOffset t 0 (cutSite L j w' - cutSite L i y')
  let err := T * (1 + 1 / x) ^ γ * scaleR μ l t
  have hlpos : 0 < l := mul_pos (sub_pos.mpr (by exact_mod_cast hij)) (by positivity)
  have hx : 0 < x := div_pos hlpos hr
  have hx' : x ≤ 1 := (div_le_one hr).mpr hlr
  have hW : 0 < scaleW μ l t := sq_pos_of_pos hq
  let S' := (layeredTime L i j ω y' w').toReal -
    tangentLine μ t (deriv (slopeCost μ) t) (cutSite L j w' - cutSite L i y')
  have hS' : cutReduced μ t L ω i j y' w' = (S' : EReal) :=
    compact_cutReduced_eq_real hL hij μ t ω y' w'
  have hcost₁ := (htest.2.1 i j hai hij hjb hlH y w).trans (compact_cutReduced_le_walk μ t ω π hπ)
  have hcost₂ := htest.2.2 i j hai hij hjb hlH y' w' hnew
  rw [EReal.coe_le_coe_iff] at hcost₁
  rw [hS', EReal.coe_le_coe_iff] at hcost₂
  change (1 - ε) * profileK μ t l old - E l (cutSite L i y) (cutSite L j w) ≤ _ at hcost₁
  change S' ≤ (1 + ε) * profileK μ t l new + E l (cutSite L i y') (cutSite L j w') at hcost₂
  have hupper := mul_le_mul_of_nonneg_left (hProfile new).2 (show 0 ≤ 1 + ε by positivity)
  have hlower := mul_nonneg (sub_nonneg.mpr hε') (hProfile old).1
  refine ⟨S', hS', (show S' - reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
    (1 + ε) * CP * (1 + |new| / scaleW μ l t) ^ p * scaleR μ l t + 2 * err by
      change E l (cutSite L i y) (cutSite L j w) ≤ err at hE
      change E l (cutSite L i y') (cutSite L j w') ≤ err at hE'
      change (1 + ε) * profileK μ t l new ≤
        (1 + ε) * (CP * (1 + |new| / scaleW μ l t) ^ p * scaleR μ l t) at hupper
      change 0 ≤ (1 - ε) * profileK μ t l old at hlower
      linarith only [hcost₁, hcost₂, hupper, hlower, hE, hE']).trans ?_⟩
  have hh := compact_replacement_loss hW hA hQ hq hT hK hCP hε hx hx' hγ hp hγp
    hscale hspeed hmove
  dsimp only [err]
  convert hh using 1
  ring

end FPPCurvature
