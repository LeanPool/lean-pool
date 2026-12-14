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
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.EndpointComparison
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkEstimates
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the cut costs after moving either transverse endpoint. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Move a transverse endpoint by at most one width at the replacement length.
The two inequalities allow movement at the start or at the end of the walk. -/
theorem compact_endpoint_move
    {μ : PtNorm 1} {t r H c u ε T K CP p γ A u₀ M η : ℝ} {L : ℕ} {a b : ℤ}
    {ω : Config 1} {E : ℝ → Vertex 1 → Vertex 1 → ℝ} {o : Vertex 1}
    (hL : 2 ≤ L) (hr : 0 < r) (hQ : 0 < scaleR μ r t)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hK : 0 ≤ K) (hCP : 0 ≤ CP)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hγp : γ * p ≤ 1 / 20)
    (hη : 0 < η) (htest : TestsWithError μ t L a b (H * r) c u ε E ω)
    {i j y w y' w' : ℤ} (hai : a ≤ i) (hjb : j ≤ b)
    {m : ℕ} (hm : 0 < m) (hmj : i + m ≤ j) :
    let l := (m : ℝ) * L
    let x := l / r
    let W := scaleW μ l t
    let Y := scaledY μ t o r
    let R := lineOffset t 0
    let rate := (((1 + ε) * CP * (2 + A) ^ p + 2 * T) * K * (2 : ℝ) ^ (γ * p)) *
      x ^ (1 / 20 : ℝ) * scaleR μ r t
    l ≤ H * r → l ≤ r → 0 < scaleR μ l t →
    scaleR μ l t ≤ K * x ^ (1 / 10 : ℝ) * scaleR μ r t →
    (∀ v : ℝ, 0 ≤ profileK μ t l v ∧
      profileK μ t l v ≤ CP * (1 + |v| / W) ^ p * scaleR μ l t) →
    (∀ x' y' : Vertex 1, |Y x'| ≤ M → |Y y'| ≤ M →
      E l x' y' ≤ T * (1 + 1 / x) ^ γ * scaleR μ l t) →
    W ≤ (u - u₀) * l →
    |Y (cutSite L i y)| ≤ M → |Y (cutSite L j w)| ≤ M →
    |Y (cutSite L i y')| ≤ M → |Y (cutSite L j w')| ≤ M →
    |R (cutSite L i y' - cutSite L i y)| ≤ W →
    |R (cutSite L j w' - cutSite L j w)| ≤ W →
    ∀ S S₁ S₂ : ℝ, cutReduced μ t L ω i j y w = (S : EReal) →
      cutReduced μ t L ω i j y' w = (S₁ : EReal) →
      cutReduced μ t L ω i j y w' = (S₂ : EReal) →
    (∀ π : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w), IsLayeredWalk L i j π →
      reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ S + η →
      let z₁ := cutSite L (i + m) (walkCutHeight L (i + m) π)
      let z₂ := cutSite L (j - m) (walkCutHeight L (j - m) π)
      |Y z₁| ≤ M ∧ |Y z₂| ≤ M ∧
        |R (z₁ - cutSite L i y)| ≤ u₀ * l ∧ |R (cutSite L j w - z₂)| ≤ u₀ * l ∧
        |R (z₁ - cutSite L i y)| / W ≤ A * (1 + 1 / x) ^ γ ∧
        |R (cutSite L j w - z₂)| / W ≤ A * (1 + 1 / x) ^ γ) →
    S₁ - S ≤ rate ∧ S₂ - S ≤ rate := by
  dsimp only
  intro hlH hlr hq hscale hProfile hE hW hy hw hy' hw' hmove₁ hmove₂ S S₁ S₂ hS hS₁ hS₂ hspeed
  let l := (m : ℝ) * L
  let W := scaleW μ l t
  let R := lineOffset t 0
  let rate := (((1 + ε) * CP * (2 + A) ^ p + 2 * T) * K * (2 : ℝ) ^ (γ * p)) *
    (l / r) ^ (1 / 20 : ℝ) * scaleR μ r t
  have hi : i < i + (m : ℤ) := by omega
  have hj : j - (m : ℤ) < j := by omega
  have hij' : i ≤ j - (m : ℤ) := by omega
  have hL₁ : 1 ≤ L := by omega
  have hl₁ : (((i + (m : ℤ) : ℤ) : ℝ) - i) * L = l := by
    simp only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left, l]
  have hl₂ : ((j : ℝ) - ((j - (m : ℤ) : ℤ) : ℝ)) * L = l := by
    simp only [Int.cast_sub, Int.cast_natCast, sub_sub_cancel, l]
  have hdiff₁ (x x' z : Vertex 1) : R (z - x') - R (z - x) = -R (x' - x) := by
    simp only [R, ← lineOffset_sub t 0]
    ring
  have hdiff₂ (z y y' : Vertex 1) : R (y' - z) - R (y - z) = R (y' - y) := by
    simp only [R, ← lineOffset_sub t 0]
    ring
  suffices hh : ∀ δ : ℝ, 0 < δ → S₁ - S ≤ rate + δ ∧ S₂ - S ≤ rate + δ by
    constructor
    · by_contra! h
      have hh' := (hh ((S₁ - S - rate) / 2) (by linarith)).1
      linarith only [h, hh']
    · by_contra! h
      have hh' := (hh ((S₂ - S - rate) / 2) (by linarith)).2
      linarith only [h, hh']
  intro δ hδ
  let e := min δ η
  have he : 0 < e := lt_min hδ hη
  obtain ⟨π, hπ, hπcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS he
  have hcost : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ S + e := hπcost.le
  obtain ⟨hz₁, hz₂, hangular₁, hangular₂, hspeed₁, hspeed₂⟩ :=
    hspeed π hπ (hcost.trans (add_le_add le_rfl (min_le_right ..)))
  constructor
  · obtain ⟨p₁, q₁, hdec, hp₁, hq₁⟩ := exists_append_walkCutHeight hL₁ hi.le hmj π hπ
    let z := cutSite L (i + m) (walkCutHeight L (i + m) π)
    have hdiff : |R (z - cutSite L i y') - R (z - cutSite L i y)| ≤ W := by
      rwa [hdiff₁, abs_neg]
    have hnew : |R (z - cutSite L i y')| ≤ u * l := by
      have hh := abs_add_le (R (z - cutSite L i y') - R (z - cutSite L i y))
        (R (z - cutSite L i y))
      rw [sub_add_cancel] at hh
      linarith only [hh, hdiff, hangular₁, hW]
    have hreplace := compact_replacement_cost_gap hL hr hQ hA hT hK hCP hε hε' hγ hp hγp
      htest hai hi (hmj.trans hjb) p₁ hp₁ (y' := y') (w' := walkCutHeight L (i + m) π)
    simp only [hl₁] at hreplace
    obtain ⟨P', hP', hgap⟩ := hreplace hlH hlr hq hscale hProfile (hE _ _ hy hz₁)
      (hE _ _ hy' hz₁) hnew hspeed₁ hdiff
    have hc := compact_replace_prefix hi.le hmj p₁ q₁ hq₁ hS₁ hP' (hdec ▸ hcost)
    linarith only [hc, hgap, (min_le_left δ η : e ≤ δ)]
  · obtain ⟨p₁, q₁, hdec, hp₁, hq₁⟩ := exists_append_walkCutHeight hL₁ hij' hj.le π hπ
    let z := cutSite L (j - m) (walkCutHeight L (j - m) π)
    have hdiff : |R (cutSite L j w' - z) - R (cutSite L j w - z)| ≤ W := by
      rwa [hdiff₂]
    have hnew : |R (cutSite L j w' - z)| ≤ u * l := by
      have hh := abs_add_le (R (cutSite L j w' - z) - R (cutSite L j w - z))
        (R (cutSite L j w - z))
      rw [sub_add_cancel] at hh
      linarith only [hh, hdiff, hangular₂, hW]
    have hreplace := compact_replacement_cost_gap hL hr hQ hA hT hK hCP hε hε' hγ hp hγp
      htest (hai.trans hij') hj hjb q₁ hq₁ (y' := walkCutHeight L (j - m) π) (w' := w')
    simp only [hl₂] at hreplace
    obtain ⟨Q', hQ', hgap⟩ := hreplace hlH hlr hq hscale hProfile (hE _ _ hz₂ hw)
      (hE _ _ hz₂ hw') hnew hspeed₂ hdiff
    have hc := compact_replace_suffix hij' hj.le p₁ q₁ hp₁ hS₂ hQ' (hdec ▸ hcost)
    linarith only [hc, hgap, (min_le_left δ η : e ≤ δ)]

end FPPCurvature
