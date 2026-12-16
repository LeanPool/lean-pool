/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Assembly
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.OuterCost
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import Mathlib.Tactic.Linarith

/-! The two exterior witness pieces, cut at scaled times −2 and 2. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The selected prefix at minus two and suffix at plus two have no cost increase. -/
theorem upper_exterior_witness_costs (μ : PtNorm 1) (t r W h D : ℝ) (L d : ℕ)
    (hL : 1 ≤ L) (hr : 0 < r) (hLr : (L : ℝ) ≤ r) (hh : h ≤ 1) (o ō : Site)
    (z z' ζ : PairSample) (e f : Bool) (hle : ∀ c, z' c ≤ z c)
    (pr : LayerProblem) (π : Cls → FullWalk L pr.m) (J : Cls)
    (hlo : 0 ≤ scaledCut L r (pairSite o ō e) (-2))
    (hhi : scaledCut L r (pairSite o ō e) 2 ≤ pr.m)
    (hord : scaledCut L r (pairSite o ō e) (-2) ≤ scaledCut L r (pairSite o ō e) 2) :
    let a := scaledCut L r (pairSite o ō e) (-2)
    let b := scaledCut L r (pairSite o ō e) 2
    let ω := primaryField (assignment (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō)
      e f
      (completion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) z' ζ))
    kernelCost μ t ω ((π J).walk.take (cutIndex L a (π J).walk)) ≤
      kernelCost μ t (primaryField (sampleOf e z)) ((π J).walk.take (cutIndex L a (π J).walk)) ∧
    kernelCost μ t ω ((π .A).walk.drop (cutIndex L b (π .A).walk)) ≤
      kernelCost μ t (primaryField (sampleOf e z)) ((π .A).walk.drop (cutIndex L b (π .A).walk)) :=
        by
  dsimp only
  let oe := pairSite o ō e
  let a := scaledCut L r oe (-2)
  let b := scaledCut L r oe 2
  let ω := primaryField (assignment (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) e f
    (completion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) z' ζ))
  let original := primaryField (sampleOf e z)
  have ha := (sep_scaledCut_bounds (by omega : 0 < L) oe hr (-2)).2
  have hb := (sep_scaledCut_bounds (by omega : 0 < L) oe hr 2).1
  have ha' : ((a * L : ℤ) : ℝ) ≤ ((siteVertex L d oe).1 : ℝ) - r := by
    have hh := (div_le_iff₀ hr).mp ha
    change ((a - oe.1 : ℤ) : ℝ) * L ≤ -2 * r at hh
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Int.cast_mul, siteVertex, cutSite,
      vtx] at hh ⊢
    linarith only [hh, hr]
  have hb' : ((siteVertex L d oe).1 : ℝ) + r ≤ ((b * L : ℤ) : ℝ) := by
    have hh := (lt_div_iff₀ hr).mp hb
    rw [sub_mul, div_mul_cancel₀ _ hr.ne'] at hh
    change 2 * r - L < ((b - oe.1 : ℤ) : ℝ) * L at hh
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Int.cast_mul, siteVertex, cutSite,
      vtx] at hh ⊢
    linarith only [hh, hLr]
  obtain ⟨p, q, hJ, hp, hq⟩ :=
    exists_append_walkCutHeight hL hlo (hord.trans hhi) (π J).walk (π J).layered
  obtain ⟨u, v, hA, hu, hv⟩ :=
    exists_append_walkCutHeight hL (hlo.trans hord) hhi (π .A).walk (π .A).layered
  have hpCost : kernelCost μ t ω p ≤ kernelCost μ t original p :=
    upper_outer_cost_le μ t r W h D L d hL hr.le hh o ō z z' ζ e f hle p hp (Or.inl ha')
  have hvCost : kernelCost μ t ω v ≤ kernelCost μ t original v :=
    upper_outer_cost_le μ t r W h D L d hL hr.le hh o ō z z' ζ e f hle v hv (Or.inr hb')
  constructor
  · have h₁ := upper_witPrefix_append μ t J ω (π J) p q hp hq hJ
    have h₂ := upper_witPrefix_append μ t J original (π J) p q hp hq hJ
    dsimp only [witPrefix] at h₁ h₂
    change kernelCost μ t ω ((π J).walk.take (cutIndex L a (π J).walk)) ≤
      kernelCost μ t original ((π J).walk.take (cutIndex L a (π J).walk))
    linarith only [h₁, h₂, hpCost]
  · have h₁ := sep_witSuffix_append μ t ω (π .A) u v hu hv hA
    have h₂ := sep_witSuffix_append μ t original (π .A) u v hu hv hA
    dsimp only [witSuffix] at h₁ h₂
    change kernelCost μ t ω ((π .A).walk.drop (cutIndex L b (π .A).walk)) ≤
      kernelCost μ t original ((π .A).walk.drop (cutIndex L b (π .A).walk))
    linarith only [h₁, h₂, hvCost]

end FPPCurvature
