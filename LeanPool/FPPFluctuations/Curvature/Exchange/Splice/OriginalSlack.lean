/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.CompactWindow
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.FitWindow
import LeanPool.FPPFluctuations.Curvature.Exchange.Splice.WindowCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! A through-site competitor for the sharing test in the original sample. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At the two half-radius cuts, change the central transition of the approaching witness
to the prescribed window height and keep its initial and terminal portions. -/
theorem splice_original_prescribed_slack (μ : PtNorm 1) (t r D₁ B K b h ξ : ℝ)
    {L d n s : ℕ} (hL : 1 ≤ L) (hr : 0 < r) (hQ : 0 < scaleR μ r t)
    (hrs : r = 2 * n * (L : ℝ)) (hhs : h * r = s * (L : ℝ))
    (pr : LayerProblem) (o : Site) (ho : o.1 ≤ pr.m)
    (hos : 8 * r ≤ (o.1 : ℝ) * L) (hom : (o.1 : ℝ) * L + 8 * r ≤ pr.m * (L : ℝ))
    (ω : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (hcenter : CenterBound μ t L d pr o r D₁ ω)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (hMt : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ ≤ 1)
    (hslack : fullValue μ t L pr J (primaryField ω) (π J) ≤
      levelMin μ t L pr J (primaryField ω) + ((ρ * scaleR μ r t : ℝ) : EReal))
    (hoff : |witY μ t L d pr o r π J o.1| ≤ ρ)
    (hε : ρ + D₁ * (h + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ b)
    (herr : 3 * ρ + 2 * K * (2 * b + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ ξ)
    (hB : 4 ≤ B) (hD : D₁ ≤ B) (hb : b ≤ 1 / 4) (hh : h ≤ 1 / 4)
    {c : ℤ} (hc : c = (o.1 : ℤ) - s ∨ c = (o.1 : ℤ) + s)
    (y : ℤ) (hy : |scaledY μ t (siteVertex L d o) r (cutSite L c y)| ≤ b) :
    let inside := fun x => |scaledU (siteVertex L d o) r x| ≤ B ∧
      |scaledY μ t (siteVertex L d o) r x| ≤ B
    (∀ i j w z : ℤ, inside (cutSite L i w) → inside (cutSite L j z) →
      1 / B ≤ ((j - i : ℤ) : ℝ) * L / r →
      (∃ S : ℝ, cutReduced μ t L (primaryField ω) i j w z = (S : EReal) ∧ |S| ≤ K * scaleR μ r t) ∧
      ∀ w' z' : ℤ, inside (cutSite L i w') → inside (cutSite L j z') →
        ∀ v : ℝ, v ≤ 1 →
          |scaledY μ t (siteVertex L d o) r (cutSite L i w') - scaledY μ t (siteVertex L d o) r
          (cutSite L i w)| ≤ v →
          |scaledY μ t (siteVertex L d o) r (cutSite L j z') - scaledY μ t (siteVertex L d o) r
          (cutSite L j z)| ≤ v →
          ∀ S S' : ℝ, cutReduced μ t L (primaryField ω) i j w z = (S : EReal) →
            cutReduced μ t L (primaryField ω) i j w' z' = (S' : EReal) →
            |S' - S| ≤ K * (v + (L : ℝ) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) →
    ∃ V : FullWalk L pr.m, walkCutHeight L c V.walk = y ∧
      fullValue μ t L pr J (primaryField ω) V ≤
        levelMin μ t L pr J (primaryField ω) + ((ξ * scaleR μ r t : ℝ) : EReal) := by
  dsimp only
  intro hcompact
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  obtain ⟨ha, hac, hce, he, hUa, hUc, hUe, hQa, hQe⟩ :=
    splice_comparison_cuts hL' hr hrs hhs hh o hos hom hc
  have hδ : 0 < ρ * scaleR μ r t := mul_pos hρ₀ hQ
  have hQ' : 1 / B ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hB
  have hy₀ := sep_start_mem_of_slack μ t pr J (primaryField ω) (π J) _ hMt hslack
  have hw := hslack.trans (add_le_add_right
    (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_left hQ.le hρ)) _)
  obtain ⟨hiA, hiC, hiE, hiY, hnear⟩ := splice_compact_window_inputs μ t r D₁ B b h
    hL pr o ho ω π J hcenter hw hρ hoff hε (by linarith only [hB]) hD
    (by linarith only [hb, hB]) (by linarith only [hh]) ha hac hce he hUa hUc hUe hy
  obtain ⟨V, hV, hcost⟩ := splice_original_window_competitor hL μ t r B K pr J
    (primaryField ω) (siteVertex L d o) (π J) ha hac hce he htangent hy₀ y hδ
    (by linarith only [hb]) (hQ'.trans hQa) (hQ'.trans hQe) hnear hiA hiC hiE hiY hcompact
  refine ⟨V, hV, hcost.trans ((add_le_add hslack le_rfl).trans ?_)⟩
  rw [add_assoc, ← EReal.coe_add]
  apply add_le_add le_rfl
  apply EReal.coe_le_coe_iff.mpr
  have h := mul_le_mul_of_nonneg_right herr hQ.le
  linarith only [h]

end FPPCurvature
