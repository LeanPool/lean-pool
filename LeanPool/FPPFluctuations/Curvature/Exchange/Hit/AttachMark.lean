/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.FarCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.WitnessAttachments
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith

/-! Original-sample attachments at a mark with the absolute cut estimate of l:compact. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At a bounded mark, attach to the original witness at times ±3. The ordinary portions read
the original primary field and the paths within the marked layer read its designated field.
The displacement on either side is kept in the cut height. -/
theorem hit_attach_marked_layer (μ : PtNorm 1) (t r B : ℝ) {L d : ℕ} (hL : 0 < L)
    (pr : LayerProblem) (o : Site) (z : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (s : ℕ) (hr : 0 < r) (hs : r = 2 * s * L) (hLr : (L : ℝ) / r ≤ 1 / 2)
    (hleft : 8 * r ≤ (o.1 : ℝ) * L) (hright : (o.1 : ℝ) * L + 8 * r ≤ (pr.m : ℝ) * L)
    (hB : 3 ≤ B) (hW : 1 ≤ scaleW μ r t) (hd : (d : ℝ) ≤ scaleW μ r t)
    (φ : Config 1) {R P E δ A K : ℝ} (hends : LayerEndsAt μ t L R P E φ)
    (i : ℤ) (x : Vertex 1) (hx : |(x.1 : ℝ)| ≤ R) (hy : |(x.2 0 : ℝ)| ≤ R)
    (hxl : i * L ≤ x.1) (hxr : x.1 ≤ (i + 1) * L)
    (hU : |scaledU (siteVertex L d o) r x| ≤ 2)
    (hY : |scaledY μ t (siteVertex L d o) r x| + 2 ≤ B)
    (dispLeft dispRight : Bool) (hδ : 0 < δ)
    (hcut : ∀ a b y w : ℤ,
      (|scaledU (siteVertex L d o) r (cutSite L a y)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L a y)| ≤ B) →
      (|scaledU (siteVertex L d o) r (cutSite L b w)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L b w)| ≤ B) →
      1 / B ≤ ((b - a) * L : ℝ) / r →
      ∃ T : ℝ, cutReduced μ t L (primaryField z) a b y w = (T : EReal) ∧ |T| ≤ A)
    (hYwit : ∀ c : ℤ, |((c - o.1 : ℤ) : ℝ) * L| ≤ 3 * r →
      |witY μ t L d pr o r π J c| ≤ B)
    (hX : witX μ t L pr o z π J (scaledCut L r o (-3)) ≤ K)
    (hZ : witZ μ t L pr o z π J (scaledCut L r o 3) ≤ K)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v) :
    let yLeft := round ((x.2 0 : ℝ) - t * (x.1 - i * L)) + boolShift d dispLeft
    let yRight := round ((x.2 0 : ℝ) + t * ((i + 1) * L - x.1))
    let c₀ := witC0 μ t L pr o z π
    (∃ (p : (latticeGraph 1).Walk (cutSite L 0 (π J).y₀) (cutSite L i yLeft))
      (q : (latticeGraph 1).Walk (cutSite L i (yLeft - boolShift d dispLeft)) x),
      IsLayeredWalk L 0 i p ∧ IsLayeredWalk L i (i + 1) q ∧
        pr.price J (π J).y₀ + (pr.q - deriv (slopeCost μ) t) * (π J).y₀ +
          kernelCost μ t (primaryField z) p + kernelCost μ t φ q ≤
            (levelMin μ t L pr J (primaryField z)).toReal - c₀ + (A + P + δ + K)) ∧
    (∃ (p : (latticeGraph 1).Walk x (cutSite L (i + 1) yRight))
      (q : (latticeGraph 1).Walk (cutSite L (i + 1) (yRight - boolShift d dispRight))
        (cutSite L pr.m (π J).y₁)),
      IsLayeredWalk L i (i + 1) p ∧ IsLayeredWalk L (i + 1) pr.m q ∧
        kernelCost μ t φ p + kernelCost μ t (primaryField z) q -
          (pr.q - deriv (slopeCost μ) t) * (π J).y₁ ≤ P + A + δ + K + c₀) := by
  intro yLeft yRight c₀
  let a := scaledCut L r o (-3)
  let b := scaledCut L r o 3
  let y (c : ℤ) := walkCutHeight L c (π J).walk
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hl (c : ℤ) (hc₀ : 0 ≤ c) (hcm : c ≤ pr.m)
      (htime : |scaledU (siteVertex L d o) r (cutSite L c (y c))| ≤ 3) :
      |scaledY μ t (siteVertex L d o) r (cutSite L c (y c))| ≤ B := by
    obtain h := hYwit c
    rw [sep_scaledU_cutSite, abs_div, abs_of_pos hr, div_le_iff₀ hr] at htime
    have hh := h htime
    rw [witY, sep_cutPoint_eq hL (π J) hc₀ hcm] at hh
    exact hh
  obtain ⟨ha, hai, hib, hb⟩ :=
    hit_far_cut_order (m := pr.m) o s hL hr hs hLr hleft hright x i hxl hxr hU
  have haM : a ≤ pr.m := by omega
  have hb₀ : 0 ≤ b := by omega
  have htLeft : scaledU (siteVertex L d o) r (cutSite L a (y a)) = -3 :=
    (hit_far_cut_times o s hr hLp.ne' hs (y a)).1
  have htRight : scaledU (siteVertex L d o) r (cutSite L b (y b)) = 3 :=
    (hit_far_cut_times o s hr hLp.ne' hs (y b)).2
  have hd' (disp : Bool) : |(boolShift d disp : ℝ)| ≤ scaleW μ r t := by
    cases disp
    · norm_num [boolShift]
      exact zero_le_one.trans hW
    · simpa [boolShift, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] using hd
  have hdRight : |((-boolShift d dispRight : ℤ) : ℝ)| ≤ scaleW μ r t := by
    rw [Int.cast_neg, abs_neg]
    exact hd' dispRight
  obtain ⟨hcLeft, hcRight⟩ := hit_far_cut_bounds μ t r B A L d o (primaryField z) x i (y a) (y b)
    (boolShift d dispLeft) (-boolShift d dispRight) hr hLr hW hB htLeft htRight (hd' dispLeft)
    hdRight hxl hxr hU hY
    (hl a ha haM (by rw [htLeft]; norm_num)) (hl b hb₀ hb (by rw [htRight]; norm_num)) hcut
  refine ⟨hit_extend_left_attachment μ t hL pr o z π J φ hends i a ha hai (hib.trans hb)
      x hx hy hxl hxr dispLeft hδ hcLeft hX htangent,
    hit_extend_right_attachment μ t hL pr o z π J φ hends i b (ha.trans hai) hib hb
      x hx hy hxl hxr dispRight hδ ?_ hZ htangent⟩
  simpa only [sub_eq_add_neg] using hcRight

end FPPCurvature
