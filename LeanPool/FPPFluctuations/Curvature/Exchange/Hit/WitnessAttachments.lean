/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Attachments
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Extending the two-sided layer attachment by an original approaching witness. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Finish the marked layer in its own field, keep the exit displacement, and continue
in the original primary field by following the witness from the far cut. -/
theorem hit_extend_right_attachment (μ : PtNorm 1) (t : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (z : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (φ : Config 1) {R P E δ A K : ℝ} (hends : LayerEndsAt μ t L R P E φ)
    (i j : ℤ) (hi : 0 ≤ i) (hij : i + 1 ≤ j) (hj : j ≤ pr.m)
    (x : Vertex 1) (hx : |(x.1 : ℝ)| ≤ R) (hy : |(x.2 0 : ℝ)| ≤ R)
    (hxl : i * L ≤ x.1) (hxr : x.1 ≤ (i + 1) * L) (disp : Bool) (hδ : 0 < δ)
    (hcut : ∃ T : ℝ, cutReduced μ t L (primaryField z) (i + 1) j
      (round ((x.2 0 : ℝ) + t * ((i + 1) * L - x.1)) - boolShift d disp)
      (walkCutHeight L j (π J).walk) = (T : EReal) ∧ |T| ≤ A)
    (hwit : witZ μ t L pr o z π J j ≤ K)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v) :
    let y₂ := round ((x.2 0 : ℝ) + t * ((i + 1) * L - x.1))
    ∃ (p : (latticeGraph 1).Walk x (cutSite L (i + 1) y₂))
      (q : (latticeGraph 1).Walk (cutSite L (i + 1) (y₂ - boolShift d disp)) (cutSite L pr.m (π
      J).y₁)),
      IsLayeredWalk L i (i + 1) p ∧ IsLayeredWalk L (i + 1) pr.m q ∧
        kernelCost μ t φ p + kernelCost μ t (primaryField z) q -
          (pr.q - deriv (slopeCost μ) t) * (π J).y₁ ≤ P + A + δ + K + witC0 μ t L pr o z π := by
  intro y₂
  have hj₀ : 0 ≤ j := by omega
  obtain ⟨p, q, hp, hq, hcost⟩ :=
    hit_split_connect_to_cut μ t L d (primaryField z) φ hends i j x hx hy hxl hxr
      (walkCutHeight L j (π J).walk) disp hδ hcut htangent
  obtain ⟨l, r, hπ, hl, hr⟩ := exists_append_walkCutHeight hL hj₀ hj (π J).walk (π J).layered
  refine ⟨p, q.append r, hp, hq.append hij hj hr, ?_⟩
  have hR := sep_witSuffix_append μ t (primaryField z) (π J) l r hl hr hπ
  unfold witZ at hwit
  rw [hR] at hwit
  rw [sep_kernelCost_append]
  linarith only [hcost, hwit]

/-- Start with the original witness, join the entrance face of the marked layer before its
displacement, and reach the mark in the field of that layer. -/
theorem hit_extend_left_attachment (μ : PtNorm 1) (t : ℝ) {L d : ℕ} (hL : 1 ≤ L)
    (pr : LayerProblem) (o : Site) (z : RSample) (π : Cls → FullWalk L pr.m) (J : Cls)
    (φ : Config 1) {R P E δ A K : ℝ} (hends : LayerEndsAt μ t L R P E φ)
    (i j : ℤ) (hj : 0 ≤ j) (hji : j ≤ i) (hi : i + 1 ≤ pr.m)
    (x : Vertex 1) (hx : |(x.1 : ℝ)| ≤ R) (hy : |(x.2 0 : ℝ)| ≤ R)
    (hxl : i * L ≤ x.1) (hxr : x.1 ≤ (i + 1) * L) (disp : Bool) (hδ : 0 < δ)
    (hcut : ∃ T : ℝ, cutReduced μ t L (primaryField z) j i
      (walkCutHeight L j (π J).walk)
      (round ((x.2 0 : ℝ) - t * (x.1 - i * L)) + boolShift d disp) = (T : EReal) ∧ |T| ≤ A)
    (hwit : witX μ t L pr o z π J j ≤ K)
    (htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v) :
    let y₁ := round ((x.2 0 : ℝ) - t * (x.1 - i * L)) + boolShift d disp
    ∃ (p : (latticeGraph 1).Walk (cutSite L 0 (π J).y₀) (cutSite L i y₁))
      (q : (latticeGraph 1).Walk (cutSite L i (y₁ - boolShift d disp)) x),
      IsLayeredWalk L 0 i p ∧ IsLayeredWalk L i (i + 1) q ∧
        pr.price J (π J).y₀ + (pr.q - deriv (slopeCost μ) t) * (π J).y₀ +
          kernelCost μ t (primaryField z) p + kernelCost μ t φ q ≤
            (levelMin μ t L pr J (primaryField z)).toReal - witC0 μ t L pr o z π + (A + P + δ + K)
            := by
  intro y₁
  have hjm : j ≤ pr.m := by omega
  obtain ⟨p, q, hp, hq, hcost⟩ :=
    hit_split_connect_from_cut μ t L d (primaryField z) φ hends i j x hx hy hxl hxr
      (walkCutHeight L j (π J).walk) disp hδ hcut htangent
  obtain ⟨l, r, hπ, hl, hr⟩ := exists_append_walkCutHeight hL hj hjm (π J).walk (π J).layered
  refine ⟨l.append p, q, hl.append hj hji hp, hq, ?_⟩
  have hkernel : kernelCost μ t (primaryField z) ((π J).walk.take (cutIndex L j (π J).walk)) =
      kernelCost μ t (primaryField z) l := by
    have h := sep_kernelCost_append μ t (primaryField z) ((π J).walk.take (cutIndex L j (π J).walk))
      ((π J).walk.drop (cutIndex L j (π J).walk))
    rw [Walk.append_take_drop_eq] at h
    have htail := sep_witSuffix_append μ t (primaryField z) (π J) l r hl hr hπ
    simp only [witSuffix] at htail
    have hfull : kernelCost μ t (primaryField z) (π J).walk =
        kernelCost μ t (primaryField z) l + kernelCost μ t (primaryField z) r := by
      conv_lhs => rw [hπ]
      exact sep_kernelCost_append μ t (primaryField z) l r
    rw [hfull] at h
    linarith only [h, htail]
  unfold witX witPrefix at hwit
  rw [hkernel] at hwit
  rw [sep_kernelCost_append]
  linarith only [hcost, hwit]

end FPPCurvature
