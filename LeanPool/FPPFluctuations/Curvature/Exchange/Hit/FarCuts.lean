/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Attachments
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ProjectionCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two witness attachment cuts lie at scaled times −3 and 3. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At a dyadic radius, the cuts three radii on either side of the site are exact. -/
theorem hit_far_cut_times {L d : ℕ} (o : Site) {r : ℝ} (s : ℕ) (hr : 0 < r)
    (hL : (L : ℝ) ≠ 0) (hs : r = 2 * s * L) (y : ℤ) :
    scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o (-3)) y) = -3 ∧
    scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o 3) y) = 3 := by
  have ht (u : ℤ) : scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o u) y) = u := by
    have hprod : (u : ℝ) * r = (((u * (2 * s : ℤ) : ℤ) : ℝ)) * L := by
      rw [hs]
      push_cast
      ring
    rw [sep_scaledU_cutSite, scaledCut, hprod, mul_div_cancel_right₀ _ hL, Int.floor_intCast,
      add_sub_cancel_left, ← hprod, mul_div_cancel_right₀ _ hr.ne']
  exact ⟨by simpa only [Int.cast_neg, Int.cast_ofNat] using ht (-3),
    by simpa only [Int.cast_ofNat] using ht 3⟩

/-- The layer faces of a mark in the four rows or the central slab are separated by at least
half a scaled time unit from the corresponding far cut. If its rounded face shifts by at most
one transverse unit, the finite-cut bound applies with the same square width. -/
theorem hit_far_cut_bounds (μ : PtNorm 1) (t r B A : ℝ) (L d : ℕ) (o : Site) (ω : Config 1)
    (v : Vertex 1) (i yLeft yRight eLeft eRight : ℤ)
    (hr : 0 < r) (hLr : (L : ℝ) / r ≤ 1 / 2) (hW : 1 ≤ scaleW μ r t)
    (hB : 3 ≤ B)
    (htLeft : scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o (-3)) yLeft) = -3)
    (htRight : scaledU (siteVertex L d o) r (cutSite L (scaledCut L r o 3) yRight) = 3)
    (heLeft : |(eLeft : ℝ)| ≤ scaleW μ r t) (heRight : |(eRight : ℝ)| ≤ scaleW μ r t)
    (hleft : i * L ≤ v.1) (hright : v.1 ≤ (i + 1) * L)
    (hU : |scaledU (siteVertex L d o) r v| ≤ 2)
    (hY : |scaledY μ t (siteVertex L d o) r v| + 2 ≤ B)
    (hYLeft : |scaledY μ t (siteVertex L d o) r (cutSite L (scaledCut L r o (-3)) yLeft)| ≤ B)
    (hYRight : |scaledY μ t (siteVertex L d o) r (cutSite L (scaledCut L r o 3) yRight)| ≤ B)
    (hcut : ∀ a b y w : ℤ,
      (|scaledU (siteVertex L d o) r (cutSite L a y)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L a y)| ≤ B) →
      (|scaledU (siteVertex L d o) r (cutSite L b w)| ≤ B ∧
        |scaledY μ t (siteVertex L d o) r (cutSite L b w)| ≤ B) →
      1 / B ≤ ((b - a) * L : ℝ) / r →
      ∃ T : ℝ, cutReduced μ t L ω a b y w = (T : EReal) ∧ |T| ≤ A) :
    let a := scaledCut L r o (-3)
    let b := scaledCut L r o 3
    let xLeft := round ((v.2 0 : ℝ) - t * (v.1 - i * L)) + eLeft
    let xRight := round ((v.2 0 : ℝ) + t * ((i + 1) * L - v.1)) + eRight
    (∃ T : ℝ, cutReduced μ t L ω a i yLeft xLeft = (T : EReal) ∧ |T| ≤ A) ∧
      (∃ T : ℝ, cutReduced μ t L ω (i + 1) b xRight yRight = (T : EReal) ∧ |T| ≤ A) := by
  intro a b xLeft xRight
  let O := siteVertex L d o
  have hL : (L : ℝ) ≤ r := (div_le_one hr).mp (hLr.trans (by norm_num))
  have hUB : |scaledU O r v| + 1 ≤ B := by linarith only [hU, hB]
  have hformLeft : (v.2 0 : ℝ) + t * (((i * L : ℤ) : ℝ) - v.1) =
      (v.2 0 : ℝ) - t * (v.1 - i * L) := by push_cast; ring
  have hformRight : (v.2 0 : ℝ) + t * (((((i + 1) * L : ℤ)) : ℝ) - v.1) =
      (v.2 0 : ℝ) + t * ((i + 1) * L - v.1) := by push_cast; ring
  have hsqLeft := hit_shifted_projection_in_square μ t r B L O v i i eLeft
    hr hL hW heLeft hUB hY hleft hright (Or.inl rfl)
  have hsqRight := hit_shifted_projection_in_square μ t r B L O v i (i + 1) eRight
    hr hL hW heRight hUB hY hleft hright (Or.inr rfl)
  simp only [hformLeft] at hsqLeft
  simp only [hformRight] at hsqRight
  have hfaceLeft := (hit_layer_face_bounds μ t r L O v i hr hW hleft hright i (Or.inl rfl)).1
  have hfaceRight := (hit_layer_face_bounds μ t r L O v i hr hW hleft hright (i + 1) (Or.inr rfl)).1
  rw [sep_scaledU_cutSite] at hfaceLeft hfaceRight htLeft htRight
  have hrecip : 1 / B ≤ 1 / 2 := by
    apply (div_le_iff₀ (show 0 < B by linarith only [hB])).2
    linarith only [hB]
  have hfarLeft : |scaledU O r (cutSite L a yLeft)| ≤ B := by
    rw [sep_scaledU_cutSite, htLeft]
    norm_num
    exact hB
  have hfarRight : |scaledU O r (cutSite L b yRight)| ≤ B := by
    rw [sep_scaledU_cutSite, htRight]
    norm_num
    exact hB
  refine ⟨hcut a i yLeft xLeft ⟨hfarLeft, hYLeft⟩ hsqLeft (hrecip.trans ?_),
    hcut (i + 1) b xRight yRight hsqRight ⟨hfarRight, hYRight⟩ (hrecip.trans ?_)⟩
  · have heq : ((i - (a : ℝ)) * L) / r =
        (((i - o.1 : ℤ) : ℝ) * L) / r - (((a - o.1 : ℤ) : ℝ) * L) / r := by
      push_cast
      rw [← sub_div]
      ring
    rw [heq, htLeft]
    linarith only [(abs_le.mp hfaceLeft).1, (abs_le.mp hU).1, hLr]
  · have heq : (((b : ℝ) - (i + 1)) * L) / r =
        (((b - o.1 : ℤ) : ℝ) * L) / r - (((i + 1 - o.1 : ℤ) : ℝ) * L) / r := by
      push_cast
      rw [← sub_div]
      ring
    push_cast
    rw [heq, htRight]
    have hhi := (abs_le.mp hfaceRight).2
    push_cast at hhi
    push_cast
    linarith only [hhi, (abs_le.mp hU).2, hLr]

end FPPCurvature
