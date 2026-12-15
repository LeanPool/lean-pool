/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ProjectionCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounded layer-end attachments for the exterior comparison at a mark (pl:4817). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem hit_attachment_kernelCost_copy (μ : PtNorm 1) (t : ℝ) (φ : Config 1)
    {u u' v : Vertex 1} (q : (latticeGraph 1).Walk u v) (h : u = u') :
    kernelCost μ t φ (q.copy h rfl) = kernelCost μ t φ q := by
  subst u'
  rw [Walk.copy_rfl_rfl]

/-- A projected layer face stays in a bounded square even when the ordinary connector starts
or ends on the opposite side of the option displacement. -/
theorem hit_shifted_projection_in_square (μ : PtNorm 1) (t r B : ℝ) (L : ℕ)
    (O v : Vertex 1) (i c e : ℤ)
    (hr : 0 < r) (hLr : (L : ℝ) ≤ r) (hW : 1 ≤ scaleW μ r t)
    (he : |(e : ℝ)| ≤ scaleW μ r t) (hU : |scaledU O r v| + 1 ≤ B)
    (hY : |scaledY μ t O r v| + 2 ≤ B)
    (hleft : i * L ≤ v.1) (hright : v.1 ≤ (i + 1) * L) (hc : c = i ∨ c = i + 1) :
    let a := round ((v.2 0 : ℝ) + t * (((c * L : ℤ) : ℝ) - v.1))
    |scaledU O r (cutSite L c (a + e))| ≤ B ∧
      |scaledY μ t O r (cutSite L c (a + e))| ≤ B := by
  intro a
  have hWpos : 0 < scaleW μ r t := zero_lt_one.trans_le hW
  obtain ⟨hu, hy⟩ := hit_layer_face_bounds μ t r L O v i hr hW hleft hright c hc
  change |scaledU O r (cutSite L c a) - scaledU O r v| ≤ (L : ℝ) / r at hu
  change |scaledY μ t O r (cutSite L c a)| ≤ _ at hy
  have heq : scaledY μ t O r (cutSite L c (a + e)) =
      scaledY μ t O r (cutSite L c a) + (e : ℝ) / scaleW μ r t := by
    simp only [scaledY, lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub,
      Int.cast_add, sub_zero, cutSite, vtx, ← add_div]
    ring
  have hratio : |(e : ℝ) / scaleW μ r t| ≤ 1 := by
    rwa [abs_div, abs_of_pos hWpos, div_le_one hWpos]
  constructor
  · change |scaledU O r (cutSite L c a)| ≤ B
    have hu' := abs_sub_le (scaledU O r (cutSite L c a)) (scaledU O r v) 0
    simp only [sub_zero] at hu'
    linarith only [hu', hu.trans ((div_le_one hr).2 hLr), hU]
  · rw [heq]
    exact (abs_add_le ..).trans (by linarith only [hy, hratio, hY])

/-- An absolute bound on a finite cut minimum yields an ordinary connector in the same field
with one prescribed positive unit of cost slack. -/
theorem hit_cut_connector_of_absolute (μ : PtNorm 1) (t : ℝ) (L : ℕ) (ω : Config 1)
    (i j y w : ℤ) {Q A : ℝ} (hQ : 0 < Q)
    (hcut : ∃ T : ℝ, cutReduced μ t L ω i j y w = (T : EReal) ∧ |T| ≤ A)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    ∃ p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w),
      IsLayeredWalk L i j p ∧ kernelCost μ t ω p ≤ A + Q := by
  obtain ⟨T, hT, hbound⟩ := hcut
  obtain ⟨p, hp, hcost⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hT hQ
  rw [← sep_kernelCost_eq_reducedCost μ t ω p htangent] at hcost
  exact ⟨p, hp, hcost.le.trans (add_le_add_left ((le_abs_self T).trans hbound) Q)⟩

/-- Attach from a mark to a later cut. The first path uses the field of the marked layer and
the second uses the original primary field, beginning after the chosen exit displacement. -/
theorem hit_split_connect_to_cut (μ : PtNorm 1) (t : ℝ) (L d : ℕ) {R P E δ A : ℝ}
    (ω φ : Config 1) (hends : LayerEndsAt μ t L R P E φ)
    (i j : ℤ) (x : Vertex 1) (hx : |(x.1 : ℝ)| ≤ R) (hy : |(x.2 0 : ℝ)| ≤ R)
    (hxl : i * L ≤ x.1) (hxr : x.1 ≤ (i + 1) * L) (y : ℤ) (disp : Bool) (hδ : 0 < δ)
    (hcut : ∃ T : ℝ, cutReduced μ t L ω (i + 1) j
      (round ((x.2 0 : ℝ) + t * ((i + 1) * L - x.1)) - boolShift d disp) y = (T : EReal) ∧
        |T| ≤ A)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let y₂ := round ((x.2 0 : ℝ) + t * ((i + 1) * L - x.1))
    ∃ (p : (latticeGraph 1).Walk x (cutSite L (i + 1) y₂))
      (q : (latticeGraph 1).Walk (cutSite L (i + 1) (y₂ - boolShift d disp)) (cutSite L j y)),
      IsLayeredWalk L i (i + 1) p ∧ IsLayeredWalk L (i + 1) j q ∧
        kernelCost μ t φ p + kernelCost μ t ω q ≤ P + A + δ := by
  intro y₂
  obtain ⟨p, hp, hpc, _⟩ := (hends i x hx hy hxl hxr).2
  obtain ⟨q, hq, hqc⟩ := hit_cut_connector_of_absolute μ t L ω (i + 1) j
    (y₂ - boolShift d disp) y hδ hcut htangent
  rw [← sep_kernelCost_eq_reducedCost μ t φ p htangent] at hpc
  exact ⟨p, q, hp, hq, by linarith only [hpc, hqc]⟩

/-- Attach from an earlier cut to a mark. At the entrance to the marked layer the ordinary
connector ends at the height before displacement. -/
theorem hit_split_connect_from_cut (μ : PtNorm 1) (t : ℝ) (L d : ℕ) {R P E δ A : ℝ}
    (ω φ : Config 1) (hends : LayerEndsAt μ t L R P E φ)
    (i j : ℤ) (x : Vertex 1) (hx : |(x.1 : ℝ)| ≤ R) (hy : |(x.2 0 : ℝ)| ≤ R)
    (hxl : i * L ≤ x.1) (hxr : x.1 ≤ (i + 1) * L) (y : ℤ) (disp : Bool) (hδ : 0 < δ)
    (hcut : ∃ T : ℝ, cutReduced μ t L ω j i y
      (round ((x.2 0 : ℝ) - t * (x.1 - i * L)) + boolShift d disp) = (T : EReal) ∧
        |T| ≤ A)
    (htangent : ∀ z, kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z) :
    let y₁ := round ((x.2 0 : ℝ) - t * (x.1 - i * L)) + boolShift d disp
    ∃ (p : (latticeGraph 1).Walk (cutSite L j y) (cutSite L i y₁))
      (q : (latticeGraph 1).Walk (cutSite L i (y₁ - boolShift d disp)) x),
      IsLayeredWalk L j i p ∧ IsLayeredWalk L i (i + 1) q ∧
        kernelCost μ t ω p + kernelCost μ t φ q ≤ A + P + δ := by
  intro y₁
  obtain ⟨q, hq, hqc, _⟩ := (hends i x hx hy hxl hxr).1
  obtain ⟨p, hp, hpc⟩ := hit_cut_connector_of_absolute μ t L ω j i y y₁ hδ hcut htangent
  rw [← sep_kernelCost_eq_reducedCost μ t φ q htangent] at hqc
  have he : round ((x.2 0 : ℝ) - t * (x.1 - i * L)) = y₁ - boolShift d disp := by
    dsimp only [y₁]
    omega
  have hh : cutSite L i (round ((x.2 0 : ℝ) - t * (x.1 - i * L))) =
      cutSite L i (y₁ - boolShift d disp) := congrArg (cutSite L i) he
  refine ⟨p, q.copy hh rfl, hp, ?_, ?_⟩
  · simpa only [IsLayeredWalk, Walk.darts_copy] using hq
  · rw [hit_attachment_kernelCost_copy]
    linarith only [hpc, hqc]

end FPPCurvature
