/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.RowTime
import Mathlib.Tactic.Linarith

/-! The two incoming rows agree on a side once the short gap has small transverse motion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- At the two faces of the common incoming cut, the endpoints of the prescribed segments
are at most twice the prescription tolerance apart in scaled time. -/
theorem hit_incoming_gap_time (r ε : ℝ) (L d : ℕ) (o : Site) (u v : Vertex 1)
    (hr : 0 < r)
    (hcut₀ : (((rowCut L r o 0 - o.1 : ℤ) * L : ℤ) : ℝ) = -2 * r)
    (hcut₁ : (((rowCut L r o 1 - o.1 : ℤ) * L : ℤ) : ℝ) = -r)
    (hu : 1 - ε ≤ channelTime L r (rowCut L r o 0) u)
    (hu' : channelTime L r (rowCut L r o 0) u ≤ 1)
    (hv : 0 ≤ channelTime L r (rowCut L r o 1) v)
    (hv' : channelTime L r (rowCut L r o 1) v ≤ ε) :
    |scaledU (siteVertex L d o) r v - scaledU (siteVertex L d o) r u| ≤ 2 * ε := by
  have hc₀ : (((rowCut L r o 0 - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart 0 * r := by
    simpa only [rowStart, Matrix.cons_val_zero] using hcut₀
  have hc₁ : (((rowCut L r o 1 - o.1 : ℤ) * L : ℤ) : ℝ) = rowStart 1 * r := by
    norm_num [rowStart, hcut₁]
  rw [hit_scaledU_add_channelTime r L d o 0 u hr.ne' hc₀,
    hit_scaledU_add_channelTime r L d o 1 v hr.ne' hc₁, abs_le]
  norm_num [rowStart]
  exact ⟨by linarith only [hu', hv, hu, hv'], by linarith only [hu, hv']⟩

/-- The gap's motion bound identifies the same curve index in both incoming rows. -/
theorem hit_incoming_segments_same_curve (μ : PtNorm 1) (t r ε M : ℝ) {L d : ℕ} (o : Site)
    (hr : 0 < r) (hL : 1 ≤ L)
    (hspan₀ : (rowLayers L r 0 : ℝ) * L = r)
    (hspan₁ : (rowLayers L r 1 : ℝ) * L = (1 / 2) * r)
    (box : Fin 4 → Set (Vertex 1)) (y₁ y₂ : Cls → ℝ)
    (S₀ S₁ H b₀ b₁ : ℝ) (ω : Config 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    {a b c d' : ℕ} (l₀ l₁ : Fin 2)
    (h₀ : RowSegment μ t r 1 L (rowCut L r o 0) (rowLayers L r 0) (rowBase t L d r o 0)
      S₀ H ε (fun s => lerp (y₁ (clsOf l₀)) (sideHeight (clsOf l₀)) s - rowShift μ t L d r o 0)
      b₀ (box 0) ω p a b)
    (h₁ : RowSegment μ t r (1 / 2) L (rowCut L r o 1) (rowLayers L r 1) (rowBase t L d r o 1)
      S₁ H ε (fun s => lerp (sideHeight (clsOf l₁)) (y₂ (clsOf l₁)) (2 * s) - rowShift μ t L d r o
      1)
      b₁ (box 1) ω p c d')
    (hy₁ : |y₁ (clsOf l₀) - sideHeight (clsOf l₀)| ≤ M)
    (hy₂ : |y₂ (clsOf l₁) - sideHeight (clsOf l₁)| ≤ M)
    (herr : (ε + ε * M) + (ε + 2 * ε * M) ≤ 1)
    (hgap : |scaledY μ t (siteVertex L d o) r (p.getVert c) -
        scaledY μ t (siteVertex L d o) r (p.getVert b)| < 1) :
    l₀ = l₁ := by
  have h₀' := h₀
  have h₁' := h₁
  obtain ⟨hab, _, _, _, _, _, _, _, _, _, hend, hclose₀, _⟩ := h₀'
  obtain ⟨hcd, _, _, _, _, _, _, _, _, hstart, _, hclose₁, _⟩ := h₁'
  have htime₀ := (hit_row_time_interval μ t r 1 hr hL (by rwa [one_mul]) h₀ b hab.le le_rfl).2
  have htime₁ := (hit_row_time_interval μ t r (1 / 2) hr hL hspan₁ h₁ c le_rfl hcd.le).1
  have hheight₀ := hit_row_height_close μ t r L d o 0 (p.getVert b) _ ε (hclose₀ b hab.le le_rfl)
  have hheight₁ := hit_row_height_close μ t r L d o 1 (p.getVert c) _ ε (hclose₁ c le_rfl hcd.le)
  have hside₀ := hit_incoming_left_endpoint l₀ hy₁ hend htime₀
  have hside₁ := hit_incoming_right_endpoint l₁ hy₂ htime₁ hstart
  exact hit_incoming_index_eq ((abs_sub_le _ _ _).trans (add_le_add hheight₀ hside₀))
    ((abs_sub_le _ _ _).trans (add_le_add hheight₁ hside₁)) hgap herr

end FPPCurvature
