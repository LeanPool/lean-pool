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

/-! Row vertex height bounds that depend on the witnesses and the prescription tolerance. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- At every prescribed vertex, including the two incident end steps, interpolation of bounded
endpoint heights gives the same bound up to the prescription tolerance. -/
theorem hit_row_segment_height {μ : PtNorm 1} {t r α : ℝ} (hr : 0 < r)
    {L d : ℕ} (hL : 1 ≤ L) (o : Site) (i : Fin 4)
    (hspan : (rowLayers L r i : ℝ) * L = α * r)
    {A B M scale S H ε offset : ℝ}
    (hA : |A| ≤ M) (hB : |B| ≤ M) (hscale₀ : 0 ≤ scale) (hscale : scale * α = 1)
    {box : Set (Vertex 1)} {ω : Config 1}
    {u v : Vertex 1} {p : (latticeGraph 1).Walk u v} {a b : ℕ}
    (hseg : RowSegment μ t r α L (rowCut L r o i) (rowLayers L r i) (rowBase t L d r o i)
      S H ε (fun s => lerp A B (scale * s) - rowShift μ t L d r o i) offset box ω p a b)
    {n : ℕ} (han : a ≤ n) (hnb : n ≤ b) :
    |scaledY μ t (siteVertex L d o) r (p.getVert n)| ≤ M + ε := by
  obtain ⟨hlo, hhi⟩ := hit_row_time_interval μ t r α hr hL hspan hseg n han hnb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hclose, _⟩ := hseg
  exact hit_row_height_bound μ t r L d o i (p.getVert n) A B _ M ε hA hB
    (mul_nonneg hscale₀ hlo) ((mul_le_mul_of_nonneg_left hhi hscale₀).trans_eq hscale)
    (hclose n han hnb)

/-- Both endpoints of the central gap of any decomposition stay within the witness height bound
plus the prescribed error. This uses the curves from the two inside rows. -/
theorem hit_core_endpoint_heights (μ : PtNorm 1) (t r ε H M : ℝ) (L d : ℕ) (o : Site)
    (hr : 0 < r) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hspan₁ : (rowLayers L r 1 : ℝ) * L = (1 / 2) * r)
    (hspan₂ : (rowLayers L r 2 : ℝ) * L = (1 / 2) * r)
    (S : Fin 4 → ℝ) (box : Fin 4 → Set (Vertex 1))
    (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ) (ω : Config 1)
    (hy₂ : ∀ J, |y₂ J| ≤ M) (hy₃ : |y₃| ≤ M)
    {m i : ℕ} {κ : OptionKind} (W : OptionWalk L d m i κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (h : IsRowDecomposition μ t r L d o S H ε box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃) :
    |scaledY μ t (siteVertex L d o) r (W.pre.getVert b₁)| ≤ M + ε ∧
    |scaledY μ t (siteVertex L d o) r (W.post.getVert a₂)| ≤ M + ε := by
  obtain ⟨_, _, _, h₁, h₂, _⟩ := h
  have hs : |sideHeight (clsOf l)| ≤ M := by
    cases clsOf l <;> simpa only [sideHeight, abs_neg, abs_one] using hM
  have hz : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using zero_le_one.trans hM
  exact ⟨hit_row_segment_height hr hL o 1 hspan₁ hs (hy₂ _) (by norm_num) (by norm_num)
    h₁ h₁.1.le le_rfl,
    hit_row_segment_height hr hL o 2 hspan₂ hy₃ hz (by norm_num) (by norm_num)
      h₂ le_rfl h₂.1.le⟩

end FPPCurvature
