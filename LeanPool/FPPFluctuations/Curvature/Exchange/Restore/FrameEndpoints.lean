/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Field
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The row endpoint estimates at the three interfaces used in restoration. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem restore_frame_row_clock {L : ℕ} (hL : 0 < L) (o : Site) (s : ℕ)
    (hs : 0 < s) {r : ℝ} (hr : r = 2 * s * L) (i : Fin 4) :
    (((rowCut L r o i - o.1 : ℤ) : ℝ) * L) / r = rowStart i ∧
      (rowLayers L r i : ℝ) * L = rowLength i * r := by
  subst r
  obtain ⟨ha, hb⟩ := outside_row_geometry hL o s i
  have hL₀ : (L : ℝ) ≠ 0 := by positivity
  have hs₀ : (s : ℝ) ≠ 0 := by positivity
  rw [ha, hb]
  fin_cases i <;> constructor
  all_goals
    norm_num [rowStart, rowLength]
  all_goals first
    | exact ⟨hs.ne', hL.ne'⟩
    | (ring; done)
    | (field_simp [hs₀, hL₀, hs.ne', hL.ne']; done)
    | (field_simp [hs₀, hL₀, hs.ne', hL.ne']; norm_num)

/-- The joins begin and end close in time, and the endpoints of the core approach the original
witness anchors at the two half-radius faces. -/
theorem restore_frame_endpoint_control {L d m : ℕ} (hL : 1 ≤ L) {o : Site} {r : ℝ} {s : ℕ}
    (hs : 0 < s) (hr : r = 2 * s * L)
    (μ : PtNorm 1) (t : ℝ) (S : Fin 4 → ℝ) (Hs εv : ℝ)
    (box : Fin 4 → Set (Vertex 1)) (y₁ x₁ y₂ x₂ : Cls → ℝ) (y₃ z₃ y₄ z₄ : ℝ)
    (ω : Config 1) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (l : Fin 2)
    {a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hrows : IsRowDecomposition μ t r L d o S Hs εv box y₁ x₁ y₂ x₂ y₃ z₃ y₄ z₄ ω
      W l a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃)
    (K : ℝ) (hK : 1 ≤ K) (hy₁ : |y₁ (clsOf l)| ≤ K) (hy₂ : |y₂ (clsOf l)| ≤ K)
    (hy₃ : |y₃| ≤ K) (hy₄ : |y₄| ≤ K) :
    let U := scaledU (siteVertex L d o) r
    let Y := scaledY μ t (siteVertex L d o) r
    (-1 - εv ≤ U (W.pre.getVert b₀) ∧ U (W.pre.getVert b₀) ≤ -1) ∧
    (-1 ≤ U (W.pre.getVert a₁) ∧ U (W.pre.getVert a₁) ≤ -1 + εv) ∧
    (1 - εv ≤ U (W.post.getVert b₂) ∧ U (W.post.getVert b₂) ≤ 1) ∧
    (1 ≤ U (W.post.getVert a₃) ∧ U (W.post.getVert a₃) ≤ 1 + εv) ∧
    (-1 / 2 - εv ≤ U (W.pre.getVert b₁) ∧ U (W.pre.getVert b₁) ≤ -1 / 2) ∧
    (1 / 2 ≤ U (W.post.getVert a₂) ∧ U (W.post.getVert a₂) ≤ 1 / 2 + εv) ∧
    |Y (W.pre.getVert b₁) - y₂ (clsOf l)| ≤ εv + (2 * K) * (2 * εv) ∧
    |Y (W.post.getVert a₂) - y₃| ≤ εv + (2 * K) * (2 * εv) ∧
    |Y (W.pre.getVert b₀) - sideHeight (clsOf l)| ≤ εv + (2 * K) * εv ∧
    |Y (W.pre.getVert a₁) - sideHeight (clsOf l)| ≤ εv + (2 * K) * (2 * εv) ∧
    |Y (W.post.getVert b₂)| ≤ εv + (2 * K) * (2 * εv) ∧
    |Y (W.post.getVert a₃)| ≤ εv + (2 * K) * εv := by
  intro U Y
  have hr₀ : 0 < r := by rw [hr]; positivity
  have hside : |sideHeight (clsOf l)| ≤ K := by
    cases h : clsOf l <;> simpa only [h, sideHeight, abs_neg, abs_one] using hK
  have hzero : |(0 : ℝ)| ≤ K := abs_zero.trans_le (zero_le_one.trans hK)
  have hclock := restore_frame_row_clock hL o s hs hr
  have hdiv (a : ℝ) : a / (1 / 2) = 2 * a := by ring
  obtain ⟨_, _, h₀, h₁, h₂, h₃⟩ := hrows
  have he₀ := restore_row_endpoints μ t r hL hr₀ o 0 (y₁ (clsOf l)) (sideHeight (clsOf l))
    1 (S 0) Hs εv (-x₁ (clsOf l) / scaleR μ r t) K hy₁ hside one_pos
    (by simpa only [rowLength, Matrix.cons_val_zero] using (hclock 0).2)
    (box 0) ω W.pre a₀ b₀ (by simpa only [div_one] using h₀)
  have he₁ := restore_row_endpoints μ t r hL hr₀ o 1 (sideHeight (clsOf l)) (y₂ (clsOf l))
    (1 / 2) (S 1) Hs εv (x₂ (clsOf l) / scaleR μ r t) K hside hy₂ (by norm_num)
    (by simpa [rowLength] using (hclock 1).2)
    (box 1) ω W.pre a₁ b₁ (by simpa only [hdiv] using h₁)
  have he₂ := restore_row_endpoints μ t r hL hr₀ o 2 y₃ 0
    (1 / 2) (S 2) Hs εv (z₃ / scaleR μ r t) K hy₃ hzero (by norm_num)
    (by simpa [rowLength] using (hclock 2).2)
    (box 2) ω W.post a₂ b₂ (by simpa only [hdiv] using h₂)
  have he₃ := restore_row_endpoints μ t r hL hr₀ o 3 0 y₄
    1 (S 3) Hs εv (-z₄ / scaleR μ r t) K hzero hy₄ one_pos
    (by simpa [rowLength] using (hclock 3).2)
    (box 3) ω W.post a₃ b₃ (by simpa only [div_one] using h₃)
  dsimp only at he₀ he₁ he₂ he₃
  rw [(hclock 0).1] at he₀
  rw [(hclock 1).1] at he₁
  rw [(hclock 2).1] at he₂
  rw [(hclock 3).1] at he₃
  norm_num [rowStart, hdiv] at he₀ he₁ he₂ he₃
  obtain ⟨_, _, h₀₁, h₀₂, _, h₀₃⟩ := he₀
  obtain ⟨h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := he₁
  obtain ⟨h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆⟩ := he₂
  obtain ⟨h₃₁, h₃₂, _, _, h₃₃, _⟩ := he₃
  exact ⟨⟨by linarith only [h₀₁], by linarith only [h₀₂]⟩,
    ⟨by linarith only [h₁₁], by linarith only [h₁₂]⟩, ⟨by linarith only [h₂₃], by linarith only
    [h₂₄]⟩, ⟨h₃₁, h₃₂⟩,
    ⟨by linarith only [h₁₃], by linarith only [h₁₄]⟩, ⟨h₂₁, h₂₂⟩,
    h₁₆, h₂₅, h₀₃, h₁₅, h₂₆, h₃₃⟩

end FPPCurvature
