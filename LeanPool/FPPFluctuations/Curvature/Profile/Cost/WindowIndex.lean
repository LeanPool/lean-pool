/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Mesh
public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Counting
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic budgets for the mesh and for the individual lattice sites. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem profileCost_one_le_H (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t h : ℝ)
    (x y : Vertex 1) : 1 ≤ profileH μ t h s x y := by
  have hh := div_nonneg (add_nonneg (abs_nonneg (lineOffset t h x)) (abs_nonneg (lineOffset t h y)))
    (scaleW_pos μ hs t).le
  unfold profileH
  linarith only [hh]

theorem profileCost_offset_le_H (μ : PtNorm 1) {s : ℝ} (hs : 0 < s) (t h : ℝ)
    (x y : Vertex 1) :
    |lineOffset t h x| ≤ scaleW μ s t * profileH μ t h s x y ∧
    |lineOffset t h y| ≤ scaleW μ s t * profileH μ t h s x y := by
  have hw := scaleW_pos μ hs t
  have he : scaleW μ s t * profileH μ t h s x y =
      2 * scaleW μ s t + (|lineOffset t h x| + |lineOffset t h y|) := by
    unfold profileH
    field_simp
  rw [he]
  constructor <;> linarith only [hw, abs_nonneg (lineOffset t h x), abs_nonneg (lineOffset t h y)]

private theorem profileCost_time_offset {s a : ℝ} (hs : 1 ≤ s) (x : Vertex 1)
    (hx : a ≤ x.1) (hx' : (x.1 : ℝ) ≤ a + 8 * s) :
    |(x.1 : ℝ) - (⌊a⌋ : ℝ)| ≤ 9 * s := by
  have hf := Int.floor_le a
  have hg := Int.lt_floor_add_one a
  rw [abs_of_nonneg (sub_nonneg.mpr (hf.trans hx))]
  linarith only [hg, hx', hs]

private theorem profileCost_log_sum_budget {z D S H : ℝ} (hz : 1 ≤ z) (hD : 1 ≤ D)
    (hS : 1 ≤ S) (hH : 1 ≤ H) :
    z + 8 * Real.log (D * S * H) ≤
      (9 + 8 * Real.log D) * (z + Real.log H) * (1 + Real.log S) := by
  have hD₀ := zero_lt_one.trans_le hD
  have hS₀ := zero_lt_one.trans_le hS
  have hH₀ := zero_lt_one.trans_le hH
  rw [Real.log_mul (mul_ne_zero hD₀.ne' hS₀.ne') hH₀.ne', Real.log_mul hD₀.ne' hS₀.ne']
  have hlD := Real.log_nonneg hD
  have hlS := Real.log_nonneg hS
  have hlH := Real.log_nonneg hH
  have hzH : 1 ≤ z + Real.log H := by linarith only [hz, hlH]
  have hmain : z + 8 * (Real.log D + Real.log S + Real.log H) ≤
      (9 + 8 * Real.log D) * (z + Real.log H) + 8 * Real.log S := by
    have hh := mul_le_mul_of_nonneg_left hzH (show 0 ≤ 8 * Real.log D by positivity)
    linarith only [hh, hz, hlH]
  calc
    _ ≤ _ := hmain
    _ ≤ (9 + 8 * Real.log D) * (z + Real.log H) * 1 +
        ((9 + 8 * Real.log D) * (z + Real.log H)) * Real.log S := by
      rw [mul_one]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ hlS
      exact (show (8 : ℝ) ≤ 9 + 8 * Real.log D by linarith only [hlD]).trans
        (le_mul_of_one_le_right (by positivity) hzH)
    _ = _ := by ring

/-- Site-by-site tests can pay for their additional time and height indices using the logarithm of
s.
-/
theorem profileCost_site_log_bound (μ : PtNorm 1) {D : ℝ} (hD : 1 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s z a h t : ℝ}, 1 ≤ s → 1 ≤ z → scaleW μ s t ≤ D * s →
      ∀ x y : Vertex 1, a ≤ x.1 → (x.1 : ℝ) ≤ y.1 → (y.1 : ℝ) ≤ a + 8 * s →
      z + profileCostLogWeight (profileCostSiteIndex ⌊a⌋ h t x) +
        profileCostLogWeight (profileCostSiteIndex ⌊a⌋ h t y) ≤
        A * (z + Real.log (profileH μ t h s x y)) * (1 + Real.log s) := by
  let D' := D + 12
  have hD' : 1 ≤ D' := by dsimp [D']; linarith only [hD]
  refine ⟨9 + 8 * Real.log D', by linarith only [Real.log_nonneg hD'], ?_⟩
  intro s z a h t hs hz hw x y hx hxy hy
  let H := profileH μ t h s x y
  have hH : 1 ≤ H := profileCost_one_le_H μ (zero_lt_one.trans_le hs) t h x y
  have hW := profileCost_offset_le_H μ (zero_lt_one.trans_le hs) t h x y
  have hsH : 1 ≤ s * H := one_le_mul_of_one_le_of_one_le hs hH
  have hsH' : s ≤ s * H := le_mul_of_one_le_right (zero_le_one.trans hs) hH
  have hLog (v : Vertex 1) (hv : a ≤ v.1) (hv' : (v.1 : ℝ) ≤ a + 8 * s)
      (hvH : |lineOffset t h v| ≤ scaleW μ s t * H) :
      profileCostLogWeight (profileCostSiteIndex ⌊a⌋ h t v) ≤ 4 * Real.log (D' * s * H) := by
    apply profileCostLogWeight_le
    · have htime := profileCost_time_offset hs v hv hv'
      simp only [profileCostSiteIndex, Int.cast_sub]
      have h := mul_le_mul_of_nonneg_right (show 0 ≤ D * s by positivity) (zero_le_one.trans hH)
      dsimp [D']
      nlinarith only [htime, hsH, hsH', h]
    · have hheight := profileCost_site_index_height ⌊a⌋ h t v
      have hwH := mul_le_mul_of_nonneg_right hw (zero_le_one.trans hH)
      dsimp [D']
      nlinarith only [hheight, hwH, hvH, hsH]
  have hL := hLog x hx (hxy.trans hy) hW.1
  have hR := hLog y (hx.trans hxy) hy hW.2
  exact (show _ ≤ z + 8 * Real.log (D' * s * H) by linarith only [hL, hR]).trans
    (profileCost_log_sum_budget hz hD' hs hH)

/-- Mesh tests need only the logarithm of the normalized distance to the reference line. -/
theorem profileCost_mesh_log_bound (μ : PtNorm 1) {mRatio d : ℝ}
    (hmR : 0 < mRatio) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s n z a h t : ℝ}, 1 ≤ s → s ≤ n → 1 ≤ z →
      scaleW μ s t ≤ scaleW μ n t →
      ∀ x y : Vertex 1, a ≤ x.1 → (x.1 : ℝ) ≤ y.1 → (y.1 : ℝ) ≤ a + 8 * s →
      z + profileCostLogWeight (profileCostMeshIndex ⌊a⌋ h t (mRatio * n) (mRatio * scaleW μ n t) d
        x) +
        profileCostLogWeight (profileCostMeshIndex ⌊a⌋ h t (mRatio * n) (mRatio * scaleW μ n t) d
          y) ≤
        A * (z + Real.log (profileH μ t h s x y)) := by
  let D := 2 + 9 / (mRatio * d) + 1 / (mRatio * d)
  have hD : 1 ≤ D := by
    have h₁ : 0 ≤ 9 / (mRatio * d) := by positivity
    have h₂ : 0 ≤ 1 / (mRatio * d) := by positivity
    dsimp [D]
    linarith only [h₁, h₂]
  refine ⟨9 + 8 * Real.log D, by linarith only [Real.log_nonneg hD], ?_⟩
  intro s n z a h t hs hsn hz hwn x y hx hxy hy
  let H := profileH μ t h s x y
  let w := mRatio * scaleW μ n t
  have hs₀ := zero_lt_one.trans_le hs
  have hn := hs₀.trans_le hsn
  have hw : 0 < w := mul_pos hmR (scaleW_pos μ hn t)
  have hH : 1 ≤ H := profileCost_one_le_H μ hs₀ t h x y
  have hW := profileCost_offset_le_H μ hs₀ t h x y
  have hLog (v : Vertex 1) (hv : a ≤ v.1) (hv' : (v.1 : ℝ) ≤ a + 8 * s)
      (hvH : |lineOffset t h v| ≤ scaleW μ s t * H) :
      profileCostLogWeight (profileCostMeshIndex ⌊a⌋ h t (mRatio * n) w d v) ≤ 4 * Real.log (D * H)
        := by
    apply profileCostLogWeight_le
    · have htime := (profileCost_time_offset hs v hv hv').trans (mul_le_mul_of_nonneg_left hsn (by
      norm_num))
      have hden : 0 < mRatio * n * d := by positivity
      have hdiv : |((v.1 : ℝ) - ⌊a⌋) / (mRatio * n * d)| ≤ 9 / (mRatio * d) := by
        rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
        convert htime using 1
        field_simp
      simp only [profileCostMeshIndex]
      have hbound := profileCost_abs_floor_le (((v.1 : ℝ) - ⌊a⌋) / (mRatio * n * d))
      have hDH := le_mul_of_one_le_right (zero_le_one.trans hD) hH
      dsimp [D] at hDH
      linarith only [hbound, hdiv, hDH, show 0 ≤ 1 / (mRatio * d) by positivity]
    · have hden : 0 < w * d := mul_pos hw hd
      have hdiv : |lineOffset t h v / (w * d)| ≤ H / (mRatio * d) := by
        rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
        calc
          _ ≤ scaleW μ n t * H := hvH.trans (mul_le_mul_of_nonneg_right hwn (zero_le_one.trans hH))
          _ = H / (mRatio * d) * (w * d) := by dsimp [w]; field_simp
      simp only [profileCostMeshIndex]
      have hbound := profileCost_abs_floor_le (lineOffset t h v / (w * d))
      have he : D * H = 2 * H + (9 / (mRatio * d)) * H + H / (mRatio * d) := by
        dsimp [D]
        ring
      rw [he]
      linarith only [hbound, hdiv, hH, show 0 ≤ 9 / (mRatio * d) * H by positivity]
  have hL := hLog x hx (hxy.trans hy) hW.1
  have hR := hLog y (hx.trans hxy) hy hW.2
  have hZ := profileCost_log_sum_budget hz hD (S := 1) le_rfl hH
  simp only [mul_one, Real.log_one, add_zero] at hZ
  exact (show _ ≤ z + 8 * Real.log (D * H) by linarith only [hL, hR]).trans hZ

end FPPCurvature
