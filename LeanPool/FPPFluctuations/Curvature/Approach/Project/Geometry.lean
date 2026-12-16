/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI

/-! Nested grid cylinders and the geometry of retaining a failed radius test (pl:4213–4215). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- After rounding to the two grids, both small collar cuts lie inside the large middle window. -/
theorem project_grid_collars_inside (T₀ ρ ρ' : ℕ) (hρ : 1 ≤ ρ) (hρ' : 1 ≤ ρ') (i : ℤ)
    (hsep : (4 * ((T₀ : ℝ) + 2) + 1) * ρ' ≤ ρ) :
    gridCut ρ i - (T₀ + 1 : ℕ) * ρ ≤ gridCut ρ' i - 2 * (T₀ + 2 : ℕ) * ρ' ∧
    gridCut ρ' i + 2 * (T₀ + 2 : ℕ) * ρ' ≤ gridCut ρ i + (T₀ + 1 : ℕ) * ρ := by
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_gridCut_sub_le ρ hρ i)
  obtain ⟨hl', hr'⟩ := abs_le.mp (abs_gridCut_sub_le ρ' hρ' i)
  simp only [Int.cast_sub] at hl hr hl' hr'
  have h : (0 : ℝ) ≤ (T₀ : ℝ) * ρ := by positivity
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [hr, hl', hsep, h]
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [hl, hr', hsep, h]

/-- Every failing cut or interval of the original radius is in the larger middle window. -/
theorem project_grid_middle_contains (T₀ ρ : ℕ) (hρ : 1 ≤ ρ) (i : ℤ) :
    gridCut ρ i - (T₀ + 1 : ℕ) * ρ ≤ i - (T₀ : ℤ) * ρ ∧
    i + (T₀ : ℤ) * ρ ≤ gridCut ρ i + (T₀ + 1 : ℕ) * ρ := by
  obtain ⟨hl, hr⟩ := abs_le.mp (abs_gridCut_sub_le ρ hρ i)
  simp only [Int.cast_sub] at hl hr
  have hn : (0 : ℝ) ≤ ρ := by positivity
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [hr, hn]
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith only [hl, hn]

theorem project_abs_offset_trans (t : ℝ) (u v w : Vertex 1) :
    |lineOffset t 0 (u - w)| ≤ |lineOffset t 0 (u - v)| + |lineOffset t 0 (v - w)| := by
  rw [← lineOffset_sub t 0 w u, ← lineOffset_sub t 0 v u, ← lineOffset_sub t 0 w v]
  exact abs_sub_le _ _ _

/-- The two rounded centers differ in offset by at most the sum of their widths. -/
theorem project_grid_offset_bound (μ : PtNorm 1) (t : ℝ) (L ρ ρ' : ℕ) (hρ : 1 ≤ ρ)
    (hρ' : 1 ≤ ρ') (i h : ℤ) (hW : 1 ≤ scaleW μ (ρ * L) t) (hW' : 1 ≤ scaleW μ (ρ' * L) t) :
    |lineOffset t 0 (cutSite L (gridCut ρ' i) (gridHeight μ t L ρ' i h) -
        cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))| ≤
      scaleW μ (ρ * L) t + scaleW μ (ρ' * L) t := by
  have h₀ := abs_lineOffset_sub_gridHeight_le μ t L ρ hρ i h hW
  have h₁ := abs_lineOffset_sub_gridHeight_le μ t L ρ' hρ' i h hW'
  have he := project_abs_offset_trans t
    (cutSite L (gridCut ρ' i) (gridHeight μ t L ρ' i h)) (cutSite L i h)
    (cutSite L (gridCut ρ i) (gridHeight μ t L ρ i h))
  rw [← lineOffset_sub t 0 (cutSite L i h), abs_sub_comm, lineOffset_sub] at he
  exact he.trans ((add_le_add h₁ h₀).trans_eq (add_comm ..))

/-- The layer and range bounds give inclusion of the two resampling holes. -/
theorem project_resampleCylinderEdges_subset (μ : PtNorm 1) (t : ℝ) (L ρ ρ' T : ℕ)
    (D : ℝ) (κ κ' y y' : ℤ)
    (h₀ : κ - T * ρ ≤ κ' - T * ρ') (h₁ : κ' + T * ρ' ≤ κ + T * ρ)
    (hoff : |lineOffset t 0 (cutSite L κ' y' - cutSite L κ y)| ≤
      scaleW μ (ρ * L) t + scaleW μ (ρ' * L) t)
    (hW : D * scaleW μ (ρ' * L) t + (scaleW μ (ρ * L) t + scaleW μ (ρ' * L) t) ≤
      D * scaleW μ (ρ * L) t) :
    resampleCylinderEdges μ t L ρ' T D κ' y' ⊆ resampleCylinderEdges μ t L ρ T D κ y := by
  intro e he
  refine ⟨he.1, h₀.trans he.2.1, he.2.2.1.trans_le h₁, fun v hv => ?_⟩
  obtain ⟨hv₀, hv₁, hvW⟩ := he.2.2.2 v hv
  refine ⟨(mul_le_mul_of_nonneg_right h₀ (Int.natCast_nonneg L)).trans hv₀,
    hv₁.trans (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg L)), ?_⟩
  exact (project_abs_offset_trans t v (cutSite L κ' y') (cutSite L κ y)).trans
    ((add_le_add hvW hoff).trans hW)

/-- A sufficiently long interval retains a subinterval on one side of the hole. -/
theorem project_interval_retained {a b lo hi : ℤ} {s : ℝ} (hs : 0 < s) (horder : lo ≤ hi)
    (hlen : s ≤ ((b - a : ℤ) : ℝ)) (hgap : ((hi - lo : ℤ) : ℝ) ≤ s / 5) :
    (∃ j, a ≤ j ∧ j ≤ b ∧ j ≤ lo ∧ s ≤ 5 * ((j - a : ℤ) : ℝ)) ∨
    (∃ j, a ≤ j ∧ j ≤ b ∧ hi ≤ j ∧ s ≤ 5 * ((b - j : ℤ) : ℝ)) := by
  have hab : a ≤ b := by
    have hh := hs.le.trans hlen
    exact sub_nonneg.mp (by exact_mod_cast hh)
  by_cases hob : b ≤ lo
  · exact Or.inl ⟨b, hab, le_rfl, hob, by linarith only [hs, hlen]⟩
  by_cases hoa : hi ≤ a
  · exact Or.inr ⟨a, le_rfl, hab, hoa, by linarith only [hs, hlen]⟩
  by_cases hl : s ≤ 5 * ((lo - a : ℤ) : ℝ)
  · have hl' : a ≤ lo := by
      have hh : (0 : ℝ) ≤ ((lo - a : ℤ) : ℝ) := by linarith only [hl, hs]
      exact sub_nonneg.mp (by exact_mod_cast hh)
    exact Or.inl ⟨lo, hl', le_of_not_ge hob, le_rfl, hl⟩
  right
  have hright : s ≤ 5 * ((b - hi : ℤ) : ℝ) := by
    have hgap' : (0 : ℝ) ≤ ((hi - lo : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr horder
    push_cast at hgap hlen hl hgap' ⊢
    linarith only [hgap, hlen, hl, hs]
  have hright' : hi ≤ b := by
    have hh : (0 : ℝ) ≤ ((b - hi : ℤ) : ℝ) := by linarith only [hright, hs]
    exact sub_nonneg.mp (by exact_mod_cast hh)
  exact ⟨hi, le_of_not_ge hoa, hright', le_rfl, hright⟩

private theorem project_offset_cut_increment (t : ℝ) (L : ℕ) (k l x y : ℤ) :
    lineOffset t 0 (cutSite L k x - cutSite L l y) =
      ((x - y : ℤ) : ℝ) - t * (((k - l) * L : ℤ) : ℝ) := by
  change ((x - y : ℤ) : ℝ) - 0 - t * ((k * L - l * L : ℤ) : ℝ) = _
  rw [sub_zero, sub_mul]

/-- Moving a failing cut by the length of the small interval keeps half of its separation,
provided each old walk has the regular-radius motion bound there. -/
theorem project_cut_gap_after_move (t : ℝ) (L : ℕ) (k l x x' y y' : ℤ) (w : ℝ)
    (hgap : w < |((x - x' : ℤ) : ℝ)|)
    (h₁ : |lineOffset t 0 (cutSite L k x - cutSite L l y)| ≤ w / 4)
    (h₂ : |lineOffset t 0 (cutSite L k x' - cutSite L l y')| ≤ w / 4) :
    w / 2 < |((y - y' : ℤ) : ℝ)| := by
  rw [project_offset_cut_increment] at h₁ h₂
  let d := t * (((k - l) * L : ℤ) : ℝ)
  have he : ((x - x' : ℤ) : ℝ) =
      ((((x - y : ℤ) : ℝ) - d) - (((x' - y' : ℤ) : ℝ) - d)) + ((y - y' : ℤ) : ℝ) := by
    push_cast
    ring
  have h := (abs_sub_le (((x - y : ℤ) : ℝ) - d) 0 (((x' - y' : ℤ) : ℝ) - d))
  rw [sub_zero, zero_sub, abs_neg] at h
  have hh := (abs_add_le ((((x - y : ℤ) : ℝ) - d) - (((x' - y' : ℤ) : ℝ) - d))
    ((y - y' : ℤ) : ℝ)).trans (add_le_add_left h _)
  rw [← he] at hh
  linarith only [hh, hgap, h₁, h₂]

end FPPCurvature
