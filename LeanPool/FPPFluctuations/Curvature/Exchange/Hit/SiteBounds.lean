/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Lattice.RegInputs.Scale
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Tactic.Linarith

/-! Scale and absolute site bounds for the original layer-end tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Under the uniform tilt bound the transverse scale is bounded linearly by the radius. -/
theorem hit_scaleW_le_linear (μ : PtNorm 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → scaleW μ s t ≤ D * s := by
  obtain ⟨C, hC, hshift⟩ := reg_scaleR_shift μ
  have hR₁ : 0 < scaleR μ 1 0 := (FPPLattice.Provider.scaleR_spec μ one_pos 0).1
  let D := (C * (scaleR μ 1 0 + Real.sqrt (5 / 4))) ^ 2
  refine ⟨D, by dsimp [D]; positivity, fun t ht s hs => ?_⟩
  have hscale : scaleR μ 1 t ≤ C * (scaleR μ 1 0 + Real.sqrt (5 / 4)) := by
    have h := hshift 0 t (by norm_num) (ht.trans (by norm_num)) 1 le_rfl
    simp only [sub_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (Real.sqrt_le_sqrt (ht.trans (by
      norm_num))) _) hC.le)
  have hpos : 0 < scaleR μ s t := (FPPLattice.Provider.scaleR_spec μ (zero_lt_one.trans_le hs) t).1
  have h := (scaleR_le_sqrt_mul μ one_pos hs t).trans
    (mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _))
  have hh := pow_le_pow_left₀ hpos.le h 2
  rwa [div_one, mul_pow, Real.sq_sqrt (zero_le_one.trans hs), mul_comm s] at hh

/-- The layer count used for the reference sample is at most the length parameter (k^{20}). -/
theorem hit_respLayers_le {k : ℕ} (hk : 1 ≤ k) {ζ : ℝ} (hζ : ζ ≤ 1 / 100) :
    respLayers ζ k ≤ k ^ 20 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := zero_lt_one.trans_le hkR
  unfold respLayers
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 20, ← Real.rpow_mul hkpos.le,
    ← Real.rpow_natCast (k : ℝ) 19, ← Real.rpow_sub hkpos]
  apply Real.rpow_le_rpow_of_exponent_le hkR
  norm_num
  linarith only [hζ]

/-- Points in the retained site set have bounded absolute coordinates when the number of layers
is at most twice the length parameter. -/
theorem hit_site_absolute_bounds {h₀ : ℝ} {n L d m : ℕ} (o : Site)
    (ho : o ∈ siteSet h₀ n L d m) (hm : m ≤ 2 * n) (hL : L ≤ n) :
    |((siteVertex L d o).1 : ℝ)| ≤ 2 * (n : ℝ) ^ 2 ∧
      |((siteVertex L d o).2 0 : ℝ)| ≤ (n : ℝ) ^ 3 / 2 := by
  have ho' := (Finset.mem_filter.mp ho).2
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  refine ⟨?_, ho'.2.2⟩
  rw [abs_of_nonneg (by positivity)]
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hL' : (L : ℝ) ≤ n := by exact_mod_cast hL
  have ha := mul_le_mul hm' hL' (Nat.cast_nonneg L) (by positivity : 0 ≤ (2 : ℝ) * n)
  nlinarith only [ha, ho'.2.1]

/-- Marked radii do not exceed the length parameter. -/
theorem hit_mark_radius_le_size {h₀ : ℝ} (hh₀ : 0 ≤ h₀) {k r : ℕ} (hk : 1 ≤ k)
    (hr : r ∈ markRadii h₀ k) : (r : ℝ) ≤ (k : ℝ) ^ 20 := by
  obtain ⟨_, _, _, _, hhi⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (1 : ℝ) ≤ (k : ℝ) ^ 20 := one_le_pow₀ hk'
  calc
    _ ≤ ((k : ℝ) ^ 20) ^ (1 - h₀ / 8) := hhi
    _ ≤ ((k : ℝ) ^ 20) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hh₀])
    _ = _ := Real.rpow_one _

end FPPCurvature
