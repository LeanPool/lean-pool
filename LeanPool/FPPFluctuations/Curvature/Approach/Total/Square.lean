/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.Total.Grid
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Move

/-! Locating the shifted box and the opposite cut endpoints in the compactness square. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem encounter_scaled_square (μ : PtNorm 1) (t : ℝ) {L ρ D : ℕ} (hL : 0 < L)
    (hρ : 0 < ρ) (hD : 0 < D) (i h : ℤ)
    (hwidth : (D : ℝ) ≤ scaleW μ (ρ * L) t) {B M : ℝ} (hB : 5 ≤ B) (hM : M + 1 ≤ B)
    {j w : ℤ} (hj : |j - encounterGridCut ρ i| ≤ 2 * (ρ : ℤ))
    (hw : |lineOffset t 0 (cutSite L j w - cutSite L (encounterGridPoint t L ρ D i h).1
      (encounterGridPoint t L ρ D i h).2)| ≤ M * scaleW μ (ρ * L) t) :
    |scaledU (cutSite L i h) (ρ * L) (cutSite L j w)| ≤ B ∧
      |scaledY μ t (cutSite L i h) (ρ * L) (cutSite L j w)| ≤ B := by
  let z := encounterGridPoint t L ρ D i h
  let W := scaleW μ (ρ * L) t
  have hW : 0 < W := (show (0 : ℝ) < D by exact_mod_cast hD).trans_le hwidth
  have hr : 0 < (ρ : ℝ) * L := mul_pos (by exact_mod_cast hρ) (by exact_mod_cast hL)
  have hc := encounterGridCut_bounds hρ i
  have hh := abs_le.mp hj
  have hdist : |j - i| ≤ 5 * (ρ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hdist' : |(j : ℝ) - i| ≤ 5 * ρ := by exact_mod_cast hdist
  have hoff := encounterGridPoint_rounding t L ρ hD i h
  have hoff' : |lineOffset t 0 (cutSite L z.1 z.2 - cutSite L i h)| ≤ W := by
    exact hoff.trans (by linarith only [hW, hwidth])
  refine ⟨?_, ?_⟩
  · simp only [scaledU, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, abs_div,
      abs_of_pos hr]
    refine (div_le_iff₀ hr).mpr ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ))]
    calc
      _ ≤ (5 * (ρ : ℝ)) * L := mul_le_mul_of_nonneg_right hdist' (by positivity)
      _ ≤ B * ((ρ : ℝ) * L) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hB hr.le
  · rw [scaledY, abs_div, abs_of_pos hW]
    exact (div_le_iff₀ hW).mpr
      ((encounter_abs_lineOffset_le t hw hoff').trans
        (by simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hM hW.le))

end FPPCurvature
