/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith

/-! Rounding a one-layer continuation of the chord in l:center (pl:3786–3797). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Filter

private theorem center_abs_deriv_slopeCost_le (μ : PtNorm 1) (t : ℝ) :
    |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) := by
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lip' (apply_nonneg _ _) (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_slopeCost_sub_le μ x t)

/-- Rounding the transverse increment changes the tangent-profile cost by a bounded amount
per unit of rounding error, uniformly in the positive lag. -/
theorem center_profileK_round_bound (μ : PtNorm 1) (t : ℝ) {l : ℝ} (hl : 0 < l) (w d : ℝ) :
    |profileK μ t l (w + d) - profileK μ t l w| ≤ 2 * μ.val (pt2 0 1) * |d| := by
  rw [profileK_eq μ t hl.ne', profileK_eq μ t hl.ne']
  let a := slopeCost μ (t + (w + d) / l) - slopeCost μ (t + w / l)
  have he : l * (slopeCost μ (t + (w + d) / l) - slopeCost μ t) -
      deriv (slopeCost μ) t * (w + d) -
      (l * (slopeCost μ (t + w / l) - slopeCost μ t) - deriv (slopeCost μ) t * w) =
        l * a + -(deriv (slopeCost μ) t * d) := by dsimp [a]; ring
  have ha := abs_slopeCost_sub_le μ (t + (w + d) / l) (t + w / l)
  change |a| ≤ _ at ha
  rw [show t + (w + d) / l - (t + w / l) = d / l by ring,
    abs_div, abs_of_pos hl] at ha
  rw [he]
  calc
    _ ≤ l * |a| + |deriv (slopeCost μ) t| * |d| := by
      simpa only [abs_neg, abs_mul, abs_of_pos hl] using abs_add_le (l * a)
        (-(deriv (slopeCost μ) t * d))
    _ ≤ l * (μ.val (pt2 0 1) * (|d| / l)) + μ.val (pt2 0 1) * |d| :=
      add_le_add (mul_le_mul_of_nonneg_left ha hl.le)
        (mul_le_mul_of_nonneg_right (center_abs_deriv_slopeCost_le μ t) (abs_nonneg d))
    _ = _ := by field_simp; ring

/-- Extending a portion using its chord slope and subtracting the cost of the extension yields
a lower comparison with tolerance `3 ε`. The two rounding errors are uniformly bounded. -/
theorem center_chord_padding_budget (μ : PtNorm 1) (t : ℝ)
    {l L w δ ε A E₁ E₂ : ℝ} (hL : 0 < L) (hLl : L ≤ l)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hδ : |δ| ≤ 1 / 2)
    (hK : 0 ≤ profileK μ t l w)
    (h : (1 - ε) * profileK μ t (l + L) (w + (L * (w / l) + δ)) - E₁ ≤
      (1 + ε) * profileK μ t L (L * (w / l) + δ) + E₂ + A) :
    (1 - 3 * ε) * profileK μ t l w - (E₁ + E₂ + 2 * μ.val (pt2 0 1)) ≤ A := by
  have hl := hL.trans_le hLl
  have hll := add_pos hl hL
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  have hround {s : ℝ} (hs : 0 < s) (v : ℝ) :
      |profileK μ t s (v + δ) - profileK μ t s v| ≤ V :=
    (center_profileK_round_bound μ t hs v δ).trans (by
      change 2 * V * |δ| ≤ V
      nlinarith only [mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2 * V by positivity)])
  have hA := (abs_le.mp (hround hll (w + L * (w / l)))).1
  have hB := (abs_le.mp (hround hL (L * (w / l)))).2
  rw [← add_assoc] at h
  have h_ext : profileK μ t L (L * (w / l)) = (L / l) * profileK μ t l w := by
    unfold profileK
    rw [mul_div_cancel_left₀ _ hL.ne']
    field_simp
  have h_all :
      profileK μ t (l + L) (w + L * (w / l)) = (1 + L / l) * profileK μ t l w := by
    unfold profileK
    rw [show (w + L * (w / l)) / (l + L) = w / l by field_simp]
    field_simp
  rw [h_ext] at hB
  rw [h_all] at hA
  have h₁ := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hε')
  have h₂ := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1 + ε)
  have hsmall := mul_le_mul_of_nonneg_left ((div_le_one hl).mpr hLl)
    (mul_nonneg (by positivity : 0 ≤ 2 * ε) hK)
  linarith only [h, h₁, h₂, hsmall]

/-- At the left end the height is rounded down the chord, and the forward displacement
of the added layer is within half a lattice unit of the prescribed displacement. -/
theorem center_round_left (L : ℕ) (i y : ℤ) (t v : ℝ) :
    ∃ z : ℤ, |lineOffset t 0 (cutSite L i y - cutSite L (i - 1) z) - L * v| ≤ 1 / 2 := by
  let h := (y : ℝ) - (t + v) * L
  refine ⟨round h, ?_⟩
  have hE : lineOffset t 0 (cutSite L i y - cutSite L (i - 1) (round h)) - L * v =
      h - round h := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, h,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
    ring
  rw [hE]
  exact abs_sub_round h

/-- At the right end use the forward continuation of the same chord. -/
theorem center_round_right (L : ℕ) (i y : ℤ) (t v : ℝ) :
    ∃ z : ℤ, |lineOffset t 0 (cutSite L (i + 1) z - cutSite L i y) - L * v| ≤ 1 / 2 := by
  let h := (y : ℝ) + (t + v) * L
  refine ⟨round h, ?_⟩
  have hE : lineOffset t 0 (cutSite L (i + 1) (round h) - cutSite L i y) - L * v =
      (round h : ℝ) - h := by
    simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, h,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one]
    ring
  rw [hE, abs_sub_comm]
  exact abs_sub_round h

end FPPCurvature
