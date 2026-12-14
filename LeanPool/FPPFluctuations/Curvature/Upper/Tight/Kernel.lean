/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Frame.Defs
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Visits
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Tactic.FieldSimp

/-! The crossing kernel is finite and dominates the free-cost lower bound (pl:1092). -/

public section

namespace FPPCurvature

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open scoped ENNReal

theorem upper_tight_kernel_eq (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1) (t p Q : ℝ)
    (N : ℕ) (hN : 2 ≤ N) (ω : Config 1) (i k : ℤ) :
    upperStripKernel μ σ t p Q 0 N ω i k =
      ((((corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k)).toReal -
        upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))) / Q : ℝ) : EReal) := by
  have hfin := corTime_lt_top hσ (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) ω
    (u := corVtx σ 0 i) (v := corVtx σ N k)
    (by simp [corInStrip]) (by simp [corInStrip])
  have he : (((corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k)).toReal : ℝ) : EReal) =
      (corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k) : EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hfin.ne)
      (EReal.coe_ennreal_ne_bot _)
  simp only [upperStripKernel, corColumn, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero,
    add_zero, zero_add]
  let r := (corTime σ 0 N ω (corVtx σ 0 i) (corVtx σ N k)).toReal
  let a := upperForm μ t p (point (corVtx σ N k - corVtx σ 0 i))
  change (_ - (a : EReal)) * ((1 / Q : ℝ) : EReal) = (((r - a) / Q : ℝ) : EReal)
  rw [div_eq_mul_one_div (r - a), EReal.coe_mul, EReal.coe_sub, he]

theorem upper_tight_free_le_corTime (σ : ℤ) (N : ℕ) (ω : Config 1) (u v : Vertex 1) :
    (passageTime ω u v : ℝ≥0∞) ≤ corTime σ 0 N ω u v :=
  le_iInf₂ fun γ _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω γ)

theorem upper_tight_face_R (σ : ℤ) (n t : ℝ) (l k : ℤ) :
    upperAdaptedR σ n t (corVtx σ l k) = (l : ℝ) / ((1 + σ * t) * n) := by
  unfold upperAdaptedR
  congr 1
  change ((l - σ * k : ℤ) : ℝ) + (σ : ℝ) * (k : ℝ) = (l : ℝ)
  push_cast
  ring

theorem upper_tight_face_Y (σ : ℤ) {n t : ℝ} (hn : n ≠ 0) (_hΛ : 1 + (σ : ℝ) * t ≠ 0)
    (w : ℝ) (l k : ℤ) :
    upperAdaptedY σ n t w (corVtx σ l k) =
      ((k : ℝ) - t * l / (1 + σ * t)) / (w / (1 + σ * t)) := by
  unfold upperAdaptedY
  rw [upper_tight_face_R]
  change ((k : ℝ) - t * n * ((l : ℝ) / ((1 + σ * t) * n))) / _ = _
  congr 2
  field_simp

theorem upper_tight_kernel_lower (μ : PtNorm 1) (σ : ℤ) (hσ : |σ| ≤ 1)
    (n t Q w p c H : ℝ) (hn : 0 < n) (hQ : 0 < Q) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hΛ : 0 < 1 + (σ : ℝ) * t) (N : ℕ) (hN : 2 ≤ N)
    (hNH : (N : ℝ) / ((1 + σ * t) * n) ≤ H) (ω : Config 1)
    (hω : upperLocalShortfall μ σ n t Q w p c (1 / 4) H 0 ω < ⊤) (i k : ℤ) :
    ((-(upperLocalShortfall μ σ n t Q w p c (1 / 4) H 0 ω).toReal -
      (|(i : ℝ) / (w / (1 + σ * t))| +
        |((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t))|) / 4 : ℝ) : EReal) ≤
      upperStripKernel μ σ t p Q 0 N ω i k := by
  let u := corVtx σ 0 i
  let v := corVtx σ N k
  have hr : -H ≤ upperAdaptedR σ n t (u - 0) ∧ upperAdaptedR σ n t (u - 0) ≤
      upperAdaptedR σ n t (v - 0) ∧ upperAdaptedR σ n t (v - 0) ≤ H := by
    simp only [sub_zero, u, v, upper_tight_face_R, Int.cast_zero, zero_div, Int.cast_natCast]
    exact ⟨neg_nonpos.mpr hH, by positivity, hNH⟩
  have hf := upper_local_shortfall_bound μ σ n t Q w p c (1 / 4) H 0 ω u v hr hω
  simp only [sub_zero, u, v, upper_tight_face_Y σ hn.ne' hΛ.ne', Int.cast_zero, mul_zero,
    zero_div, Int.cast_natCast] at hf
  have hg : (passageTime ω u v : ℝ) ≤ (corTime σ 0 N ω u v).toReal := by
    have hfin := corTime_lt_top hσ (by exact_mod_cast hN : (0 : ℤ) + 2 ≤ (N : ℤ)) ω
      (u := u) (v := v) (by simp [u, corInStrip]) (by simp [v, corInStrip])
    simpa only [ENNReal.coe_toReal] using
      ENNReal.toReal_mono hfin.ne (upper_tight_free_le_corTime σ N ω u v)
  rw [upper_tight_kernel_eq μ σ hσ t p Q N hN, EReal.coe_le_coe_iff]
  apply le_trans _ (div_le_div_of_nonneg_right (sub_le_sub_right hg _) hQ.le)
  linarith only [hf, mul_nonneg hc (abs_nonneg
    (((k : ℝ) - t * N / (1 + σ * t)) / (w / (1 + σ * t)) - (i : ℝ) / (w / (1 + σ * t))))]

end FPPCurvature
