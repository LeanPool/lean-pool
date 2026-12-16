/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
public import LeanPool.FPPFluctuations.Lattice.ScCell.Defs
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate identities for the tilted extension and the far-chord estimate. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem upper_local_lambda_bounds {σ : ℤ} {t : ℝ} (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1)
    (ht : |t| ≤ 1) (hst : 0 ≤ (σ : ℝ) * t) :
    |(σ : ℝ)| ≤ 1 ∧ 1 ≤ 1 + (σ : ℝ) * t ∧ 1 + (σ : ℝ) * t ≤ 2 := by
  have hs : |(σ : ℝ)| ≤ 1 := by rcases hσ with rfl | rfl | rfl <;> norm_num
  have h := mul_le_mul hs ht (abs_nonneg _) zero_le_one
  rw [← abs_mul, abs_of_nonneg hst, one_mul] at h
  exact ⟨hs, by linarith only [hst], by linarith only [h]⟩

theorem upper_local_coordinates (σ : ℤ) {n t w : ℝ} (hn : n ≠ 0) (hw : w ≠ 0)
    (hlam : 1 + (σ : ℝ) * t ≠ 0) (q : Vertex 1) :
    (q.1 : ℝ) = n * upperAdaptedR σ n t q -
      σ * (w / (1 + σ * t)) * upperAdaptedY σ n t w q ∧
    (q.2 0 : ℝ) = t * n * upperAdaptedR σ n t q +
      (w / (1 + σ * t)) * upperAdaptedY σ n t w q := by
  have hy : (w / (1 + (σ : ℝ) * t)) * upperAdaptedY σ n t w q =
      (q.2 0 : ℝ) - t * n * upperAdaptedR σ n t q := by
    unfold upperAdaptedY
    exact mul_div_cancel₀ _ (div_ne_zero hw hlam)
  constructor
  · rw [mul_assoc, hy]
    unfold upperAdaptedR
    field_simp
    ring
  · rw [hy]
    ring

theorem upper_local_coordY (σ : ℤ) {n t w : ℝ} (hn : n ≠ 0) (hw : w ≠ 0)
    (hlam : 1 + (σ : ℝ) * t ≠ 0) (q : Vertex 1) :
    scCoordY t w q = upperAdaptedY σ n t w q := by
  obtain ⟨hx, hy⟩ := upper_local_coordinates σ hn hw hlam q
  unfold scCoordY
  rw [hx, hy]
  apply (div_eq_iff hw).2
  have he : (w / (1 + (σ : ℝ) * t)) * (1 + (σ : ℝ) * t) = w :=
    div_mul_cancel₀ _ hlam
  linear_combination upperAdaptedY σ n t w q * he

theorem upper_local_coordR (σ : ℤ) {n t w : ℝ} (hn : n ≠ 0) (hw : w ≠ 0)
    (hlam : 1 + (σ : ℝ) * t ≠ 0) (q : Vertex 1) :
    scCoordR n q = upperAdaptedR σ n t q -
      σ * ((w / (1 + σ * t)) / n) * upperAdaptedY σ n t w q := by
  unfold scCoordR
  rw [(upper_local_coordinates σ hn hw hlam q).1]
  field_simp

theorem upper_local_form_eq_scLinear (μ : PtNorm 1) (t p : ℝ) (q : Vertex 1) :
    upperForm μ t p (point q) = scLinear μ t p q := by
  change (slopeCost μ t - t * p) * (q.1 : ℝ) + p * (q.2 0 : ℝ) = _
  unfold scLinear
  ring

theorem upper_local_point_eq (q : Vertex 1) : point q = pt2 q.1 (q.2 0) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i
    rfl

theorem upper_local_form_sub (μ : PtNorm 1) (t p : ℝ) (a b : Vertex 1) :
    upperForm μ t p (point (a - b)) =
      upperForm μ t p (point a) - upperForm μ t p (point b) := by
  simp only [upper_local_form_eq_scLinear, scLinear, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
    Int.cast_sub]
  ring

theorem upper_local_pt2_decompose (s d t a : ℝ) :
    pt2 (s - a * d) (t * s + d) = s • pt2 1 t + d • pt2 (-a) 1 := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change s - a * d = s * 1 + d * (-a)
    ring
  · ext i
    fin_cases i
    change t * s + d = s * t + d * 1
    ring

end FPPCurvature
