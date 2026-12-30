/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.Inputs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.BoxPotential
import Mathlib.Analysis.Normed.Affine.Convex

/-! # Finite deterministic sets for the random cut points

Tracking confines a cut to a bounded
region; its incident edge has both endpoints in one deterministic finite box.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Roads

theorem norm_toPlane_sub_of_adj {u v : ℤ × ℤ} (huv : grid.Adj u v) :
    ‖toPlane v - toPlane u‖ = 1 := by
  have he : ‖toPlane v - toPlane u‖ ^ 2 = 1 := by
    rw [Convex.norm_sq_eq]
    simp only [PiLp.sub_apply, toPlane, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases Shape.grid_adj_iff.1 huv with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals
      have hh0 := congrArg (fun z : ℤ => (z : ℝ)) h0
      have hh1 := congrArg (fun z : ℤ => (z : ℝ)) h1
      push_cast at hh0 hh1
      simp only [hh0, hh1, sub_self]
      norm_num
  nlinarith only [he, norm_nonneg (toPlane v - toPlane u)]

theorem endpoint_norm_le_of_mem_segment {u v : ℤ × ℤ} (huv : grid.Adj u v)
    {x : Plane} (hx : x ∈ segment ℝ (toPlane u) (toPlane v)) :
    ‖toPlane u‖ ≤ ‖x‖ + 1 ∧ ‖toPlane v‖ ≤ ‖x‖ + 1 := by
  have hd := (mem_segment_iff_wbtw.1 hx).dist_add_dist
  have hdist : dist (toPlane u) (toPlane v) = 1 := by
    rw [dist_eq_norm, norm_sub_rev]
    exact norm_toPlane_sub_of_adj huv
  rw [hdist] at hd
  have hdu : dist (toPlane u) x ≤ 1 := by linarith only [hd, dist_nonneg (x := x) (y := toPlane v)]
  have hdv : dist (toPlane v) x ≤ 1 := by
    rw [dist_comm]
    linarith only [hd, dist_nonneg (x := toPlane u) (y := x)]
  constructor
  · calc
      _ = ‖(toPlane u - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖toPlane u - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ _ := by rw [← dist_eq_norm]; linarith only [hdu]
  · calc
      _ = ‖(toPlane v - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖toPlane v - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ _ := by rw [← dist_eq_norm]; linarith only [hdv]

theorem norm_le_of_tracking {n : ℕ+} (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (d : Plane) (r t : ℝ) {x : Plane}
    (hx : ‖frame ((1 / (n : ℝ)) • x - t • d)‖ ≤ r) :
    ‖x‖ ≤ (n : ℝ) * (‖frame.symm.toContinuousLinearMap‖ * |r| + |t| * ‖d‖) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have he : ‖(1 / (n : ℝ)) • x - t • d‖ ≤ ‖frame.symm.toContinuousLinearMap‖ * |r| := by
    calc
      _ = ‖frame.symm (frame ((1 / (n : ℝ)) • x - t • d))‖ := by
        rw [frame.symm_apply_apply]
      _ ≤ _ := (frame.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self r)) (norm_nonneg _))
  have hs : ‖(1 / (n : ℝ)) • x‖ ≤ ‖frame.symm.toContinuousLinearMap‖ * |r| + |t| * ‖d‖ := by
    calc
      _ = ‖((1 / (n : ℝ)) • x - t • d) + t • d‖ := by rw [sub_add_cancel]
      _ ≤ ‖(1 / (n : ℝ)) • x - t • d‖ + ‖t • d‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul, Real.norm_eq_abs]; exact add_le_add he le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div] at hs
  have hh := mul_le_mul_of_nonneg_left hs hn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hh

theorem mem_vertexBox_of_norm_le {N : ℕ} {z : ℤ × ℤ} (hz : ‖toPlane z‖ ≤ N) :
    z ∈ Calibration.vertexBox N := by
  have h0 := abs_le.mp ((Shape.abs_fst_le_norm_toPlane z).trans hz)
  have h1 := abs_le.mp ((Shape.abs_snd_le_norm_toPlane z).trans hz)
  simp only [Calibration.vertexBox, Finset.mem_Icc, Prod.le_def]
  exact ⟨⟨by exact_mod_cast h0.1, by exact_mod_cast h1.1⟩,
    ⟨by exact_mod_cast h0.2, by exact_mod_cast h1.2⟩⟩

theorem exists_ae_cut_vertices_mem_box {P : Measure Config} [IsProbabilityMeasure P]
    {n : ℕ+} {frame : Plane ≃L[ℝ] (Fin 2 → ℝ)} {d : Plane} {r : ℝ} {U : PrivateField}
    (R : AdmissibleRoad P n frame d r U) (t : ℝ) :
    letI := U.sampleMeasurable
    ∃ N : ℕ, ∀ᵐ q ∂(P.prod (Measure.infinitePi U.law)),
      (R.rule q).val.1 ⌊cutParameter (R.rule q) t⌋ ∈ Calibration.vertexBox N ∧
      (R.rule q).val.1 (⌊cutParameter (R.rule q) t⌋ + 1) ∈ Calibration.vertexBox N := by
  let := U.sampleMeasurable
  let C := (n : ℝ) * (‖frame.symm.toContinuousLinearMap‖ * |r| + |t| * ‖d‖) + 1
  obtain ⟨N, hN⟩ := exists_nat_ge C
  dsimp only [C] at hN
  refine ⟨N, ?_⟩
  filter_upwards [ae_roadCut_tracking R] with q hq
  have hp := endpoint_norm_le_of_mem_segment ((R.rule q).property.1 _)
    (walkPoint_mem_segment (R.rule q) (cutParameter (R.rule q) t))
  have hx := norm_le_of_tracking frame d r t (hq t)
  change ‖walkPoint (R.rule q) (cutParameter (R.rule q) t)‖ ≤ _ at hx
  exact ⟨mem_vertexBox_of_norm_le (hp.1.trans (by linarith only [hx, hN])),
    mem_vertexBox_of_norm_le (hp.2.trans (by linarith only [hx, hN]))⟩

end AhlbergHoffman.Strict.Roads
