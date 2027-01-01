/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Uniform

/-! # The moving-front intensity from the same native preparation -/

@[expose] public section

open Complex Filter Set C19SpeedLimit
open scoped Topology

namespace Moshinsky
noncomputable section

private theorem width_error_uniform {t₀ T : ℝ} (ht₀ : 0 < t₀) {δ : ℝ} (hd : 0 < δ) :
    ∃ W > 0, ∀ width ≥ W, ∀ t ∈ Icc t₀ T,
      ‖apertureProfile t width 0 - edgeLimit t‖ < δ := by
  let K (t : ℝ) := ‖gaussianScale (imaginaryParameter t)‖ * (4 * t)
  have hn : Continuous (imaginaryParameter : ℝ → ℂ) := by
    unfold imaginaryParameter
    fun_prop
  have hK : ContinuousOn K (Icc t₀ T) := by
    intro t ht
    have hs : ContinuousAt (fun s : ℝ => gaussianScale (imaginaryParameter s)) t :=
      (gaussianScale_continuousAt_imaginary (ht₀.trans_le ht.1)).comp
        (f := imaginaryParameter) (x := t) hn.continuousAt
    exact (hs.norm.mul (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hK
  let W := 1 + max 0 B / δ
  have hW : 0 < W := by
    dsimp [W]
    positivity
  refine ⟨W,hW,fun width hw t ht => ?_⟩
  have hwpos := hW.trans_le hw
  refine (aperture_edge_width_error (ht₀.trans_le ht.1) hwpos).trans_lt ?_
  apply (div_lt_iff₀ hwpos).2
  have hk : K t ≤ B := hB ⟨t,ht,rfl⟩
  have hwd : δ * W ≤ δ * width := mul_le_mul_of_nonneg_left hw hd.le
  have he : δ * W = δ + max 0 B := by
    unfold W
    field_simp [hd.ne']
  linarith [le_max_right (0 : ℝ) B]

private theorem intensity_near_half {z w : ℂ} (hw : ‖w‖ = 1 / 2)
    {ε : ℝ}
    (h : ‖z - w‖ < min 1 (ε / 2)) : |intensity z - 1 / 4| < ε := by
  have h1 := h.trans_le (min_le_left _ _)
  have h2 := h.trans_le (min_le_right _ _)
  have hn := abs_norm_sub_norm_le z w
  have hz : ‖z‖ + ‖w‖ ≤ 2 := by linarith [norm_sub_norm_le z w]
  rw [intensity, show (1 / 4 : ℝ) = ‖w‖^2 by rw [hw]; norm_num,
    show ‖z‖^2 - ‖w‖^2 = (‖z‖-‖w‖)*(‖z‖+‖w‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  exact (mul_le_mul hn hz (by positivity) (norm_nonneg _)).trans_lt (by linarith)

/-- For any sufficiently wide aperture, a single prepared packet yields
the quarter-intensity benchmark along the moving front throughout a
compact positive-time interval, with one error tolerance at actual ticks. -/
theorem native_moving_front_quarter_uniform {h p t₀ T : ℝ} (hs : StableBand h)
    (ht₀ : 0 < t₀) (htT : t₀ ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ W > 0, ∀ width ≥ W, ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ t ∈ Icc t₀ T, ∀ j : Fin 2,
        |intensity (packetObservation L h (movingDensity d width p)
          (R / M) (-(M : ℤ)) (2 * M) t (2 * t*p) j) - 1 / 4| < ε := by
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ / 2 := div_pos (lt_min zero_lt_one (by positivity)) (by norm_num)
  have hT : 0 ≤ T := ht₀.le.trans htT
  have hX : 0 ≤ 2 * T * |p| :=
    mul_nonneg (mul_nonneg (by norm_num) hT) (abs_nonneg p)
  obtain ⟨W,hW,hE⟩ := width_error_uniform (T := T) ht₀ hδ
  refine ⟨W,hW,fun width hw => ?_⟩
  obtain ⟨d,R,M,N,hd,hR,hM,hU⟩ := native_moving_shutter_uniform
    (p := p) (T := T) (X := 2 * T*|p|) hs ht₀ htT hX (hW.trans_le hw).le hδ
  refine ⟨d,R,M,N,hd,hR,hM,fun L _ hL t ht j => ?_⟩
  let x := 2 * t*p
  have htpos := ht₀.trans_le ht.1
  have hx : |x| ≤ 2 * T*|p| := by
    unfold x
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos htpos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) (abs_nonneg p)
  have hfirst := hU L hL t ht x hx j
  let z := incidentPhase p t x * edgeLimit t
  have hnorm : ‖edgeLimit t‖ = 1 / 2 := by
    have hb := edgeLimit_quarter htpos
    unfold intensity at hb
    have he : ‖edgeLimit t‖^2 = (1 / 2 : ℝ)^2 := by rw [hb]; norm_num
    exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp he
  have hz : ‖z‖ = 1 / 2 := by unfold z; rw [norm_mul, incidentPhase_norm, one_mul, hnorm]
  have hsecond : ‖movingAperture p t width x - z‖ < δ / 2 := by
    unfold z
    rw [movingAperture_translation htpos, ← mul_sub, norm_mul, incidentPhase_norm, one_mul]
    have hx0 : frontCoordinate p t x = 0 := by unfold frontCoordinate x; exact sub_self _
    rw [hx0]
    exact hE width hw t ht
  apply intensity_near_half hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (movingAperture p t width x) z).trans_lt ?_
  change _ < δ
  linarith only [hfirst,hsecond]

end
end Moshinsky
