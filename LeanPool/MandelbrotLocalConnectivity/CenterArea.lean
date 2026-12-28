/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DiskModel
public import LeanPool.MandelbrotLocalConnectivity.FirstStep
public import LeanPool.MandelbrotLocalConnectivity.Vertex

/-! # The area estimate (6.7) of [Jas26b]

`M i : ℍ → ℍ` are the lifts of the internal coordinates of the `n` basins to one universal
covering `p` of `ℂ \ W`. The parts of the
arms between the internal moduli `2^{-2^{-j}}` and `2^{-2^{-j-1}}` have disjoint neighborhoods
that are embedded in `ℂ \ W`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate UpperHalfPlane ENNReal

namespace MLC.FinOrb

/-- area of small hyperbolic disks -/
lemma volume_ball_ge (a : ℍ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ 2 / 4) ≤ volume (ball a r) :=
  by
  rw [UpperHalfPlane.volume_eq_lintegral, UpperHalfPlane.image_coe_ball]
  have ha := a.im_pos
  set S := ball ((a.center r : ℍ) : ℂ) (a.im * Real.sinh r) with hS
  have hsinh : r ≤ Real.sinh r := (Real.self_le_sinh_iff).2 hr.le
  have him : ∀ z ∈ S, z.im ≤ a.im * Real.exp r ∧ 0 < z.im := fun z hz =>
    by
    have h1 :=
      (abs_le.1
        ((abs_im_le_norm (z - (a.center r : ℂ))).trans
          (by simpa [dist_eq_norm] using (mem_ball.1 hz).le)))
    rw [sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.center_im] at h1
    have h2 :=
      (abs_lt.1
        ((abs_im_le_norm (z - (a.center r : ℂ))).trans_lt
          (by simpa [dist_eq_norm] using mem_ball.1 hz)))
    rw [sub_im, UpperHalfPlane.coe_im, UpperHalfPlane.center_im] at h2
    have h3 : Real.cosh r + Real.sinh r = Real.exp r := Real.cosh_add_sinh r
    have h4 := Real.sinh_lt_cosh r
    constructor
    · rw [← h3]; nlinarith [h1.2]
    · nlinarith [h2.1]
  have h1 :
    ∀ z ∈ S,
      ENNReal.ofReal ((1 / (a.im * Real.exp r)) ^ 2) ≤ ((1 / ‖z.im‖₊) ^ 2 : NNReal) :=
    fun z hz => by
    obtain ⟨h1, h2⟩ := him z hz
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [Real.norm_of_nonneg h2.le]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le h2 h1) 2
  refine le_trans ?_ (setLIntegral_mono' measurableSet_ball h1)
  rw [setLIntegral_const, Complex.volume_ball, ←
    ENNReal.ofReal_pow (by have := Real.sinh_pos_iff.2 hr; positivity), ←
    ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ←
    ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : Real.exp r ≤ 2.7182818286 := (Real.exp_le_exp.2 hr1).trans Real.exp_one_lt_d9.le
  have he0 := Real.exp_pos r
  have h2 :
    (1 / (a.im * Real.exp r)) ^ 2 * ((a.im * Real.sinh r) ^ 2 * (NNReal.pi : ℝ)) =
      Real.sinh r ^ 2 * π / Real.exp r ^ 2 :=
    by rw [NNReal.coe_real_pi]; field_simp
  rw [h2, div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : r ^ 2 ≤ Real.sinh r ^ 2 := pow_le_pow_left₀ hr.le hsinh 2
  have h4 : Real.exp r ^ 2 ≤ 7.5 := by nlinarith
  have h5 : r ^ 2 * Real.exp r ^ 2 ≤ Real.sinh r ^ 2 * 7.5 :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith [Real.pi_gt_three, sq_nonneg (Real.sinh r)]

lemma tanh_bounds :
    Real.tanh (1 / 2) ≥ 46 / 100 ∧
      Real.tanh (Real.log 2 / 4) ≤ 18 / 100 ∧ Real.tanh (1 / 8) ≥ 1 / 16 :=
  by
  have ht : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x / 2 ≤ Real.tanh x := fun x h0 h1 =>
    by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
    have h2 : x ≤ Real.sinh x := (Real.self_le_sinh_iff).2 h0
    have h3 : Real.cosh x ≤ 2 := by
      rw [Real.cosh_eq]
      have h4 := (Real.exp_le_exp.2 h1).trans Real.exp_one_lt_d9.le
      have h5 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    nlinarith
  refine ⟨?_, ?_, by have := ht (1 / 8) (by norm_num) (by norm_num); linarith⟩
  · rw [ge_iff_le, Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _), Real.sinh_eq,
      Real.cosh_eq]
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos (1 / 2)
    have h4 := Real.exp_one_gt_d9
    have h5 :
      0 ≤ Real.exp (1 / 2) * (0.54 * Real.exp (1 / 2) - 1.46 * Real.exp (-(1 / 2))) := by
      nlinarith
    have h6 := nonneg_of_mul_nonneg_right h5 h3
    linarith
  · have h1 : Real.log 2 / 4 ≤ 18 / 100 := by linarith [Real.log_two_lt_d9]
    have h0 : 0 ≤ Real.log 2 / 4 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    refine le_trans ?_ h1
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
    have h2 : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := fun x hx =>
      by
      have hm : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) :=
        by
        refine
          monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy =>
            ?_
        have h3 :
          HasDerivAt (fun x => x * Real.cosh x - Real.sinh x)
            (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
          ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
        rw [h3.deriv]
        rw [interior_Ici] at hy
        have := mul_pos (mem_Ioi.1 hy) (Real.sinh_pos_iff.2 (mem_Ioi.1 hy)); linarith
      have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
      simpa only [zero_mul, Real.sinh_zero, sub_self, sub_nonneg] using this
    exact h2 _ h0

/-- a univalent piece: the length of the image is controlled by the area of the image -/
lemma piece {M : ℍ → ℍ} (hM : Hol (up M)) {ζ : ℍ} (hi : InjOn M (ball ζ 1)) {z : ℍ}
    (hz : dist z ζ ≤ Real.log 2 / 2) :
    ENNReal.ofReal (dist (M z) (M ζ) ^ 2 / 10 ^ 9) ≤ volume (M '' ball ζ (1 / 4)) :=
  by
  obtain ⟨t1, t2, t3⟩ := tanh_bounds
  set F := dF M ζ with hF
  set ρ := Real.tanh (1 / 2) with hρ
  have hρ1 : ρ < 1 := Real.tanh_lt_one _
  have hρ0 : 0 < ρ := by linarith
  have hball : ∀ (r : ℝ) (z : ℍ), ‖ycay ζ z‖ < Real.tanh (r / 2) ↔ z ∈ ball ζ r :=
    fun r z => by
    rw [norm_ycay, mem_ball]
    constructor
    · intro h; by_contra! h2
      rcases h2.eq_or_lt with h3 | h3
      · rw [h3] at h; exact lt_irrefl _ h
      · exact absurd (tanh_lt (show r / 2 < dist z ζ / 2 by linarith)) (not_lt.2 h.le)
    · intro h; exact tanh_lt (by linarith)
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := fun u hu =>
    (hd_dF hM ζ ((by simpa using hu : ‖u‖ < ρ).trans hρ1)).differentiableWithinAt
  have hFi : InjOn F (ball 0 ρ) := fun u hu v hv huv =>
    by
    have hu' : ‖u‖ < ρ := by simpa using hu
    have hv' : ‖v‖ < ρ := by simpa using hv
    obtain ⟨x, rfl⟩ := ycay_surj ζ (hu'.trans hρ1)
    obtain ⟨y, rfl⟩ := ycay_surj ζ (hv'.trans hρ1)
    rw [hF, dF_ycay, dF_ycay] at huv
    have h1 : M x = M y := by
      have := congrArg (cay (M ζ)) huv
      rw [cay_ycay, cay_ycay] at this; exact UpperHalfPlane.ext this
    rw [hi ((hball 1 x).1 hu') ((hball 1 y).1 hv') h1]
  -- Rescale the map to the unit disk.
  set G : ℂ → ℂ := fun u => F (ρ * u) with hG
  have hmem : ∀ u : ℂ, u ∈ ball (0 : ℂ) 1 → (ρ : ℂ) * u ∈ ball (0 : ℂ) ρ := fun u hu =>
    by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
    have : ‖u‖ < 1 := by simpa using hu
    nlinarith
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hGd : DifferentiableOn ℂ G (ball 0 1) := hFd.comp (by fun_prop) hmem
  have hGi : InjOn G (ball 0 1) := fun u hu v hv h =>
    mul_left_cancel₀ hρc (hFi (hmem u hu) (hmem v hv) h)
  have hG' : deriv G 0 = deriv F 0 * ρ :=
    by
    have h1 : HasDerivAt F (deriv F 0) (ρ * 0) := by
      rw [mul_zero]; exact (hFd.differentiableAt (ball_mem_nhds _ hρ0)).hasDerivAt
    have h2 :=
      HasDerivAt.comp (h₂ := F) (h := fun u : ℂ => (ρ : ℂ) * u) (0 : ℂ) h1
        ((hasDerivAt_id (0 : ℂ)).const_mul (ρ : ℂ))
    have h3 : deriv G 0 = deriv F 0 * (ρ * 1) := h2.deriv
    rw [h3, mul_one]
  set κ := ‖deriv F 0‖ with hκ
  have hF0 : F 0 = 0 := dF_zero M ζ
  have hκ1 : κ ≤ 1 :=
    by
    have :=
      norm_deriv_le_one_of_mapsTo_ball (f := dF M ζ) (c := 0) (R := 1)
        (fun u hu => (hd_dF hM ζ (by simpa using hu)).differentiableWithinAt)
        (by rw [dF_zero]; exact dF_maps M ζ) one_pos
    exact this
  have hκ0 : 0 < κ :=
    norm_pos_iff.2
      (MLC.Koebe.deriv_ne_zero_of_injOn isOpen_ball hFd hFi (mem_ball_self hρ0))
  -- Estimate the hyperbolic distance.
  have hd : dist (M z) (M ζ) ≤ 160 * κ :=
    by
    have h1 : ‖ycay ζ z‖ ≤ 18 / 100 := by
      rw [norm_ycay]; refine le_trans ?_ t2
      rcases (show dist z ζ / 2 ≤ Real.log 2 / 4 by linarith).eq_or_lt with h | h
      · rw [h]
      · exact (tanh_lt h).le
    have h2 : ‖ycay ζ z / ρ‖ ≤ 2 / 5 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ0.le, div_le_iff₀ hρ0]; linarith
    have h3 :=
      MLC.Vertex.koebe_lip hGd hGi (ρ := 2 / 5) (by norm_num) (x := 0) (y := ycay ζ z / ρ)
        (by norm_num) h2
    have h4 : G (ycay ζ z / ρ) = ycay (M ζ) (M z) := by
      simp only [hG]
      rw [mul_div_cancel₀ _ hρc, hF, dF_ycay]
    have h5 : G 0 = 0 := by simp [hG, hF0]
    rw [h4, h5, sub_zero, sub_zero, hG', norm_mul, norm_real,
      Real.norm_of_nonneg hρ0.le] at h3
    have h6 : ‖ycay (M ζ) (M z)‖ ≤ 40 * κ :=
      by
      refine h3.trans ?_
      calc
        8 / (1 - 2 / 5) ^ 3 * (κ * ρ) * ‖ycay ζ z / ρ‖ ≤
            8 / (1 - 2 / 5) ^ 3 * (κ * 1) * (2 / 5) :=
          by gcongr
        _ ≤ 40 * κ := by norm_num; linarith
    rw [norm_ycay] at h6
    have h7 : dist (M z) (M ζ) ≤ 1 :=
      (schwarz_pick hM z ζ).trans (hz.trans (by linarith [Real.log_two_lt_d9]))
    have h0 : 0 ≤ dist (M z) (M ζ) := dist_nonneg
    have h8 : dist (M z) (M ζ) / 2 / 2 ≤ Real.tanh (dist (M z) (M ζ) / 2) :=
      by
      set x := dist (M z) (M ζ) / 2
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by simp only [x]; linarith
      rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos _)]
      have h2 : x ≤ Real.sinh x := (Real.self_le_sinh_iff).2 hx0
      have h3 : Real.cosh x ≤ 2 := by
        rw [Real.cosh_eq]
        have h4 := (Real.exp_le_exp.2 hx1).trans Real.exp_one_lt_d9.le
        have h5 : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        linarith
      nlinarith
    linarith
  -- Estimate the area from the image disk.
  have hsub : ball (M ζ) (κ / 64) ⊆ M '' ball ζ (1 / 4) := fun x hx =>
    by
    have hs : (0 : ℝ) < 1 / 16 := by norm_num
    have h16 : ball (0 : ℂ) (1 / 16) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
    have h1 := MLC.koebe.quarter hs (hFd.mono h16) (hFi.mono h16)
    have h2 : ‖ycay (M ζ) x‖ < 1 / 16 * κ / 4 :=
      by
      rw [norm_ycay]
      have h3 : dist x (M ζ) < κ / 64 := hx
      have h4 : Real.tanh (dist x (M ζ) / 2) ≤ dist x (M ζ) / 2 :=
        by
        have h0 : 0 ≤ dist x (M ζ) / 2 := by positivity
        rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _)]
        set y := dist x (M ζ) / 2
        have h5 : y ≤ 1 := by simp only [y]; linarith
        have h6 : |Real.sinh y / 1| ≤ |Real.sinh y| := by simp
        have hm : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) :=
          by
          refine
            monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
              fun y hy => ?_
          have h3 :
            HasDerivAt (fun x => x * Real.cosh x - Real.sinh x)
              (1 * Real.cosh y + y * Real.sinh y - Real.cosh y) y :=
            ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
          rw [h3.deriv]
          rw [interior_Ici] at hy
          have := mul_pos (mem_Ioi.1 hy) (Real.sinh_pos_iff.2 (mem_Ioi.1 hy)); linarith
        have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 h0) h0
        simpa only [zero_mul, Real.sinh_zero, sub_self, sub_nonneg] using this
      linarith [dist_nonneg (x := x) (y := M ζ)]
    obtain ⟨u, hu, hux⟩ :=
      h1
        (show ycay (M ζ) x ∈ ball (F 0) (1 / 16 * ‖deriv F 0‖ / 4) by
          rw [hF0]
          simpa using h2)
    have hu' : ‖u‖ < 1 / 16 := by simpa using hu
    obtain ⟨y, rfl⟩ := ycay_surj ζ (hu'.trans (by norm_num))
    refine
      ⟨y,
        (hball (1 / 4) y).1
          (hu'.trans_le (by rw [show (1 / 4 / 2 : ℝ) = 1 / 8 by norm_num]; exact t3)),
        ?_⟩
    rw [hF, dF_ycay] at hux
    have := congrArg (cay (M ζ)) hux
    rw [cay_ycay, cay_ycay] at this; exact UpperHalfPlane.ext this
  refine le_trans ?_ (measure_mono hsub)
  refine
    le_trans (ENNReal.ofReal_le_ofReal ?_)
      (volume_ball_ge (M ζ) (r := κ / 64) (by positivity) (by linarith))
  have h0 : 0 ≤ dist (M z) (M ζ) := dist_nonneg
  have h1 := pow_le_pow_left₀ h0 hd 2
  nlinarith [sq_nonneg κ]

end MLC.FinOrb
