/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CuspLift
public import LeanPool.MandelbrotLocalConnectivity.CenterArc

/-! # From the half-plane models to the based disks, for [Jas26b, Section 6] -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

lemma ycay_ii {y : ℝ} (hy : 0 < y) (z : ℍ) :
    ycay (ii y) z = (z - Complex.I * y) / (z + Complex.I * y) := by
  rw [ycay, coe_ii hy]; congr 1; simp

lemma cay_eq {y : ℝ} (hy : 0 < y) (η : ℂ) (z : ℍ) : MLC.Center.cay η y z = η * ycay (ii y) z := by
  rw [MLC.Center.cay, ycay_ii hy]

lemma E_ycay (a z : ℍ) : Pick.E (ycay a z) = Real.exp (dist z a) :=
  by
  rw [Pick.E, norm_ycay, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos (dist z a / 2)
  have h1 :
    Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) =
      Real.exp (-(dist z a / 2)) :=
    Real.cosh_sub_sinh _
  have h2 :
    Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2) =
      Real.exp (dist z a / 2) :=
    Real.cosh_add_sinh _
  have h3 :
    (1 + Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) /
        (1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2)) =
      (Real.cosh (dist z a / 2) + Real.sinh (dist z a / 2)) /
        (Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2)) :=
    by
    have : Real.cosh (dist z a / 2) - Real.sinh (dist z a / 2) ≠ 0 := by
      rw [h1]; exact (Real.exp_pos _).ne'
    have h4 : 1 - Real.sinh (dist z a / 2) / Real.cosh (dist z a / 2) ≠ 0 := by
      rw [one_sub_div hc.ne']; exact div_ne_zero this hc.ne'
    field_simp
  rw [h3, h1, h2, ← Real.exp_sub]; congr 1; ring

lemma dF_ycay (F : ℍ → ℍ) (a z : ℍ) : dF F a (ycay a z) = ycay (F a) (F z) := by
  rw [dF, cay_ycay, UpperHalfPlane.ofComplex_apply]

lemma ycay_surj (a : ℍ) {u : ℂ} (hu : ‖u‖ < 1) : ∃ z : ℍ, ycay a z = u := by
  refine ⟨⟨cay a u, cay_im a hu⟩, ?_⟩
  have h1 := one_sub_ne hu
  have h2 := conj_sub_ne ⟨cay a u, cay_im a hu⟩ a
  rw [ycay, div_eq_iff h2]
  change cay a u - a = u * (cay a u - conj (a : ℂ))
  rw [cay]; field_simp; ring

lemma dF_lt (F : ℍ → ℍ) (a : ℍ) (u : ℂ) : ‖dF F a u‖ < 1 := norm_ycay_lt _ _

/-- isometries are rotations in the based disks -/
lemma rot {g : ℍ → ℍ} (hg : Hol (up g)) (hi : ∀ z w, dist (g z) (g w) = dist z w) (a : ℍ) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ z, ycay (g a) (g z) = η * ycay a z :=
  by
  set F := dF g a with hF
  have hn : ∀ u : ℂ, ‖u‖ < 1 → ‖F u‖ = ‖u‖ := fun u hu =>
    by
    obtain ⟨z, rfl⟩ := ycay_surj a hu
    rw [hF, dF_ycay, norm_ycay, norm_ycay, hi]
  have hd : DifferentiableOn ℂ F (ball 0 1) := fun u hu =>
    (hd_dF hg a (by simpa using hu)).differentiableWithinAt
  have h0 : F 0 = 0 := dF_zero g a
  set Q := dslope F 0 with hQ
  have hQd : DifferentiableOn ℂ Q (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hd
  have hQe : ∀ u, F u = u * Q u := fun u =>
    by
    have := sub_smul_dslope F 0 u
    simpa [h0] using this.symm
  have hQ1 : ∀ u : ℂ, ‖u‖ < 1 → u ≠ 0 → ‖Q u‖ = 1 := fun u hu hu0 =>
    by
    have h1 := hn u hu
    rw [hQe, norm_mul] at h1
    exact mul_left_cancel₀ (norm_pos_iff.2 hu0).ne' (by rw [h1, mul_one])
  have hQ0 : ‖Q 0‖ = 1 :=
    by
    have h1 : Tendsto (fun u => ‖Q u‖) (𝓝[≠] 0) (𝓝 ‖Q 0‖) :=
      ((hQd.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt.norm.tendsto).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with u h2 h3
    exact (hQ1 u (by simpa using h3) h2).symm
  have hQc : EqOn Q (Function.const ℂ (Q 0)) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
      isOpen_ball hQd (mem_ball_self one_pos) fun u hu =>
      by
      change ‖Q u‖ ≤ ‖Q 0‖
      rcases eq_or_ne u 0 with rfl | h
      · exact le_rfl
      · rw [hQ1 u (by simpa using hu) h, hQ0]
  refine ⟨Q 0, hQ0, fun z => ?_⟩
  rw [← dF_ycay, ← hF, hQe, hQc (by simpa using norm_ycay_lt a z), mul_comm]; rfl

/-- the derivative at the center of a based disk -/
lemma deriv_dF {F : ℍ → ℍ} (hF : Hol (up F)) (a : ℍ) :
    deriv (dF F a) 0 = dh (up F) a * (a.im / (F a).im) :=
  by
  have h2 :
    HasDerivAt (dF F a)
      (2 * Complex.I * (F a).im / ((F a : ℂ) - conj (F a : ℂ)) ^ 2 *
        (dh (up F) a * (2 * Complex.I * a.im)))
      0 :=
    by
    have e1 := hF.hd a
    rw [← cay_zero a] at e1
    have e2 := e1.comp (0 : ℂ) (hd_cay a)
    have e3 := hd_ycay (F a) (F a)
    have e4 : ((up F ∘ UpperHalfPlane.ofComplex) ∘ cay a) 0 = (F a : ℂ) := by
      simp [cay_zero]
    rw [← e4] at e3
    convert e3.comp (0 : ℂ) e2 using 1
    · funext u;
      simp only [Function.comp_apply, dF, ycay, up_apply, cay_zero,
        UpperHalfPlane.ofComplex_apply]
    · rw [e4]
  rw [h2.deriv]
  have e : (F a : ℂ) - conj (F a : ℂ) = 2 * Complex.I * (F a).im := by
    apply Complex.ext <;> simp
    ring
  have hb' : ((F a).im : ℂ) ≠ 0 := by exact_mod_cast (F a).im_pos.ne'
  rw [e]; field_simp

/-- **The radial limit and the angular derivative** `e y' / y` of an inverse lift at an end. -/
theorem radial_of_form {J : ℍ → ℍ} {g f : ℂ → ℂ} {e : ℕ} (he : 0 < e) {η η' : ℂ} {y y' : ℝ}
    (hy : 0 < y) (hy' : 0 < y')
    (hη' : ‖η'‖ = 1) (hg : DifferentiableOn ℂ g (ball 0 1)) (hJ : ∀ z : ℍ, (J z : ℂ) =
        z / e + g (ee (z / e)))
    (hf : ∀ z : ℍ, f (η * ycay (ii y) z) = η' * ycay (ii y') (J z)) : Pick.Radial f η η' (e * y' /
        y) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he0 : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  obtain ⟨M, hM0, hM⟩ := bdd_high hg
  -- the height of `s η`
  set Y : ℝ → ℝ := fun s => y * (1 + s) / (1 - s) with hY
  have hinv : Tendsto (fun s : ℝ => (1 - s)⁻¹) (𝓝[<] 1) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun s : ℝ => 1 - s := by fun_prop
      have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      rwa [sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs using sub_pos.2 (mem_Iio.1 hs)
  have hYt : Tendsto Y (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun s : ℝ => y * (1 + s)) (𝓝[<] 1) (𝓝 (y * (1 + 1))) := by
      have : Continuous fun s : ℝ => y * (1 + s) := by fun_prop
      exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
    exact (h1.pos_mul_atTop (by positivity) hinv).congr fun s => (div_eq_mul_inv _ _).symm
  have hs01 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds (zero_lt_one : (0 : ℝ)
        < 1))] with s h1 h2
    exact ⟨h2, h1⟩
  have hYpos : ∀ s, 0 < s → s < 1 → 0 < Y s := fun s h1 h2 => by
    have : 0 < 1 - s := by linarith
    simp only [hY]; positivity
  have hpt : ∀ s : ℝ, 0 < s → s < 1 → ycay (ii y) (ii (Y s)) = s := fun s h1 h2 => by
    have h3 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h2).ne'
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have h4 : (Complex.I * (Y s : ℝ) + Complex.I * y : ℂ) = Complex.I * (2 * y / (1 - s)) := by
      simp only [hY]; push_cast; field_simp; ring
    have h5 : (Complex.I * (Y s : ℝ) - Complex.I * y : ℂ) = Complex.I * (2 * y / (1 - s)) * s := by
      simp only [hY]; push_cast; field_simp; ring
    rw [ycay_ii hy, coe_ii (hYpos s h1 h2), h4, h5, mul_div_cancel_left₀]
    exact mul_ne_zero Complex.I_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hyc) h3)
  set c : ℝ → ℂ := fun s => J (ii (Y s)) with hc
  have hval : ∀ s : ℝ, 0 < s → s < 1 → f (s * η) = η' * ycay (ii y') (J (ii (Y s))) :=
      fun s h1 h2 => by
    rw [← hf, hpt s h1 h2, mul_comm]
  -- `J / Y → i / e`
  have hYi : Tendsto (fun s => (Y s)⁻¹) (𝓝[<] 1) (𝓝 0) := tendsto_inv_atTop_zero.comp hYt
  have hlim : Tendsto (fun s => c s * ((Y s)⁻¹ : ℝ)) (𝓝[<] 1) (𝓝 (Complex.I / e)) := by
    have h1 : Tendsto (fun s => g (ee ((ii (Y s) : ℂ) / e)) * ((Y s)⁻¹ : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => M * (Y s)⁻¹) ?_ (by simpa using hYi.const_mul M)
      filter_upwards [hs01, hYt.eventually_ge_atTop (e : ℝ)] with s h1 h2
      have h3 := hYpos s h1.1 h1.2
      rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 h3).le]
      refine mul_le_mul_of_nonneg_right (hM _ ?_) (inv_pos.2 h3).le
      rw [coe_ii h3, ← ofReal_natCast, div_ofReal_im, le_div_iff₀ he']; simpa using h2
    have h2 := h1.const_add (Complex.I / e)
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hs01] with s h1
    have h3 := hYpos s h1.1 h1.2
    have h4 : (Y s : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
    simp only [hc]
    rw [hJ, coe_ii h3, ofReal_inv]; field_simp
  have hden : Tendsto (fun s => (c s + Complex.I * y') * ((Y s)⁻¹ : ℝ)) (𝓝[<] 1) (𝓝 (Complex.I /
      e)) := by
    have h1 : Tendsto (fun s => (Complex.I * y') * (((Y s)⁻¹ : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 ((Complex.I *
        y') * ((0 : ℝ) : ℂ))) :=
      ((continuous_ofReal.tendsto 0).comp hYi).const_mul _
    have h2 := hlim.add h1
    simp only [ofReal_zero, mul_zero, add_zero] at h2
    exact h2.congr fun s => by ring
  have hnum : Tendsto (fun s => (c s - Complex.I * y') * ((Y s)⁻¹ : ℝ)) (𝓝[<] 1) (𝓝 (Complex.I /
      e)) := by
    have h1 : Tendsto (fun s => (Complex.I * y') * (((Y s)⁻¹ : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 ((Complex.I *
        y') * ((0 : ℝ) : ℂ))) :=
      ((continuous_ofReal.tendsto 0).comp hYi).const_mul _
    have h2 := hlim.sub h1
    simp only [ofReal_zero, mul_zero, sub_zero] at h2
    exact h2.congr fun s => by ring
  have hIe : (Complex.I / e : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero he0
  have hL : Tendsto (fun s : ℝ => f (s * η)) (𝓝[<] 1) (𝓝 η') := by
    have h1 := (hnum.div hden hIe).const_mul η'
    rw [div_self hIe, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hs01] with s h2
    have h3 := hYpos s h2.1 h2.2
    have h4 : (((Y s)⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h3).ne'
    rw [hval s h2.1 h2.2, ycay_ii hy', Pi.div_apply, mul_div_mul_right _ _ h4]
  refine ⟨hL, ?_⟩
  -- the derivative
  have him : Tendsto (fun s => (c s).im * (Y s)⁻¹) (𝓝[<] 1) (𝓝 (1 / e)) := by
    have h1 := (Complex.continuous_im.tendsto _).comp hlim
    have h2 : (Complex.I / e : ℂ).im = 1 / e := by rw [← ofReal_natCast, div_ofReal_im,
        Complex.I_im]
    rw [h2] at h1
    exact h1.congr fun s => by simp
  have hsq : Tendsto (fun s => ‖(c s + Complex.I * y') * ((Y s)⁻¹ : ℝ)‖ ^ 2) (𝓝[<] 1) (𝓝 ((1 / e)
      ^ 2)) := by
    have h1 := (hden.norm).pow 2
    rwa [norm_div, Complex.norm_I, Complex.norm_natCast] at h1
  have hfac : Tendsto (fun s => 4 * y' * ((c s).im * (Y s)⁻¹) * ((1 + y * (Y s)⁻¹) / (2 * y)) /
      ‖(c s + Complex.I * y') * ((Y s)⁻¹ : ℝ)‖ ^ 2 / (1 + ‖f (s * η)‖)) (𝓝[<] 1) (𝓝 (e * y' / y))
          := by
    have h1 := ((((him.const_mul (4 * y')).mul (((hYi.const_mul y).const_add 1).div_const (2 *
        y))).div hsq (by positivity)).div
      (hL.norm.const_add 1) (by rw [hη']; norm_num))
    refine h1.trans (le_of_eq ?_)
    congr 1; rw [hη']; field_simp; ring
  refine hfac.congr' ?_
  filter_upwards [hs01] with s h2
  have h3 := hYpos s h2.1 h2.2
  have hz := (J (ii (Y s))).im_pos
  obtain ⟨h5, -, h6, -⟩ := Center.Data.cay_add hη' hy' hz
  rw [cay_eq hy', ← hval s h2.1 h2.2] at h6
  change 0 < ‖c s + Complex.I * y'‖ at h5
  change (1 - ‖f (s * η)‖ ^ 2) * ‖c s + Complex.I * y'‖ ^ 2 = 4 * y' * (c s).im at h6
  have h7 : 0 < 1 + ‖f (s * η)‖ := by positivity
  have h8 : 0 < 1 - s := by linarith [h2.2]
  have h9 : (1 + y * (Y s)⁻¹) / (2 * y) * (Y s) = 1 / (1 - s) := by
    simp only [hY]
    have : 1 + s ≠ 0 := by linarith [h2.1]
    field_simp; ring
  rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.2 h3).le, div_eq_div_iff h7.ne' h8.ne',
      div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  have h10 : (1 + y * (Y s)⁻¹) / (2 * y) * (1 - s) = (Y s)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_; rw [mul_assoc, mul_comm (1 - s), ← mul_assoc,
        h9]; field_simp
  calc _ = 4 * y' * (c s).im * (Y s)⁻¹ * ((1 + y * (Y s)⁻¹) / (2 * y) * (1 - s)) := by ring
    _ = 4 * y' * (c s).im * (Y s)⁻¹ ^ 2 := by rw [h10]; ring
    _ = _ := by rw [← h6]; ring

/--
**Disjoint horoballs**: the horoballs at `η`, `η'` of height `H` in the coordinates where the
origin has the heights
`y`, `y'`. -/
theorem horo_ineq {η η' : ℂ} (hη : ‖η‖ = 1) (hη' : ‖η'‖ = 1) {y y' H : ℝ} (hy : 0 < y)
    (hy' : 0 < y') (hH : 0 < H)
    (hd :
      ∀ u : ℂ,
        ‖u‖ < 1 →
          ¬(H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) ∧ H * ‖η' - u‖ ^ 2 < y' * (1 - ‖u‖ ^ 2))) :
    4 * (y * y') ≤ H ^ 2 * ‖η - η'‖ ^ 2 :=
  by
  have key :
    ∀ (η : ℂ) (y : ℝ),
      ‖η‖ = 1 →
        0 < y →
          ∀ u : ℂ,
            ‖u - (H / (H + y) : ℝ) * η‖ < y / (H + y) →
              ‖u‖ < 1 ∧ H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) :=
    by
    intro η y hη hy u hu
    have hs : 0 < H + y := by linarith
    have h1 : ‖u - (H / (H + y) : ℝ) * η‖ ^ 2 < (y / (H + y)) ^ 2 :=
      pow_lt_pow_left₀ hu (norm_nonneg _) two_ne_zero
    have h2 : ‖η‖ ^ 2 = 1 := by rw [hη]; norm_num
    have h3 :
      (H + y) * ‖u - (H / (H + y) : ℝ) * η‖ ^ 2 =
        H * ‖η - u‖ ^ 2 + y * ‖u‖ ^ 2 - H * y / (H + y) * ‖η‖ ^ 2 :=
      by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofReal_mul,
        im_ofReal_mul]
      field_simp; ring
    rw [h2, mul_one] at h3
    have h4 : (H + y) * (y / (H + y)) ^ 2 + H * y / (H + y) = y := by field_simp; ring
    have h5 := mul_lt_mul_of_pos_left h1 hs
    have h6 : H * ‖η - u‖ ^ 2 < y * (1 - ‖u‖ ^ 2) := by nlinarith
    have h7 : 0 < y * (1 - ‖u‖ ^ 2) := lt_of_le_of_lt (by positivity) h6
    have h8 : 0 < 1 - ‖u‖ ^ 2 := pos_of_mul_pos_right h7 hy.le
    exact ⟨by nlinarith [norm_nonneg u], h6⟩
  have hs : 0 < H + y := by linarith
  have hs' : 0 < H + y' := by linarith
  have h1 :
    Disjoint (ball ((H / (H + y) : ℝ) * η) (y / (H + y)))
      (ball ((H / (H + y') : ℝ) * η') (y' / (H + y'))) :=
    by
    rw [Set.disjoint_left]
    intro u hu hu'
    obtain ⟨a, b⟩ := key η y hη hy u (by simpa [dist_eq_norm] using hu)
    exact hd u a ⟨b, (key η' y' hη' hy' u (by simpa [dist_eq_norm] using hu')).2⟩
  rw [disjoint_ball_ball_iff (by positivity) (by positivity), dist_eq_norm] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 :
    ‖(H / (H + y) : ℝ) * η - (H / (H + y') : ℝ) * η'‖ ^ 2 =
      (H / (H + y)) * (H / (H + y')) * ‖η - η'‖ ^ 2 + (H / (H + y)) ^ 2 * ‖η‖ ^ 2 +
          (H / (H + y')) ^ 2 * ‖η'‖ ^ 2 -
        (H / (H + y)) * (H / (H + y')) * (‖η‖ ^ 2 + ‖η'‖ ^ 2) :=
    by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul];
    ring
  rw [h3, hη, hη'] at h2
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (H + y) * (H + y'))
  have h5 :
    ((y / (H + y) + y' / (H + y')) ^ 2 -
          ((H / (H + y)) ^ 2 + (H / (H + y')) ^ 2 - 2 * ((H / (H + y)) * (H / (H + y'))))) *
        ((H + y) * (H + y')) =
      4 * (y * y') :=
    by field_simp; ring
  have h6 :
    (H / (H + y)) * (H / (H + y')) * ‖η - η'‖ ^ 2 * ((H + y) * (H + y')) =
      H ^ 2 * ‖η - η'‖ ^ 2 :=
    by field_simp
  nlinarith

/-- the height in the coordinate at the end `η` -/
lemma height_iff {η : ℂ} (hη : ‖η‖ = 1) {y H : ℝ} (hy : 0 < y) (z : ℍ) :
    H * ‖η - η * ycay (ii y) z‖ ^ 2 < y * (1 - ‖η * ycay (ii y) z‖ ^ 2) ↔ H < z.im := by
  obtain ⟨h1, h2, h3, -⟩ := Center.Data.cay_add hη hy z.im_pos
  rw [cay_eq hy] at h2 h3
  set W := ‖(z : ℂ) + Complex.I * y‖
  have h4 : 0 < W ^ 2 := by positivity
  rw [← mul_lt_mul_iff_left₀ h4]
  have e1 : H * ‖η - η * ycay (ii y) z‖ ^ 2 * W ^ 2 = 4 * y ^ 2 * H := by
    calc _ = H * (‖η - η * ycay (ii y) z‖ * W) ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  have e2 : y * (1 - ‖η * ycay (ii y) z‖ ^ 2) * W ^ 2 = 4 * y ^ 2 * z.im := by
    calc _ = y * ((1 - ‖η * ycay (ii y) z‖ ^ 2) * W ^ 2) := by ring
      _ = _ := by rw [h3, UpperHalfPlane.coe_im]; ring
  rw [e1, e2, mul_lt_mul_iff_right₀ (by positivity)]

end MLC.FinOrb
