/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BoettB
public import LeanPool.MandelbrotLocalConnectivity.BoettP
public import LeanPool.MandelbrotLocalConnectivity.LitRenF
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The Böttcher map of `z² + c`, III: the exterior map of the Mandelbrot set

* `Wm c`: for `c ∉ M` the Böttcher coordinate of the critical value `c` of `f_c` (and `0` for `c ∈
  M`); `|Wm c| = exp(2 G_c(0))`;
* `Wm_bij`: `Wm` is a holomorphic bijection of `Mᶜ` onto `{|w| > 1}` (Douady-Hubbard);
* `Phi`: its inverse. **`extMap : Crossing.ExtMap Phi`** and **`dh : Yb z (Phi z) = Phi z`**;
* **`conn_M : IsConnected M`** (Douady-Hubbard).
None of the theorems has hypotheses.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function

namespace MLC.Btt
open MLC.FinOrb

variable {c s w : ℂ}

/-! ## 1. The potential of the critical value -/

lemma Gr_M (h : c ∈ M) : Gr c 0 = 0 := Gr_eq_zero h

lemma mem_M_of_Gr (h : Gr c 0 = 0) : c ∈ M := by
  have h1 : (0 : ℂ) ∈ Two.Kf c := by rw [RootActual.Kf_eq]; exact h
  exact h1

lemma Gr_c (c : ℂ) : Gr c c = 2 * Gr c 0 := by
  have := Gr_f c 0; rwa [show f c 0 = c by simp [f]] at this

/-- a lower bound for the potential near `∞`, uniform in the parameter -/
lemma Gr_low (h : 2 ≤ ‖c‖) : Real.log (‖c‖ / 2) ≤ Gr c c :=
  by
  have h1 : ∀ n : ℕ, ‖c‖ ≤ ‖(f c)^[n] c‖ ∧ (‖c‖ / 2) ^ 2 ^ n ≤ ‖(f c)^[n] c‖ / 2 := fun n =>
    by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      set z := (f c)^[n] c
      have h2 : ‖z‖ ^ 2 - ‖c‖ ≤ ‖f c z‖ := by
        have hsub := norm_sub_le (f c z) c
        rw [f, add_sub_cancel_right, norm_pow] at hsub
        rw [f]
        linarith only [hsub]
      have h3 : 0 ≤ (‖c‖ / 2) ^ 2 ^ n := by positivity
      refine ⟨by nlinarith [ih.1], ?_⟩
      rw [pow_succ, pow_mul]
      have h4 : ((‖c‖ / 2) ^ 2 ^ n) ^ 2 ≤ (‖z‖ / 2) ^ 2 := pow_le_pow_left₀ h3 ih.2 2
      nlinarith [ih.1]
  refine ge_of_tendsto' (Gr_tendsto c c) fun n => ?_
  have h2 : 0 < ‖c‖ / 2 := by linarith
  have h3 := (h1 n).2.trans (by linarith [norm_nonneg ((f c)^[n] c)] : _ ≤ ‖(f c)^[n] c‖)
  have hlog : Real.log (‖c‖ / 2) * 2 ^ n = Real.log ((‖c‖ / 2) ^ 2 ^ n) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [le_div_iff₀ (by positivity), Lp, hlog]
  exact Real.log_le_log (by positivity) (h3.trans (le_max_right _ _))

/-! ## 2. The Böttcher coordinate of the critical value -/

lemma exists_W (hc : c ∉ M) : ∃ w : ℂ, 1 < ‖w‖ ∧ Gr c 0 < Real.log ‖w‖ ∧ Yb w c = c := by
  have h0 : 0 < Gr c 0 := lt_of_le_of_ne (Gr_nonneg c 0) fun h => hc (mem_M_of_Gr h.symm)
  exact ParamFacts.boe_surj boe c c (by rw [Gr_c]; linarith)

open Classical in
/-- the Böttcher coordinate of the critical value -/
noncomputable def Wm (c : ℂ) : ℂ := if h : c ∈ M then 0 else (exists_W h).choose

lemma Wm_spec (hc : c ∉ M) : 1 < ‖Wm c‖ ∧ Gr c 0 < Real.log ‖Wm c‖ ∧ Yb (Wm c) c = c := by
  rw [Wm, dite_eq_right hc]; exact (exists_W hc).choose_spec

lemma Wm_M (hc : c ∈ M) : Wm c = 0 := by rw [Wm, dite_eq_left hc]

lemma Wm_log (hc : c ∉ M) : Real.log ‖Wm c‖ = 2 * Gr c 0 := by
  obtain ⟨h1, h2, h3⟩ := Wm_spec hc
  rw [← Yb_gr h1 h2, h3, Gr_c]

lemma Wm_uniq (hc : c ∉ M) (h1 : 1 < ‖w‖) (h2 : Gr c 0 < Real.log ‖w‖) (h3 : Yb w c = c) :
    w = Wm c := by
  obtain ⟨k1, k2, k3⟩ := Wm_spec hc
  exact Yb_inj h1 h2 k1 k2 (h3.trans k3.symm)

/-- **`Wm` is holomorphic** outside `M`. -/
theorem Wm_diff : DifferentiableOn ℂ Wm Mᶜ := fun c₀ hc₀ => by
  obtain ⟨k1, k2, k3⟩ := Wm_spec hc₀
  set w₀ := Wm c₀
  set H : ℂ × ℂ → ℂ := fun u => Yb u.2 u.1 - u.1
  have a1 : AnalyticAt ℂ H (c₀, w₀) := by
    have h1 : AnalyticAt ℂ (fun u : ℂ × ℂ => (u.2, u.1)) (c₀, w₀) := analyticAt_snd.prod
        analyticAt_fst
    exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => Yb p.1 p.2) (f := fun u : ℂ × ℂ => (u.2, u.1))
        (boe.an w₀ c₀ k1 k2) h1).sub analyticAt_fst
  have hH' : ContDiffAt ℂ ⊤ H (c₀, w₀) := a1.contDiffAt
  -- the derivative in `w`
  have hO : IsOpen {w : ℂ | 1 < ‖w‖ ∧ Gr c₀ 0 < Real.log ‖w‖} := by
    have h1 : {w : ℂ | 1 < ‖w‖ ∧ Gr c₀ 0 < Real.log ‖w‖} = {w : ℂ | max 1 (Real.exp (Gr c₀ 0))
        < ‖w‖} := by
      ext w; simp only [mem_ofPred_eq, max_lt_iff]
      exact and_congr_right fun h => by rw [Real.lt_log_iff_exp_lt (one_pos.trans h)]
    rw [h1]; exact isOpen_lt continuous_const continuous_norm
  have hY : DifferentiableOn ℂ (fun w => Yb w c₀) {w : ℂ | 1 < ‖w‖ ∧ Gr c₀ 0 < Real.log ‖w‖} :=
      fun w hw => (ext.diffw w c₀ hw.1 hw.2).differentiableWithinAt
  have hd := TauCeti.deriv_ne_zero_of_injOn hY hO (fun w hw w' hw' h => Yb_inj hw.1 hw.2 hw'.1
      hw'.2 h) (z := w₀) ⟨k1, k2⟩
  have hd1 : HasDerivAt (fun w => H (c₀, w)) (deriv (fun w => Yb w c₀) w₀) w₀ := (ext.diffw w₀ c₀
      k1 k2).hasDerivAt.sub_const c₀
  have hd2 : HasFDerivAt (fun w => H (c₀, w)) (fderiv ℂ H (c₀, w₀) ∘L .inr ℂ ℂ ℂ) w₀ :=
      a1.differentiableAt.hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right c₀ w₀)
  have hinv : (fderiv ℂ H (c₀, w₀) ∘L .inr ℂ ℂ ℂ).IsInvertible := by
    rw [hd2.unique hd1.hasFDerivAt]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd), ?_⟩
    ext; simp
  set ω := hH'.implicitFunction (by simp) hinv
  have o1 : AnalyticAt ℂ ω c₀ := (hH'.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  have o2 : ω c₀ = w₀ := hH'.implicitFunction_apply_self (by simp) hinv
  have o3 : ∀ᶠ c in 𝓝 c₀, Yb (ω c) c = c := by
    filter_upwards [hH'.eventually_apply_implicitFunction (by simp) hinv] with c h
    have e : H (c₀, w₀) = 0 := sub_eq_zero.2 k3
    rw [e] at h; exact sub_eq_zero.1 h
  have o4 : ∀ᶠ c in 𝓝 c₀, (c, ω c) ∈ {p : ℂ × ℂ | 1 < ‖p.2‖ ∧ p.2⁻¹ ∈ {s | ‖s‖ < rad p.1}} := by
    have h1 : ContinuousAt (fun c => ‖ω c‖) c₀ := o1.continuousAt.norm
    have h2 : ContinuousAt (fun c => ‖(ω c)⁻¹‖ - rad c) c₀ := ((o1.continuousAt.inv₀ (by
        rw [o2]; exact norm_pos_iff.1 (one_pos.trans k1))).norm).sub rad_cont.continuousAt
    filter_upwards [h1.eventually (lt_mem_nhds (show 1 < ‖ω c₀‖
      by rw [o2]; exact k1)), h2.eventually (gt_mem_nhds (show
      ‖(ω c₀)⁻¹‖ - rad c₀ < 0 by rw [o2]; linarith [inv_mem k1 k2]))] with c h3 h4
    exact ⟨h3, by show ‖(ω c)⁻¹‖ < rad c; linarith⟩
  refine (o1.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [o3, o4, isClosed_M.isOpen_compl.mem_nhds hc₀] with c h1 ⟨h2, h3⟩ h4
  refine (Wm_uniq h4 h2 ?_ h1).symm
  have h5 := (lt_rad (inv_ne_zero (norm_pos_iff.1 (one_pos.trans h2)))).1 h3
  rwa [norm_inv, Real.log_inv, neg_neg] at h5

/-! ## 3. `Wm` near `∞` -/

lemma M_bdd (h : c ∈ M) : ‖c‖ ≤ 2 := by simpa [f] using mem_M_iff.1 h 1

lemma Wm_low (h : 2 < ‖c‖) : c ∉ M ∧ ‖c‖ / 2 ≤ ‖Wm c‖ := by
  have hc : c ∉ M := fun h1 => absurd (M_bdd h1) (not_le.2 h)
  refine ⟨hc, ?_⟩
  have h1 := Gr_low h.le
  rw [Gr_c, ← Wm_log hc] at h1
  exact (Real.log_le_log_iff (by linarith) (one_pos.trans (Wm_spec hc).1)).1 h1

/-- `H(t) = 1/Wm(1/t)` -/
noncomputable def Hm (t : ℂ) : ℂ := (Wm t⁻¹)⁻¹

lemma Hm_zero : Hm 0 = 0 := by
  rw [Hm, inv_zero, Wm_M (mem_M_iff.2 fun n => ?_), inv_zero]
  have : ∀ n : ℕ, (f 0)^[n] 0 = 0 := fun n => iterate_fixed (by simp [f]) n
  rw [this, norm_zero]; norm_num

lemma Hm_bd {t : ℂ} (ht : ‖t‖ < 1 / 2) : ‖Hm t‖ ≤ 2 * ‖t‖ :=
  by
  rcases eq_or_ne t 0 with rfl | h0
  · simp [Hm_zero]
  have h1 : 2 < ‖t⁻¹‖ := by rw [norm_inv, lt_inv_comm₀ two_pos (norm_pos_iff.2 h0)]; linarith
  have h2 := (Wm_low h1).2
  have h3 := norm_pos_iff.2 h0
  rw [norm_inv] at h2
  rw [Hm, norm_inv,
    inv_le_comm₀ (by linarith [show 0 < ‖t‖⁻¹ / 2 by positivity]) (by positivity), mul_inv]
  linarith

/-- the square of `H(t)/t` tends to `1` -/
lemma Hm_sq : Tendsto (fun t => (Hm t / t) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℂ => 32 * ‖t‖ + 6 * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℂ => 32 * ‖t‖ + 6 * ‖t‖ := by fun_prop
    have h2 := this.tendsto 0; simp only [norm_zero, mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ h1)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (show (0 : ℝ)
      < 1 / 100 by norm_num))] with t ht0 ht
  have ht0 : t ≠ 0 := ht0
  have ht := mem_ball_zero_iff.1 ht
  have hp := norm_pos_iff.2 ht0
  set c := t⁻¹
  have hcn : ‖c‖ * ‖t‖ = 1 := by rw [← norm_mul, inv_mul_cancel₀ ht0, norm_one]
  have hc2 : 2 < ‖c‖ := by rw [norm_inv, lt_inv_comm₀ two_pos hp]; linarith
  have hcM := (Wm_low hc2).1
  obtain ⟨k1, k2, k3⟩ := Wm_spec hcM
  have hs := inv_mem k1 k2
  have hsb : ‖(Wm c)⁻¹‖ ≤ 2 * ‖t‖ := Hm_bd (by linarith)
  set s := (Wm c)⁻¹
  have e1 := (vb_sol c).eqn s hs
  -- `H(t)/t = v(s)`
  have e2 : Hm t / t = vb s c := by
    have h2 : Wm c * vb s c = c := k3
    have h3 : Wm c ≠ 0 := norm_pos_iff.1 (one_pos.trans k1)
    change (Wm c)⁻¹ / t = _
    rw [div_eq_mul_inv]; change (Wm c)⁻¹ * c = _
    nth_rewrite 2 [← h2]; field_simp
  rw [e2]; beta_reduce at e1; rw [e1]
  have hss : ‖s ^ 2‖ ≤ 4 * ‖t‖ ^ 2 := by rw [norm_pow]; nlinarith [norm_nonneg s]
  have hN : (s ^ 2, c) ∈ Nr := by
    change ‖s ^ 2‖ * (8 * (1 + ‖c‖)) < 1
    calc _ ≤ 4 * ‖t‖ ^ 2 * (8 * (1 + ‖c‖)) := by gcongr
      _ = 32 * ‖t‖ ^ 2 + 32 * ‖t‖ * (‖c‖ * ‖t‖) := by ring
      _ < 1 := by rw [hcn]; nlinarith
  have e3 : vb (s ^ 2) c = Vn (s ^ 2, c) := (vb_sol c).unique (near_sol c) (sq_lt hs (rad_le c))
      (mem_Nr.1 hN)
  have e4 : ‖Vn (s ^ 2, c) - 1‖ ≤ 32 * ‖t‖ := by
    refine le_of_tendsto' ((It_lim hN).sub_const 1).norm fun n => (It_near n _ hN).1.trans ?_
    change 2 * (‖c‖ * ‖s ^ 2‖ ^ 2) ≤ _
    calc 2 * (‖c‖ * ‖s ^ 2‖ ^ 2) ≤ 2 * (‖c‖ * (4 * ‖t‖ ^ 2) ^ 2) := by gcongr
      _ = 32 * ‖t‖ ^ 3 * (‖c‖ * ‖t‖) := by ring
      _ ≤ 32 * ‖t‖ := by rw [hcn]; nlinarith [pow_pos hp 2, pow_pos hp 3, mul_pos hp hp]
  have e5 : ‖c * s ^ 2‖ ≤ 6 * ‖t‖ := by
    rw [norm_mul]
    calc ‖c‖ * ‖s ^ 2‖ ≤ ‖c‖ * (4 * ‖t‖ ^ 2) := by gcongr
      _ = 4 * ‖t‖ * (‖c‖ * ‖t‖) := by ring
      _ ≤ _ := by rw [hcn]; linarith
  rw [e3, show Vn (s ^ 2, c) - c * s ^ 2 - 1 = (Vn (s ^ 2, c) - 1) - c * s ^ 2 by ring]
  exact (norm_sub_le _ _).trans (add_le_add e4 e5)

lemma Hm_inj : ∃ δ > 0, InjOn Hm (ball 0 δ) :=
  by
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ Hm t :=
    by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num))] with t
      h0 ht
    have h0 : t ≠ 0 := h0
    have ht := mem_ball_zero_iff.1 ht
    have h2 : 2 < ‖t⁻¹‖ := by rw [norm_inv, lt_inv_comm₀ two_pos (norm_pos_iff.2 h0)]; linarith
    have h3 := (Wm_low h2).1
    have h4 : DifferentiableAt ℂ Wm t⁻¹ :=
      (Wm_diff _ h3).differentiableAt (isClosed_M.isOpen_compl.mem_nhds h3)
    exact
      (h4.comp t (differentiableAt_inv h0)).inv
        (norm_pos_iff.1 (one_pos.trans (Wm_spec h3).1))
  have h2 : ContinuousAt Hm 0 := by
    rw [ContinuousAt, Hm_zero]
    refine squeeze_zero_norm' (a := fun t : ℂ => 2 * ‖t‖) ?_ ?_
    · filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with t
        ht using Hm_bd (mem_ball_zero_iff.1 ht)
    · have : Continuous fun t : ℂ => 2 * ‖t‖ := by fun_prop
      simpa using this.tendsto 0
  have h3 : AnalyticAt ℂ Hm 0 :=
    analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt h1 h2
  have h4 : deriv Hm 0 ≠ 0 := fun h5 =>
    by
    have h6 := (hasDerivAt_iff_tendsto_slope.1 h3.differentiableAt.hasDerivAt).pow 2
    have h7 : (deriv Hm 0) ^ 2 = 1 :=
      tendsto_nhds_unique h6
        (Hm_sq.congr fun t => by rw [slope_def_field, Hm_zero, sub_zero, sub_zero])
    rw [h5] at h7; norm_num at h7
  obtain ⟨V, hV, hi⟩ := (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero h3).2 h4
  obtain ⟨δ, hδ, h5⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨δ, hδ, hi.mono h5⟩

/-! ## 4. The exterior map -/

lemma Gr0_cont : Continuous fun c => Gr c 0 :=
  by
  have h : Continuous fun c : ℂ => (c, (0 : ℂ)) := by fun_prop
  exact
    Continuous.comp (g := fun x : ℂ × ℂ => Gr x.1 x.2) (f := fun c : ℂ => (c, (0 : ℂ)))
      LitRen.Gr_joint h

/-- the parameters with bounded potential are bounded -/
lemma bdd_of_Gr {b : ℝ} (h : 2 * Gr c 0 ≤ b) : ‖c‖ ≤ 2 + 2 * Real.exp b := by
  by_contra! h1
  have h2 : 2 < ‖c‖ := by linarith [Real.exp_pos b]
  have h3 := Gr_low h2.le
  rw [Gr_c] at h3
  have h4 := (Real.log_le_iff_le_exp (by linarith)).1 (h3.trans h)
  linarith

/--
**`Wm` is a bijection of the complement of `M` onto the exterior of the disk** (Douady-Hubbard).
-/
theorem Wm_bij : BijOn Wm Mᶜ {w | 1 < ‖w‖} :=
  by
  have hlow : ∀ c ∉ M, ‖Wm c‖ = Real.exp (2 * Gr c 0) := fun c hc => by
    rw [← Wm_log hc, Real.exp_log (one_pos.trans (Wm_spec hc).1)]
  refine
    bijOn_of_proper isClosed_M.isOpen_compl Wm_diff (fun c hc => (Wm_spec hc).1)
      (fun a b ha => ?_) ⟨3, fun h => absurd (M_bdd h) (by norm_num)⟩ ?_
  · have h1 :
      Mᶜ ∩ {c | a ≤ ‖Wm c‖ ∧ ‖Wm c‖ ≤ b} =
        {c | a ≤ Real.exp (2 * Gr c 0) ∧ Real.exp (2 * Gr c 0) ≤ b} :=
      by
      ext c
      constructor
      · rintro ⟨h, h2⟩; rw [mem_ofPred_eq, hlow c h] at h2; exact h2
      · intro h
        have hc : c ∉ M := fun h2 => by
          have := h.1; rw [Gr_M h2, mul_zero, Real.exp_zero] at this; linarith
        exact ⟨hc, by rw [mem_ofPred_eq, hlow c hc]; exact h⟩
    have he : Continuous fun c => Real.exp (2 * Gr c 0) :=
      Real.continuous_exp.comp (continuous_const.mul Gr0_cont)
    rw [h1]
    refine
      Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le continuous_const he).inter (isClosed_le he continuous_const))
        (isBounded_iff_forall_norm_le.2 ⟨2 + 2 * Real.exp b, fun c hc => ?_⟩)
    refine bdd_of_Gr ?_
    have h2 := hc.2
    have h3 := Real.add_one_le_exp (2 * Gr c 0)
    linarith
  · obtain ⟨δ, hδ, hi⟩ := Hm_inj
    obtain ⟨m, hm⟩ :=
      (isCompact_closedBall (0 : ℂ) δ⁻¹).bddAbove_image Gr0_cont.continuousOn
    have key : ∀ c ∈ Mᶜ ∩ {c | Real.exp (2 * m) < ‖Wm c‖}, c⁻¹ ∈ ball (0 : ℂ) δ :=
      fun c hc => by
      rw [mem_ball_zero_iff, norm_inv]
      by_contra! h
      have h0 : c ≠ 0 := fun h0 => by rw [h0, norm_zero, inv_zero] at h; linarith
      have h1 : ‖c‖ ≤ δ⁻¹ := (le_inv_comm₀ hδ (norm_pos_iff.2 h0)).1 h
      have h2 := hm ⟨c, mem_closedBall_zero_iff.2 h1, rfl⟩
      have h3 : Real.exp (2 * m) < ‖Wm c‖ := hc.2
      rw [hlow c hc.1, Real.exp_lt_exp] at h3
      beta_reduce  at h2; linarith
    refine
      ⟨Real.exp (2 * m), fun c hc c' hc' h => inv_injective (hi (key c hc) (key c' hc') ?_)⟩
    rw [Hm, Hm, inv_inv, inv_inv, h]

/-- **The exterior map of the Mandelbrot set.** -/
noncomputable def Phi (w : ℂ) : ℂ := invFunOn Wm Mᶜ w

lemma Phi_mem (hw : 1 < ‖w‖) : Phi w ∉ M ∧ Wm (Phi w) = w :=
  ⟨invFunOn_mem (Wm_bij.surjOn hw), invFunOn_eq (Wm_bij.surjOn hw)⟩

/-- **Douady-Hubbard**: the exterior map is the position of the critical value. -/
theorem dh (z : ℂ) (hz : 1 < ‖z‖) : Yb z (Phi z) = Phi z := by
  obtain ⟨h1, h2⟩ := Phi_mem hz
  have := (Wm_spec h1).2.2; rwa [h2] at this

lemma Phi_Gr (hw : 1 < ‖w‖) : 2 * Gr (Phi w) 0 = Real.log ‖w‖ := by
  obtain ⟨h1, h2⟩ := Phi_mem hw
  rw [← Wm_log h1, h2]

/-- **The Mandelbrot set has the exterior map `Phi`** (Douady-Hubbard), without hypotheses.
-/
theorem extMap : Crossing.ExtMap Phi
    where
  diff := by
    have := Wm_diff.invFunOn isClosed_M.isOpen_compl Wm_bij.injOn
    rwa [Wm_bij.image_eq] at this
  inj w hw w' hw' h := by rw [← (Phi_mem hw).2, h, (Phi_mem hw').2]
  image :=
    by
    refine
      Subset.antisymm ?_ fun c hc =>
        ⟨Wm c, (Wm_spec hc).1, Wm_bij.injOn.leftInvOn_invFunOn hc⟩
    rintro _ ⟨w, hw, rfl⟩; exact (Phi_mem hw).1
  infty := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop.2 fun B => ?_
    obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : ℂ) B).bddAbove_image Gr0_cont.continuousOn
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop
        (max 1 (Real.exp (2 * m)))] with
      w hw
    by_contra! h
    have h1 := hm ⟨Phi w, mem_closedBall_zero_iff.2 h.le, rfl⟩
    have hw1 := (le_max_left _ _).trans_lt hw
    have h2 := Phi_Gr hw1
    have h3 :=
      (Real.lt_log_iff_exp_lt (one_pos.trans hw1)).2 ((le_max_right _ _).trans_lt hw)
    beta_reduce  at h1; linarith
  green w
    hw := by
    change Tendsto _ _ _
    rw [isGreen_iff, ← Phi_Gr hw]; ring

/-! ## 5. The Mandelbrot set is connected -/

/-- **The Mandelbrot set is connected** (Douady-Hubbard). -/
theorem conn_M : IsConnected M :=
  by
  have hMc : IsCompact M :=
    Metric.isCompact_of_isClosed_isBounded isClosed_M
      (isBounded_iff_forall_norm_le.2 ⟨2, fun c hc => M_bdd hc⟩)
  have h0M : (0 : ℂ) ∈ M :=
    mem_M_iff.2 fun n => by rw [iterate_fixed (by simp [f]) n, norm_zero]; norm_num
  refine ⟨⟨0, h0M⟩, isPreconnected_closed_iff.2 fun A B hA hB hAB hA1 hB1 => ?_⟩
  by_contra hcon
  have hd : Disjoint (M ∩ A) (M ∩ B) :=
    Set.disjoint_left.2 fun x h1 h2 =>
      hcon
        ⟨x, h1.1, h1.2, h2.2⟩
          -- disjoint open neighbourhoods of the two parts
  obtain ⟨V, W, hV, hW, hAV, hBW, hVW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hMc.inter_right hA) (hMc.inter_right hB) hd
  have hMVW : M ⊆ V ∪ W := fun x hx =>
    (hAB hx).elim (fun h => Or.inl (hAV ⟨hx, h⟩)) fun h => Or.inr (hBW ⟨hx, h⟩)
  have hbd : ∀ t : ℝ, Bornology.IsBounded {c | Gr c 0 ≤ t} := fun t =>
    isBounded_iff_forall_norm_le.2
      ⟨2 + 2 * Real.exp (2 * t), fun c hc =>
        bdd_of_Gr (by have : Gr c 0 ≤ t := hc; linarith)⟩
        -- a level set in `V ∪ W`
  obtain ⟨t, ht, htVW⟩ : ∃ t > 0, {c | Gr c 0 ≤ t} ⊆ V ∪ W :=
    by
    have hK : IsCompact ({c | Gr c 0 ≤ 1} \ (V ∪ W)) :=
      (Metric.isCompact_of_isClosed_isBounded (isClosed_le Gr0_cont continuous_const)
            (hbd 1)).diff
        (hV.union hW)
    rcases ({c | Gr c 0 ≤ 1} \ (V ∪ W)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, sdiff_eq_empty.1 h⟩
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h Gr0_cont.continuousOn
      have h1 : 0 < Gr x 0 :=
        lt_of_le_of_ne (Gr_nonneg _ _) fun h2 => hx.2 (hMVW (mem_M_of_Gr h2.symm))
      refine ⟨min 1 (Gr x 0 / 2), lt_min one_pos (by linarith), fun c hc => ?_⟩
      by_contra h2
      have hc : Gr c 0 ≤ min 1 (Gr x 0 / 2) := hc
      have h3 : Gr x 0 ≤ Gr c 0 := hmin ⟨hc.trans (min_le_left _ _), h2⟩
      linarith [hc.trans (min_le_right _ _)]
        -- the level curve is connected
  have hL : IsPreconnected {c | Gr c 0 = t} :=
    by
    have h1 : {c | Gr c 0 = t} = Phi '' sphere 0 (Real.exp (2 * t)) :=
      by
      ext c
      constructor
      · intro hc
        have hc : Gr c 0 = t := hc
        have hcM : c ∉ M := fun h => by rw [Gr_M h] at hc; linarith
        refine ⟨Wm c, ?_, Wm_bij.injOn.leftInvOn_invFunOn hcM⟩
        rw [mem_sphere_zero_iff_norm, ← hc, ← Wm_log hcM,
          Real.exp_log (one_pos.trans (Wm_spec hcM).1)]
      · rintro ⟨w, hw, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hw
        have h2 := Phi_Gr (w := w) (by rw [hw]; exact Real.one_lt_exp_iff.2 (by linarith))
        rw [hw, Real.log_exp] at h2
        change Gr (Phi w) 0 = t; linarith
    rw [h1]
    refine
      (isPreconnected_sphere (by simp) _ _).image _
        (extMap.diff.continuousOn.mono fun w hw => ?_)
    rw [mem_sphere_zero_iff_norm] at hw
    change 1 < ‖w‖; rw [hw];
    exact
      Real.one_lt_exp_iff.2
        (by linarith)
          -- the part of `{G ≤ t}` that is not on the side of the level curve is open and closed
  have key :
    ∀ V W : Set ℂ,
      IsOpen V →
        IsOpen W →
          Disjoint V W →
            {c | Gr c 0 ≤ t} ⊆ V ∪ W → {c | Gr c 0 = t} ⊆ V → (M ∩ W).Nonempty → False :=
    fun V W hV hW hVW h1 h2 ⟨x, hxM, hxW⟩ =>
    by
    have e1 : {c | Gr c 0 ≤ t} ∩ W = {c | Gr c 0 ≤ t} ∩ Vᶜ :=
      by
      ext c
      exact
        ⟨fun h => ⟨h.1, fun h3 => Set.disjoint_left.1 hVW h3 h.2⟩, fun h =>
          ⟨h.1, (h1 h.1).resolve_left h.2⟩⟩
    have e2 : {c | Gr c 0 ≤ t} ∩ W = {c | Gr c 0 < t} ∩ W :=
      by
      ext c
      refine
        ⟨fun h => ⟨lt_of_le_of_ne h.1 fun h3 => Set.disjoint_left.1 hVW (h2 h3) h.2, h.2⟩,
          fun h => ⟨show Gr c 0 ≤ t from le_of_lt (show Gr c 0 < t from h.1), h.2⟩⟩
    have h3 : IsClopen ({c | Gr c 0 ≤ t} ∩ W) :=
      ⟨by rw [e1]; exact (isClosed_le Gr0_cont continuous_const).inter hV.isClosed_compl, by
        rw [e2]; exact (isOpen_lt Gr0_cont continuous_const).inter hW⟩
    have hxlevel : Gr x 0 ≤ t := by
      rw [Gr_M hxM]
      exact ht.le
    have h4 := (isClopen_iff.1 h3).resolve_left (nonempty_iff_ne_empty.1 ⟨x, hxlevel, hxW⟩)
    have h5 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← h4]
      exact (hbd t).subset inter_subset_left
    exact NormedSpace.unbounded_univ ℂ ℂ h5
  obtain ⟨a, haM, haA⟩ := hA1
  obtain ⟨b, hbM, hbB⟩ := hB1
  rcases hL.subset_or_subset hV hW hVW (fun c hc => htVW (le_of_eq hc)) with h | h
  · exact key V W hV hW hVW htVW h ⟨b, hbM, hBW ⟨hbM, hbB⟩⟩
  · exact key W V hW hV hVW.symm (by rwa [union_comm]) h ⟨a, haM, hAV ⟨haM, haA⟩⟩

end MLC.Btt
