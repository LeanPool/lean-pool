/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Lemma

/-!
# The series for the digamma function (part of milestone B3)

On the slit plane,

    ψ(w) = −γ + Σ_{n≥0} (1/(n+1) − 1/(n+w))      (w ∉ (−∞, 0]).

Proof: on the positive real axis, `log Γ = lim logGammaSeq` (Bohr–Mollerup, already in Mathlib),
and the derivatives of `logGammaSeq` converge uniformly on each `(a, b)` with `a > 0`; hence
`(log Γ)'` equals the series. The identity theorem extends the equality to the slit plane.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace DBN

local notation "γE" => Real.eulerMascheroniConstant

lemma summable_one_div_succ_sq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using this

/-! ### The real case -/

/-- A term of the digamma series (real version). -/
def dgTR (x : ℝ) (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)

lemma dgTR_eq {x : ℝ} {n : ℕ} (h : 0 < (n : ℝ) + x) :
    dgTR x n = (x - 1) / (((n : ℝ) + 1) * ((n : ℝ) + x)) := by
  unfold dgTR
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

/-- A Weierstrass bound on `a ≤ x ≤ b`, with `0 < a ≤ 1`. -/
lemma abs_dgTR_le {a b x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hax : a ≤ x) (hxb : x ≤ b) (n : ℕ) :
    |dgTR x n| ≤ (|b| + 1) / a * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hx0 : 0 < x := lt_of_lt_of_le ha hax
  have hpos : 0 < (n : ℝ) + x := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [dgTR_eq hpos, abs_div, abs_mul, abs_of_pos hn1, abs_of_pos hpos]
  have h1 : |x - 1| ≤ |b| + 1 :=
    abs_le.mpr ⟨by linarith [abs_nonneg b], by linarith [le_abs_self b]⟩
  have h2 : a * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + x) := by
    have : a * ((n : ℝ) + 1) ≤ (n : ℝ) + x := by nlinarith
    nlinarith
  have h3 : 0 < a * ((n : ℝ) + 1) ^ 2 := by positivity
  calc |x - 1| / (((n : ℝ) + 1) * ((n : ℝ) + x))
      ≤ (|b| + 1) / (a * ((n : ℝ) + 1) ^ 2) := by
        apply div_le_div₀ (by positivity) h1 h3 h2
    _ = (|b| + 1) / a * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

lemma summable_dgTR {x : ℝ} (hx : 0 < x) : Summable (dgTR x) := by
  refine Summable.of_norm_bounded
    (summable_one_div_succ_sq.mul_left ((|x| + 1) / min x 1)) (fun n ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_dgTR_le (lt_min hx one_pos) (min_le_right _ _) (min_le_left _ _) le_rfl n

lemma hasDerivAt_logGammaSeq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    HasDerivAt (fun y ↦ Real.BohrMollerup.logGammaSeq y n)
      (Real.log n - ∑ m ∈ Finset.range (n + 1), 1 / (x + m)) x := by
  unfold Real.BohrMollerup.logGammaSeq
  have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log n) (Real.log n) x := by
    simpa using (hasDerivAt_id x).mul_const (Real.log n)
  have h2 : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ Finset.range (n + 1), Real.log (y + m))
      (∑ m ∈ Finset.range (n + 1), 1 / (x + m)) x := by
    apply HasDerivAt.fun_sum
    intro m _
    have hm : 0 < x + m := by positivity
    simpa [one_div] using ((hasDerivAt_id x).add_const (m : ℝ)).log hm.ne'
  simpa using (h1.add_const _).fun_sub h2

lemma tendsto_harmonic_succ_sub_log :
    Tendsto (fun n : ℕ ↦ Real.log n - (harmonic (n + 1) : ℝ)) atTop (𝓝 (-γE)) := by
  have h := (Real.tendsto_harmonic_sub_log.add tendsto_one_div_add_atTop_nhds_zero_nat).neg
  simp only [add_zero] at h
  refine h.congr (fun n ↦ ?_)
  rw [harmonic_succ]
  push_cast
  ring

/-- The derivatives of `logGammaSeq` converge uniformly on `(a, b)`. -/
lemma tendstoUniformlyOn_deriv_logGammaSeq {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ Real.log n - ∑ m ∈ Finset.range (n + 1), 1 / (x + m))
      (fun x ↦ -γE + ∑' m, dgTR x m) atTop (Ioo a b) := by
  have hS := tendstoUniformlyOn_tsum_nat (summable_one_div_succ_sq.mul_left ((|b| + 1) / a))
    (f := fun m x ↦ dgTR x m) (s := Ioo a b)
    (fun m x hx ↦ by rw [Real.norm_eq_abs]; exact abs_dgTR_le ha ha1 hx.1.le hx.2.le m)
  have hS1 : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) ↦ ∑ m ∈ Finset.range (n + 1), dgTR x m)
      (fun x ↦ ∑' m, dgTR x m) atTop (Ioo a b) :=
    fun u hu ↦ (tendsto_add_atTop_nat 1).eventually (hS u hu)
  have hC := tendsto_harmonic_succ_sub_log.tendstoUniformlyOn_const (Ioo a b)
  refine (hC.fun_add hS1).congr (Eventually.of_forall (fun n x _ ↦ ?_))
  simp only [dgTR, Finset.sum_sub_distrib, harmonic]
  push_cast
  have e : ∀ m ∈ Finset.range (n + 1), 1 / ((m : ℝ) + x) = 1 / (x + m) :=
    fun m _ ↦ by rw [add_comm]
  rw [Finset.sum_congr rfl e]
  have e2 : ∑ m ∈ Finset.range (n + 1), ((m : ℝ) + 1)⁻¹ =
      ∑ m ∈ Finset.range (n + 1), 1 / ((m : ℝ) + 1) := by simp [one_div]
  rw [e2]
  ring

/-- `(log Γ)'(x) = −γ + Σ (1/(n+1) − 1/(n+x))` for `x > 0`. -/
theorem hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ Real.log (Real.Gamma y)) (-γE + ∑' n, dgTR x n) x := by
  set a := min (x / 2) 1
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have hxa : x ∈ Ioo a (x + 1) := ⟨lt_of_le_of_lt (min_le_left _ _) (by linarith), by linarith⟩
  refine hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    (tendstoUniformlyOn_deriv_logGammaSeq (b := x + 1) ha ha1)
    (Eventually.of_forall (fun n y hy ↦ hasDerivAt_logGammaSeq (ha.trans hy.1) n))
    (fun y hy ↦ Real.BohrMollerup.tendsto_log_gamma (ha.trans hy.1)) hxa

theorem deriv_Gamma_eq {x : ℝ} (hx : 0 < x) :
    deriv Real.Gamma x = Real.Gamma x * (-γE + ∑' n, dgTR x n) := by
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma (fun m ↦ by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      intro h; linarith)
  have h1 := hd.hasDerivAt.log hG.ne'
  have h2 := h1.unique (hasDerivAt_log_Gamma hx)
  field_simp at h2
  linarith

/-! ### The complex case -/

/-- A term of the digamma series. -/
def dgT (w : ℂ) (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + w)

/-- The sum `Σ (1/(n+1) − 1/(n+w))`. -/
def dgS (w : ℂ) : ℂ := ∑' n, dgT w n

lemma dgT_ofReal (x : ℝ) (n : ℕ) : dgT x n = (dgTR x n : ℂ) := by
  simp [dgT, dgTR]

lemma dgS_ofReal (x : ℝ) : dgS x = ((∑' n, dgTR x n : ℝ) : ℂ) := by
  rw [dgS, Complex.ofReal_tsum]
  exact tsum_congr (fun n ↦ dgT_ofReal x n)

lemma not_mem_nonpos_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) (m : ℕ) : w ≠ -m := by
  rintro rfl
  rcases mem_slitPlane_iff.mp hw with h | h
  · simp at h; linarith [m.cast_nonneg (α := ℝ)]
  · simp at h

theorem digamma_ofReal {x : ℝ} (hx : 0 < x) : digamma x = -γE + dgS x := by
  have hd : DifferentiableAt ℂ Gamma (x : ℂ) :=
    differentiableAt_Gamma _ (not_mem_nonpos_of_mem_slitPlane (ofReal_mem_slitPlane.mpr hx))
  have hdR : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma (fun m ↦ by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      intro h; linarith)
  have h1 : HasDerivAt (fun y : ℝ ↦ Gamma (y : ℂ)) (deriv Gamma (x : ℂ)) x :=
    hd.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ ↦ ((Real.Gamma y : ℝ) : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    hdR.hasDerivAt.ofReal_comp
  have e : (fun y : ℝ ↦ Gamma (y : ℂ)) = fun y : ℝ ↦ ((Real.Gamma y : ℝ) : ℂ) :=
    funext fun y ↦ Gamma_ofReal y
  rw [e] at h1
  have hderiv := h1.unique h2
  rw [digamma_def, logDeriv_apply, hderiv, Gamma_ofReal, deriv_Gamma_eq hx, dgS_ofReal x]
  have hG : (Real.Gamma x : ℂ) ≠ 0 := by exact_mod_cast (Real.Gamma_pos_of_pos hx).ne'
  push_cast
  field_simp

/-! ### Holomorphy of the series on the slit plane -/

lemma norm_nat_add_ge {w : ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : ‖w‖ ≤ R)
    (hw : ∀ n : ℕ, δ ≤ ‖(n : ℂ) + w‖) (n : ℕ) :
    min (δ / (2 * R + 1)) (1 / 4) * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + w‖ := by
  have hR0 : δ ≤ R := by
    have h0 := hw 0
    rw [Nat.cast_zero, zero_add] at h0
    exact h0.trans hR
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  by_cases hn : 2 * R ≤ n
  · have h1 : (n : ℝ) - R ≤ ‖(n : ℂ) + w‖ := by
      have := norm_sub_norm_le (n : ℂ) (-w)
      rw [norm_neg, sub_neg_eq_add, Complex.norm_natCast] at this
      linarith
    have h2 : min (δ / (2 * R + 1)) (1 / 4) * ((n : ℝ) + 1) ≤ 1 / 4 * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    have hn1 : (1 : ℝ) ≤ n := by
      have hpos : (0 : ℝ) < n := by linarith
      have : n ≠ 0 := by rintro rfl; simp at hpos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    linarith
  · push Not at hn
    have h2 : min (δ / (2 * R + 1)) (1 / 4) * ((n : ℝ) + 1) ≤ δ / (2 * R + 1) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
    have h3 : δ / (2 * R + 1) * ((n : ℝ) + 1) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [hw n]

lemma norm_dgT_le {w : ℂ} {c R : ℝ} (hc : 0 < c) (hR : ‖w‖ ≤ R)
    (hw : ∀ n : ℕ, c * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + w‖) (n : ℕ) :
    ‖dgT w n‖ ≤ (R + 1) / c * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnw : (n : ℂ) + w ≠ 0 := by
    intro h; have := hw n; rw [h, norm_zero] at this; nlinarith
  have hn1' : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn1.ne'
  have e : dgT w n = (w - 1) / (((n : ℂ) + 1) * ((n : ℂ) + w)) := by
    unfold dgT; field_simp; ring
  have hnorm1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast; ring
  rw [e, norm_div, norm_mul, hnorm1]
  have h1 : ‖w - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
  have h2 : c * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ‖(n : ℂ) + w‖ := by
    have := hw n; nlinarith
  calc ‖w - 1‖ / (((n : ℝ) + 1) * ‖(n : ℂ) + w‖) ≤ (R + 1) / (c * ((n : ℝ) + 1) ^ 2) :=
        div_le_div₀ (by linarith [norm_nonneg (w - 1)]) h1 (by positivity) h2
    _ = (R + 1) / c * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp

/-- Around each point of the slit plane there is a ball on which `‖n + w‖ ≥ δ` for
every `n`. -/
lemma exists_ball_slitPlane {w₀ : ℂ} (hw₀ : w₀ ∈ slitPlane) :
    ∃ r > 0, ∃ δ > 0, ball w₀ r ⊆ slitPlane ∧ ∀ w ∈ ball w₀ r, ∀ n : ℕ, δ ≤ ‖(n : ℂ) + w‖ := by
  rcases mem_slitPlane_iff.mp hw₀ with h | h
  · refine ⟨w₀.re / 2, by linarith, w₀.re / 2, by linarith, fun w hw ↦ ?_, fun w hw n ↦ ?_⟩
    · have : |w.re - w₀.re| < w₀.re / 2 :=
        lt_of_le_of_lt (by rw [← sub_re, dist_eq_norm]; exact abs_re_le_norm _) (mem_ball.mp hw)
      exact mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp this).1]))
    · have : |w.re - w₀.re| < w₀.re / 2 :=
        lt_of_le_of_lt (by rw [← sub_re, dist_eq_norm]; exact abs_re_le_norm _) (mem_ball.mp hw)
      have hre : w₀.re / 2 ≤ ((n : ℂ) + w).re := by
        simp only [add_re, natCast_re]
        linarith [(abs_lt.mp this).1, n.cast_nonneg (α := ℝ)]
      exact hre.trans ((le_abs_self _).trans (abs_re_le_norm _))
  · have hpos : 0 < |w₀.im| := abs_pos.mpr h
    refine ⟨|w₀.im| / 2, by linarith, |w₀.im| / 2, by linarith, fun w hw ↦ ?_, fun w hw n ↦ ?_⟩
    · have : |w.im - w₀.im| < |w₀.im| / 2 :=
        lt_of_le_of_lt (by rw [← sub_im, dist_eq_norm]; exact abs_im_le_norm _) (mem_ball.mp hw)
      refine mem_slitPlane_iff.mpr (Or.inr (fun h0 ↦ ?_))
      rw [h0, zero_sub, abs_neg] at this
      linarith
    · have : |w.im - w₀.im| < |w₀.im| / 2 :=
        lt_of_le_of_lt (by rw [← sub_im, dist_eq_norm]; exact abs_im_le_norm _) (mem_ball.mp hw)
      have him : |w₀.im| / 2 ≤ |w.im| := by
        have := abs_sub_abs_le_abs_sub w₀.im w.im
        rw [abs_sub_comm] at this
        linarith
      have : ((n : ℂ) + w).im = w.im := by simp
      calc |w₀.im| / 2 ≤ |w.im| := him
        _ = |((n : ℂ) + w).im| := by rw [this]
        _ ≤ ‖(n : ℂ) + w‖ := abs_im_le_norm _

theorem differentiableOn_dgS : DifferentiableOn ℂ dgS slitPlane := by
  intro w₀ hw₀
  obtain ⟨r, hr, δ, hδ, hsub, hball⟩ := exists_ball_slitPlane hw₀
  set R := ‖w₀‖ + r
  set c := min (δ / (2 * R + 1)) (1 / 4)
  have hR0 : 0 ≤ R := by positivity
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hd : DifferentiableOn ℂ dgS (ball w₀ r) := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_one_div_succ_sq.mul_left ((R + 1) / c)) (fun n ↦ ?_) isOpen_ball
      (fun n w hw ↦ ?_)
    · intro w hw
      have hnw : (n : ℂ) + w ≠ 0 := by
        intro h; have := hball w hw n; rw [h, norm_zero] at this; linarith
      unfold dgT
      exact (differentiableAt_const _ |>.sub
        ((differentiableAt_const _).div (differentiableAt_const _ |>.add differentiableAt_id)
          hnw)).differentiableWithinAt
    · have hwR : ‖w‖ ≤ R := by
        have := mem_ball.mp hw
        have h2 := norm_le_norm_add_norm_sub' w w₀
        rw [dist_eq_norm] at this
        linarith
      exact norm_dgT_le hc hwR (norm_nat_add_ge hδ hwR (hball w hw)) n
  exact (hd w₀ (mem_ball_self hr)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)))

theorem differentiableOn_digamma : DifferentiableOn ℂ digamma slitPlane := by
  have hG : DifferentiableOn ℂ Gamma slitPlane := fun w hw ↦
    (differentiableAt_Gamma w (not_mem_nonpos_of_mem_slitPlane hw)).differentiableWithinAt
  have hG' : DifferentiableOn ℂ (deriv Gamma) slitPlane := hG.deriv isOpen_slitPlane
  intro w hw
  rw [digamma_def]
  have : logDeriv Gamma = fun z ↦ deriv Gamma z / Gamma z := rfl
  rw [this]
  exact (hG' w hw).div (hG w hw) (Gamma_ne_zero (not_mem_nonpos_of_mem_slitPlane hw))

/-- **The digamma series** on the slit plane. -/
theorem digamma_eq_dgS {w : ℂ} (hw : w ∈ slitPlane) : digamma w = -γE + dgS w := by
  have hf : AnalyticOnNhd ℂ digamma slitPlane :=
    differentiableOn_digamma.analyticOnNhd isOpen_slitPlane
  have hg : AnalyticOnNhd ℂ (fun z ↦ -(γE : ℂ) + dgS z) slitPlane :=
    ((differentiableOn_const _).add differentiableOn_dgS).analyticOnNhd isOpen_slitPlane
  have h1 : (1 : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hU : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected h1).isConnected.isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), digamma z = -(γE : ℂ) + dgS z := by
    have hT : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine hT.frequently ?_
    have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), digamma (x : ℂ) = -(γE : ℂ) + dgS x := by
      have : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
      filter_upwards [nhdsWithin_le_nhds this] with x hx
      exact digamma_ofReal hx
    exact hev.frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU h1 hfreq hw

end DBN
