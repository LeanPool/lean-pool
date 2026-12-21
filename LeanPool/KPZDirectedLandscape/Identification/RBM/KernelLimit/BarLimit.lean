/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BarCircle
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.AiryLine
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Limit and uniform bound of the rescaled `bar(S)_{−t,n}`

`klBar δ t n w = δ^{−1} e^{T/2 − w} bar(ψ)_n(T, w)`, `T = t/δ³`. If `δ²(n − T) → −2x` and
`δ(w − T − n) → u` then `klBar → S_{−t,−x}(u)` (`tendsto_klBar`); for `tc > x`, eventually
`|klBar δ t n w| ≤ C e^{−c δ(w − T − n)}` as long as `δ(w − T − n) ≥ −M`
(`eventually_abs_klBar_le`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

/-- `δ^{−1} e^{T/2 − w} bar(ψ)_n(T, w)`, `T = t/δ³`. -/
@[expose] noncomputable def klBar (δ t : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  δ⁻¹ * (Real.exp (t / δ ^ 3 / 2 - w) * rbmHermitePsiBar (t / δ ^ 3) n w)

/-- The contour integrand on the circle of radius `1 − δc`, cut to `|s| ≤ π/δ`. -/
private noncomputable def klCut (δ t c : ℝ) (n : ℕ) (w s : ℝ) : ℂ :=
  (Ioc (-(Real.pi / δ)) (Real.pi / δ)).indicator (fun s : ℝ =>
    (klPhase (t / δ ^ 3) n w ((1 - δ * c : ℝ) * Complex.exp ((δ * s : ℝ) * Complex.I)))⁻¹) s

private theorem klBar_eq_integral {δ t c : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hr : 0 < 1 - δ * c)
    (n : ℕ) (w : ℝ) :
    (klBar δ t n w : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ s : ℝ, klCut δ t c n w s := by
  have hT : 0 < t / δ ^ 3 := by positivity
  have hπ := Real.pi_pos
  have h := integral_inv_klPhase_circle hT hr w n
  have hs := intervalIntegral.integral_comp_mul_left (a := -(Real.pi / δ)) (b := Real.pi / δ)
    (fun θ : ℝ => (klPhase (t / δ ^ 3) n w
      ((1 - δ * c : ℝ) * Complex.exp (θ * Complex.I)))⁻¹) hδ.ne'
  rw [mul_neg, mul_div_cancel₀ _ hδ.ne', h, Complex.real_smul,
    intervalIntegral.integral_of_le (by have := div_pos hπ hδ; linarith)] at hs
  unfold klCut
  rw [integral_indicator measurableSet_Ioc, hs, klBar, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp

private theorem norm_klPhase_circle (T : ℝ) (n : ℕ) (w : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖klPhase T n w (ρ * Complex.exp (θ * Complex.I))‖ = ‖klPhase T n w ρ‖ *
      Real.exp ((1 - Real.cos θ) * ρ * (w - T * ρ * (1 + Real.cos θ))) := by
  rw [norm_klPhase_ofReal T n w hρ, klPhase, norm_mul, norm_pow, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ,
    Complex.norm_exp, mul_assoc, ← Real.exp_add]
  have e : (T : ℂ) * (((ρ : ℂ) * Complex.exp (θ * Complex.I)) ^ 2 - 1) / 2 -
      (w : ℂ) * ((ρ : ℂ) * Complex.exp (θ * Complex.I) - 1) =
      ((T * (ρ ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) - 1) / 2 -
        w * (ρ * Real.cos θ - 1) : ℝ) : ℂ) +
      ((T * ρ ^ 2 * Real.cos θ * Real.sin θ - w * ρ * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    linear_combination (T : ℂ) * ρ ^ 2 * (Complex.sin θ) ^ 2 / 2 * Complex.I_sq
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]
  congr 2
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination (-(T * ρ ^ 2 / 2)) * hs

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {n : α → ℕ} {t x c : ℝ}

private theorem eventually_norm_klCut_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hcx : 0 < t * c - x) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in l, 0 < 1 - δ a * c ∧
      ∀ w : ℝ, -M ≤ δ a * (w - t / δ a ^ 3 - n a) → ∀ s : ℝ, ‖klCut (δ a) t c (n a) w s‖ ≤
        K * Real.exp (-c * (δ a * (w - t / δ a ^ 3 - n a))) *
          Real.exp (-((t * c - x) / Real.pi ^ 2) * s ^ 2) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have h0 := (tendsto_klPhase (t := t) (x := x) (u := 0) (w := fun a => t / δ a ^ 3 + n a)
    (ζ := fun _ => ((-c : ℝ) : ℂ)) hδ hn (by simpa using tendsto_const_nhds)
    tendsto_const_nhds).norm
  set L := ‖Complex.exp (t * ((-c : ℝ) : ℂ) ^ 3 / 3 + x * ((-c : ℝ) : ℂ) ^ 2 -
    (0 : ℝ) * ((-c : ℝ) : ℂ))‖
  have hL0 : 0 < L := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have h1 := h0.inv₀ hL0.ne'
  have hr : Tendsto (fun a => 1 - δ a * c) l (𝓝 1) := by
    simpa using (hδ0.mul_const c).const_sub 1
  have hrate : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3) + 2 * t * c - δ a * M) l
      (𝓝 (2 * (t * c - x))) := by
    have := (hn.add_const (2 * t * c)).sub (hδ0.mul_const M)
    convert this using 2
    ring
  refine ⟨L⁻¹ + 1, by positivity, ?_⟩
  filter_upwards [hpos, h1.eventually_lt_const (lt_add_one L⁻¹),
    hr.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    hrate.eventually_const_lt (show t * c - x < 2 * (t * c - x) by linarith)] with a ha hL hra hκ
  have ha' : 0 < δ a := ha
  have hr0 : 0 < 1 - δ a * c := by linarith
  refine ⟨hr0, fun w hw s => ?_⟩
  set T := t / δ a ^ 3 with hTdef
  have hT : 0 < T := by positivity
  have hTδ : δ a ^ 3 * T = t := by rw [hTdef]; field_simp
  set ρ := 1 - δ a * c with hρ
  have hLρ : (‖klPhase T (n a) (T + n a) (ρ : ℂ)‖)⁻¹ < L⁻¹ + 1 := by
    convert hL using 4
    rw [hρ]
    push_cast
    ring
  have hRHS : 0 ≤ (L⁻¹ + 1) * Real.exp (-c * (δ a * (w - T - n a))) *
      Real.exp (-((t * c - x) / Real.pi ^ 2) * s ^ 2) := by positivity
  unfold klCut
  by_cases hs : s ∈ Ioc (-(Real.pi / δ a)) (Real.pi / δ a)
  swap
  · rw [indicator_of_notMem hs, norm_zero]
    exact hRHS
  rw [indicator_of_mem hs, norm_inv, norm_klPhase_circle _ _ _ hr0.le, mul_inv, ← Real.exp_neg]
  have hθ : |δ a * s| ≤ Real.pi := by
    rw [abs_le]
    constructor
    · have := (mul_lt_mul_of_pos_left hs.1 ha').le
      rwa [mul_neg, mul_div_cancel₀ _ ha'.ne'] at this
    · have := mul_le_mul_of_nonneg_left hs.2 ha'.le
      rwa [mul_div_cancel₀ _ ha'.ne'] at this
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have e1 : (‖klPhase T (n a) w (ρ : ℂ)‖)⁻¹ = (‖klPhase T (n a) (T + n a) (ρ : ℂ)‖)⁻¹ *
      Real.exp (-c * (δ a * (w - T - n a))) := by
    rw [norm_klPhase_ofReal _ _ _ hr0.le, norm_klPhase_ofReal _ _ _ hr0.le, mul_inv, mul_inv,
      mul_assoc, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    congr 2
    rw [hρ]
    ring
  rw [e1]
  have hg : Real.exp (-((1 - Real.cos (δ a * s)) * ρ * (w - T * ρ * (1 + Real.cos (δ a * s))))) ≤
      Real.exp (-((t * c - x) / Real.pi ^ 2) * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    set q := 1 - Real.cos (δ a * s) with hq
    have hq1 : 2 / Real.pi ^ 2 * (δ a * s) ^ 2 ≤ q := by linarith
    have hq0 : 0 ≤ q := le_trans (by positivity) hq1
    have hB : (t * c - x) / δ a ^ 2 ≤ w - T * ρ * (1 + Real.cos (δ a * s)) := by
      have h2 : T * ρ * (1 + Real.cos (δ a * s)) ≤ T * ρ * 2 := by
        have := Real.cos_le_one (δ a * s)
        gcongr
        linarith
      have h3 : (t * c - x) / δ a ^ 2 ≤ w - T * ρ * 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h4 := mul_le_mul_of_nonneg_left hw ha'.le
        have h5 : (w - T * ρ * 2) * δ a ^ 2 = δ a * (δ a * (w - T - n a)) +
            δ a ^ 2 * (n a - T) + 2 * c * (δ a ^ 3 * T) := by
          rw [hρ]
          ring
        rw [h5, hTδ]
        linarith
      linarith
    have h6 : (1 / 2 : ℝ) * ((t * c - x) / δ a ^ 2) ≤
        ρ * (w - T * ρ * (1 + Real.cos (δ a * s))) := by
      refine mul_le_mul hra.le hB (by positivity) hr0.le
    have h7 := mul_le_mul hq1 h6 (by positivity) hq0
    have h8 : 2 / Real.pi ^ 2 * (δ a * s) ^ 2 * (1 / 2 * ((t * c - x) / δ a ^ 2)) =
        (t * c - x) / Real.pi ^ 2 * s ^ 2 := by field_simp
    rw [h8] at h7
    linarith
  gcongr

/-- **Uniform bound** for the rescaled `bar(S)_{−t,n}`. -/
theorem eventually_abs_klBar_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hcx : 0 < t * c - x) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in l, ∀ w : ℝ, -M ≤ δ a * (w - t / δ a ^ 3 - n a) →
      |klBar (δ a) t (n a) w| ≤ C * Real.exp (-c * (δ a * (w - t / δ a ^ 3 - n a))) := by
  obtain ⟨K, hK, hev⟩ := eventually_norm_klCut_le ht hδ hn hcx M
  set I := ∫ s : ℝ, Real.exp (-((t * c - x) / Real.pi ^ 2) * s ^ 2) with hIdef
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hg := integrable_exp_neg_mul_sq (show 0 < (t * c - x) / Real.pi ^ 2 by positivity)
  refine ⟨(2 * Real.pi)⁻¹ * (K * I), by positivity, ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hev] with a ha h w hw
  have hi := klBar_eq_integral (show 0 < δ a from ha) ht h.1 (n a) w
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hi, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hb := norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall (h.2 w hw))
  rw [integral_const_mul, ← hIdef] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  ring

private theorem kl_circle_coord (hδ : Tendsto δ l (𝓝[>] 0)) (s : ℝ) :
    Tendsto (fun a => (((1 - δ a * c : ℝ) : ℂ) * Complex.exp ((δ a * s : ℝ) * Complex.I) - 1) /
      (δ a : ℂ)) l (𝓝 (((-c : ℝ) : ℂ) + s * Complex.I)) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have hd : HasDerivAt (fun y : ℝ => Complex.exp ((y * s : ℝ) * Complex.I)) (s * Complex.I) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => ((y * s : ℝ) : ℂ) * Complex.I) (s * Complex.I) 0 := by
      have := ((hasDerivAt_mul_const (x := (0 : ℝ)) s).ofReal_comp).mul_const Complex.I
      exact this
    simpa using h1.cexp
  have hslope := hd.tendsto_slope_zero_right.comp hδ
  have hexp : Tendsto (fun a => Complex.exp ((δ a * s : ℝ) * Complex.I)) l (𝓝 1) := by
    have hc : Continuous fun y : ℝ => Complex.exp ((y * s : ℝ) * Complex.I) := by fun_prop
    have := (hc.tendsto 0).comp hδ0
    simpa [Function.comp_def] using this
  have h := hslope.sub (hexp.const_mul (c : ℂ))
  have e : (s : ℂ) * Complex.I - c * 1 = ((-c : ℝ) : ℂ) + s * Complex.I := by push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hpos] with a ha
  have hne : (δ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < δ a from ha).ne'
  simp only [Function.comp_apply, zero_add, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    Complex.real_smul]
  push_cast
  field_simp
  ring

/-- **Pointwise limit** of the rescaled `bar(S)_{−t,n}`: NQR's `S_{−t,−x}`. -/
theorem tendsto_klBar (t : Ioi (0 : ℝ)) {w : α → ℝ} {u : ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    [l.IsCountablyGenerated]
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t.val / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hw : Tendsto (fun a => δ a * (w a - t.val / δ a ^ 3 - n a)) l (𝓝 u)) :
    Tendsto (fun a => klBar (δ a) t.val (n a) (w a)) l (𝓝 (nqrAiryProfile t (-x) u)) := by
  have ht : 0 < t.val := t.property
  have hπ := Real.pi_pos
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  set c : ℝ := (|x| + 1) / t.val with hc
  have hc0 : 0 < c := by positivity
  have hcx : 0 < t.val * c - x := by
    rw [hc, mul_div_cancel₀ _ ht.ne']
    linarith [le_abs_self x]
  obtain ⟨K, hK, hev⟩ := eventually_norm_klCut_le ht hδ hn hcx (|u| + 1)
  have hg := integrable_exp_neg_mul_sq (show 0 < (t.val * c - x) / Real.pi ^ 2 by positivity)
  have hexp : Tendsto (fun a => Real.exp (-c * (δ a * (w a - t.val / δ a ^ 3 - n a)))) l
      (𝓝 (Real.exp (-c * u))) := (Real.continuous_exp.tendsto _).comp (hw.const_mul (-c))
  set E := Real.exp (-c * u) + 1
  have hwM : ∀ᶠ a in l, -(|u| + 1) ≤ δ a * (w a - t.val / δ a ^ 3 - n a) :=
    (hw.eventually_const_lt (show -(|u| + 1) < u by linarith [neg_abs_le u])).mono
      fun _ h => h.le
  have hbig (s : ℝ) : ∀ᶠ a in l, s ∈ Ioc (-(Real.pi / δ a)) (Real.pi / δ a) := by
    have hinf : Tendsto (fun a => Real.pi / δ a) l atTop :=
      (tendsto_inv_nhdsGT_zero.comp hδ).const_mul_atTop hπ
    filter_upwards [hinf.eventually_gt_atTop |s|] with a ha
    exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hmain : Tendsto (fun a => ∫ s : ℝ, klCut (δ a) t.val c (n a) (w a) s) l
      (𝓝 (∫ s : ℝ, klAiry t.val (-x) u (c + (-s : ℝ) * Complex.I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => K * E * Real.exp (-((t.val * c - x) / Real.pi ^ 2) * s ^ 2)) ?_ ?_
      (hg.const_mul _) ?_
    · refine Eventually.of_forall fun a => ?_
      refine Measurable.aestronglyMeasurable (Measurable.indicator ?_ measurableSet_Ioc)
      exact (((continuous_klPhase _ _ _).measurable).comp (by fun_prop)).inv
    · filter_upwards [hev, hexp.eventually_lt_const (lt_add_one _), hwM] with a h he hM
      refine Eventually.of_forall fun s => (h.2 (w a) hM s).trans ?_
      gcongr
    · refine Eventually.of_forall fun s => ?_
      have hp := (tendsto_klPhase hδ hn hw (kl_circle_coord (c := c) hδ s)).inv₀
        (Complex.exp_ne_zero _)
      rw [← Complex.exp_neg] at hp
      have e : -((t.val : ℂ) * (((-c : ℝ) : ℂ) + s * Complex.I) ^ 3 / 3 +
          x * (((-c : ℝ) : ℂ) + s * Complex.I) ^ 2 - u * (((-c : ℝ) : ℂ) + s * Complex.I)) =
          (t.val : ℂ) * ((c : ℂ) + (-s : ℝ) * Complex.I) ^ 3 / 3 +
          ((-x : ℝ) : ℂ) * ((c : ℂ) + (-s : ℝ) * Complex.I) ^ 2 -
            u * ((c : ℂ) + (-s : ℝ) * Complex.I) := by
        push_cast
        ring
      rw [e] at hp
      refine hp.congr' ?_
      filter_upwards [hpos, hbig s] with a ha hs
      have hne : (δ a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < δ a from ha).ne'
      rw [klCut, indicator_of_mem hs]
      congr 2
      field_simp
      ring
  rw [integral_neg_eq_self (fun s : ℝ => klAiry t.val (-x) u (c + s * Complex.I))] at hmain
  have hre := ((Complex.continuous_re.tendsto _).comp hmain).const_mul (2 * Real.pi)⁻¹
  rw [nqrAiryProfile_eq_integral t hc0 (by linarith) u]
  refine hre.congr' ?_
  filter_upwards [hpos, hev] with a ha h
  have hi := klBar_eq_integral (show 0 < δ a from ha) ht h.1 (n a) (w a)
  have := congrArg Complex.re hi
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  exact this.symm

end KPZIdentification.RBM.KernelLimit

end
