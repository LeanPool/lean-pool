/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.StarLine
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.AiryLine
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Limit and uniform bound of the rescaled `S_{−t,−n}`

`klStar δ t n w = δ^{−1} e^{w − T/2} ψ_n(T, w)`, `T = t/δ³`. If `δ²(n − T) → −2x` and
`δ(w − T − n) → u` then `klStar → S_{−t,x}(u)` (`tendsto_klStar`); for every `c > 0` with
`tc + x > 0`, eventually `|klStar δ t n w| ≤ C e^{−c δ(w − T − n)}` for all `w`
(`eventually_abs_klStar_le`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

/-- `δ^{−1} e^{w − T/2} ψ_n(T, w)`, `T = t/δ³`. -/
@[expose] noncomputable def klStar (δ t : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  δ⁻¹ * (Real.exp (w - t / δ ^ 3 / 2) * rbmHermitePsi (t / δ ^ 3) n w)

theorem klStar_eq_integral {δ t c : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hr : 0 < 1 + δ * c) {n : ℕ}
    (hn : (n : ℝ) < t / δ ^ 3 * (1 + δ * c) ^ 2) (w : ℝ) :
    (klStar δ t n w : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
      ∫ s : ℝ, klPhase (t / δ ^ 3) n w (1 + δ * (c + s * Complex.I)) := by
  have hT : 0 < t / δ ^ 3 := by positivity
  have h := integral_klPhase_vertical hT hr w n hn
  have hs := Measure.integral_comp_mul_left
    (fun y : ℝ => klPhase (t / δ ^ 3) n w ((1 + δ * c : ℝ) + y * Complex.I)) δ
  rw [h, abs_of_pos (inv_pos.mpr hδ), Complex.real_smul] at hs
  have he (s : ℝ) : klPhase (t / δ ^ 3) n w (1 + δ * (c + s * Complex.I)) =
      klPhase (t / δ ^ 3) n w ((1 + δ * c : ℝ) + (δ * s : ℝ) * Complex.I) := by
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [hs, klStar, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have := Real.pi_pos.ne'
  field_simp

variable {α : Type*} {l : Filter α} {δ : α → ℝ} {n : α → ℕ} {t x c : ℝ}

/-- `δ²(T − n/(1 + δc)²) → 2(tc + x)`. -/
private theorem kl_star_rate (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x))) :
    Tendsto (fun a => δ a ^ 2 * (t / δ a ^ 3 - n a / (1 + δ a * c) ^ 2)) l
      (𝓝 (2 * (t * c + x))) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have hr : Tendsto (fun a => (1 + δ a * c) ^ 2) l (𝓝 1) := by
    simpa using ((hδ0.mul_const c).const_add 1).pow 2
  have hA : Tendsto (fun a => t * (2 * c + δ a * c ^ 2)) l (𝓝 (t * (2 * c))) := by
    simpa using ((hδ0.mul_const (c ^ 2)).const_add (2 * c)).const_mul t
  have h := (hA.sub hn).div hr one_ne_zero
  have e : (t * (2 * c) - -2 * x) / 1 = 2 * (t * c + x) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hpos, hr.eventually_ne one_ne_zero] with a ha hne
  have ha' : 0 < δ a := ha
  simp only [Pi.div_apply]
  rw [div_eq_iff hne, mul_assoc, sub_mul, div_mul_cancel₀ _ hne]
  field_simp
  ring

/-- The common Gaussian majorant of the contour integrands. -/
theorem eventually_norm_klPhase_vertical_le (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hcx : 0 < t * c + x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ a in l, 0 < 1 + δ a * c ∧ (n a : ℝ) < t / δ a ^ 3 * (1 + δ a * c) ^ 2 ∧
      ∀ w s : ℝ, ‖klPhase (t / δ a ^ 3) (n a) w (1 + δ a * (c + s * Complex.I))‖ ≤
        K * Real.exp (-c * (δ a * (w - t / δ a ^ 3 - n a))) *
          Real.exp (-((t * c + x) / 2) * s ^ 2) := by
  have hpos := (tendsto_nhdsWithin_iff.mp hδ).2
  have hδ0 := (tendsto_nhdsWithin_iff.mp hδ).1
  have h0 := (tendsto_klPhase (t := t) (x := x) (u := 0) (w := fun a => t / δ a ^ 3 + n a)
    (ζ := fun _ => (c : ℂ)) hδ hn (by simpa using tendsto_const_nhds)
    tendsto_const_nhds).norm
  set L := ‖Complex.exp (t * (c : ℂ) ^ 3 / 3 + x * (c : ℂ) ^ 2 - (0 : ℝ) * c)‖
  have hr : Tendsto (fun a => 1 + δ a * c) l (𝓝 1) := by
    simpa using (hδ0.mul_const c).const_add 1
  refine ⟨L + 1, by positivity, ?_⟩
  filter_upwards [hpos, h0.eventually_lt_const (lt_add_one L),
    hr.eventually_const_lt one_pos,
    (kl_star_rate (c := c) hδ hn).eventually_const_lt
      (show t * c + x < 2 * (t * c + x) by linarith)] with a ha hL hra hrate
  have ha' : 0 < δ a := ha
  have hn' : (n a : ℝ) < t / δ a ^ 3 * (1 + δ a * c) ^ 2 := by
    have : 0 < t / δ a ^ 3 - n a / (1 + δ a * c) ^ 2 :=
      pos_of_mul_pos_right (hcx.trans hrate) (by positivity)
    rwa [sub_pos, div_lt_iff₀ (by positivity)] at this
  refine ⟨hra, hn', fun w s => ?_⟩
  have e1 : (1 : ℂ) + δ a * (c + s * Complex.I) =
      ((1 + δ a * c : ℝ) : ℂ) + ((δ a * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e2 : ((1 : ℂ) + δ a * (c : ℂ)) = ((1 + δ a * c : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  refine (norm_klPhase_vertical_le _ _ _ hra _).trans ?_
  rw [e2, norm_klPhase_ofReal _ _ _ hra.le] at hL
  rw [norm_klPhase_ofReal _ _ _ hra.le]
  set T := t / δ a ^ 3
  set r := 1 + δ a * c with hrdef
  have e3 : r ^ n a * Real.exp (T * (r ^ 2 - 1) / 2 - w * (r - 1)) =
      r ^ n a * Real.exp (T * (r ^ 2 - 1) / 2 - (T + n a) * (r - 1)) *
        Real.exp (-c * (δ a * (w - T - n a))) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hrdef]
    ring
  rw [e3]
  have hg : Real.exp (-((T - n a / r ^ 2) / 2) * (δ a * s) ^ 2) ≤
      Real.exp (-((t * c + x) / 2) * s ^ 2) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hrate.le (sq_nonneg s)
    nlinarith only [this]
  gcongr

/-- **Uniform bound** for the rescaled `S_{−t,−n}`. -/
theorem eventually_abs_klStar_le (ht : 0 < t) (hδ : Tendsto δ l (𝓝[>] 0))
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hcx : 0 < t * c + x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in l, ∀ w : ℝ,
      |klStar (δ a) t (n a) w| ≤ C * Real.exp (-c * (δ a * (w - t / δ a ^ 3 - n a))) := by
  obtain ⟨K, hK, hev⟩ := eventually_norm_klPhase_vertical_le hδ hn hcx
  set I := ∫ s : ℝ, Real.exp (-((t * c + x) / 2) * s ^ 2) with hIdef
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  have hg := integrable_exp_neg_mul_sq (show 0 < (t * c + x) / 2 by linarith)
  refine ⟨(2 * Real.pi)⁻¹ * (K * I), by positivity, ?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hev] with a ha h w
  have hi := klStar_eq_integral (show 0 < δ a from ha) ht h.1 h.2.1 w
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hi, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hb := norm_integral_le_of_norm_le (hg.const_mul _) (Eventually.of_forall (h.2.2 w))
  rw [integral_const_mul, ← hIdef] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  ring

/-- **Pointwise limit** of the rescaled `S_{−t,−n}`: NQR's `S_{−t,x}`. -/
theorem tendsto_klStar (t : Ioi (0 : ℝ)) {w : α → ℝ} {u : ℝ} (hδ : Tendsto δ l (𝓝[>] 0))
    [l.IsCountablyGenerated]
    (hn : Tendsto (fun a => δ a ^ 2 * (n a - t.val / δ a ^ 3)) l (𝓝 (-2 * x)))
    (hw : Tendsto (fun a => δ a * (w a - t.val / δ a ^ 3 - n a)) l (𝓝 u)) :
    Tendsto (fun a => klStar (δ a) t.val (n a) (w a)) l (𝓝 (nqrAiryProfile t x u)) := by
  have ht : 0 < t.val := t.property
  set c : ℝ := (|x| + 1) / t.val with hc
  have hc0 : 0 < c := by positivity
  have hcx : 0 < t.val * c + x := by
    rw [hc, mul_div_cancel₀ _ ht.ne']
    linarith [neg_abs_le x]
  obtain ⟨K, hK, hev⟩ := eventually_norm_klPhase_vertical_le hδ hn hcx
  have hg := integrable_exp_neg_mul_sq (show 0 < (t.val * c + x) / 2 by linarith)
  have hexp : Tendsto (fun a => Real.exp (-c * (δ a * (w a - t.val / δ a ^ 3 - n a)))) l
      (𝓝 (Real.exp (-c * u))) := (Real.continuous_exp.tendsto _).comp (hw.const_mul (-c))
  set E := Real.exp (-c * u) + 1
  have hmain : Tendsto (fun a => ∫ s : ℝ, klPhase (t.val / δ a ^ 3) (n a) (w a)
      (1 + δ a * (c + s * Complex.I))) l
      (𝓝 (∫ s : ℝ, klAiry t.val x u (c + s * Complex.I))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => K * E * Real.exp (-((t.val * c + x) / 2) * s ^ 2)) ?_ ?_ (hg.const_mul _) ?_
    · exact Eventually.of_forall fun a =>
        ((continuous_klPhase _ _ _).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hev, hexp.eventually_lt_const (lt_add_one _)] with a h he
      refine Eventually.of_forall fun s => (h.2.2 (w a) s).trans ?_
      gcongr
    · exact Eventually.of_forall fun s =>
        tendsto_klPhase hδ hn hw (tendsto_const_nhds (x := (c : ℂ) + s * Complex.I))
  have hre := ((Complex.continuous_re.tendsto _).comp hmain).const_mul (2 * Real.pi)⁻¹
  rw [nqrAiryProfile_eq_integral t hc0 hcx u]
  refine hre.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hδ).2, hev] with a ha h
  have hi := klStar_eq_integral (show 0 < δ a from ha) ht h.1 h.2.1 (w a)
  have := congrArg Complex.re hi
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at this
  exact this.symm

end KPZIdentification.RBM.KernelLimit

end
