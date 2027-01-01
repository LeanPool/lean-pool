/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA
public import LeanPool.MandelbrotLocalConnectivity.CanonD

/-!
# The weights of `Align` for actual maps, part A: estimates in the strip

[Jas26a, 2.3 (a), Lemma 3.4 (b)], with the argument of [Kah06, 2.4] proved here.

* `im_comp`: the maximum principle along a low lift: a function on the strip, bounded by `Im w /
  h`, composed with a low lift `T`, is bounded by `Im z / h₁`.
* `QU.im_le`, `QU.low`, `QU.high`: the vertical coordinate `y = Im Ψ` of the quadrilateral `Q(I,
  J)` is at most `τ / h_i` on the `τ`-circle of the initial disk, and at least
  `1 - τ / h_j` on that of the final disk.
* `sub_le_lintegral`: the fundamental theorem of calculus, off a countable set, as a lower bound
  for a length.
-/

public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.AlignWeight
open MLC.Funnel MLC.Surf MLC.CanonProof

/-! ## 1. The maximum principle along low lifts -/

variable {h lo hi W : ℝ} {Φ Ψ : ℂ → ℂ}

lemma qu_im_mem (q : QU h lo hi W Φ Ψ) {z : ℂ} (hz : z ∈ S h) :
    0 < (Ψ z).im ∧ (Ψ z).im < 1 :=
  (q.m' hz).2

/-- `y = Im Ψ ≤ Im z / h` in the strip -/
theorem qu_im_le (q : QU h lo hi W Φ Ψ) (hh : 0 < h) {z : ℂ} (hz : z ∈ S h) : (Ψ z).im ≤ z.im / h :=
  Surf.im_le hh q.d' (fun _w hw => (qu_im_mem q hw).2.le) q.bot hz

/--
`1 - y ∘ Θ' ≤ Im w / h'` in the strip of the far end, when `(lo, hi)` is the ideal interval of the
lift `Θ`.
-/
theorem qu_high_strip {h' a b c d : ℝ} {P P' Θ Θ' : ℂ → ℂ} (q : QU h lo hi W Φ Ψ)
    (C : Cf h h' Θ a b c d) (L : Lift P P' h h' Θ Θ') (hJ : Jv h h' Θ = Ioo lo hi) {w : ℂ}
    (hw : w ∈ S h') : 1 - (Ψ (Θ' w)).im ≤ w.im / h' :=
  by
  have e : ∀ v, 1 - (Ψ (Θ' v)).im = (I - Ψ (Θ' v)).im := fun v => by simp
  rw [e]
  have hd : DifferentiableOn ℂ (fun v => I - Ψ (Θ' v)) (S h') :=
    (differentiableOn_const _).sub (q.d'.comp L.d' L.m')
  refine Surf.im_le (f := fun v => I - Ψ (Θ' v)) C.hh' hd (fun v hv => ?_) (fun u => ?_) hw
  · rw [← e]; linarith [(qu_im_mem q (L.m' hv)).1]
  · obtain ⟨v, hv, h1⟩ := C.lim_low L u
    have h2 : Tendsto Θ' (𝓝[S h'] (u : ℂ)) (𝓝[S h] ((v : ℂ) + h * I)) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun v hv => L.m' hv⟩
    have h3 := (q.top v (hJ ▸ hv)).comp h2
    have h4 : Tendsto (fun v => 1 - (Ψ (Θ' v)).im) (𝓝[S h'] (u : ℂ)) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub h3
    simp only [sub_self] at h4
    simpa only [e] using h4

/-- the ideal interval of a lift in normal form is a bounded open interval -/
theorem cf_Jv_Ioo {h h' a b c d : ℝ} {T : ℂ → ℂ} (C : Cf h h' T a b c d)
    (hm : MapsTo T (S h) (S h')) : ∃ lo hi, lo < hi ∧ Jv h h' T = Ioo lo hi :=
  by
  refine ⟨_, _, ?_, C.Jv_eq hm⟩
  have h1 := C.α_pos
  have h2 := C.β_lt
  have h3 := C.hh
  have hp := Real.pi_pos
  refine
    mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos (by linarith) (by linarith))
        (div_lt_div_of_pos_right (by linarith) (by linarith)))
      (by positivity)

/-! ## 2. Lengths -/

/-- **The fundamental theorem of calculus off a countable set**, as a lower bound for a length: if
`x` is continuous on `[c, d]` and has a derivative bounded by `g`
off a countable set, then `x d - x c ≤ ∫ g`. -/
theorem sub_le_lintegral {c d : ℝ} (hcd : c ≤ d) {x x' : ℝ → ℝ} {E : Set ℝ} (hE : E.Countable)
    (hc : ContinuousOn x (Icc c d))
    (hd : ∀ y ∈ Ioo c d \ E, HasDerivAt x (x' y) y) {g : ℝ → ℝ≥0∞} (hxg : ∀ y ∈ Ioo c d \ E,
        ENNReal.ofReal |x' y| ≤ g y) :
    ENNReal.ofReal (x d - x c) ≤ ∫⁻ y in Ioo c d, g y := by
  classical
  by_cases hfin : ∫⁻ y in Ioo c d, g y = ⊤
  · rw [hfin]; exact le_top
  -- replace `x'` by `deriv x` off `E`, a measurable function
  set f' : ℝ → ℝ := fun y => if y ∈ E then 0 else deriv x y with hf'
  have hf'm : Measurable f' := Measurable.ite hE.measurableSet measurable_const (measurable_deriv x)
  have he : ∀ y ∈ Ioo c d \ E, f' y = x' y := fun y hy => by rw [hf']; simp only [hy.2, ite_false,
      (hd y hy).deriv]
  have hd' : ∀ y ∈ Ioo c d \ E, HasDerivAt x (f' y) y := fun y hy => by rw [he y hy]; exact hd y hy
  have hEn : volume E = 0 := hE.measure_zero volume
  have hb : ∀ᵐ y ∂(volume.restrict (Ioo c d)), ENNReal.ofReal |f' y| ≤ g y := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hEn] with y hyE hy
    rw [he y ⟨hy, hyE⟩]; exact hxg y ⟨hy, hyE⟩
  have hgi : ∫⁻ y in Ioo c d, ENNReal.ofReal ‖f' y‖ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.2 hfin)
    filter_upwards [hb] with y hy using by simpa [Real.norm_eq_abs] using hy
  have hint : IntegrableOn f' (Ioo c d) := ⟨hf'm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_norm]; exact hgi⟩
  have hII : IntervalIntegrable f' volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]; exact hint
  have h1 := integral_eq_of_hasDerivAt_off_countable_of_le x f' hcd hE hc hd' hII
  rw [← h1, intervalIntegral.integral_of_le hcd, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  calc ENNReal.ofReal (∫ y in Ioo c d, f' y) ≤ ENNReal.ofReal (∫ y in Ioo c d, |f' y|) :=
        ENNReal.ofReal_le_ofReal (integral_mono hint hint.abs fun y => le_abs_self _)
    _ = ∫⁻ y in Ioo c d, ENNReal.ofReal |f' y| := ofReal_integral_eq_lintegral_ofReal hint.abs
        (Eventually.of_forall fun y => abs_nonneg _)
    _ ≤ _ := lintegral_mono_ae hb

end MLC.AlignWeight
