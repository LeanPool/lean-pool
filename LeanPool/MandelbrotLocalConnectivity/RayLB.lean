/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
meta import Mathlib.Tactic.FieldSimp
meta import Mathlib.Tactic.FunProp
meta import Mathlib.Tactic.GCongr
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Positivity
meta import Mathlib.Tactic.Ring

/-!
# Length and area in logarithmic coordinates

Only Mathlib is used.
* `length_area`: if a holomorphic `G` on the rectangle `[s, t] × (-α, α)` moves the ends of every
  horizontal segment apart by `D`, then `2 α D² / (t - s) ≤ ∫ |G'|²` (Cauchy-Schwarz);
* `area_log`: if the maps `exp ∘ G i` are injective on `R i`, with disjoint images in the annulus
  `exp A < |u| < exp B`, then `∑ ∫ |G i'|² ≤ 2π (B - A)`;
* `strips`: both together: **the length-area inequality for disjoint strips in an annulus**, `∑ 2
  α D i² / (t i - s i) ≤ 2π (B - A)`.

`D i` is the distance of the end points in the logarithmic coordinate, not only the difference of
`log |u|`: strips that turn around `0` give the stronger form that is needed for Yoccoz's
inequality.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.RayL

lemma abs_det_deriv (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖ ^ 2 :=
  by
  have : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖ ^ 2 :=
    by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, coe_basisOneI, Complex.sq_norm, Complex.normSq_apply]
  rw [this, abs_of_nonneg (by positivity)]

lemma meas_rect {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    MeasurableSet (S ×ℂ T) :=
  (measurable_re hS).inter (measurable_im hT)

/-- change of variables for an injective holomorphic function -/
lemma lint_image {h : ℂ → ℂ} {S : Set ℂ} (hS : MeasurableSet S)
    (hd : ∀ z ∈ S, DifferentiableAt ℂ h z) (hi : InjOn h S) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in h '' S, g z = ∫⁻ z in S, ENNReal.ofReal (‖deriv h z‖ ^ 2) * g (h z) :=
  by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
      (fun z hz => ((hd z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      hi g]
  exact lintegral_congr fun z => by rw [abs_det_deriv]

lemma lint_rect {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) {g : ℂ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ z in S ×ℂ T, g z = ∫⁻ y in T, ∫⁻ x in S, g (x + y * I) :=
  by
  have h1 : S ×ℂ T = measurableEquivRealProd ⁻¹' (S ×ˢ T) := by ext z; simp [mem_reProdIm]
  have h2 :=
    volume_preserving_equiv_real_prod.setLIntegral_comp_preimage (hS.prod hT) (f :=
      fun q : ℝ × ℝ => g (q.1 + q.2 * I)) (hg.comp (by fun_prop))
  rw [h1]
  have h3 :
    ∀ z : ℂ,
      g (((measurableEquivRealProd z).1 : ℂ) + ((measurableEquivRealProd z).2 : ℂ) * I) =
        g z :=
    fun z => by simp [re_add_im]
  simp only [h3] at h2
  rw [h2, Measure.volume_eq_prod,
    setLIntegral_prod_symm (fun q : ℝ × ℝ => g (q.1 + q.2 * I))
      (hg.comp (by fun_prop)).aemeasurable]

/-- **Cauchy-Schwarz on one segment.** -/
lemma segment_bound {G : ℂ → ℂ} {s t a D : ℝ} (hst : s < t) (hD : 0 ≤ D) {U : Set ℂ}
    (hU : IsOpen U) (hG : DifferentiableOn ℂ G U) (hs : ∀ x ∈ Icc s t, (x + a * I : ℂ) ∈ U)
    (h : D ≤ ‖G (t + a * I) - G (s + a * I)‖) : ENNReal.ofReal (D ^ 2 / (t - s)) ≤ ∫⁻ x in Ioo s
        t, ENNReal.ofReal (‖deriv G (x + a * I)‖ ^ 2) := by
  have hts : 0 < t - s := sub_pos.2 hst
  have hc : ContinuousOn (fun x : ℝ => deriv G (x + a * I)) (Icc s t) := (hG.deriv
      hU).continuousOn.comp (f := fun x : ℝ => (x + a * I : ℂ)) (by fun_prop) hs
  have hc1 := hc.norm
  have hc2 : ContinuousOn (fun x : ℝ => ‖deriv G (x + a * I)‖ ^ 2) (Icc s t) := hc1.pow 2
  have i0 : IntervalIntegrable (fun x : ℝ => deriv G (x + a * I)) volume s t := (hc.mono (by rw
      [uIcc_of_le hst.le])).intervalIntegrable
  have i1 : IntervalIntegrable (fun x : ℝ => ‖deriv G (x + a * I)‖) volume s t :=
      (hc1.mono (by rw [uIcc_of_le hst.le])).intervalIntegrable
  have i2 : IntervalIntegrable (fun x : ℝ => ‖deriv G (x + a * I)‖ ^ 2) volume s t :=
      (hc2.mono (by rw [uIcc_of_le hst.le])).intervalIntegrable
  have h1 : ∫ x in s..t, deriv G (x + a * I) = G (t + a * I) - G (s + a * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G (x + a * I))
        (fun x hx => ?_) i0
    rw [uIcc_of_le hst.le] at hx
    have h3 := (hG.differentiableAt (hU.mem_nhds (hs x hx))).hasDerivAt
    exact (HasDerivAt.comp_add_const (x : ℂ) (a * I) h3).comp_ofReal
  have h2 : D ≤ ∫ x in s..t, ‖deriv G (x + a * I)‖ := by
    rw [← h1] at h; exact h.trans (intervalIntegral.norm_integral_le_integral_norm hst.le)
  let k := D / (t - s)
  have hk : 0 ≤ k := by positivity
  have h3 : D ^ 2 / (t - s) ≤ ∫ x in s..t, ‖deriv G (x + a * I)‖ ^ 2 := by
    have h4 : ∫ x in s..t, (2 * k * ‖deriv G (x + a * I)‖ - k ^ 2) ≤ ∫ x in s..t,
        ‖deriv G (x + a * I)‖ ^ 2 :=
      intervalIntegral.integral_mono_on hst.le ((i1.const_mul _).sub intervalIntegrable_const)
          i2 fun x _ => by nlinarith [sq_nonneg (‖deriv G (x + a * I)‖ - k)]
    rw [intervalIntegral.integral_sub (i1.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
    refine le_trans ?_ h4
    calc D ^ 2 / (t - s) = 2 * k * D - (t - s) * k ^ 2 := by simp only [k]; field_simp; ring
      _ ≤ _ := by gcongr
  refine (ENNReal.ofReal_le_ofReal h3).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal ((hc2.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun x => by positivity)]

/-- **Length and area** on a rectangle. -/
theorem length_area {G : ℂ → ℂ} {s t α D : ℝ} (hst : s < t) (hD : 0 ≤ D) {U : Set ℂ}
    (hU : IsOpen U) (hG : DifferentiableOn ℂ G U)
    (hs : ∀ a ∈ Ioo (-α) α, ∀ x ∈ Icc s t, (x + a * I : ℂ) ∈ U)
    (h : ∀ a ∈ Ioo (-α) α, D ≤ ‖G (t + a * I) - G (s + a * I)‖) :
    ENNReal.ofReal (2 * α * (D ^ 2 / (t - s))) ≤
      ∫⁻ z in Ioo s t ×ℂ Ioo (-α) α, ENNReal.ofReal (‖deriv G z‖ ^ 2) :=
  by
  rcases le_or_gt α 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (div_nonneg (sq_nonneg _) (by linarith)))];
    exact zero_le
  rw [lint_rect measurableSet_Ioo measurableSet_Ioo (by fun_prop)]
  calc
    _ = ∫⁻ _ in Ioo (-α) α, ENNReal.ofReal (D ^ 2 / (t - s)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ←
        ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by linarith))];
      congr 1; ring
    _ ≤ _ :=
      setLIntegral_mono' measurableSet_Ioo fun a ha =>
        segment_bound hst hD hU hG (hs a ha) (h a ha)

/-- the area of an annulus in the metric `|du| / |u|` -/
lemma annulus_area {A B : ℝ} :
    ∫⁻ u in {u : ℂ | Real.exp A < ‖u‖ ∧ ‖u‖ < Real.exp B}, ENNReal.ofReal (‖u‖⁻¹ ^ 2) =
      ENNReal.ofReal (2 * π * (B - A)) :=
  by
  have h1 :
    {u : ℂ | Real.exp A < ‖u‖ ∧ ‖u‖ < Real.exp B} = exp '' (Ioo A B ×ℂ Ioc (-π) π) :=
    by
    ext u; constructor
    · rintro ⟨h1, h2⟩
      have h0 : u ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h1)
      have h3 := norm_pos_iff.2 h0
      refine ⟨log u, ⟨⟨?_, ?_⟩, neg_pi_lt_log_im u, log_im_le_pi u⟩, exp_log h0⟩
      · change A < (log u).re; rw [log_re]; exact (Real.lt_log_iff_exp_lt h3).2 h1
      · change (log u).re < B; rw [log_re]; exact (Real.log_lt_iff_lt_exp h3).2 h2
    · rintro ⟨z, ⟨h1, -⟩, rfl⟩
      rw [mem_ofPred_eq, norm_exp]; exact ⟨Real.exp_lt_exp.2 h1.1, Real.exp_lt_exp.2 h1.2⟩
  have hm : MeasurableSet (Ioo A B ×ℂ Ioc (-π) π) :=
    meas_rect measurableSet_Ioo measurableSet_Ioc
  rw [h1,
    lint_image hm (fun z _ => differentiableAt_exp)
      (fun z hz z' hz' h => by rw [← log_exp hz.2.1 hz.2.2, h, log_exp hz'.2.1 hz'.2.2])]
  have h2 :
    ∀ z : ℂ, ENNReal.ofReal (‖deriv exp z‖ ^ 2) * ENNReal.ofReal (‖exp z‖⁻¹ ^ 2) = 1 :=
    fun z => by
    have h3 : ‖exp z‖ ≠ 0 := norm_ne_zero_iff.2 (exp_ne_zero z)
    rw [Complex.deriv_exp, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      mul_inv_cancel₀ h3, one_pow, ENNReal.ofReal_one]
  simp only [h2]
  rw [lint_rect measurableSet_Ioo measurableSet_Ioc measurable_const]
  simp only [setLIntegral_const, Real.volume_Ioo, Real.volume_Ioc, one_mul]
  rw [mul_comm, ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]; congr 1; ring

/-- **The area of disjoint regions in an annulus, in logarithmic coordinates.** -/
theorem area_log {ι : Type*} [Fintype ι] {G : ι → ℂ → ℂ} {R : ι → Set ℂ} {A B : ℝ}
    (hR : ∀ i, MeasurableSet (R i)) (hG : ∀ i, ∀ z ∈ R i, DifferentiableAt ℂ (G i) z)
    (hi : ∀ i, InjOn (fun z => exp (G i z)) (R i))
    (hd : ∀ i j, i ≠ j → ∀ z ∈ R i, ∀ w ∈ R j, exp (G i z) ≠ exp (G j w))
    (hA : ∀ i, ∀ z ∈ R i, A < (G i z).re ∧ (G i z).re < B) :
    ∑ i, ∫⁻ z in R i, ENNReal.ofReal (‖deriv (G i) z‖ ^ 2) ≤
      ENNReal.ofReal (2 * π * (B - A)) :=
  by
  have hde :
    ∀ i, ∀ z ∈ R i, HasDerivAt (fun z => exp (G i z)) (exp (G i z) * deriv (G i) z) z :=
    fun i z hz => (hG i z hz).hasDerivAt.cexp
  have h1 :
    ∀ i,
      ∫⁻ z in R i, ENNReal.ofReal (‖deriv (G i) z‖ ^ 2) =
        ∫⁻ u in (fun z => exp (G i z)) '' R i, ENNReal.ofReal (‖u‖⁻¹ ^ 2) :=
    fun i =>
    by
    rw [lint_image (hR i) (fun z hz => (hde i z hz).differentiableAt) (hi i)]
    refine setLIntegral_congr_fun (hR i) fun z hz => ?_
    have h3 : ‖exp (G i z)‖ ≠ 0 := norm_ne_zero_iff.2 (exp_ne_zero _)
    rw [(hde i z hz).deriv, ← ENNReal.ofReal_mul (by positivity), norm_mul]; congr 1;
    field_simp
  have hm : ∀ i, MeasurableSet ((fun z => exp (G i z)) '' R i) := fun i =>
    measurable_image_of_fderivWithin (hR i)
      (fun z hz => ((hde i z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) (hi i)
  simp only [h1]
  rw [← tsum_fintype (L := .unconditional ι), ←
    lintegral_iUnion hm fun i j hij =>
      disjoint_left.2
        (by rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩; exact hd i j hij z hz w hw h.symm),
    ← annulus_area]
  refine lintegral_mono_set (iUnion_subset fun i => ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ofPred_eq, norm_exp];
  exact ⟨Real.exp_lt_exp.2 (hA i z hz).1, Real.exp_lt_exp.2 (hA i z hz).2⟩

/--
**The length-area inequality for disjoint strips in an annulus.** `M` rectangles `[s i, t i] ×
(-α, α)` are mapped by `exp ∘ G i` injectively to disjoint sets in the annulus `exp A < |u| < exp
B`, and `G i` moves the ends of each horizontal
segment apart by at least `D i`. -/
theorem strips {ι : Type*} [Fintype ι] {G : ι → ℂ → ℂ} {s t D : ι → ℝ} {α A B : ℝ}
    (hst : ∀ i, s i < t i) (hα : 0 ≤ α) (hD : ∀ i, 0 ≤ D i) {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hG : ∀ i, DifferentiableOn ℂ (G i) (U i))
    (hs : ∀ i, Icc (s i) (t i) ×ℂ Ioo (-α) α ⊆ U i)
    (h : ∀ i, ∀ a ∈ Ioo (-α) α, D i ≤ ‖G i (t i + a * I) - G i (s i + a * I)‖)
    (hi : ∀ i, InjOn (fun z => exp (G i z)) (Ioo (s i) (t i) ×ℂ Ioo (-α) α))
    (hd :
      ∀ i j,
        i ≠ j →
          ∀ z ∈ Ioo (s i) (t i) ×ℂ Ioo (-α) α,
            ∀ w ∈ Ioo (s j) (t j) ×ℂ Ioo (-α) α, exp (G i z) ≠ exp (G j w))
    (hA : ∀ i, ∀ z ∈ Ioo (s i) (t i) ×ℂ Ioo (-α) α, A < (G i z).re ∧ (G i z).re < B)
    (hAB : A ≤ B) : ∑ i, 2 * α * (D i ^ 2 / (t i - s i)) ≤ 2 * π * (B - A) :=
  by
  have hsub : ∀ i, Ioo (s i) (t i) ×ℂ Ioo (-α) α ⊆ U i := fun i z hz =>
    hs i ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have h1 :=
    area_log (fun i => meas_rect measurableSet_Ioo measurableSet_Ioo)
      (fun i z hz => (hG i).differentiableAt ((hU i).mem_nhds (hsub i hz))) hi hd hA
  have h2 :=
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      length_area (hst i) (hD i) (hU i) (hG i)
        (fun a ha x hx => hs i ⟨by simpa using hx, by simpa using ha⟩) (h i)
  have h3 : ∀ i, 0 ≤ 2 * α * (D i ^ 2 / (t i - s i)) := fun i =>
    mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by linarith [hst i]))
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h3 i] at h2
  exact
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sub_nonneg.2 hAB))).1
      (h2.trans h1)

end MLC.RayL
