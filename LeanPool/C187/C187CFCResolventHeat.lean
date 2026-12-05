/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-! The bounded positive-time heat calculus of a shifted resolvent. -/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace C187.PassB

noncomputable section

/-- The heat multiplier with zero weight on the null space of the resolvent. -/
def cutoffHeatSymbol (t r : ℝ) : ℝ :=
  if 0 < r then Real.exp (-(t / r)) else 0

private theorem cutoffHeatSymbol_nonneg (t r : ℝ) : 0 ≤ cutoffHeatSymbol t r := by
  by_cases hr : 0 < r
  · simpa [cutoffHeatSymbol, hr] using (Real.exp_pos (-(t / r))).le
  · simp [cutoffHeatSymbol, hr]

private theorem cutoffHeatSymbol_le_one {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    cutoffHeatSymbol t r ≤ 1 := by
  by_cases hr : 0 < r
  · rw [cutoffHeatSymbol, ite_eq_left hr, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg ht hr.le))
  · simp [cutoffHeatSymbol, hr]

private theorem cutoffHeatSymbol_antitone_time {t u : ℝ} (h : t ≤ u) (r : ℝ) :
    cutoffHeatSymbol u r ≤ cutoffHeatSymbol t r := by
  by_cases hr : 0 < r
  · simp only [cutoffHeatSymbol, ite_eq_left hr]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h hr.le))
  · simp [cutoffHeatSymbol, hr]

private theorem cutoffHeatSymbol_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (cutoffHeatSymbol t) (𝓝 (0 : ℝ)) (𝓝 0) := by
  suffices h : Tendsto (cutoffHeatSymbol t) (𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] (0 : ℝ)) (𝓝 0) from
    (nhdsLE_sup_nhdsGT (0 : ℝ)) ▸ h
  rw [tendsto_sup]
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (ite_eq_right (not_lt.mpr hr) : cutoffHeatSymbol t r = 0).symm
  · have hlim : Tendsto (fun r : ℝ => Real.exp ((-t) * r⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos ht))
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [cutoffHeatSymbol, ite_eq_left (show 0 < r from hr), div_eq_mul_inv, neg_mul]

/-- Joint continuity holds throughout positive time, including spectral value zero. -/
theorem continuousOn_cutoffHeatSymbol :
    ContinuousOn (uncurry cutoffHeatSymbol) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy p.2 0 with hr | hr | hr
  · have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.2 < 0 :=
      (continuous_snd.tendsto p).eventually (eventually_lt_nhds hr)
    have heq : uncurry cutoffHeatSymbol =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hnear] with q hq
      simp [uncurry, cutoffHeatSymbol, not_lt.mpr hq.le]
    have hlim : Tendsto (uncurry cutoffHeatSymbol) (𝓝 p) (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' heq.symm
    simpa [ContinuousAt, uncurry, cutoffHeatSymbol, not_lt.mpr hr.le] using hlim
  · have ht' : 0 < p.1 / 2 := by positivity
    have hhalf : p.1 / 2 < p.1 := by linarith
    have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.1 / 2 ≤ q.1 :=
      ((continuous_fst.tendsto p).eventually (eventually_gt_nhds hhalf)).mono
        (fun _ hq => hq.le)
    have hlim : Tendsto (fun q : ℝ × ℝ => cutoffHeatSymbol (p.1 / 2) q.2)
        (𝓝 p) (𝓝 0) := by
      have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 p) (𝓝 p.2) :=
        continuous_snd.continuousAt
      exact (cutoffHeatSymbol_tendsto_zero ht').comp (hr ▸ hsnd)
    have h : Tendsto (uncurry cutoffHeatSymbol) (𝓝 p) (𝓝 (0 : ℝ)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun q => cutoffHeatSymbol_nonneg q.1 q.2)
        (hnear.mono fun q hq => cutoffHeatSymbol_antitone_time hq q.2)
    simpa [ContinuousAt, uncurry, cutoffHeatSymbol, hr] using h
  · have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 :=
      (continuous_snd.tendsto p).eventually (eventually_gt_nhds hr)
    have hcont : ContinuousAt (fun q : ℝ × ℝ => Real.exp (-(q.1 / q.2))) p :=
      Real.continuous_exp.continuousAt.comp
        (continuous_fst.continuousAt.div continuous_snd.continuousAt hr.ne').neg
    have heq : (fun q : ℝ × ℝ => Real.exp (-(q.1 / q.2))) =ᶠ[𝓝 p]
        uncurry cutoffHeatSymbol := by
      filter_upwards [hnear] with q hq
      simp [uncurry, cutoffHeatSymbol, hq]
    simpa [ContinuousAt, uncurry, cutoffHeatSymbol, hr] using hcont.tendsto.congr' heq

theorem continuous_cutoffHeatSymbol {t : ℝ} (ht : 0 < t) :
    Continuous (cutoffHeatSymbol t) := by
  apply continuousOn_univ.mp
  exact continuousOn_cutoffHeatSymbol.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun r _ => ⟨ht, mem_univ r⟩)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The heat family of a positively shifted resolvent, for strictly positive time. -/
def cutoffCFCHeat (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (cutoffHeatSymbol t) R

/-- The shifted heat operators are contractions. -/
theorem norm_cutoffCFCHeat_le_one (R : H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    ‖cutoffCFCHeat R t‖ ≤ 1 := by
  apply norm_cfc_le (by norm_num : (0 : ℝ) ≤ 1)
  intro r _
  rw [Real.norm_eq_abs, abs_of_nonneg (cutoffHeatSymbol_nonneg t r)]
  exact cutoffHeatSymbol_le_one ht.le r

/-- The contraction family obeys the exact positive-time semigroup law. -/
theorem cutoffCFCHeat_add (R : H →L[ℂ] H) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    cutoffCFCHeat R (t + u) = cutoffCFCHeat R t * cutoffCFCHeat R u := by
  unfold cutoffCFCHeat
  rw [← cfc_mul _ _ _ (continuous_cutoffHeatSymbol ht).continuousOn
    (continuous_cutoffHeatSymbol hu).continuousOn]
  apply cfc_congr
  intro r _
  by_cases hr : 0 < r
  · simp only [cutoffHeatSymbol, ite_eq_left hr, ← Real.exp_add, add_div, neg_add]
  · simp [cutoffHeatSymbol, hr]

/-- Positive-time continuity in operator norm. -/
theorem continuousOn_cutoffCFCHeat (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) :
    ContinuousOn (cutoffCFCHeat R) (Ioi (0 : ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F (t : Ioi (0 : ℝ)) : C(spectrum ℝ R, ℝ) :=
    ⟨fun r => cutoffHeatSymbol t r,
      (continuous_cutoffHeatSymbol t.property).comp continuous_subtype_val⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuousOn_univ.mp
    exact continuousOn_cutoffHeatSymbol.comp
      (continuous_subtype_val.comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd)).continuousOn
      (fun p _ => ⟨p.1.property, mem_univ _⟩)
  have h := (cfcL hR).continuous.comp hF
  have heq : (Ioi (0 : ℝ)).domRestrict (cutoffCFCHeat R) =
      fun t => cfcL hR (F t) := by
    funext t
    exact cfc_apply (cutoffHeatSymbol t) R (ha := hR)
      (hf := (continuous_cutoffHeatSymbol t.property).continuousOn)
  rw [heq]
  exact h

/-- Exact scalar discounted Laplace transform, including the null weight. -/
theorem integral_discount_cutoffHeatSymbol {q r : ℝ} (hq : 0 < q) (hr : 0 ≤ r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * cutoffHeatSymbol t r) = r / (1 + q * r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [cutoffHeatSymbol]
  · have hneg : -(q + r⁻¹) < 0 := neg_neg_of_pos (add_pos_of_pos_of_nonneg hq
        (inv_nonneg.mpr hr.le))
    have hrewrite (t : ℝ) :
        Real.exp (-q * t) * cutoffHeatSymbol t r = Real.exp (-(q + r⁻¹) * t) := by
      simp only [cutoffHeatSymbol, ite_eq_left hr, ← Real.exp_add]
      congr 1
      rw [div_eq_mul_inv]
      ring
    simp only [hrewrite, integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero]
    field_simp [hr.ne', (by positivity : 1 + q * r ≠ 0)]
    ring

/-- The operator integral can be evaluated or paired by a continuous linear map. -/
theorem integrableOn_discount_cutoffCFCHeat (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-q * t) • cutoffCFCHeat R t) (Ioi (0 : ℝ)) := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) (0 : ℝ)
  have hd : Continuous (fun t : ℝ => Real.exp (-q * t)) := by fun_prop
  have hc : ContinuousOn (fun t : ℝ => Real.exp (-q * t) • cutoffCFCHeat R t)
      (Ioi (0 : ℝ)) := hd.continuousOn.smul (continuousOn_cutoffCFCHeat R hR)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_cutoffCFCHeat_le_one R ht)

/-- The full operator-valued discounted transform of the shifted heat family. -/
theorem integral_discount_cutoffCFCHeat (R : H →L[ℂ] H) (hR : R.IsPositive)
    {q : ℝ} (hq : 0 < q) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) • cutoffCFCHeat R t) =
      cfc (fun r : ℝ => r / (1 + q * r)) R := by
  let f (t r : ℝ) := Real.exp (-q * t) * cutoffHeatSymbol t r
  let bound (t : ℝ) := Real.exp (-q * t)
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (-q * p.1)) := by fun_prop
  have hfc : ContinuousOn (uncurry f) (Ioi (0 : ℝ) ×ˢ spectrum ℝ R) :=
    he.continuousOn.mul (continuousOn_cutoffHeatSymbol.mono fun p hp => ⟨hp.1, mem_univ _⟩)
  have hdom : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ r ∈ spectrum ℝ R, ‖f t r‖ ≤ bound t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht r _ => by
      have he := (Real.exp_pos (-q * t)).le
      simp only [f, bound, norm_mul, Real.norm_eq_abs, abs_of_nonneg he,
        abs_of_nonneg (cutoffHeatSymbol_nonneg t r)]
      exact mul_le_of_le_one_right he (cutoffHeatSymbol_le_one (le_of_lt ht) r)
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) (0 : ℝ)
  calc
    _ = ∫ t in Ioi (0 : ℝ), cfc (f t) R := by
      apply integral_congr_ae
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      exact (cfc_const_mul _ _ _ (continuous_cutoffHeatSymbol ht).continuousOn).symm
    _ = cfc (fun r => ∫ t in Ioi (0 : ℝ), f t r) R :=
      (cfc_setIntegral measurableSet_Ioi f bound R hfc hdom hi.2 hR.isSelfAdjoint).symm
    _ = _ := by
      apply cfc_congr
      intro r hr
      exact integral_discount_cutoffHeatSymbol hq
        ((SpectrumRestricts.nnreal_iff.mp hR.spectrumRestricts) r hr)

/-- The rational transform is characterized by the shifted resolvent equation.
This avoids an operator inverse in the graph-form comparison. -/
theorem one_add_smul_cutoffCFCResolvent_mul (R : H →L[ℂ] H) (hR : R.IsPositive)
    {q : ℝ} (hq : 0 < q) :
    (1 + q • R) * cfc (fun r : ℝ => r / (1 + q * r)) R = R := by
  have hn (r : ℝ) (hr : r ∈ spectrum ℝ R) : 1 + q * r ≠ 0 := by
    have hr' := (SpectrumRestricts.nnreal_iff.mp hR.spectrumRestricts) r hr
    positivity
  have hlin : Continuous (fun r : ℝ => 1 + q * r) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hdiv : ContinuousOn (fun r : ℝ => r / (1 + q * r)) (spectrum ℝ R) :=
    continuous_id.continuousOn.div hlin.continuousOn hn
  have hA : cfc (fun r : ℝ => 1 + q * r) R = 1 + q • R := by
    rw [cfc_add R (fun _ : ℝ => 1) (q * ·) continuousOn_const
      (continuous_const.mul continuous_id).continuousOn,
      cfc_const_one ℝ R hR.isSelfAdjoint, cfc_const_mul_id q R hR.isSelfAdjoint]
  rw [← hA, ← cfc_mul _ _ _ hlin.continuousOn hdiv]
  calc
    _ = cfc (fun r : ℝ => r) R := by
      apply cfc_congr
      intro r hr
      field_simp [hn r hr]
    _ = R := cfc_id' ℝ R hR.isSelfAdjoint

/-- The exact weak comparison formula for positive discounts above the shift. -/
theorem integral_shifted_cutoffCFCHeat (R : H →L[ℂ] H) (hR : R.IsPositive)
    {s d : ℝ} (hd : s < d) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-d * t) • (Real.exp (s * t) • cutoffCFCHeat R t)) =
      cfc (fun r : ℝ => r / (1 + (d - s) * r)) R := by
  rw [← integral_discount_cutoffCFCHeat R hR (sub_pos.mpr hd)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have ht : -d * t + s * t = -(d - s) * t := by ring
  change Real.exp (-d * t) • (Real.exp (s * t) • cutoffCFCHeat R t) =
    Real.exp (-(d - s) * t) • cutoffCFCHeat R t
  rw [smul_smul, ← Real.exp_add, ht]

end

end C187.PassB
