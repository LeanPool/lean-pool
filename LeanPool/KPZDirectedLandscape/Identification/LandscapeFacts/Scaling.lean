/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Transfer

/-! # 1:2:3 scaling invariance of the directed landscape

Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Lemma 10.2 (5); Dauvergne–Zhang
(arXiv:2412.13032v3), Lemma 2.6 (5): for every real `q > 0`,
`L(x, s; y, t) =d q L(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)`, for every law `P` with
`IsDirectedLandscapeLaw P`, as continuous functions on `DirectedLandscapeDomain`.

No property of the Airy sheet is needed: the scaled sheet laws of `IsContinuumLandscapeLaw`
already match (`landscapeSheetScale_comp_scaleSheet`). -/

public section

open MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The 1:2:3 dilation of the landscape domain, `(x, s; y, t) ↦ (q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)`. -/
@[expose] noncomputable def landscapeDomainScale (q : ℝ) (hq : 0 < q) :
    C(DirectedLandscapeDomain, DirectedLandscapeDomain) where
  toFun u := ⟨![(q ^ 2)⁻¹ * u.val 0, (q ^ 2)⁻¹ * u.val 1, (q ^ 3)⁻¹ * u.val 2,
      (q ^ 3)⁻¹ * u.val 3], by
    simpa using mul_lt_mul_of_pos_left u.property (by positivity : 0 < (q ^ 3)⁻¹)⟩
  continuous_toFun := by
    have hc (j : Fin 4) : Continuous fun u : DirectedLandscapeDomain => u.val j :=
      (continuous_apply j).comp continuous_subtypeVal
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous (fun u : DirectedLandscapeDomain => (q ^ 2)⁻¹ * u.val 0)
      exact continuous_const.mul (hc 0)
    · change Continuous (fun u : DirectedLandscapeDomain => (q ^ 2)⁻¹ * u.val 1)
      exact continuous_const.mul (hc 1)
    · change Continuous (fun u : DirectedLandscapeDomain => (q ^ 3)⁻¹ * u.val 2)
      exact continuous_const.mul (hc 2)
    · change Continuous (fun u : DirectedLandscapeDomain => (q ^ 3)⁻¹ * u.val 3)
      exact continuous_const.mul (hc 3)

/-- The 1:2:3 rescaled field `q L(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)`. -/
@[expose] noncomputable def landscapeScale (q : ℝ) (hq : 0 < q)
    (g : C(DirectedLandscapeDomain, ℝ)) : C(DirectedLandscapeDomain, ℝ) :=
  q • g.comp (landscapeDomainScale q hq)

/-- The 1:2:3 rescaling read at a point. -/
@[simp] theorem landscapeScale_apply (q : ℝ) (hq : 0 < q) (g : C(DirectedLandscapeDomain, ℝ))
    (x y s t : ℝ) (h : s < t) :
    landscapeScale q hq g (continuumMetricPoint x y s t h) =
      q * g (continuumMetricPoint ((q ^ 2)⁻¹ * x) ((q ^ 2)⁻¹ * y) ((q ^ 3)⁻¹ * s)
        ((q ^ 3)⁻¹ * t) (mul_lt_mul_of_pos_left h (by positivity))) :=
  rfl

/-- Two rescalings compose to the rescaling by the product. -/
theorem landscapeScale_landscapeScale (q q' : ℝ) (hq : 0 < q) (hq' : 0 < q')
    (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeScale q hq (landscapeScale q' hq' g) = landscapeScale (q * q') (mul_pos hq hq') g := by
  apply landscape_ext_metricPoint
  intro x y s t hst
  simp only [landscapeScale_apply]
  rw [← mul_assoc]
  congr 2
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [continuumMetricPoint] <;> ring

/-- Rescaling by `1` is the identity. -/
theorem landscapeScale_one (g : C(DirectedLandscapeDomain, ℝ)) :
    landscapeScale 1 one_pos g = g :=
  landscape_ext_metricPoint fun x y s t hst => by simp

/-- The rescaling is continuous on the field space. -/
theorem continuous_landscapeScale (q : ℝ) (hq : 0 < q) : Continuous (landscapeScale q hq) :=
  (continuous_const_smul q).comp (ContinuousMap.continuous_precomp _)

/-- The rescaling is a measurable embedding. -/
theorem measurableEmbedding_landscapeScale (q : ℝ) (hq : 0 < q) :
    MeasurableEmbedding (landscapeScale q hq) := by
  have hinv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
      (g : C(DirectedLandscapeDomain, ℝ)) : landscapeScale a ha (landscapeScale b hb g) = g := by
    rw [landscapeScale_landscapeScale,
      show landscapeScale (a * b) (mul_pos ha hb) g = landscapeScale 1 one_pos g by
        congr 1, landscapeScale_one]
  exact landscape_measurableEmbedding_of_inverse (continuous_landscapeScale q hq)
    (continuous_landscapeScale q⁻¹ (inv_pos.mpr hq))
    (hinv _ _ _ _ (inv_mul_cancel₀ hq.ne')) (hinv _ _ _ _ (mul_inv_cancel₀ hq.ne'))

/-- The spatial dilation of a sheet matching `landscapeScale`, `f ↦ q f(q⁻² x, q⁻² y)`. -/
@[expose] noncomputable def landscapeSheetScale (q : ℝ) (f : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  q • f.comp ⟨fun p => ((q ^ 2)⁻¹ * p.1, (q ^ 2)⁻¹ * p.2), by fun_prop⟩

/-- The sheet dilation is measurable. -/
theorem measurable_landscapeSheetScale (q : ℝ) : Measurable (landscapeSheetScale q) :=
  ((continuous_const_smul q).comp (ContinuousMap.continuous_precomp _)).measurable

private theorem rpow_third_scale (q d : ℝ) (hq : 0 < q) (hd : 0 < d) :
    ((q ^ 3)⁻¹ * d) ^ ((1 : ℝ) / 3) = q⁻¹ * d ^ ((1 : ℝ) / 3) := by
  rw [Real.mul_rpow (by positivity) hd.le, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le]
  norm_num

private theorem rpow_neg_two_thirds_scale (q d : ℝ) (hq : 0 < q) (hd : 0 < d) :
    ((q ^ 3)⁻¹ * d) ^ (-(2 : ℝ) / 3) = q ^ 2 * d ^ (-(2 : ℝ) / 3) := by
  rw [Real.mul_rpow (by positivity) hd.le, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hq.le]
  norm_num

/-- The sheet dilation turns the duration-`q⁻³ d` scaling into the duration-`d` scaling. -/
theorem landscapeSheetScale_comp_scaleSheet (q d : ℝ) (hq : 0 < q) (hd : 0 < d)
    (he : 0 < (q ^ 3)⁻¹ * d) :
    landscapeSheetScale q ∘ continuumLandscapeScaleSheet ((q ^ 3)⁻¹ * d) he =
      continuumLandscapeScaleSheet d hd := by
  funext f
  ext p
  simp only [Function.comp_apply, landscapeSheetScale, continuumLandscapeScaleSheet,
    smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_eq_mul,
    rpow_third_scale q d hq hd, rpow_neg_two_thirds_scale q d hq hd]
  rw [show (q ^ 2)⁻¹ * p.1 * (q ^ 2 * d ^ (-(2 : ℝ) / 3)) = p.1 * d ^ (-(2 : ℝ) / 3) by
      field_simp,
    show (q ^ 2)⁻¹ * p.2 * (q ^ 2 * d ^ (-(2 : ℝ) / 3)) = p.2 * d ^ (-(2 : ℝ) / 3) by
      field_simp,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]

/-- DOV Lemma 10.2 (5), 1:2:3 rescaling with a real parameter `q > 0`:
`L(x, s; y, t) =d q L(q⁻² x, q⁻³ s; q⁻² y, q⁻³ t)` as continuous functions on
`DirectedLandscapeDomain`. -/
theorem map_landscapeScale {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) (q : ℝ) (hq : 0 < q) : P.map (landscapeScale q hq) = P := by
  refine map_eq_of_transfer hP _ (measurableEmbedding_landscapeScale q hq)
    (fun i => ⟨((q ^ 3)⁻¹ * i.val.1, (q ^ 3)⁻¹ * i.val.2),
      mul_lt_mul_of_pos_left i.property (by positivity)⟩)
    (fun _ => landscapeSheetScale q) (fun _ => measurable_landscapeSheetScale q)
    (fun g i => rfl) ?_ ?_ ?_
  · -- The dilated sheet of the compressed slab is the original scaled sheet.
    intro σ _ i
    have hd : 0 < i.val.2 - i.val.1 := sub_pos.mpr i.property
    have he : 0 < (q ^ 3)⁻¹ * (i.val.2 - i.val.1) := by positivity
    rw [continuumLandscapeScaleSheet_congr _ he (by ring),
      Measure.map_map (measurable_landscapeSheetScale q)
        (measurable_continuumLandscapeScaleSheet _ he),
      landscapeSheetScale_comp_scaleSheet q _ hq hd he]
  · -- A positive dilation of time preserves the separation order.
    have hb : 0 < (q ^ 3)⁻¹ := by positivity
    intro i j hij
    exact hij.imp (fun h => mul_le_mul_of_nonneg_left h hb.le)
      (fun h => mul_le_mul_of_nonneg_left h hb.le)
  · -- Dilate the seam; the factor `q > 0` preserves the inequalities.
    intro g hg x y t r s htr hrs
    have hb : 0 < (q ^ 3)⁻¹ := by positivity
    obtain ⟨hle, w, hw⟩ := hg ((q ^ 2)⁻¹ * x) ((q ^ 2)⁻¹ * y) ((q ^ 3)⁻¹ * t) ((q ^ 3)⁻¹ * r)
      ((q ^ 3)⁻¹ * s) (mul_lt_mul_of_pos_left htr hb) (mul_lt_mul_of_pos_left hrs hb)
    refine ⟨fun z => ?_, q ^ 2 * w, ?_⟩
    · simp only [landscapeScale_apply]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hle _) hq.le
    · have hw' : (q ^ 2)⁻¹ * (q ^ 2 * w) = w := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      simp only [landscapeScale_apply, hw']
      rw [← mul_add, hw]

end KPZIdentification.LandscapeFacts

end
