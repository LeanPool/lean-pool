/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19QuantumRecurrence.Dephasing
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Absolute continuity of the native phase measure -/

@[expose] public section

open Complex Ehrenfest MeasureTheory Filter Set
open scoped Ehrenfest Topology ENNReal

namespace C19Recurrence

noncomputable section

/-- The inverse image of a null set is null on a measurable set where the
map is injective and its derivative never vanishes. -/
theorem null_preimage_on_branch {f d : ℝ → ℝ} {s t : Set ℝ}
    (hf : Measurable f) (hd : Measurable d) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (ht0 : volume t = 0) (hder : ∀ x, HasDerivAt f (d x) x)
    (hinj : InjOn f s) (hnz : ∀ x ∈ s, d x ≠ 0) :
    volume (f ⁻¹' t ∩ s) = 0 := by
  let e := f ⁻¹' t ∩ s
  have he : MeasurableSet e := (hf ht).inter hs
  have h0 : volume (f '' e) = 0 := measure_mono_null (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1) ht0
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul he
    (fun x _ => (hder x).hasDerivWithinAt) (hinj.mono inter_subset_right) (fun _ => 1)
  simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul, h0] at hJ
  have hzero :=
    (lintegral_eq_zero_iff ((continuous_abs.measurable.comp hd).ennreal_ofReal)).1 hJ.symm
  have hmem : ∀ᵐ x ∂(volume.restrict e), x ∈ e := ae_restrict_mem he
  have : ∀ᵐ x ∂(volume.restrict e), False := by
    filter_upwards [hzero, hmem] with x hz hx
    exact hnz x hx.2 (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (abs_nonneg _)))
  simpa [ae_iff] using this

private theorem injective_open_of_sign {f d : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (d x) x)
    (sgn : (∀ x ∈ Ioo a b, 0 < d x) ∨ (∀ x ∈ Ioo a b, d x < 0)) :
    InjOn f (Ioo a b) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  rcases sgn with h | h
  · exact (strictMonoOn_of_deriv_pos (convex_Ioo a b) hc.continuousOn (fun x hx => by
      rw [(hf x).deriv]; exact h x (by simpa [isOpen_Ioo.interior_eq] using hx))).injOn
  · exact (strictAntiOn_of_deriv_neg (convex_Ioo a b) hc.continuousOn (fun x hx => by
      rw [(hf x).deriv]; exact h x (by simpa [isOpen_Ioo.interior_eq] using hx))).injOn

private theorem haar_eq_standard :
    @volume UnitAddCircle (AddCircle.measureSpace 1) = (volume : Measure UnitAddCircle) := by
  change _ = AddCircle.haarAddCircle
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- A real function on the circle with two strictly monotone smooth lifts
pushes Haar measure to an absolutely continuous phase distribution. -/
theorem circle_map_ac_of_two_branches (f : UnitAddCircle → ℝ) (hf : Continuous f)
    (d : ℝ → ℝ) (hd : Continuous d)
    (hder : ∀ x : ℝ, HasDerivAt (fun x : ℝ => f x) (d x) x)
    (leftSign : (∀ x ∈ Ioo (0 : ℝ) (1 / 2), 0 < d x) ∨ (∀ x ∈ Ioo (0 : ℝ) (1 / 2), d x < 0))
    (rightSign : (∀ x ∈ Ioo (1 / 2 : ℝ) 1, 0 < d x) ∨ (∀ x ∈ Ioo (1 / 2 : ℝ) 1, d x < 0)) :
    (volume : Measure UnitAddCircle).map f ≪ volume := by
  have hc : Continuous (fun x : ℝ => f x) :=
    hf.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hleft := injective_open_of_sign hder leftSign
  have hright := injective_open_of_sign hder rightSign
  have hne {a b : ℝ} (h : (∀ x ∈ Ioo a b, 0 < d x) ∨ (∀ x ∈ Ioo a b, d x < 0)) :
      ∀ x ∈ Ioo a b, d x ≠ 0 := by
    intro x hx
    rcases h with h | h
    · exact ne_of_gt (h x hx)
    · exact ne_of_lt (h x hx)
  refine Measure.AbsolutelyContinuous.mk fun t ht ht0 => ?_
  let g : ℝ → ℝ := fun x => f x
  have h0 := null_preimage_on_branch hc.measurable hd.measurable measurableSet_Ioo ht ht0
    hder hleft (hne leftSign)
  have h1 := null_preimage_on_branch hc.measurable hd.measurable measurableSet_Ioo ht ht0
    hder hright (hne rightSign)
  have hsubset : g ⁻¹' t ∩ Ioc (0 : ℝ) 1 ⊆
      ((g ⁻¹' t ∩ Ioo 0 (1 / 2)) ∪ (g ⁻¹' t ∩ Ioo (1 / 2) 1)) ∪ {(1 / 2 : ℝ), 1} := by
    intro x hx
    rcases lt_trichotomy x (1 / 2 : ℝ) with hl | he | hr
    · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, hl⟩)
    · exact Or.inr (by simp [he])
    · rcases hx.2.2.lt_or_eq with hlt | he
      · exact Or.inl (Or.inr ⟨hx.1, hr, hlt⟩)
      · exact Or.inr (by simp [he])
  have hh := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, haar_eq_standard] at hh
  rw [Measure.map_apply hf.measurable ht, ← hh.map_eq,
    Measure.map_apply hh.measurable (hf.measurable ht),
      Measure.restrict_apply (hh.measurable (hf.measurable ht))]
  exact measure_mono_null hsubset (measure_union_null (measure_union_null h0 h1)
    (measure_union_null (measure_singleton _) (measure_singleton _)))

private theorem sine_first {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.sin (2 * Real.pi * t) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos (by positivity) ht.1
  · nlinarith [mul_pos Real.pi_pos (sub_pos.2 ht.2)]

private theorem sine_second {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.sin (2 * Real.pi * t) < 0 := by
  have hp : 0 < Real.sin (2 * Real.pi * t - Real.pi) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · nlinarith [mul_pos Real.pi_pos (sub_pos.2 ht.1)]
    · nlinarith [mul_pos Real.pi_pos (sub_pos.2 ht.2)]
  rw [Real.sin_sub_pi] at hp
  linarith

/-- The fundamental cosine coordinate has no singular part under Haar measure. -/
theorem cosine_phase_map_ac : (volume : Measure UnitAddCircle).map qcos ≪ volume := by
  have hc : Continuous qcos := Complex.continuous_re.comp (AddCircle.fourier 1).continuous
  let d (t : ℝ) := -(2 * Real.pi * Real.sin (2 * Real.pi * t))
  have hd : Continuous d := by unfold d; fun_prop
  have he : (fun t : ℝ => qcos t) = fun t => Real.cos (2 * Real.pi * t) := funext qcos_lift
  refine circle_map_ac_of_two_branches qcos hc d hd (fun t => ?_)
    (Or.inr fun t ht => ?_) (Or.inl fun t ht => ?_)
  · rw [he]
    have hh := ((hasDerivAt_id t).const_mul (2 * Real.pi)).cos
    simpa [d, mul_comm] using hh
  · exact neg_neg_of_pos (mul_pos (by positivity) (sine_first ht))
  · exact neg_pos_of_neg (mul_neg_of_pos_of_neg (by positivity) (sine_second ht))

private theorem slice_coeff_ne_ae :
    ∀ᵐ y ∂(volume : Measure Slice), sliceCoefficient y ≠ 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0).symm
  have he (p : UnitAddCircle × (Fin 1 → UnitAddCircle)) : sliceCoefficient (e p) =
      1 + qcos p.1 + qcos (p.2 0) := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', sliceCoefficient]
  have hm : MeasurePreserving e (volume : Measure (UnitAddCircle × (Fin 1 → UnitAddCircle)))
      (volume : Measure Slice) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => UnitAddCircle) 0).symm _
  have hc : Continuous qcos := Complex.continuous_re.comp (AddCircle.fourier 1).continuous
  have hC : Continuous sliceCoefficient := by
    unfold sliceCoefficient
    fun_prop
  rw [ae_iff]
  simp only [not_not]
  have hC0 : MeasurableSet {y | sliceCoefficient y = 0} :=
    hC.measurable (measurableSet_singleton 0)
  rw [← hm.map_eq, Measure.map_apply e.measurable hC0]
  have hr : e ⁻¹' {y | sliceCoefficient y = 0} =
      {p : UnitAddCircle × (Fin 1 → UnitAddCircle) | 1 + qcos p.1 + qcos (p.2 0) = 0} := by
    ext p
    change sliceCoefficient (e p) = 0 ↔ 1 + qcos p.1 + qcos (p.2 0) = 0
    rw [he]
  rw [hr, Measure.volume_eq_prod]
  have hM : MeasurableSet {p : UnitAddCircle × (Fin 1 → UnitAddCircle) |
    1 + qcos p.1 + qcos (p.2 0) = 0} :=
    ((continuous_const.add (hc.comp continuous_fst)).add
      (hc.comp ((continuous_apply 0).comp continuous_snd))).measurable (measurableSet_singleton _)
  rw [Measure.prod_apply_symm hM]
  apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right hM)).2
  filter_upwards with y
  have hn := cosine_phase_map_ac (measure_singleton (-1 - qcos (y 0)))
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _)] at hn
  change volume ((fun x : UnitAddCircle => (x, y)) ⁻¹'
      {p : UnitAddCircle × (Fin 1 → UnitAddCircle) | 1 + qcos p.1 + qcos (p.2 0) = 0}) = 0
  have heq : ((fun x : UnitAddCircle => (x, y)) ⁻¹'
      {p : UnitAddCircle × (Fin 1 → UnitAddCircle) | 1 + qcos p.1 + qcos (p.2 0) = 0}) =
        qcos ⁻¹' {-1 - qcos (y 0)} := by
    ext x
    change (1 + qcos x + qcos (y 0) = 0) ↔ qcos x = -1 - qcos (y 0)
    constructor <;> intro h <;> linarith
  rwa [heq]

private theorem angle_fiber_map_ac {h : ℝ} (hs : StableStep h) {y : Slice}
    (hy : sliceCoefficient y ≠ 0) :
    (volume : Measure UnitAddCircle).map (fun x => angle h (fiber x y)) ≪ volume := by
  have hfc : Continuous (fun x => fiber x y) := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · exact continuous_const
  have hfa := (Real.continuous_arccos.comp (continuous_argument h)).comp hfc
  have hd := (continuous_phaseSlope hs).comp (hfc.comp (AddCircle.continuous_mk' (1 : ℝ)))
  have hp : 0 < h ^ 2 * 8 * Real.pi := mul_pos (mul_pos (pow_pos hs.1 _) (by norm_num)) Real.pi_pos
  have hdpos (t : ℝ) : 0 < Real.sqrt (1 - arccosArgument h (fiber t y) ^ 2) :=
    Real.sqrt_pos.2 (radicand_pos hs _)
  refine circle_map_ac_of_two_branches _ hfa _ hd (angle_fiber_derivative hs y) ?_ ?_
  · rcases lt_or_gt_of_ne hy with hy | hy
    · right; intro t ht; change phaseSlope h (fiber t y) < 0; rw [phaseSlope_fiber]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp (sine_first ht)) hy) (hdpos t)
    · left; intro t ht; change 0 < phaseSlope h (fiber t y); rw [phaseSlope_fiber]
      exact div_pos (mul_pos (mul_pos hp (sine_first ht)) hy) (hdpos t)
  · rcases lt_or_gt_of_ne hy with hy | hy
    · left; intro t ht; change 0 < phaseSlope h (fiber t y); rw [phaseSlope_fiber]
      exact div_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp (sine_second ht)) hy) (hdpos t)
    · right; intro t ht; change phaseSlope h (fiber t y) < 0; rw [phaseSlope_fiber]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sine_second ht)) hy)
        (hdpos t)

/-- The native three-dimensional centered phase has an absolutely continuous
pushforward of normalized Haar measure. -/
theorem native_phase_map_ac {h : ℝ} (hs : StableStep h) :
    (volume : Measure Torus).map (angle h) ≪ volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).symm
  have he (p : UnitAddCircle × Slice) : e p = fiber p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', fiber]
  have hm : MeasurePreserving e (volume : Measure (UnitAddCircle × Slice))
    (volume : Measure Torus) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).symm _
  have ha : Continuous (angle h) := Real.continuous_arccos.comp (continuous_argument h)
  refine Measure.AbsolutelyContinuous.mk fun t ht ht0 => ?_
  have hT := ha.measurable ht
  have hP := e.measurable hT
  rw [Measure.map_apply ha.measurable ht, ← hm.map_eq, Measure.map_apply e.measurable hT,
    Measure.volume_eq_prod, Measure.prod_apply_symm hP]
  apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right hP)).2
  filter_upwards [slice_coeff_ne_ae] with y hy
  have hn := angle_fiber_map_ac hs hy ht0
  have hfc : Continuous (fun x => fiber x y) := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_id
    · exact continuous_const
  have hmeas : Measurable (fun x => angle h (fiber x y)) := (ha.comp hfc).measurable
  rw [Measure.map_apply hmeas ht] at hn
  change volume ((fun x : UnitAddCircle => (x, y)) ⁻¹' e ⁻¹' angle h ⁻¹' t) = 0
  have heq : ((fun x : UnitAddCircle => (x, y)) ⁻¹' e ⁻¹' angle h ⁻¹' t) =
      (fun x => angle h (fiber x y)) ⁻¹' t := by
    ext x
    change angle h (e (x, y)) ∈ t ↔ angle h (fiber x y) ∈ t
    rw [he]
  rw [heq]
  exact hn

end
end C19Recurrence
