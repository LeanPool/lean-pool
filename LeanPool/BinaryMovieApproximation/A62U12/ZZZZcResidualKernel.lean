/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZbBinaryCylinders

/-! Ordinary-origin residual kernel, tested against an arbitrary nonnegative
measurable payoff (including a full stopped continuation, not just tails). -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set A62U12.Window A62U12.Bridge
open scoped ENNReal NNReal
/-- Unelapsed part of a duration when the origin lies at fractional position `θ`. -/
def residualTime (t : ℝ) (θ : Fraction) : ℝ := (1-(θ:ℝ))*t
theorem weighted_fraction_map (t : ℝ≥0) :
    (t • uniformFraction.map (residualTime t) : Measure ℝ)=volume.restrict (Ioo 0 (t:ℝ)) := by
  let μ : Measure ℝ := t • uniformFraction.map (residualTime t)
  let ν : Measure ℝ := volume.restrict (Ioo 0 (t:ℝ))
  have mr : Measurable (residualTime t) := by unfold residualTime; fun_prop
  have tot : μ univ=ν univ := by simp [μ,ν,Real.volume_Ioo]
  have tail (s : ℝ) : μ (Ioi s)=ν (Ioi s) := by
    rw [show μ (Ioi s)=(t:ℝ≥0∞)*uniformFraction ((residualTime t) ⁻¹' Ioi s) by
      simp [μ,Measure.map_apply mr measurableSet_Ioi]]
    rw [show ν (Ioi s)=volume (Ioi s ∩ Ioo 0 (t:ℝ)) from Measure.restrict_apply measurableSet_Ioi]
    by_cases hs : 0≤s
    · have e : Ioi s ∩ Ioo 0 (t:ℝ)=Ioo s (t:ℝ) := by
        ext x;
        simp only [mem_inter_iff, mem_Ioi, mem_Ioo, and_congr_right_iff, and_iff_right_iff_imp];
        intro h _;
        exact hs.trans_lt h
      rw [e,Real.volume_Ioo];
      change (t:ℝ≥0∞)*uniformFraction {θ : Fraction | s<(1-(θ:ℝ))*(t:ℝ)}=_;
      simpa using fraction_residual s t hs t.val_nonneg
    · have e : (residualTime t) ⁻¹' Ioi s=univ := by
        apply eq_univ_of_forall;intro θ
        exact (lt_of_not_ge hs).trans_le (mul_nonneg (sub_nonneg.mpr θ.property.2) t.val_nonneg)
      have inter : Ioi s ∩ Ioo 0 (t:ℝ)=Ioo 0 (t:ℝ) := inter_eq_right.mpr (fun _ hx =>
        (lt_of_not_ge hs).trans hx.1)
      simp [e,inter,Real.volume_Ioo]
  have : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
  apply Measure.ext_of_Iic μ ν;intro a
  rw [←compl_Ioi,measure_compl measurableSet_Ioi
    (measure_ne_top _ _),measure_compl measurableSet_Ioi (measure_ne_top _ _),tot,tail]
theorem weighted_fraction_test (t : ℝ≥0) {F : ℝ → ℝ≥0∞} (mf : Measurable F) :
    (t:ℝ≥0∞)*(∫⁻ θ,F (residualTime t θ) ∂uniformFraction)=∫⁻ x in Ioo 0 (t:ℝ),F x := by
  rw [←weighted_fraction_map,lintegral_smul_measure,lintegral_map mf
    (by unfold residualTime;fun_prop)]
  rfl
theorem clock_test {g : ℝ → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ t : ℝ≥0,g t ∂clockVol)=∫⁻ t in Ioi (0:ℝ),g t := by
  rw [clockVol,lintegral_map (f:=fun t : ℝ≥0 => g t) (mg.comp measurable_coe_nnreal_real)
    (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  simp [Real.coe_toNNReal _ ht.out.le]
theorem residual_disintegration {f F : ℝ → ℝ≥0∞} (mf : Measurable f) (mF : Measurable F) :
    (∫⁻ t : ℝ≥0, f t*((t:ℝ≥0∞)*∫⁻ θ,F (residualTime t θ) ∂uniformFraction) ∂clockVol)=
      ∫⁻ s in Ioi (0:ℝ),(∫⁻ t in Ioi s,f t)*F s := by
  let g (t s : ℝ) := if s<t then f t*F s else 0
  have mg : Measurable (Function.uncurry g) :=
    ((mf.comp measurable_fst).mul (mF.comp measurable_snd)).ite (measurableSet_lt measurable_snd
      measurable_fst) measurable_const
  have inner (t : ℝ) : f t*(∫⁻ s in Ioo 0 t,F s)=∫⁻ s in Ioi (0:ℝ),g t s := by
    rw [←lintegral_const_mul _ mF]
    change _=∫⁻ s in Ioi (0:ℝ),(Iio t).indicator (fun s => f t*F s) s
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    rw [show Iio t ∩ Ioi 0=Ioo 0 t by ext; simp [and_comm]]
  simp_rw [weighted_fraction_test _ mF,inner]
  rw [clock_test (g:=fun t => ∫⁻ s in Ioi
    (0:ℝ),g t s) mg.lintegral_prod_right',lintegral_lintegral_swap mg.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with s hs
  change (∫⁻ t in Ioi (0:ℝ),(Ioi s).indicator (fun t => f t*F s) t)=_
  rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hs.out.le),lintegral_mul_const _ mf]
end A62U12.Path
