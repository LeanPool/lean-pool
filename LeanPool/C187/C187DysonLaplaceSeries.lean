/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187DysonCoefficientMeasurability
public import LeanPool.C187.C187LaplaceConfiguration

/-! Laplace transforms of the native terminal Dyson coefficients and their sum. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

attribute [local irreducible] configFreeLaw configFreeDensity configDysonMoment
attribute [local irreducible] configFreeResolventKernel in
private theorem measurable_kernel_row {L : ℕ} (q : ℝ) (a : KatoConfiguration L) :
    Measurable (fun y => configFreeResolventKernel q (a, y)) :=
  (measurable_configFreeResolventKernel L q).comp (measurable_const.prodMk measurable_id)

/-- The exponential time discount as a nonnegative integration weight. -/
noncomputable def timeDiscount (q t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-q * t))

private theorem measurable_timeDiscount (q : ℝ) : Measurable (timeDiscount q) := by
  unfold timeDiscount
  fun_prop

/-- Discounted transform of a configuration Dyson coefficient. -/
noncomputable def configDysonLaplace {L : ℕ} (D F : KatoConfiguration L → ℝ≥0∞)
    (q : ℝ) (n : ℕ) (a : KatoConfiguration L) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), timeDiscount q t * configDysonMoment D F n t a

theorem measurable_configDysonLaplace {L : ℕ} {D F : KatoConfiguration L → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) (q : ℝ) (n : ℕ) :
    Measurable (configDysonLaplace D F q n) := by
  exact (((measurable_timeDiscount q).comp measurable_fst).mul
    (measurable_configDysonMoment hD hF n)).lintegral_prod_left'

private theorem lintegral_Ioi_when_lt {t : ℝ} (H : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0 : ℝ), if s < t then H s else 0) = ∫⁻ s in Icc 0 t, H s := by
  have hset : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := Set.inter_comm ..
  simpa only [Set.indicator_apply, Set.mem_Iio, hset, restrict_Ioo_eq_restrict_Icc] using
    (lintegral_indicator (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (measurableSet_Iio (a := t)) H).trans
      (congrArg (fun μ : Measure ℝ => ∫⁻ s, H s ∂μ)
        (Measure.restrict_restrict measurableSet_Iio))

/-- Transforming the next native Dyson coefficient introduces one exact
physical free resolvent row and one multiplication by the weight. -/
theorem configDysonLaplace_succ {L : ℕ} {D F : KatoConfiguration L → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) (q : ℝ) (n : ℕ)
    (a : KatoConfiguration L) :
    configDysonLaplace D F q (n + 1) a = ∫⁻ y,
      (D y * configDysonLaplace D F q n y) * configFreeResolventKernel q (a, y) := by
  let X := KatoConfiguration L
  let G (p : ℝ × X) := configDysonMoment D F n p.1 p.2
  have hG : Measurable G := measurable_configDysonMoment hD hF n
  let H (t s : ℝ) := ∫⁻ y, (D y * G (t - s, y)) ∂configFreeLaw a s.toNNReal
  have hm (t : ℝ) : Measurable (H t) := by
    -- The kernel parameter includes the time difference.
    let κ : ProbabilityTheory.Kernel ℝ X := {
      toFun := fun s => configFreeLaw a s.toNNReal
      measurable' := (measurable_configFreeLaw L).comp
        (measurable_const.prodMk measurable_real_toNNReal) }
    let _ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun s => by
      change IsProbabilityMeasure (configFreeLaw a s.toNNReal)
      infer_instance⟩
    have hJ : Measurable (fun p : ℝ × X => D p.2 * G (t - p.1, p.2)) :=
      (hD.comp measurable_snd).mul
        (hG.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
    exact hJ.lintegral_kernel_prod_right' (κ := κ)
  have hp := configLaplace_dysonStep (L := L) a q D hD G hG
  have hinner (t : ℝ) :
      (∫⁻ s in Ioi (0 : ℝ), if s < t then timeDiscount q t * H t s else 0) =
        timeDiscount q t * ∫⁻ s in Icc 0 t, H t s := by
    rw [lintegral_Ioi_when_lt, lintegral_const_mul _ (hm t)]
  change (∫⁻ t in Ioi (0 : ℝ), timeDiscount q t * configDysonMoment D F (n + 1) t a) = _
  rw [show (∫⁻ t in Ioi (0 : ℝ), timeDiscount q t * configDysonMoment D F (n + 1) t a) =
      ∫⁻ t : ℝ, ∫⁻ s in Ioi (0 : ℝ), if s < t then timeDiscount q t * H t s else 0 from ?_]
  · exact hp
  · rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro t
    rw [hinner]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, configDysonMoment]
    · rw [indicator_of_notMem ht]
      have ht' : t ≤ 0 := le_of_not_gt ht
      rw [← restrict_Ioo_eq_restrict_Icc, Ioo_eq_empty (not_lt_of_ge ht'), Measure.restrict_empty,
        lintegral_zero_measure, mul_zero]

/-- The zeroth coefficient transforms the exact free heat law. -/
theorem configDysonLaplace_zero {L : ℕ} (D : KatoConfiguration L → ℝ≥0∞)
    {F : KatoConfiguration L → ℝ≥0∞} (hF : Measurable F) (q : ℝ)
    (a : KatoConfiguration L) :
    configDysonLaplace D F q 0 a = ∫⁻ y, F y * configFreeResolventKernel q (a, y) := by
  let K (p : ℝ × (KatoConfiguration L × KatoConfiguration L)) :=
    configFreeDensity p.1 p.2.1 p.2.2
  have hK : Measurable K := measurable_configFreeDensity L
  change _ = ∫⁻ y, F y * discountedHeatKernel K q (a, y)
  rw [discountedHeatKernel_weighted_row hF hK]
  unfold configDysonLaplace
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [configDysonMoment, configFreeLaw_eq_density a ht]
  apply congrArg (fun z : ℝ≥0∞ => timeDiscount q t * z)
  have hr : Measurable (configFreeDensity t a) :=
    hK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (lintegral_withDensity_eq_lintegral_mul volume hr hF).trans ?_
  exact lintegral_congr fun y => mul_comm _ _

private theorem ennreal_tsum_head (P : ℕ → ℝ≥0∞) :
    (∑' n, P n) = P 0 + ∑' n, P (n + 1) := by
  calc
    _ = ⨆ n : ℕ, ∑ k ∈ Finset.range (n + 1), P k :=
      ENNReal.tsum_eq_iSup_nat' (tendsto_atTop_mono Nat.le_succ tendsto_id)
    _ = ⨆ n : ℕ, P 0 + ∑ k ∈ Finset.range n, P (k + 1) := by
      apply iSup_congr
      intro n
      rw [Finset.sum_range_succ', add_comm]
    _ = _ := by rw [← ENNReal.add_iSup, ENNReal.tsum_eq_iSup_nat]

private theorem tsum_eq_lintegral_of_rows {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F D K : X → ℝ≥0∞) (hF : Measurable F)
    (hD : Measurable D) (hK : Measurable K) (U : ℕ → X → ℝ≥0∞)
    (hU : ∀ n, Measurable (U n)) (P : ℕ → ℝ≥0∞)
    (hzero : P 0 = ∫⁻ y, F y * K y ∂μ)
    (hsucc : ∀ n, P (n + 1) = ∫⁻ y, (D y * U n y) * K y ∂μ) :
    (∑' n : ℕ, P n) = ∫⁻ y, (F y + D y * (∑' n : ℕ, U n y)) * K y ∂μ := by
  have hsum (y : X) :
      (F y + D y * (∑' n : ℕ, U n y)) * K y =
      F y * K y + ∑' n : ℕ, (D y * U n y) * K y := by
    rw [add_mul, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  simp_rw [hsum]
  have hFK : Measurable (fun y => F y * K y) := hF.mul hK
  rw [lintegral_add_left hFK]
  have hDK (n : ℕ) : AEMeasurable (fun y => (D y * U n y) * K y) μ :=
    ((hD.mul (hU n)).mul hK).aemeasurable
  rw [lintegral_tsum hDK]
  have hhead := ennreal_tsum_head P
  have htail : (∑' n, P (n + 1)) = ∑' n, ∫⁻ y, (D y * U n y) * K y ∂μ :=
    tsum_congr hsucc
  rw [hhead, hzero, htail]

attribute [local irreducible] configFreeResolventKernel configDysonLaplace in
/-- The positive termwise Laplace sum solves the exact free-kernel equation
with physical forcing equal to the terminal observable plus the weight
times the summed transform. -/
theorem configDysonLaplace_tsum_fixedPoint {L : ℕ} {D F : KatoConfiguration L → ℝ≥0∞}
    (hD : Measurable D) (hF : Measurable F) (q : ℝ) (a : KatoConfiguration L) :
    (∑' n : ℕ, configDysonLaplace D F q n a) = ∫⁻ y,
      (F y + D y * (∑' n : ℕ, configDysonLaplace D F q n y)) *
        configFreeResolventKernel q (a, y) :=
  tsum_eq_lintegral_of_rows (volume : Measure (KatoConfiguration L)) F D
    (fun y => configFreeResolventKernel q (a, y)) hF hD (measurable_kernel_row q a)
    (configDysonLaplace D F q) (measurable_configDysonLaplace hD hF q)
    (fun n => configDysonLaplace D F q n a)
    (configDysonLaplace_zero D hF q a) (fun n => configDysonLaplace_succ hD hF q n a)

end C187.PassB
