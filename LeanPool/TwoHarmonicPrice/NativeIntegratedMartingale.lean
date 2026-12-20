/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSignedLiftReadback
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded drift times the martingale increment after each start.
Integrating in that start gives the required finite-variation correction. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

theorem integrate_mg (J : ℝ → Proc Ω) (m : ∀ u, Martingale (J u) F P)
    (c : ∀ t ω, Continuous (fun u => J u t ω))
    (bound : ∀ t, ∃ C, ∀ u, (∫ ω, ‖J u t ω‖ ∂P) ≤ C) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Martingale (fun t ω => ∫ u, J u t ω ∂ν) F P := by
  have joint (t : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace _ _ _ (F t)) _ (fun z => J z.1 t z.2) := by
    let : MeasurableSpace Ω := F t
    exact
      measurable_uncurry_of_continuous_of_measurable (c t)
        (fun u => ((m u).stronglyMeasurable t).measurable)
  have ad (t : ℝ≥0) : StronglyMeasurable[F t] (fun ω => ∫ u, J u t ω ∂ν) := by
    let : MeasurableSpace Ω := F t
    exact (joint t).stronglyMeasurable.integral_prod_left' (μ := ν)
  have hi (t : ℝ≥0) : Integrable (fun z : ℝ × Ω => J z.1 t z.2) (ν.prod P) := by
    have jm : Measurable (fun z : ℝ × Ω => J z.1 t z.2) :=
      measurable_uncurry_of_continuous_of_measurable (c t)
        (fun u => (((m u).stronglyMeasurable t).mono (F.le _)).measurable)
    obtain ⟨C, hb⟩ := bound t
    refine
      (integrable_prod_iff jm.aestronglyMeasurable).2
        ⟨ae_of_all _ (fun u => (m u).integrable t),
          (integrable_const C).mono'
            jm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun ω => norm_nonneg _))]
    exact hb u
  refine ⟨ad, fun s t st => ?_⟩
  apply Filter.EventuallyEq.symm
  refine
    ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t).integral_prod_right
      (fun _ _ _ => (hi s).integral_prod_right.integrableOn) ?_ (ad s).aestronglyMeasurable
  intro A hA _
  have e (r : ℝ≥0) : (∫ ω in A, ∫ u, J u r ω ∂ν ∂P) = ∫ u, ∫ ω in A, J u r ω ∂P ∂ν := by
    apply Eq.symm
    apply integral_integral_swap
    exact (hi r).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  change (∫ ω in A, ∫ u, J u s ω ∂ν ∂P) = ∫ ω in A, ∫ u, J u t ω ∂ν ∂P
  rw [e, e]
  exact integral_congr_ae (ae_of_all _ fun u => (m u).setIntegral_eq st hA)

theorem drift_correction {M b : Proc Ω} (m : Martingale M F P)
    (c : ∀ ω, Continuous (fun t => M t ω)) (bm : ∀ t, StronglyMeasurable[F t] (b t))
    (bc : ∀ ω, Continuous (fun t => b t ω)) {K : ℝ} (hk : 0 ≤ K) (bb : ∀ t ω, ‖b t ω‖ ≤ K) :
    Martingale (fun t ω => area b t ω * M t ω - area (b * M) t ω) F P := by
  let J := fun (u : ℝ) (t : ℝ≥0) (ω : Ω) => b u.toNNReal ω * (M t ω - M (min t u.toNNReal) ω)
  have jm (u : ℝ) : Martingale (J u) F P := by
    let d : Proc Ω := fun t => M t - M (min t u.toNNReal)
    have md : Martingale d F P := m.sub (native_martingale_deterministic_stop m _)
    exact
      native_martingale_left_multiply_after_zero md (s := u.toNNReal)
        (by intro r hr; simp [d, min_eq_left hr]) (b u.toNNReal) (bm _)
        (fun t =>
          (md.integrable t).bdd_mul ((bm _).mono (F.le _)).aestronglyMeasurable
            (ae_of_all _ (bb _)))
  have jc (t : ℝ≥0) (ω : Ω) : Continuous (fun u => J u t ω) :=
    ((bc ω).comp continuous_real_toNNReal).mul
      (continuous_const.sub ((c ω).comp (continuous_const.min continuous_real_toNNReal)))
  have jb (t : ℝ≥0) : ∃ C, ∀ u, (∫ ω, ‖J u t ω‖ ∂P) ≤ C := by
    let B := ∫ ω, ‖M t ω‖ ∂P
    refine ⟨K * (B + B), fun u => ?_⟩
    let s := min t u.toNNReal
    have se : (∫ ω, ‖M s ω‖ ∂P) ≤ B := by
      refine
        le_trans (le_of_eq (integral_congr_ae ?_))
          (integral_norm_condExp_le (μ := P) (m := F s) (M t))
      filter_upwards [m.condExp_ae_eq (min_le_left t u.toNNReal)] with ω e using
        congrArg norm e.symm
    have h :=
      integral_mono ((jm u).integrable t).norm
        ((((m.integrable t).norm).add ((m.integrable s).norm)).const_mul K)
        (fun ω =>
          show ‖J u t ω‖ ≤ K * (‖M t ω‖ + ‖M s ω‖)
            by
            unfold J
            rw [norm_mul]
            exact mul_le_mul (bb _ _) (norm_sub_le _ _) (norm_nonneg _) hk)
    refine h.trans ?_
    rw [integral_const_mul]
    change K * (∫ ω, ‖M t ω‖ + ‖M s ω‖ ∂P) ≤ _
    rw [integral_add (m.integrable t).norm (m.integrable s).norm]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl se) hk
  apply mg_of_cuts
  intro T
  let ν := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have g := integrate_mg J jm jc jb ν
  convert native_martingale_deterministic_stop g T using 1
  funext t ω
  let r := min t T
  change area b r ω * M r ω - area (b * M) r ω = ∫ u in Ioc (0 : ℝ) (T : ℝ), J u r ω
  rw [← intervalIntegral.integral_of_le T.coe_nonneg]
  have it := (jc r ω).intervalIntegrable (μ := volume)
  have zz : (∫ u in (r : ℝ)..(T : ℝ), J u r ω) = 0 := by
    refine
      Eq.trans (b := ∫ _ in (r : ℝ)..(T : ℝ), (0 : ℝ)) (intervalIntegral.integral_congr ?_)
        (by simp)
    intro u hu
    rw [uIcc_of_le (show (r : ℝ) ≤ T from min_le_right _ _)] at hu
    have hr : r ≤ u.toNNReal := by
      exact_mod_cast
        (show (r : ℝ) ≤ (u.toNNReal : ℝ) from hu.1.trans (Real.le_coe_toNNReal _))
    simp [J, min_eq_left hr]
  rw [← intervalIntegral.integral_add_adjacent_intervals (it 0 r) (it r T), zz, add_zero]
  have a : Continuous (fun u : ℝ => b u.toNNReal ω) := (bc ω).comp continuous_real_toNNReal
  have d : Continuous (fun u : ℝ => (b * M) u.toNNReal ω) :=
    ((bc ω).mul (c ω)).comp continuous_real_toNNReal
  rw [area, area, ← intervalIntegral.integral_mul_const, ←
    intervalIntegral.integral_sub ((a.intervalIntegrable _ _).mul_const _)
      (d.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le r.coe_nonneg] at hu
  have hr : u.toNNReal ≤ r := by
    exact_mod_cast (show (u.toNNReal : ℝ) ≤ r by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
  simp [J, min_eq_right hr, mul_sub]

end Bridge
end C201.AppendixB.Path
