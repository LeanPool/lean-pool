/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaKilledHarmonic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Toda doob transition -/

@[expose] public section

/-! # The single-step Toda Doob transition

The normalized endpoint path density of Corwin–Hammond, `genthsec`, with
coefficient-one killing potential from `e.QTLHgen`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

private theorem continuous_endpoint (N : ℕ) (t : ℝ≥0) :
    Continuous (fun p : TodaState N × InputPaths N => fun i => p.1 i + p.2 i t) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_fst).add
    ((continuous_eval_const t).comp ((continuous_apply i).comp continuous_snd))

private theorem measurable_killing_integral (N : ℕ) (t : ℝ≥0) :
    Measurable (fun p : TodaState N × InputPaths N =>
      ∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((p.1 i.succ + p.2 i.succ s.toNNReal) -
          (p.1 i.castSucc + p.2 i.castSucc s.toNNReal))) := by
  -- Joint continuity on the finite time carrier gives measurable occupation integrals.
  have hc : Continuous (fun z : (TodaState N × InputPaths N) × Iic t =>
      ∑ i : Fin N, Real.exp ((z.1.1 i.succ + z.1.2 i.succ z.2.val) -
        (z.1.1 i.castSucc + z.1.2 i.castSucc z.2.val))) := by
    apply continuous_finsetSum
    intro i _
    have he (j : Fin (N + 1)) : Continuous (fun z :
        (TodaState N × InputPaths N) × Iic t => z.1.1 j + z.1.2 j z.2.val) :=
      ((continuous_apply j).comp continuous_fst.fst).add
        (continuous_eval.comp (((continuous_apply j).comp continuous_fst.snd).prodMk
          continuous_snd.subtypeVal))
    exact ((he i.succ).sub (he i.castSucc)).rexp
  have hm := hc.stronglyMeasurable.integral_prod_right'
    (ν := occupationTimeMeasure t)
  have he (p : TodaState N × InputPaths N) :=
    (FeynmanKacRegularityAux.occupation_integral_eq_interval
      (fun s : ℝ => ∑ i : Fin N,
        Real.exp ((p.1 i.succ + p.2 i.succ s.toNNReal) -
          (p.1 i.castSucc + p.2 i.castSucc s.toNNReal))) (by fun_prop) t).2.2
  simp only [Real.toNNReal_coe] at he
  convert hm.measurable using 1
  exact (funext he).symm

/-- Corwin–Hammond, `genthsec` and `e.QTLHgen`: one smooth positive Whittaker
witness yields conservative endpoint kernels for the literal normalized killed
Brownian path density, including the identity transition at time zero. -/
theorem exists_smooth_whittaker_doob_transition (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittakerValue N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.val) -
                (x i.castSucc + w i.castSucc u.val))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          (∀ t, IsMarkovKernel (K t)) ∧ K 0 = Kernel.id ∧
          ∀ (t : ℝ≥0) (x : TodaState N), K t x =
            Measure.map (fun w : InputPaths N => fun i => x i + w i t)
              ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))) := by
  classical
  -- Choose the accepted harmonic witness before the Brownian law and all endpoints.
  obtain ⟨ψ, hs, hψ, hh⟩ := exists_smooth_whittaker_killed_harmonic N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  let P := brownianInputLaw N W
  let X := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) => fun i => x i + w i t
  let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) * ψ (X t x w) / ψ x
  change (∀ x t, _ ∧ (∀ w, 0 < R t x w) ∧ Integrable (R t x) P ∧
    (∫ w, R t x w ∂P) = 1) ∧ ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
      (∀ t, IsMarkovKernel (K t)) ∧
      K 0 = Kernel.id ∧ ∀ t x, K t x = Measure.map (X t x)
        (P.withDensity (fun w => ENNReal.ofReal (R t x w)))
  have hpos (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) : 0 < R t x w :=
    div_pos (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ x).2.1
  -- Divide the accepted integrable harmonic identity by the positive starting value.
  have hi (x : TodaState N) (t : ℝ≥0) : Integrable (R t x) P :=
    (hh W hW x t).2.1.div_const (ψ x)
  have hmean (x : TodaState N) (t : ℝ≥0) : (∫ w, R t x w ∂P) = 1 := by
    dsimp only [R]
    rw [integral_div, (hh W hW x t).2.2, div_self (ne_of_gt (hψ x).2.1)]
  refine ⟨fun x t => ⟨(hh W hW x t).1, hpos t x, hi x t, hmean x t⟩, ?_⟩
  have hX (t : ℝ≥0) : Measurable (fun p : TodaState N × InputPaths N => X t p.1 p.2) :=
    (continuous_endpoint N t).measurable
  have hXt (t : ℝ≥0) (x : TodaState N) : Measurable (X t x) :=
    (hX t).comp (measurable_const.prodMk measurable_id)
  have hR (t : ℝ≥0) : Measurable (fun p : TodaState N × InputPaths N => R t p.1 p.2) :=
    ((measurable_killing_integral N t).neg.exp.mul
      (hs.continuous.measurable.comp (hX t))).div
        (hs.continuous.measurable.comp measurable_fst)
  let M := fun (t : ℝ≥0) (x : TodaState N) =>
    Measure.map (X t x) (P.withDensity (fun w => ENNReal.ofReal (R t x w)))
  -- Each measurable terminal set is a fixed-law lower integral of a joint indicator.
  have hM (t : ℝ≥0) : Measurable (M t) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hf : Measurable (fun p : TodaState N × InputPaths N =>
        ENNReal.ofReal (R t p.1 p.2) * A.indicator (fun _ => (1 : ℝ≥0∞)) (X t p.1 p.2)) :=
      (hR t).ennreal_ofReal.mul ((measurable_const.indicator hA).comp (hX t))
    have he (x : TodaState N) : M t x A = ∫⁻ w,
        ENNReal.ofReal (R t x w) * A.indicator (fun _ => (1 : ℝ≥0∞)) (X t x w) ∂P := by
      rw [show M t x = Measure.map (X t x)
        (P.withDensity (fun w => ENNReal.ofReal (R t x w))) from rfl,
        Measure.map_apply (hXt t x) hA,
        withDensity_apply _ (hXt t x hA),
        ← lintegral_indicator (hXt t x hA)]
      apply lintegral_congr
      intro w
      by_cases hw : X t x w ∈ A <;> simp only [Set.indicator_apply,
        Set.mem_preimage, hw, ite_true, ite_false, mul_one, mul_zero]
    convert hf.lintegral_prod_right' (ν := P) using 1
    exact funext he
  let K : ℝ≥0 → Kernel (TodaState N) (TodaState N) := fun t => ⟨M t, hM t⟩
  refine ⟨K, ?_, ?_, fun _ _ => rfl⟩
  · intro t
    constructor
    intro x
    constructor
    change M t x univ = 1
    rw [show M t x = Measure.map (X t x)
      (P.withDensity (fun w => ENNReal.ofReal (R t x w))) from rfl,
      Measure.map_apply (hXt t x) MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi x t) (ae_of_all _ fun w => (hpos t x w).le),
      hmean x t, ENNReal.ofReal_one]
  · -- The vector Brownian provider pins every coordinate at zero almost surely.
    have hB := isBrownianVectorOn_pi_provider (fun _ : Fin (N + 1) => W)
      (fun _ => hW) (0 : ℝ≥0)
    have hz : ∀ᵐ w ∂P, ∀ i, w i 0 = 0 := by
      filter_upwards [hB.zero] with w hw
      intro i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z i) hw
    apply Kernel.ext
    intro x
    change M 0 x = Kernel.id x
    have he : X 0 x =ᵐ[P] fun _ => x := by
      filter_upwards [hz] with w hw
      funext i
      exact (add_eq_left.mpr (hw i))
    have hr : (fun w => ENNReal.ofReal (R 0 x w)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [he] with w hw
      simp only [R, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
        Real.exp_zero, one_mul, hw, div_self (ne_of_gt (hψ x).2.1), ENNReal.ofReal_one]
    dsimp only [M]
    rw [withDensity_congr_ae hr, withDensity_const, one_smul, Measure.map_congr he,
      Measure.map_const, measure_univ, one_smul, Kernel.id_apply]

end PathLaws.Polymer.OCY

end
