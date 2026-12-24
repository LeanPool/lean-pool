/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorSymbolClock

/-! # Native Selector Fourier Reset -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

open Complex (I)
variable (θ : CellVector →L[ℝ] ℝ) (l : ℝ)

theorem char_ad (t : ℝ≥0) : Measurable[history R t] (char R θ l t) := by
  have h : Measurable[history R t] (past R t) := Measurable.of_comap_le le_rfl
  have m : Measurable (fun x : World ι => costClock R θ l t x.2.1) := by
    have c (i : ι) : Measurable (fun x : World ι => clock R t x.2.1 i) :=
      (measurable_pi_apply i).comp
        ((clock_cont R).measurable.comp
          (measurable_const.prodMk (measurable_fst.comp measurable_snd)))
    unfold costClock
    fun_prop
  have d : Measurable (displacement R t) :=
    ((disp_cont R).comp (continuous_const.prodMk continuous_id)).measurable
  have a : Measurable (char R θ l t) := by
    unfold char wave
    fun_prop
  have e : char R θ l t = char R θ l t ∘ past R t := by
    funext x
    simp only [Function.comp_apply, char, disp_past R le_rfl]
    simp only [costClock, past, clock_stop R t t le_rfl]
  rw [e]
  exact a.comp h

theorem char_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → World ι) (mf : Measurable f) (t : ℝ≥0) :
    Integrable (fun x => char R θ l t (f x)) μ := by
  obtain ⟨K, hK⟩ := char_bound R θ l t
  exact
    Integrable.of_bound
      (((char_ad R θ l t).mono ((history R).le _) le_rfl).comp mf).aestronglyMeasurable K
      (ae_of_all _ fun _ => hK _ le_rfl _)

theorem char_mean (t : ℝ≥0) (q : Pt) : (∫ z, char R θ l t (pack (q, z)) ∂fresh ι) = 1 := by
  rw [integral_prod _
      (char_integrable R θ l _ (fun z => pack (q, z))
        (pack_m.comp (measurable_const.prodMk measurable_id)) t)]
  have e (b : Noise) :
    (∫ x : Bank ι, char R θ l t (pack (q, b, x)) ∂blockNoiseLaw) =
      osc (Real.sqrt (2 * R.γ) * l) t b := by
    simp_rw [factor]
    let g := fun i : ι × Fin 2 => osc (θ (R.σ i.1 i.2)) (clock R t (q.2, b) i.1)
    change
      (∫ x : Bank ι,
          osc (Real.sqrt (2 * R.γ) * l) t b * ∏ i, g i (x i) ∂Measure.pi (fun _ => W)) =
        _
    rw [integral_const_mul, integral_fintype_prod_eq_prod g]
    simp [g, osc_mean]
  simp_rw [e]
  exact osc_mean _ _

theorem disp_add (s t : ℝ≥0) (x : World ι) :
    displacement R (s + t) x = displacement R s x + displacement R t (op R s x) := by
  apply Prod.ext
  · rw [add_comm s t]
    exact
      clockedDisplacement_add (selectorFlow R.γ) (selectorClock R.γ R.B.a R.B.ha (R.D.w R.p))
        (selectorClock_continuous _ _ _ _) (selectorClock_zero _ _ _ _)
        (selectorClock_add _ _ _ _) R.J R.σ s t x.2
  · change
      Real.sqrt (2 * R.γ) * x.2.1.2.1 (s + t) =
        Real.sqrt (2 * R.γ) * x.2.1.2.1 s +
          Real.sqrt (2 * R.γ) * (x.2.1.2.1 (s + t) - x.2.1.2.1 s)
    ring

theorem char_add (s t : ℝ≥0) (x : World ι) :
    char R θ l (s + t) x = char R θ l s x * char R θ l t (op R s x) := by
  have E (i : ι) : clock R (s + t) x.2.1 i = clock R s x.2.1 i + clock R t (op R s x).2.1 i := by
    rw [add_comm s t]
    exact selectorClock_add _ _ _ _ i s t _
  unfold char wave costClock
  rw [disp_add, ← Complex.exp_add]
  simp only [Prod.fst_add, Prod.snd_add, _root_.map_add, E, NNReal.coe_add,
    Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  ring
end Restart
end C201.AppendixB.Selector.Common
