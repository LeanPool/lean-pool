/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-! # Finite Markov node histories and their forward entropy charge -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ProbabilityTheory ENNReal BigOperators

namespace C201.AppendixB.Path

private theorem klDiv_compProd_sameMeasure {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure A) [IsFiniteMeasure μ] (K L : Kernel A X)
    [IsMarkovKernel K] [IsMarkovKernel L] (hAc : ∀ x, K x ≪ L x) :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ L) = ∫⁻ x, klDiv (K x) (L x) ∂μ := by
  have hJoint : μ ⊗ₘ K ≪ μ ⊗ₘ L :=
    Measure.AbsolutelyContinuous.compProd_right (ae_of_all _ hAc)
  have hF : Measurable (fun p : A × X ↦ ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal)) :=
    (measurable_klFun.comp (Kernel.measurable_rnDeriv K L).ennreal_toReal).ennreal_ofReal
  calc
    _ = ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ K).rnDeriv (μ ⊗ₘ L) p).toReal) ∂(μ ⊗ₘ L) :=
      klDiv_eq_lintegral_klFun_of_ac hJoint
    _ = ∫⁻ p, ENNReal.ofReal (klFun (K.rnDeriv L p.1 p.2).toReal) ∂(μ ⊗ₘ L) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right μ K L] with p hp
      rw [hp]
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (klFun (K.rnDeriv L x y).toReal) ∂(L x) ∂μ :=
      Measure.lintegral_compProd hF
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [klDiv_eq_lintegral_klFun_of_ac (hAc x)]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)] with y hy
      rw [hy]

private theorem measurable_history_snoc {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable
      (fun p : (Fin (n + 1) → X) × X ↦ Fin.snoc (α := fun _ : Fin (n + 2) ↦ X) p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using
      (measurable_snd : Measurable (Prod.snd : (Fin (n + 1) → X) × X → X))
  · simp only [Fin.snoc_castSucc]
    change
      Measurable
        ((fun z : Fin (n + 1) → X ↦ z j) ∘
          (Prod.fst : (Fin (n + 1) → X) × X → (Fin (n + 1) → X)))
    exact (measurable_pi_apply j).comp measurable_fst

/-- A finite node history starts at μ₀ and appends each new state through
the native composition-product with the kernel at the last stored node. -/
noncomputable def nativeEulerNodeHistory {X : Type*} [MeasurableSpace X] (K : Kernel X X)
    (μ₀ : Measure X) : (n : ℕ) → Measure (Fin (n + 1) → X)
  | 0 => μ₀.map (fun x _ ↦ x)
  | n + 1 =>
    (nativeEulerNodeHistory K μ₀ n ⊗ₘ
          K.comap (fun p ↦ p (Fin.last n)) (measurable_pi_apply (Fin.last n))).map
      (fun p ↦ Fin.snoc p.1 p.2)

instance nativeEulerNodeHistory_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (K : Kernel X X) [IsMarkovKernel K] (μ₀ : Measure X) [IsProbabilityMeasure μ₀] (n : ℕ) :
    IsProbabilityMeasure (nativeEulerNodeHistory K μ₀ n) := by
  induction n with
  | zero => unfold nativeEulerNodeHistory; infer_instance
  | succ n ih =>
    have _ := ih
    rw [nativeEulerNodeHistory]
    infer_instance

/-- The accumulated charge uses the n actual preceding nodes of the
n-transition history. The final node has no additional charge. -/
noncomputable def nativeEulerHistoryCharge {X : Type*} (b : X → ℝ≥0∞) (n : ℕ)
    (p : Fin (n + 1) → X) : ℝ≥0∞ :=
  ∑ i : Fin n, b (p i.castSucc)

private theorem measurable_nativeEulerHistoryCharge {X : Type*} [MeasurableSpace X]
    {b : X → ℝ≥0∞} (hb : Measurable b) (n : ℕ) : Measurable (nativeEulerHistoryCharge b n) :=
  Finset.measurable_fun_sum _ fun i _ ↦ hb.comp (measurable_pi_apply i.castSucc)

private theorem nativeEulerHistoryCharge_append {X : Type*} (b : X → ℝ≥0∞) (n : ℕ)
    (p : Fin (n + 1) → X) (y : X) :
    nativeEulerHistoryCharge b (n + 1) (Fin.snoc p y) =
      nativeEulerHistoryCharge b n p + b (p (Fin.last n)) :=
  by simp only [nativeEulerHistoryCharge, Fin.sum_univ_castSucc, Fin.snoc_castSucc]

private theorem nativeEulerHistoryCharge_lintegral_append {X : Type*} [MeasurableSpace X]
    {b : X → ℝ≥0∞} (hb : Measurable b) (n : ℕ) (μ : Measure (Fin (n + 1) → X))
    [IsProbabilityMeasure μ] (K : Kernel (Fin (n + 1) → X) X) [IsMarkovKernel K] :
    (∫⁻ z, nativeEulerHistoryCharge b (n + 1) z ∂((μ ⊗ₘ K).map (fun p ↦ Fin.snoc p.1 p.2))) =
      (∫⁻ p, nativeEulerHistoryCharge b n p ∂μ) + ∫⁻ p, b (p (Fin.last n)) ∂μ := by
  rw [lintegral_map (measurable_nativeEulerHistoryCharge hb (n + 1))
      (measurable_history_snoc n)]
  simp only [nativeEulerHistoryCharge_append]
  have hM :
    Measurable
      (fun p : (Fin (n + 1) → X) × X ↦
        nativeEulerHistoryCharge b n p.1 + b (p.1 (Fin.last n))) :=
    ((measurable_nativeEulerHistoryCharge hb n).comp measurable_fst).add
      (hb.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst))
  rw [Measure.lintegral_compProd hM]
  simp only [lintegral_const, measure_univ, mul_one]
  exact lintegral_add_left (measurable_nativeEulerHistoryCharge hb n) _

/-- The entropy of a finite history from a shared initial probability is
bounded by the charge accumulated under the numerator history. -/
theorem nativeEulerNodeHistory_klDiv_le {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] (K L : Kernel X X)
    [IsMarkovKernel K] [IsMarkovKernel L] (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (b : X → ℝ≥0∞) (hb : Measurable b)
    (hAc : ∀ x, K x ≪ L x) (hBound : ∀ x, klDiv (K x) (L x) ≤ b x) (n : ℕ) :
    klDiv (nativeEulerNodeHistory K μ₀ n) (nativeEulerNodeHistory L μ₀ n) ≤
      ∫⁻ p, nativeEulerHistoryCharge b n p ∂(nativeEulerNodeHistory K μ₀ n) := by
  induction n with
  | zero =>
    change klDiv (μ₀.map (fun (x : X) (_ : Fin 1) ↦ x)) (μ₀.map (fun (x : X) (_ : Fin 1) ↦ x)) ≤ _
    rw [klDiv_self]
    exact bot_le
  | succ n ih =>
    let μ := nativeEulerNodeHistory K μ₀ n
    let ν := nativeEulerNodeHistory L μ₀ n
    let K' := K.comap (fun p : Fin (n + 1) → X ↦ p (Fin.last n)) (measurable_pi_apply (Fin.last n))
    let L' := L.comap (fun p : Fin (n + 1) → X ↦ p (Fin.last n)) (measurable_pi_apply (Fin.last n))
    have hAc' (p : Fin (n + 1) → X) : K' p ≪ L' p := hAc (p (Fin.last n))
    let _ : IsProbabilityMeasure μ := nativeEulerNodeHistory_isProbabilityMeasure K μ₀ n
    let _ : IsProbabilityMeasure ν := nativeEulerNodeHistory_isProbabilityMeasure L μ₀ n
    let append : (Fin (n + 1) → X) × X → Fin (n + 2) → X := fun p ↦ Fin.snoc p.1 p.2
    change klDiv ((μ ⊗ₘ K').map append) ((ν ⊗ₘ L').map append) ≤ _
    calc
      _ ≤ klDiv (μ ⊗ₘ K') (ν ⊗ₘ L') :=
        klDiv_map_le _ _ (measurable_history_snoc n)
      _ = klDiv μ ν + klDiv (μ ⊗ₘ K') (μ ⊗ₘ L') := klDiv_compProd_eq_add μ ν K' L'
      _ = klDiv μ ν + ∫⁻ p, klDiv (K' p) (L' p) ∂μ := by
        rw [klDiv_compProd_sameMeasure μ K' L' hAc']
      _ ≤ (∫⁻ p, nativeEulerHistoryCharge b n p ∂μ) + ∫⁻ p, b (p (Fin.last n)) ∂μ :=
        add_le_add ih (lintegral_mono fun p ↦ hBound (p (Fin.last n)))
      _ = _ := (nativeEulerHistoryCharge_lintegral_append hb n μ K').symm

end C201.AppendixB.Path
