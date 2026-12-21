/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Bounded measurable tests for the native Kullback–Leibler divergence -/

@[expose] public section

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal Topology

namespace C201.AppendixB.Path

variable {X : Type*} [MeasurableSpace X]

/-- The exponential test functional on a pair of probability laws. -/
noncomputable def entropyTest (P Q : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂P) - (∫ x, Real.exp (f x) ∂Q) + 1

private theorem entropy_young {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x * t - Real.exp t + 1 ≤ klFun x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp only [zero_mul, zero_sub, klFun_zero]
    linarith [Real.exp_pos t]
  have H := Real.add_one_le_exp (t - Real.log x)
  rw [Real.exp_sub, Real.exp_log h, le_div_iff₀ h] at H
  unfold klFun
  linarith only [H]

private theorem entropyTest_integral {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : P ≪ Q) {f : X → ℝ} (hf : Measurable f) {b : ℝ}
    (hb : ∀ x, |f x| ≤ b) :
    Integrable (fun x => (P.rnDeriv Q x).toReal * f x - Real.exp (f x) + 1) Q ∧
      entropyTest P Q f = ∫ x, (P.rnDeriv Q x).toReal * f x - Real.exp (f x) + 1 ∂Q := by
  have hi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable b (ae_of_all _ hb)
  have hj : Integrable (fun x => Real.exp (f x)) Q := by
    apply Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable (Real.exp b)
    exact
      ae_of_all _ fun x => by
        change |Real.exp (f x)| ≤ Real.exp b
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb _))
  have hk := (integrable_toReal_rnDeriv_mul_iff h).2 hi
  refine ⟨(hk.sub hj).add (integrable_const _), ?_⟩
  have hdiff : Integrable (fun x => (P.rnDeriv Q x).toReal * f x - Real.exp (f x)) Q :=
    hk.sub hj
  rw [integral_add hdiff (integrable_const (1 : ℝ)), integral_sub hk hj,
    integral_toReal_rnDeriv_mul h]
  simp [entropyTest]

/-- Every bounded measurable exponential test gives a lower bound, also when KL is infinite.
-/
theorem entropyTest_le_klDiv {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : X → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) :
    ENNReal.ofReal (entropyTest P Q f) ≤ klDiv P Q := by
  by_cases H : klDiv P Q = ⊤
  · simp [H]
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp H
  obtain ⟨hs, he⟩ := entropyTest_integral hac hf hb
  rw [he, ← ENNReal.ofReal_toReal H, toReal_klDiv_eq_integral_klFun hac]
  apply ENNReal.ofReal_le_ofReal
  exact
    integral_mono hs ((integrable_klFun_rnDeriv_iff hac).2 hint)
      (fun x => entropy_young ENNReal.toReal_nonneg _)

private noncomputable def logTest (n : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then -(n : ℝ) else if |Real.log x| ≤ n then Real.log x else 0

private theorem measurable_logTest (n : ℕ) : Measurable (logTest n) := by
  unfold logTest
  exact
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite
        (measurableSet_le (continuous_abs.measurable.comp Real.measurable_log)
          measurable_const)
        Real.measurable_log measurable_const)

private theorem logTest_bound (n : ℕ) (x : ℝ) : |logTest n x| ≤ n := by
  unfold logTest
  split_ifs <;> simp_all

private theorem logTest_score_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * logTest n x - Real.exp (logTest n x) + 1 := by
  by_cases h : x = 0
  · subst x
    have he : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    simp [logTest]
  by_cases hb : |Real.log x| ≤ n
  · simpa [logTest, h, hb, Real.exp_log (lt_of_le_of_ne hx (Ne.symm h)), klFun,
      sub_add_eq_add_sub] using klFun_nonneg hx
  · simp [logTest, h, hb]

private theorem logTest_score_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => x * logTest n x - Real.exp (logTest n x) + 1) atTop (𝓝 (klFun x)) := by
  by_cases h : x = 0
  · subst x
    have H := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [logTest, Function.comp_def, klFun_zero] using H.neg.add_const 1
  · have E := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |Real.log x|
    refine tendsto_const_nhds.congr' (E.mono fun n hn => ?_)
    simp only [logTest, ite_eq_right h, ite_eq_left hn,
      Real.exp_log (lt_of_le_of_ne hx (Ne.symm h)), klFun]
    ring

/-- For absolutely continuous pairs the cutoff tests recover the complete native divergence,
including the case where the log likelihood is not integrable. -/
private theorem klDiv_le_of_all_tests_ac {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hac : P ≪ Q) {C : ℝ≥0∞}
    (hC : ∀ (f : X → ℝ) (_ : Measurable f) (b : ℝ) (_ : ∀ x, |f x| ≤ b),
      ENNReal.ofReal (entropyTest P Q f) ≤ C) : klDiv P Q ≤ C := by
  let r := fun x => (P.rnDeriv Q x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let f := fun n x => logTest n (r x)
  let s := fun n x => r x * f n x - Real.exp (f n x) + 1
  have hf (n : ℕ) : Measurable (f n) := (measurable_logTest n).comp hr
  have hs (n : ℕ) : Measurable (s n) := ((hr.mul (hf n)).sub
    (Real.measurable_exp.comp (hf n))).add measurable_const
  have h_n (n : ℕ) : ∫⁻ x, ENNReal.ofReal (s n x) ∂Q ≤ C := by
    obtain ⟨hI, hE⟩ := entropyTest_integral hac (hf n) fun x => logTest_bound n (r x)
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (ae_of_all _ fun x => logTest_score_nonneg n (x := r x) ENNReal.toReal_nonneg)]
    exact hE ▸ hC (f n) (hf n) n (fun x => logTest_bound n (r x))
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (s n x)) atTop ∂Q := by
      apply lintegral_congr
      intro x
      exact (ENNReal.tendsto_ofReal (logTest_score_tendsto (x := r x)
        ENNReal.toReal_nonneg)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (s n x) ∂Q) atTop :=
      lintegral_liminf_le fun n => (hs n).ennreal_ofReal
    _ ≤ C := le_of_le_of_eq (liminf_le_liminf (.of_forall h_n)) (liminf_const C)

/-- A finite bound on all bounded measurable tests prevents singular mass. Together with the
cutoff log test this gives the converse with no absolute-continuity premise. -/
theorem klDiv_le_of_all_entropyTests {P Q : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {C : ℝ≥0∞}
    (hC :
      ∀ (f : X → ℝ) (_ : Measurable f) (b : ℝ) (_ : ∀ x, |f x| ≤ b),
        ENNReal.ofReal (entropyTest P Q f) ≤ C) :
    klDiv P Q ≤ C := by
  by_cases hc : C = ⊤
  · simp [hc]
  refine klDiv_le_of_all_tests_ac ?_ hC
  apply Measure.AbsolutelyContinuous.mk
  intro A hm hq
  by_contra hp
  have hmpos : 0 < P.real A := ENNReal.toReal_pos hp (measure_ne_top _ _)
  let b := (C.toReal + 1) / P.real A
  let f := A.indicator (fun _ : X => b)
  have H :=
    hC f (measurable_const.indicator hm) |b|
      (fun x => by by_cases hx : x ∈ A <;> simp [f, hx])
  have he : (∫ x, Real.exp (f x) ∂Q) = 1 := by
    calc
      _ = ∫ _ : X, (1 : ℝ) ∂Q :=
        integral_congr_ae <|
          (measure_eq_zero_iff_ae_notMem.mp hq).mono fun x hx => by simp [f, hx]
      _ = _ := by simp
  have hscore : entropyTest P Q f = C.toReal + 1 := by
    rw [entropyTest, he, integral_indicator_const _ hm, smul_eq_mul]
    change P.real A * ((C.toReal + 1) / P.real A) - 1 + 1 = _
    field_simp [hmpos.ne']
    ring
  rw [hscore] at H
  have h := ENNReal.toReal_mono hc H
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  linarith

end C201.AppendixB.Path
