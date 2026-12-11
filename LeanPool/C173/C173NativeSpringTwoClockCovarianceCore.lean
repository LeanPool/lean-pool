/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173Call40ConditionalTupleCandidate
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # C173 Native Spring Two Clock Covariance Core -/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory
namespace C173.SpringBridge

open C173.Call40

private theorem clock_cross_abs_le (a b : ℝ) : ‖a * b‖ ≤ a ^ 2 + b ^ 2 := by
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b, sq_nonneg a, sq_nonneg b]

private theorem clock_prod_integrable
    {X S T : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure S} [IsFiniteMeasure ν] {ρ : Measure T} [IsFiniteMeasure ρ]
    (F : X → S → ℝ) (G : X → T → ℝ)
    (hF : StronglyMeasurable (fun p : X × S => F p.1 p.2))
    (hG : StronglyMeasurable (fun p : X × T => G p.1 p.2))
    (M N : ℝ)
    (fM : ∀ s, MemLp (fun x => F x s) 2 μ ∧ (∫ x, (F x s) ^ 2 ∂μ) ≤ M)
    (gM : ∀ t, MemLp (fun x => G x t) 2 μ ∧ (∫ x, (G x t) ^ 2 ∂μ) ≤ N) :
    Integrable (fun p : X × (S × T) => F p.1 p.2.1 * G p.1 p.2.2) (μ.prod (ν.prod ρ)) := by
  have hFM := hF.comp_measurable
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd) :
      Measurable (fun p : X × (S × T) => (p.1, p.2.1)))
  have hGM := hG.comp_measurable
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd) :
      Measurable (fun p : X × (S × T) => (p.1, p.2.2)))
  apply integrable_prod_of_uniform_sections _
    (hFM.mul hGM).aestronglyMeasurable (M + N)
  · intro p
    exact (fM p.1).1.integrable_mul (gM p.2).1
  · intro p
    have hf := (fM p.1).1
    have hg := (gM p.2).1
    calc
      _ ≤ ∫ x, (F x p.1) ^ 2 + (G x p.2) ^ 2 ∂μ :=
        integral_mono (hf.integrable_mul hg).norm
          (hf.integrable_sq.add hg.integrable_sq) (fun x => clock_cross_abs_le _ _)
      _ = (∫ x, (F x p.1) ^ 2 ∂μ) + (∫ x, (G x p.2) ^ 2 ∂μ) :=
        integral_add hf.integrable_sq hg.integrable_sq
      _ ≤ M + N := add_le_add (fM p.1).2 (gM p.2).2

private theorem clock_single_integrable
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    (F : X → S → ℝ) (hF : StronglyMeasurable (fun p : X × S => F p.1 p.2))
    (M : ℝ)
    (fM : ∀ s, MemLp (fun x => F x s) 2 μ ∧ (∫ x, (F x s) ^ 2 ∂μ) ≤ M) :
    Integrable (fun p : X × S => F p.1 p.2) (μ.prod ν) := by
  apply integrable_prod_of_uniform_sections _ hF.aestronglyMeasurable (1 + M)
  · intro s
    exact (fM s).1.integrable (by norm_num)
  · intro s
    have hf := (fM s).1
    refine (integral_mono (hf.integrable (by norm_num)).norm
      ((integrable_const (1 : ℝ)).add hf.integrable_sq) (fun x => ?_)).trans ?_
    · change ‖F x s‖ ≤ 1 + (F x s) ^ 2
      have e := clock_cross_abs_le (F x s) 1
      rw [mul_one, one_pow] at e
      exact e.trans_eq (add_comm _ _)
    · change (∫ x, 1 + (F x s) ^ 2 ∂μ) ≤ 1 + M
      rw [integral_add (integrable_const _) hf.integrable_sq, integral_const, probReal_univ,
        one_smul]
      exact add_le_add le_rfl (fM s).2

private theorem clock_integral_memLp_two
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure S} [IsFiniteMeasure ν]
    (F : X → S → ℝ) (hF : StronglyMeasurable (fun p : X × S => F p.1 p.2))
    (M : ℝ)
    (fM : ∀ s, MemLp (fun x => F x s) 2 μ ∧ (∫ x, (F x s) ^ 2 ∂μ) ≤ M) :
    MemLp (fun x => ∫ s, F x s ∂ν) 2 μ := by
  have hs := clock_single_integrable (ν := ν) F hF M fM
  refine (memLp_two_iff_integrable_sq hs.integral_prod_left.aestronglyMeasurable).2 ?_
  have hp := clock_prod_integrable (ν := ν) (ρ := ν) F F hF hF M M fM fM
  refine hp.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
  simpa only [pow_two] using (integral_prod_mul (μ := ν) (ν := ν) (F x) (F x))

/-- Covariance and both L² seats for literal finite clocks. The actual
physical instance uses the independently checked stationary dark row
moments; uniform absolute integrability is proved here, not assumed. -/
theorem native_spring_two_clock_covariance_fubini
    {X S T : Type*} [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : Measure S} [IsFiniteMeasure ν] {ρ : Measure T} [IsFiniteMeasure ρ]
    (F : X → S → ℝ) (G : X → T → ℝ)
    (hF : StronglyMeasurable (fun p : X × S => F p.1 p.2))
    (hG : StronglyMeasurable (fun p : X × T => G p.1 p.2))
    (M N : ℝ)
    (fM : ∀ s, MemLp (fun x => F x s) 2 μ ∧ (∫ x, (F x s) ^ 2 ∂μ) ≤ M)
    (gM : ∀ t, MemLp (fun x => G x t) 2 μ ∧ (∫ x, (G x t) ^ 2 ∂μ) ≤ N) :
    let A (x : X) := ∫ s, F x s ∂ν
    let B (x : X) := ∫ t, G x t ∂ρ
    MemLp A 2 μ ∧ MemLp B 2 μ ∧
      cov[A, B;μ] = ∫ p : S × T, cov[fun x => F x p.1, fun x => G x p.2;μ] ∂(ν.prod ρ) := by
  let A (x : X) := ∫ s, F x s ∂ν
  let B (x : X) := ∫ t, G x t ∂ρ
  let J (p : X × (S × T)) := F p.1 p.2.1 * G p.1 p.2.2
  let f (s : S) := ∫ x, F x s ∂μ
  let g (t : T) := ∫ x, G x t ∂μ
  have fI := clock_single_integrable (ν := ν) F hF M fM
  have gI := clock_single_integrable (ν := ρ) G hG N gM
  have jI : Integrable J (μ.prod (ν.prod ρ)) :=
    clock_prod_integrable (ν := ν) (ρ := ρ) F G hF hG M N fM gM
  have hA : MemLp A 2 μ := clock_integral_memLp_two F hF M fM
  have hB : MemLp B 2 μ := clock_integral_memLp_two G hG N gM
  have eJ (p : S × T) :
      cov[fun x => F x p.1, fun x => G x p.2;μ] =
        (∫ x, J (x, p) ∂μ)-f p.1 * g p.2 := by
    rw [covariance_eq_sub (fM p.1).1 (gM p.2).1]
    rfl
  have aE : (∫ x, A x ∂μ) = ∫ s, f s ∂ν := integral_integral_swap fI
  have bE : (∫ x, B x ∂μ) = ∫ t, g t ∂ρ := integral_integral_swap gI
  have abE : (∫ x, (A * B) x ∂μ) = ∫ p, ∫ x, J (x, p) ∂μ ∂(ν.prod ρ) := by
    calc
      _ = ∫ x, ∫ p, J (x, p) ∂(ν.prod ρ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        exact (integral_prod_mul (μ := ν) (ν := ρ) (F x) (G x)).symm
      _ = _ := integral_integral_swap jI
  have fgI : Integrable (fun p : S × T => f p.1 * g p.2) (ν.prod ρ) :=
    fI.integral_prod_right.mul_prod gI.integral_prod_right
  change MemLp A 2 μ ∧ MemLp B 2 μ ∧ cov[A, B;μ] = _
  refine ⟨hA, hB, ?_⟩
  rw [covariance_eq_sub hA hB]
  simp_rw [eJ]
  rw [integral_sub jI.integral_prod_right fgI, abE, aE, bE, integral_prod_mul f g]

end C173.SpringBridge
