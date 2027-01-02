/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Systems.DTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.CTLTIProperties
public import LeanPool.SignalProcessingLib.Systems.DifferenceEquations
public import LeanPool.SignalProcessingLib.Systems.DifferentialEquations
public import LeanPool.SignalProcessingLib.Signals.SingularityFunctions

/-!
# Chapter 2 applications

Selected worked applications and structural contrasts from Chapter 2 of
Oppenheim, Willsky and Nawab, second edition.
-/

@[expose] public section

namespace SignalProcessingLib.Books.Oppenheim.Chapter02

open Real MeasureTheory

/-- Well-defined convolution on all bounded measurable inputs holds for a causal
exponential iff its decay rate is strictly positive. -/
theorem damped_exponential_conv_bibo_iff (a : ℝ) :
    (∀ x : CTSignal ℝ, Measurable x → AmplitudeBounded x →
      ∃ y, HasCTConv x (rightExponential a) y) ↔ 0 < a := by
  constructor
  · intro h
    refine (integrable_rightExponential_iff a).mp ?_
    refine integrable_of_hasCTConv_bounded ?_ h
    have hind : rightExponential a = (Set.Ici 0).indicator (fun t => exp (-a * t)) := by
      funext t
      by_cases ht : 0 ≤ t <;> simp [rightExponential, Set.indicator, ht]
    rw [hind]
    exact (Continuous.measurable (by fun_prop)).indicator measurableSet_Ici
  · intro ha x mx ⟨B, hB, hx⟩
    exact ⟨_, (hasCTConv_of_bounded_integrable hB mx.aestronglyMeasurable hx
      ((integrable_rightExponential_iff a).2 ha)).1⟩

/-- Well-defined convolution on all bounded discrete inputs holds for a causal
geometric sequence iff `|r| < 1`. -/
theorem geometric_conv_bibo_iff (r : ℝ) :
    (∀ x : DTSignal ℝ, AmplitudeBounded x → ∃ y, HasDTConv x (rightGeometric r) y) ↔
      |r| < 1 := by
  constructor
  · intro h
    exact (summable_rightGeometric_iff r).mp (summable_of_hasDTConv_bounded h)
  · intro hr x ⟨B, hB, hx⟩
    exact ⟨_, (hasDTConv_of_bounded_summable hB hx
      ((summable_rightGeometric_iff r).2 hr)).1⟩

/-- The first difference and accumulator are mutual convolution inverses, yet the
accumulator fails `ℓ¹` summability. -/
theorem difference_accumulation_contrast :
    HasDTConv ((dtImpulse : DTSignal ℝ) - shift 1 (dtImpulse : DTSignal ℝ)) dtStep dtImpulse ∧
      ¬ Summable (fun n => ‖(dtStep n : ℝ)‖) :=
  ⟨hasDTConv_firstDiff_step, not_summable_dtStep⟩

/-- A decaying first-order recursive filter is BIBO stable and inverts the
corresponding two-tap difference operator. -/
theorem firstOrder_stable_inverse :
    HasDTConv ((dtImpulse : DTSignal ℝ) - (1 / 2 : ℝ) • shift 1 (dtImpulse : DTSignal ℝ))
      (rightGeometric (1 / 2)) dtImpulse ∧
      BIBOStable (dtConvSystem (rightGeometric (1 / 2))) :=
  ⟨hasDTConv_firstOrder_inverse (1 / 2),
    biboStable_dtConvSystem ((summable_rightGeometric_iff (1 / 2)).2 (by norm_num))⟩

/-- A repeated root of a 2nd-order discrete characteristic polynomial generates two
homogeneous solutions `r ^ n` and `n * r ^ n`. -/
theorem dt_repeated_root_pair {r : ℝ} (hr : r ≠ 0) (b : ℕ → ℝ) :
    let a : ℕ → ℝ := fun k =>
    if k = 0 then 1 else if k = 1 then -2 * r else if k = 2 then r ^ 2 else 0
    DifferenceEq 2 0 a b 0 (fun n : ℤ => r ^ n) ∧
      DifferenceEq 2 0 a b 0 (fun n : ℤ => (n : ℝ) * r ^ n) := by
  intro a
  have hchar : a 0 * r ^ 2 + a 1 * r + a 2 = 0 := by simp [a]; ring
  have hderiv : 2 * a 0 * r + a 1 = 0 := by simp [a]
  exact ⟨differenceEq_secondOrder_root a b hr hchar,
    differenceEq_secondOrder_repeated_root a b hr hchar hderiv⟩

/-- A repeated root of a 2nd-order continuous characteristic polynomial generates
both `exp (s * t)` and `t * exp (s * t)`. -/
theorem ct_repeated_root_pair (s : ℝ) {M : ℕ} (b : ℕ → ℝ) :
    let a : ℕ → ℝ := fun k =>
    if k = 0 then s ^ 2 else if k = 1 then -2 * s else if k = 2 then 1 else 0
    DifferentialEq 2 M a b 0 (fun t => exp (s * t)) ∧
      DifferentialEq 2 M a b 0 (fun t => t * exp (s * t)) := by
  intro a
  have hchar0 : ∑ k ∈ Finset.range (2 + 1), a k * s ^ k = 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a]
    norm_num
    ring
  have hchar : a 0 + a 1 * s + a 2 * s ^ 2 = 0 := by simp [a]; ring
  have hderiv : a 1 + 2 * a 2 * s = 0 := by simp [a]
  exact ⟨differentialEq_exp_root a b s hchar0,
    differentialEq_secondOrder_repeated_root a b s hchar hderiv⟩

/-- Cascading two stable geometric filters is associative on bounded inputs. -/
theorem geometric_cascade_assoc {r₁ r₂ : ℝ} (h₁ : |r₁| < 1) (h₂ : |r₂| < 1)
    {x : DTSignal ℝ} (hx : AmplitudeBounded x) :
    dtConv (dtConv x (rightGeometric r₁)) (rightGeometric r₂) =
      dtConv x (dtConv (rightGeometric r₁) (rightGeometric r₂)) := by
  obtain ⟨B, hB, hxb⟩ := hx
  exact dtConv_assoc_of_bounded_summable hB hxb
    ((summable_rightGeometric_iff r₁).2 h₁) ((summable_rightGeometric_iff r₂).2 h₂)

/-- Cascading two decaying continuous exponentials is associative on bounded measurable inputs. -/
theorem exponential_cascade_assoc {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : CTSignal ℝ} (mx : AEStronglyMeasurable x volume) (hx : AmplitudeBounded x) :
    ctConv (ctConv x (rightExponential a)) (rightExponential b) =
      ctConv x (ctConv (rightExponential a) (rightExponential b)) := by
  obtain ⟨B, hB, hxb⟩ := hx
  exact ctConv_assoc_of_bounded_integrable hB mx hxb
    ((integrable_rightExponential_iff a).2 ha) ((integrable_rightExponential_iff b).2 hb)

end SignalProcessingLib.Books.Oppenheim.Chapter02
