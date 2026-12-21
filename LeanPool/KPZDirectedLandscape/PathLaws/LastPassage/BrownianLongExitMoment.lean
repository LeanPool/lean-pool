/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ExponentialAgreement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianLowerTailRate
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Brownian long exit moment -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace PathLaws.LastPassage

/-- Brownian tail route, Step 4: the long horizontal exit probability is bounded
by the Gaussian prefix and the two comparison moments. -/
theorem brownian_long_exit_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (X Y F : Ω → ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hpn : Real.sqrt m * n ^ ((2 : ℝ) / 3) ≤ n / 4)
    (hX : HasLaw X (gaussianReal ((1 + 2 * ((1 / 32 : ℝ) *
      ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n))) *
      (Real.sqrt m * n ^ ((2 : ℝ) / 3)))
      (Real.toNNReal (Real.sqrt m * n ^ ((2 : ℝ) / 3)))) μ)
    (hXY : X ⟂ᵢ[μ] Y)
    (hEF : (fun z => X z + Y z) =ᵐ[μ.restrict E] F)
    (hY : Integrable (fun z => Real.exp (((1 / 32 : ℝ) *
      ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) * Y z)) μ)
    (hF : Integrable (fun z => Real.exp (-((1 / 32 : ℝ) *
      ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) * F z)) μ)
    (hYm : (∫ z, Real.exp (((1 / 32 : ℝ) *
      ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) * Y z) ∂μ) ≤
      Real.exp (∫ u in (Real.sqrt (n / (n - Real.sqrt m * n ^ ((2 : ℝ) / 3))) -
        ((1 / 32 : ℝ) * ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) / 2)..
        (Real.sqrt (n / (n - Real.sqrt m * n ^ ((2 : ℝ) / 3))) +
        ((1 / 32 : ℝ) * ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) / 2),
        (n - Real.sqrt m * n ^ ((2 : ℝ) / 3)) * u + n / u))
    (hFm : (∫ z, Real.exp (-((1 / 32 : ℝ) *
      ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)) * F z) ∂μ) ≤
      Real.exp (∫ u in (1 + 2 * ((1 / 32 : ℝ) *
        ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n)))..
        (1 + ((1 / 32 : ℝ) * ((Real.sqrt m * n ^ ((2 : ℝ) / 3)) / n))),
        n * u + n / u)) :
    let p := Real.sqrt m * n ^ ((2 : ℝ) / 3)
    let «λ» := (1 / 32 : ℝ) * (p / n)
    let a := 1 + 2 * «λ»
    let b := 1 + «λ»
    let T := n - p
    let α := Real.sqrt (n / T)
    let ℓ := α - «λ» / 2
    let h := α + «λ» / 2
    IntervalIntegrable (fun u : ℝ => T * u + n / u) volume ℓ h ∧
    IntervalIntegrable (fun u : ℝ => n * u + n / u) volume a b ∧
    μ.real E ≤ Real.exp (-m ^ ((3 : ℝ) / 2) / 512) := by
  refine ⟨(brownian_lower_tail_long_exit_scale_le hm hn hpn).1,
    (brownian_lower_tail_long_exit_scale_le hm hn hpn).2.1, ?_⟩
  let p := Real.sqrt m * n ^ ((2 : ℝ) / 3)
  let t := (1 / 32 : ℝ) * (p / n)
  let a := 1 + 2 * t
  let T := n - p
  let α := Real.sqrt (n / T)
  let L := ∫ u in (α - t / 2)..(α + t / 2), T * u + n / u
  let R := ∫ u in a..(1 + t), n * u + n / u
  have hp : 0 ≤ p := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_of_lt hn) _)
  -- The Gaussian law supplies the prefix exponential moment and its integrability.
  have hXi : Integrable (fun z => Real.exp (t * X z)) μ := by
    exact hX.integrable_comp (integrable_exp_mul_gaussianReal t)
  have hXm : (∫ z, Real.exp (t * X z) ∂μ) =
      Real.exp (t * a * p + t ^ 2 * p / 2) := by
    have hh := mgf_gaussianReal hX t
    change (∫ z, Real.exp (t * X z) ∂μ) = _ at hh
    rw [Real.coe_toNNReal _ hp] at hh
    convert hh using 1; congr 1; ring
  -- Independence gives integrability and factorization of the positive moment.
  have hsum : Integrable (fun z => Real.exp (t * (X z + Y z))) μ := by
    have hi := (hXY.exp_mul t t).integrable_mul hXi hY
    change Integrable (fun z => Real.exp (t * X z) * Real.exp (t * Y z)) μ at hi
    simpa only [Pi.mul_apply, ← Real.exp_add, ← mul_add] using hi
  have hfactor : (∫ z, Real.exp (t * (X z + Y z)) ∂μ) =
      (∫ z, Real.exp (t * X z) ∂μ) * (∫ z, Real.exp (t * Y z) ∂μ) := by
    exact hXY.mgf_add hXi.aestronglyMeasurable hY.aestronglyMeasurable
  -- Agreement on the exit event and the deterministic rate bound finish the estimate.
  have hs := PathLaws.measure_real_sq_le_integral_exp_mul_of_ae_eq μ hE
    (fun z => X z + Y z) F t hEF hsum hF
  have hr := (brownian_lower_tail_long_exit_scale_le hm hn hpn).2.2
  have hb : (μ.real E) ^ 2 ≤ (Real.exp (-m ^ ((3 : ℝ) / 2) / 512)) ^ 2 := by
    calc
      _ ≤ _ := hs
      _ ≤ Real.exp (t * a * p + t ^ 2 * p / 2) * Real.exp L * Real.exp R := by
        rw [hfactor, hXm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hYm (Real.exp_pos _).le) hFm
          (integral_nonneg (fun _ => (Real.exp_pos _).le))
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (t * a * p + t ^ 2 * p / 2 + L + R) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 256 : ℝ) * m ^ ((3 : ℝ) / 2)) := Real.exp_le_exp.mpr hr
      _ = (Real.exp (-m ^ ((3 : ℝ) / 2) / 512)) ^ 2 := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
  nlinarith only [hb, measureReal_nonneg (μ := μ) (s := E),
    Real.exp_pos (-m ^ ((3 : ℝ) / 2) / 512)]

end PathLaws.LastPassage
