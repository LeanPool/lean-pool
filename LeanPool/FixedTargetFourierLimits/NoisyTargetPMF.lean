/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.PMFFourierRecursion
public import LeanPool.FixedTargetFourierLimits.LocalTargetLog
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Tactic

/-! Noisy TargetPMF for the selected C153 scope. -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace C153.NoisyTargetPMF

private theorem pmf_integral_eq_tsum_mul {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (g : α → ℂ) (hg : Integrable g p.toMeasure) :
    (∫ a, g a ∂p.toMeasure) =
      ∑' a, ((p a).toReal : ℂ) * g a := by
  rw [PMF.integral_eq_tsum p g hg]
  congr 1

/-- The discrete Poisson law of rate `r` represented as a probability mass function. -/
def poissonPMF (r : NNReal) : PMF ℕ :=
  (ProbabilityTheory.poissonMeasure r).toPMF

/-- The law of `k + A - B` for independent Poisson variables `A` and `B` of rate `k * D`. -/
def noisyShiftLaw (D : ℝ) (hD : 0 ≤ D) (k : ℕ) : PMF ℤ :=
  let r : NNReal := ⟨(k : ℝ) * D, mul_nonneg (Nat.cast_nonneg k) hD⟩
  (poissonPMF r).bind (fun a : ℕ =>
    (poissonPMF r).map (fun b : ℕ => (k : ℤ) + (a : ℤ) - (b : ℤ)))

/-- The one-sided Poisson generating function, stated as an integral of the
actual count PMF rather than as an assumed characteristic function. -/
theorem poissonPMF_fourier (r : NNReal) (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂(poissonPMF r).toMeasure) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [poissonPMF, Measure.toPMF_toMeasure]
  rw [ProbabilityTheory.integral_poissonMeasure r]
  calc
    (∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
        (n.factorial : ℝ)) • z ^ n) =
      ∑' n : ℕ, (Complex.exp (-(r : ℂ))) *
        (((r : ℂ) * z) ^ n / (n.factorial : ℂ)) := by
          congr 1
          funext n
          change ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
            (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n = _
          push_cast
          rw [mul_pow]
          ring_nf
    _ = Complex.exp (-(r : ℂ)) *
        ∑' n : ℕ, (((r : ℂ) * z) ^ n / (n.factorial : ℂ)) := by
          rw [← tsum_mul_left]
    _ = Complex.exp (-(r : ℂ)) * Complex.exp ((r : ℂ) * z) := by
          rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
            Complex.exp_eq_exp_ℂ]
    _ = Complex.exp ((r : ℂ) * (z - 1)) := by
          rw [← Complex.exp_add]
          ring_nf

private theorem zpow_shift_difference (z : ℂ) (hz : z ≠ 0) (k a b : ℕ) :
    z ^ ((k : ℤ) + (a : ℤ) - (b : ℤ)) =
      z ^ k * z ^ a * (z⁻¹) ^ b := by
  rw [zpow_sub₀ hz, zpow_add₀ hz]
  simp only [zpow_natCast]
  simp [div_eq_mul_inv, inv_pow]

private theorem poisson_inner_fourier (r : NNReal) (z : ℂ) (hz : z ≠ 0)
    (k a : ℕ) :
    C153.PMFFourierRecursion.pmfFourier
        ((poissonPMF r).map (fun b : ℕ => (k : ℤ) + (a : ℤ) - (b : ℤ))) z =
      z ^ k * z ^ a * Complex.exp ((r : ℂ) * (z⁻¹ - 1)) := by
  rw [C153.PMFFourierRecursion.pmfFourier, C153.PMFFourierRecursion.pmf_map_integral]
  calc
    (∫ b : ℕ, z ^ ((k : ℤ) + (a : ℤ) - (b : ℤ)) ∂(poissonPMF r).toMeasure) =
      ∫ b : ℕ, (z ^ k * z ^ a) * (z⁻¹) ^ b ∂(poissonPMF r).toMeasure := by
        congr 1
        funext b
        exact zpow_shift_difference z hz k a b
    _ = (z ^ k * z ^ a) *
          (∫ b : ℕ, (z⁻¹) ^ b ∂(poissonPMF r).toMeasure) := by
          rw [integral_const_mul]
    _ = _ := by rw [poissonPMF_fourier]

/-- Two independent Poisson counts, with the second subtracted, after a
deterministic integer shift. -/
theorem poisson_difference_fourier (r : NNReal) (z : ℂ)
    (hz : ‖z‖ = 1) (k : ℕ) :
    C153.PMFFourierRecursion.pmfFourier
        ((poissonPMF r).bind (fun a : ℕ =>
          (poissonPMF r).map (fun b : ℕ =>
            (k : ℤ) + (a : ℤ) - (b : ℤ)))) z =
      z ^ k * Complex.exp ((r : ℂ) * (z - 1)) *
        Complex.exp ((r : ℂ) * (z⁻¹ - 1)) := by
  let p := poissonPMF r
  let f : ℕ → PMF ℤ := fun a => p.map
    (fun b : ℕ => (k : ℤ) + (a : ℤ) - (b : ℤ))
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hi : Integrable (fun x : ℤ => z ^ x) (p.bind f).toMeasure := by
    apply C153.PMFFourierRecursion.bounded_integrable
    intro x
    simp [norm_zpow, hz]
  have hplus : (∑' a : ℕ, ((p a).toReal : ℂ) * z ^ a) =
      Complex.exp ((r : ℂ) * (z - 1)) := by
    rw [← pmf_integral_eq_tsum_mul p (fun a : ℕ => z ^ a)
      (C153.PMFFourierRecursion.bounded_integrable p (fun a : ℕ => z ^ a) (by
        intro a
        simp [norm_pow, hz]))]
    exact poissonPMF_fourier r z
  change (∫ x : ℤ, z ^ x ∂(p.bind f).toMeasure) = _
  rw [C153.PMFFourierRecursion.pmf_bind_integral p f (fun x : ℤ => z ^ x) hi]
  have hinner (a : ℕ) :
      (∫ x : ℤ, z ^ x ∂(f a).toMeasure) =
        z ^ k * z ^ a * Complex.exp ((r : ℂ) * (z⁻¹ - 1)) := by
    exact poisson_inner_fourier r z hz0 k a
  simp_rw [hinner]
  calc
    (∑' a : ℕ, ((p a).toReal : ℂ) *
      (z ^ k * z ^ a * Complex.exp ((r : ℂ) * (z⁻¹ - 1)))) =
      (z ^ k * Complex.exp ((r : ℂ) * (z⁻¹ - 1))) *
        (∑' a : ℕ, ((p a).toReal : ℂ) * z ^ a) := by
          rw [← tsum_mul_left]
          congr 1
          funext a
          ring
    _ = _ := by rw [hplus]; ring

/-- The actual one-time displacement law at integer time `k` for the exact
noisy-shift target: a deterministic shift by `k` plus independent positive
and negative Poisson counts of rate `kD`. Its Fourier transform is exactly
the `k`-th power of the selected DRE1 target multiplier. -/
theorem noisyShiftLaw_fourier (D : ℝ) (hD : 0 ≤ D) (k : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    C153.PMFFourierRecursion.pmfFourier (noisyShiftLaw D hD k) z =
      (C153.LocalTargetLog.noisyShiftTarget D z) ^ k := by
  let r : NNReal := ⟨(k : ℝ) * D, mul_nonneg (Nat.cast_nonneg k) hD⟩
  unfold noisyShiftLaw
  change C153.PMFFourierRecursion.pmfFourier
    ((poissonPMF r).bind (fun a : ℕ =>
      (poissonPMF r).map (fun b : ℕ =>
        (k : ℤ) + (a : ℤ) - (b : ℤ)))) z = _
  rw [poisson_difference_fourier r z hz k]
  have hr : (r : ℂ) = (k : ℂ) * (D : ℂ) := by
    change ((((k : ℝ) * D : ℝ) : ℂ)) = (k : ℂ) * (D : ℂ)
    push_cast
    ring
  rw [hr]
  change z ^ k * Complex.exp (((k : ℂ) * (D : ℂ)) * (z - 1)) *
    Complex.exp (((k : ℂ) * (D : ℂ)) * (z⁻¹ - 1)) =
      (z * Complex.exp ((D : ℂ) * (z + z ^ (-1 : ℤ) - 2))) ^ k
  calc
    z ^ k * Complex.exp (((k : ℂ) * (D : ℂ)) * (z - 1)) *
        Complex.exp (((k : ℂ) * (D : ℂ)) * (z⁻¹ - 1)) =
      z ^ k * Complex.exp (((k : ℂ) * (D : ℂ)) * (z - 1) +
        ((k : ℂ) * (D : ℂ)) * (z⁻¹ - 1)) := by
          rw [mul_assoc, ← Complex.exp_add]
    _ = z ^ k * Complex.exp ((k : ℂ) *
        ((D : ℂ) * (z + z⁻¹ - 2))) := by
          congr 1
          ring_nf
    _ = (z * Complex.exp ((D : ℂ) * (z + z ^ (-1 : ℤ) - 2))) ^ k := by
          rw [mul_pow, Complex.exp_natCast_mul]
          simp



end C153.NoisyTargetPMF
