/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.DTFourierTransformProperties
public import LeanPool.SignalProcessingLib.Systems.DifferenceEquations

/-!
# Frequency Response of LTI Difference Equations (Oppenheim § 5.8)

This module connects linear constant-coefficient difference equations to their
discrete-time Fourier transforms and `2π`-periodic rational frequency responses
`H(e^{jΩ}) = B(e^{jΩ}) / A(e^{jΩ})`, verifies the complex-exponential
eigenfunction property directly on difference equations, and analyzes standard
first-order IIR, second-order digital resonator, and FIR moving-average models.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SignalProcessingLib

/-! ## Difference-Equation Polynomials and Lifting -/

/-- Evaluation of a discrete-time difference-operator polynomial
`∑_{k=0}^K c_k e^{-j Ω k}`. -/
noncomputable def dtPolyEvalExp (K : ℕ) (c : ℕ → ℂ) (Ω : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), c k * dtTone (-Ω) (k : ℤ)

/-- Rational `2π`-periodic frequency response `H(e^{jΩ}) = B(e^{jΩ}) / A(e^{jΩ})`
of a constant-coefficient difference equation (Oppenheim eq. 5.56). -/
noncomputable def differenceFreqResponse (N M : ℕ) (a b : ℕ → ℂ) (Ω : ℝ) : ℂ :=
  dtPolyEvalExp M b Ω / dtPolyEvalExp N a Ω

lemma dtTone_shift_two_pi (Ω : ℝ) (k : ℤ) :
    dtTone (-(Ω + 2 * Real.pi)) k = dtTone (-Ω) k := by
  simp only [dtTone, ctTone]
  have hexc :
      (((-(Ω + 2 * Real.pi) * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((-Ω * (k : ℝ) : ℝ) : ℂ) * Complex.I +
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `dtPolyEvalExp K c` is `2π`-periodic in `Ω`. -/
theorem dtPolyEvalExp_periodic (K : ℕ) (c : ℕ → ℂ) :
    Function.Periodic (dtPolyEvalExp K c) (2 * Real.pi) := by
  intro Ω
  unfold dtPolyEvalExp
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dtTone_shift_two_pi]

/-- `differenceFreqResponse N M a b` is `2π`-periodic in `Ω`. -/
theorem differenceFreqResponse_periodic (N M : ℕ) (a b : ℕ → ℂ) :
    Function.Periodic (differenceFreqResponse N M a b) (2 * Real.pi) := by
  intro Ω
  unfold differenceFreqResponse
  rw [dtPolyEvalExp_periodic M b Ω, dtPolyEvalExp_periodic N a Ω]

/-- Lifting a real-coefficient, real-signal `DifferenceEq` to `ℂ`. -/
theorem DifferenceEq.toComplex {N M : ℕ} {a b : ℕ → ℝ} {x y : DTSignal ℝ}
    (h : DifferenceEq N M a b x y) :
    DifferenceEq N M (fun k => (a k : ℂ)) (fun k => (b k : ℂ))
      (fun n => (x n : ℂ)) (fun n => (y n : ℂ)) := by
  intro n
  have hn := congrArg Complex.ofReal (h n)
  push_cast at hn
  exact hn

/-! ## DTFT of Difference Equations and Eigenfunction Solutions -/

private theorem dtFourierTransform_poly_shift (K : ℕ) (c : ℕ → ℂ) {z : DTSignal ℂ}
    (hz : Summable (fun n : ℤ => ‖z n‖)) (Ω : ℝ) :
    dtFourierTransform (fun n => ∑ k ∈ Finset.range (K + 1), c k * z (n - (k : ℤ))) Ω =
      dtPolyEvalExp K c Ω * dtFourierTransform z Ω := by
  rw [dtFourierTransform_finset_sum]
  · unfold dtPolyEvalExp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz_shift : Summable (fun n : ℤ => ‖shift (k : ℤ) z n‖) := by
      change Summable (fun n : ℤ => ‖z (n - (k : ℤ))‖)
      exact (Equiv.subRight (k : ℤ)).summable_iff.mpr hz
    have h1 := dtFourierTransform_smul (c k) (shift (k : ℤ) z) Ω
    have h2 := dtFourierTransform_shift hz (k : ℤ) Ω
    change dtFourierTransform (fun n => c k * shift (k : ℤ) z n) Ω = _
    rw [h1, h2]
    ring
  · intro k _
    have hz_shift : Summable (fun n : ℤ => ‖z (n - (k : ℤ))‖) :=
      (Equiv.subRight (k : ℤ)).summable_iff.mpr hz
    simpa [norm_mul] using hz_shift.mul_left ‖c k‖

/-- Frequency-response theorem for complex constant-coefficient difference
equations (Oppenheim § 5.8, eq. 5.56): `Y(e^{jΩ}) = H(e^{jΩ}) X(e^{jΩ})`
wherever `A(e^{jΩ}) ≠ 0`. -/
theorem dtFourierTransform_differenceEq {N M : ℕ} {a b : ℕ → ℂ} {x y : DTSignal ℂ}
    (hde : DifferenceEq N M a b x y)
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖))
    {Ω : ℝ} (hdenom : dtPolyEvalExp N a Ω ≠ 0) :
    dtFourierTransform y Ω =
      differenceFreqResponse N M a b Ω * dtFourierTransform x Ω := by
  have heq :
      (fun n : ℤ => ∑ k ∈ Finset.range (N + 1), a k * y (n - (k : ℤ))) =
        fun n : ℤ => ∑ k ∈ Finset.range (M + 1), b k * x (n - (k : ℤ)) :=
    funext hde
  have hft := congrArg (fun z => dtFourierTransform z Ω) heq
  rw [dtFourierTransform_poly_shift N a hy Ω, dtFourierTransform_poly_shift M b hx Ω] at hft
  unfold differenceFreqResponse
  rw [div_mul_eq_mul_div, eq_div_iff hdenom, mul_comm, hft]

/-- Real-signal corollary of `dtFourierTransform_differenceEq`. -/
theorem dtFourierTransform_differenceEq_real {N M : ℕ} {a b : ℕ → ℝ} {x y : DTSignal ℝ}
    (hde : DifferenceEq N M a b x y)
    (hx : Summable (fun n : ℤ => ‖x n‖)) (hy : Summable (fun n : ℤ => ‖y n‖))
    {Ω : ℝ} (hdenom : dtPolyEvalExp N (fun k => (a k : ℂ)) Ω ≠ 0) :
    dtFourierTransform (fun n => (y n : ℂ)) Ω =
      differenceFreqResponse N M (fun k => (a k : ℂ)) (fun k => (b k : ℂ)) Ω *
        dtFourierTransform (fun n => (x n : ℂ)) Ω := by
  refine dtFourierTransform_differenceEq hde.toComplex ?_ ?_ hdenom
  · simpa using hx
  · simpa using hy

private lemma dtTone_sub (Ω : ℝ) (n k : ℤ) :
    dtTone Ω (n - k) = dtTone (-Ω) k * dtTone Ω n := by
  simp only [dtTone, ctTone, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Steady-state complex-exponential eigenfunction property on difference
equations: whenever `A(e^{jΩ}) ≠ 0`, `y[n] = H(e^{jΩ}) e^{j Ω n}` solves the
difference equation driven by `e^{j Ω n}`. -/
theorem differenceEq_dtTone_eigenfunction {N M : ℕ} (a b : ℕ → ℂ) {Ω : ℝ}
    (hdenom : dtPolyEvalExp N a Ω ≠ 0) :
    DifferenceEq N M a b (dtTone Ω)
      (fun n => differenceFreqResponse N M a b Ω * dtTone Ω n) := by
  intro n
  have hlhs :
      (∑ k ∈ Finset.range (N + 1),
          a k * (differenceFreqResponse N M a b Ω * dtTone Ω (n - (k : ℤ)))) =
        differenceFreqResponse N M a b Ω * dtPolyEvalExp N a Ω * dtTone Ω n := by
    unfold dtPolyEvalExp
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dtTone_sub]
    ring
  have hrhs :
      (∑ k ∈ Finset.range (M + 1), b k * dtTone Ω (n - (k : ℤ))) =
        dtPolyEvalExp M b Ω * dtTone Ω n := by
    unfold dtPolyEvalExp
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dtTone_sub]
    ring
  rw [hlhs, hrhs]
  unfold differenceFreqResponse
  rw [div_mul_cancel₀ _ hdenom]

/-! ## Concrete First-Order, Second-Order Resonator, and FIR Models -/

/-- Denominator coefficients for the causal first-order IIR system
`y[n] - r y[n - 1] = x[n]`. -/
def dtFirstOrderCoeffA (r : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => -(r : ℂ)
  | _ => 0

/-- Numerator coefficients for `y[n] - r y[n - 1] = x[n]`. -/
def dtFirstOrderCoeffB : ℕ → ℂ
  | 0 => 1
  | _ => 0

theorem dtPolyEvalExp_firstOrder_eq (r Ω : ℝ) :
    dtPolyEvalExp 1 (dtFirstOrderCoeffA r) Ω = 1 - (r : ℂ) * dtTone (-Ω) 1 := by
  unfold dtPolyEvalExp
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [dtFirstOrderCoeffA, Nat.cast_zero, dtTone, ctTone_zero, mul_one,
    Int.cast_zero, Nat.cast_one]
  ring

theorem dtPolyEvalExp_firstOrder_ne_zero {r : ℝ} (hr : |r| < 1) (Ω : ℝ) :
    dtPolyEvalExp 1 (dtFirstOrderCoeffA r) Ω ≠ 0 := by
  rw [dtPolyEvalExp_firstOrder_eq]
  intro h0
  have h1 : (1 : ℂ) = (r : ℂ) * dtTone (-Ω) 1 := sub_eq_zero.mp h0
  have hn := congrArg norm h1
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one] at hn
  linarith

theorem differenceFreqResponse_firstOrder (r Ω : ℝ) :
    differenceFreqResponse 1 0 (dtFirstOrderCoeffA r) dtFirstOrderCoeffB Ω =
      1 / (1 - (r : ℂ) * dtTone (-Ω) 1) := by
  unfold differenceFreqResponse
  rw [dtPolyEvalExp_firstOrder_eq]
  simp [dtPolyEvalExp, dtFirstOrderCoeffB, dtTone, ctTone_zero]

/-- Denominator coefficients for the second-order digital resonator
`y[n] - 2 r cos θ y[n - 1] + r² y[n - 2] = x[n]`. -/
noncomputable def dtSecondOrderCoeffA (r θ : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => -((2 * r * Real.cos θ : ℝ) : ℂ)
  | 2 => ((r ^ 2 : ℝ) : ℂ)
  | _ => 0

/-- Numerator coefficients for the canonical second-order digital resonator. -/
def dtSecondOrderCoeffB : ℕ → ℂ
  | 0 => 1
  | _ => 0

/-- Conjugate-pole factorization of the second-order digital resonator
denominator polynomial `1 - 2r cos θ e^{-jΩ} + r² e^{-2jΩ}`. -/
theorem dtPolyEvalExp_secondOrder_eq (r θ Ω : ℝ) :
    dtPolyEvalExp 2 (dtSecondOrderCoeffA r θ) Ω =
      (1 - (r : ℂ) * dtTone (θ - Ω) 1) * (1 - (r : ℂ) * dtTone (-(θ + Ω)) 1) := by
  unfold dtPolyEvalExp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [dtSecondOrderCoeffA, Nat.cast_zero, Int.cast_zero, dtTone, ctTone_zero,
    mul_one, Nat.cast_one, Nat.cast_ofNat]
  have hcos : ctTone θ ((1 : ℤ) : ℝ) + ctTone (-θ) ((1 : ℤ) : ℝ) =
      (2 : ℂ) * (Real.cos θ : ℂ) := by
    have hc : ((Real.cos θ : ℝ) : ℂ) = Complex.cos (θ : ℂ) := by simp
    rw [hc, Complex.cos]
    simp only [ctTone]
    push_cast
    field_simp
  have hp1 : ctTone (-Ω) ((1 : ℤ) : ℝ) * (ctTone θ ((1 : ℤ) : ℝ) + ctTone (-θ) ((1 : ℤ) : ℝ)) =
      ctTone (θ - Ω) ((1 : ℤ) : ℝ) + ctTone (-(θ + Ω)) ((1 : ℤ) : ℝ) := by
    rw [mul_add]
    congr 1 <;> simp only [ctTone, ← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring
  have hp2 : ctTone (θ - Ω) ((1 : ℤ) : ℝ) * ctTone (-(θ + Ω)) ((1 : ℤ) : ℝ) =
      ctTone (-Ω) ((2 : ℤ) : ℝ) := by
    simp only [ctTone, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc
      1 + -↑(2 * r * Real.cos θ) * ctTone (-Ω) ((1 : ℤ) : ℝ) +
          ↑(r ^ 2) * ctTone (-Ω) ((2 : ℤ) : ℝ)
        = 1 - (r : ℂ) * (ctTone (-Ω) ((1 : ℤ) : ℝ) * (2 * (Real.cos θ : ℂ))) +
            (r : ℂ) ^ 2 * ctTone (-Ω) ((2 : ℤ) : ℝ) := by push_cast; ring
    _ = 1 - (r : ℂ) * (ctTone (θ - Ω) ((1 : ℤ) : ℝ) + ctTone (-(θ + Ω)) ((1 : ℤ) : ℝ)) +
          (r : ℂ) ^ 2 * (ctTone (θ - Ω) ((1 : ℤ) : ℝ) * ctTone (-(θ + Ω)) ((1 : ℤ) : ℝ)) := by
          rw [← hcos, hp1, hp2]
    _ = (1 - (r : ℂ) * ctTone (θ - Ω) ((1 : ℤ) : ℝ)) *
          (1 - (r : ℂ) * ctTone (-(θ + Ω)) ((1 : ℤ) : ℝ)) := by ring

theorem dtPolyEvalExp_secondOrder_ne_zero {r : ℝ} (hr : |r| < 1) (θ Ω : ℝ) :
    dtPolyEvalExp 2 (dtSecondOrderCoeffA r θ) Ω ≠ 0 := by
  rw [dtPolyEvalExp_secondOrder_eq]
  have hf1 : 1 - (r : ℂ) * dtTone (θ - Ω) 1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = (r : ℂ) * dtTone (θ - Ω) 1 := sub_eq_zero.mp h0
    have hn := congrArg norm h1
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one] at hn
    linarith
  have hf2 : 1 - (r : ℂ) * dtTone (-(θ + Ω)) 1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = (r : ℂ) * dtTone (-(θ + Ω)) 1 := sub_eq_zero.mp h0
    have hn := congrArg norm h1
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, dtTone_norm, mul_one] at hn
    linarith
  exact mul_ne_zero hf1 hf2

theorem differenceFreqResponse_secondOrder (r θ Ω : ℝ) :
    differenceFreqResponse 2 0 (dtSecondOrderCoeffA r θ) dtSecondOrderCoeffB Ω =
      1 / ((1 - (r : ℂ) * dtTone (θ - Ω) 1) * (1 - (r : ℂ) * dtTone (-(θ + Ω)) 1)) := by
  unfold differenceFreqResponse
  rw [dtPolyEvalExp_secondOrder_eq]
  simp [dtPolyEvalExp, dtSecondOrderCoeffB, dtTone, ctTone_zero]

/-- Coefficients for the `M`-point FIR moving-average filter
`y[n] = (1 / M) ∑_{k=0}^{M-1} x[n - k]`. -/
def dtMovingAvgCoeffA : ℕ → ℂ
  | 0 => 1
  | _ => 0

/-- Constant numerator coefficients for an `M`-point moving-average filter. -/
noncomputable def dtMovingAvgCoeffB (M : ℕ) : ℕ → ℂ :=
  fun _ => ((1 / (M : ℝ) : ℝ) : ℂ)

theorem differenceFreqResponse_movingAvg {M : ℕ} (hM : 0 < M) (Ω : ℝ) :
    differenceFreqResponse 0 (M - 1) dtMovingAvgCoeffA (dtMovingAvgCoeffB M) Ω =
      dtFreqResponse (dtMovingAvgImpulse M) Ω := by
  rw [dtFreqResponse_movingAvg hM Ω]
  unfold differenceFreqResponse
  have hden : dtPolyEvalExp 0 dtMovingAvgCoeffA Ω = 1 := by
    simp [dtPolyEvalExp, dtMovingAvgCoeffA, dtTone, ctTone_zero]
  rw [hden, div_one]
  unfold dtPolyEvalExp dtMovingAvgCoeffB
  have hlen : M - 1 + 1 = M := Nat.sub_add_cancel hM
  rw [hlen, ← Finset.mul_sum]

end SignalProcessingLib
