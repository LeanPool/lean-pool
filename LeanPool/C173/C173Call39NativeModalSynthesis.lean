/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeHarmonicModeLaw
public import LeanPool.C173.C173NativeConditionalWick
import Mathlib.Tactic.Ring

/-! # Physical covariance of finite modal sums

Replay candidate: the pinned native imports must be available. This does
not introduce a second stochastic model; the sums use exactly the Gibbs-started
native state. See NATIVE_REPLAY.log for current replay scope.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal BigOperators

namespace C173.Call39

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable [Fintype E] [DecidableEq E] {P : Measure Ω} [IsProbabilityMeasure P]

omit [DecidableEq ι] in
/-- Bilinear covariance of finite sums of native orthonormal modes at two
physical times. Rates are allowed to repeat; the Gram input, not distinct
rates, kills off-diagonal terms. The coefficients are chosen by the caller
(e.g. eigenvector coordinates multiplied by powers of the physical rates). -/
theorem native_spectral_sum_covariance
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (v : E → ι → ℝ) (rate : E → ℝ)
    (hEig : ∀ i, K *ᵥ v i = rate i • v i) (hRate : ∀ i, 0 < rate i)
    (hGram : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0)
    (l r : E → ℝ) {s t : ℝ}
    (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    cov[fun w ↦ ∑ i, l i * Call27.linearMode (v i) (path.state s w),
      fun w ↦ ∑ j, r j * Call27.linearMode (v j) (path.state t w); P] =
      ∑ i, l i * (r i * ((T / rate i) * Real.exp (-rate i * |t - s|))) := by
  classical
  let X (i : E) (w : Ω) := Call27.linearMode (v i) (path.state s w)
  let Y (i : E) (w : Ω) := Call27.linearMode (v i) (path.state t w)
  have hXL (i : E) : MemLp (X i) 2 P :=
    ((native_harmonic_linear_block K hK hT path hind hH v (fun _ ↦ s) (fun _ ↦ hs)).eval
      i).memLp_two
  have hYL (i : E) : MemLp (Y i) 2 P :=
    ((native_harmonic_linear_block K hK hT path hind hH v (fun _ ↦ t) (fun _ ↦ ht)).eval
      i).memLp_two
  let date (j : Bool × E) := if j.1 then s else t
  have hd (j : Bool × E) : date j ∈ Icc 0 (H : ℝ) := by
    obtain ⟨b, i⟩ := j
    cases b <;> simp [date, hs, ht]
  have hC (i j : E) : cov[X i, Y j; P] =
      (T / rate j) * (if i = j then 1 else 0) * Real.exp (-rate j * |t - s|) := by
    have hc := native_harmonic_mode_covariance_eval K hK hT path hind hH
      (fun k : Bool × E ↦ v k.2) (fun k ↦ rate k.2) date
      (fun k ↦ hEig k.2) (fun k ↦ hRate k.2) hd (true, i) (false, j)
    simpa only [X, Y, date, harmonicModeCovariance, hGram, ite_true, Bool.false_eq_true,
      ite_false] using hc
  change cov[fun w ↦ ∑ i, l i * X i w, fun w ↦ ∑ j, r j * Y j w; P] = _
  rw [covariance_fun_sum_fun_sum
    (fun i ↦ (hXL i).const_mul (l i)) (fun j ↦ (hYL j).const_mul (r j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hC]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end C173.Call39
