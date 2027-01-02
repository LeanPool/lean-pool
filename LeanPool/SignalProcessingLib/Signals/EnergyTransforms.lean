/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Energy
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Changing time and amplitude in energy calculations

Continuous time uses the absolute Jacobian. A bijection on the integers instead
preserves counting measure. The zero time scale is deliberately excluded from
the continuous-time change of variables.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter

variable {V : Type*} [Norm V] {u : DTSignal V} {x : CTSignal V} {E F P Q : ℝ}

theorem HasDTEnergy.unique (h : HasDTEnergy u E) (h' : HasDTEnergy u F) : E = F :=
  HasSum.unique h h'

theorem HasCTEnergy.unique (h : HasCTEnergy x E) (h' : HasCTEnergy x F) : E = F :=
  h.2.symm.trans h'.2

theorem HasDTPower.unique (h : HasDTPower u P) (h' : HasDTPower u Q) : P = Q :=
  tendsto_nhds_unique h h'

theorem HasCTPower.unique (h : HasCTPower x P) (h' : HasCTPower x Q) : P = Q :=
  tendsto_nhds_unique h.2 h'.2

theorem HasDTEnergy.reindex (h : HasDTEnergy u E) (e : ℤ ≃ ℤ) :
    HasDTEnergy (u ∘ e) E :=
  (e.hasSum_iff (f := fun n => ‖u n‖ ^ 2)).mpr h

theorem HasDTEnergy.shifted (h : HasDTEnergy u E) (d : ℤ) : HasDTEnergy (shift d u) E :=
  h.reindex (Equiv.subRight d)

theorem HasDTEnergy.reflected (h : HasDTEnergy u E) : HasDTEnergy (reflect u) E :=
  h.reindex (Equiv.neg ℤ)

theorem HasCTEnergy.affine (h : HasCTEnergy x E) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasCTEnergy (affineTime a b x) (E / |a|) := by
  let f := fun t => ‖x t‖ ^ 2
  have hi : Integrable f := h.1
  have he : (∫ t, f t) = E := h.2
  refine ⟨(integrable_comp_mul_left_iff (fun t => f (t + b)) ha).mpr
    (hi.comp_add_right b), ?_⟩
  change (∫ t : ℝ, f (a * t + b)) = _
  rw [Measure.integral_comp_mul_left (fun t => f (t + b)) a, integral_add_right_eq_self f,
    he, smul_eq_mul, abs_inv, div_eq_mul_inv, mul_comm]

theorem HasCTEnergy.shifted (h : HasCTEnergy x E) (d : ℝ) : HasCTEnergy (shift d x) E := by
  have he : affineTime 1 (-d) x = shift d x := by
    funext t
    simp [affineTime, shift, sub_eq_add_neg]
  simpa [he] using h.affine one_ne_zero (-d)

theorem HasCTEnergy.reflected (h : HasCTEnergy x E) : HasCTEnergy (reflect x) E := by
  have he : affineTime (-1) 0 x = reflect x := by
    funext t
    simp [affineTime, reflect]
  simpa [he] using h.affine (by norm_num : (-1 : ℝ) ≠ 0) 0

variable {K : Type*} [NormedField K] {z : DTSignal K} {w : CTSignal K}

theorem HasDTEnergy.scaled (h : HasDTEnergy z E) (a : K) :
    HasDTEnergy (a • z) (‖a‖ ^ 2 * E) := by
  have hs : HasSum (fun n => ‖z n‖ ^ 2) E := h
  simpa only [HasDTEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow] using
    hs.mul_left (‖a‖ ^ 2)

theorem HasCTEnergy.scaled (h : HasCTEnergy w E) (a : K) :
    HasCTEnergy (a • w) (‖a‖ ^ 2 * E) := by
  simp only [HasCTEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

theorem HasDTPower.scaled (h : HasDTPower z P) (a : K) :
    HasDTPower (a • z) (‖a‖ ^ 2 * P) := by
  unfold HasDTPower at *
  simpa only [dtWindowEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum, mul_div_assoc] using h.const_mul (‖a‖ ^ 2)

theorem HasCTPower.scaled (h : HasCTPower w P) (a : K) :
    HasCTPower (a • w) (‖a‖ ^ 2 * P) := by
  simp only [HasCTPower, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  refine ⟨fun T => (h.1 T).const_mul _, ?_⟩
  simpa only [ctWindowEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    integral_const_mul, mul_div_assoc] using h.2.const_mul (‖a‖ ^ 2)

end SignalProcessingLib
