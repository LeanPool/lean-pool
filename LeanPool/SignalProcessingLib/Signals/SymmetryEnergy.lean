/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Symmetry
public import LeanPool.SignalProcessingLib.Signals.EnergyTransforms
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Cancellation and energy of symmetric components

Odd signals cancel in symmetric sums. The parallelogram law also splits energy
into contributions from the even and odd parts, for both real and complex values.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

variable {K : Type*} [RCLike K]

theorem odd_sum_zero {f : DTSignal K} {s : K} (hf : Function.Odd f) (hs : HasSum f s) :
    s = 0 := by
  have h : HasSum (fun n => f (-n)) s := (Equiv.neg ℤ).hasSum_iff.mpr hs
  have heq : (fun n => f (-n)) = fun n => -f n := funext hf
  rw [heq] at h
  have he : s = -s := h.unique hs.neg
  have hz : 2 * s = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact he
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem odd_integral_zero {f : CTSignal K} (hf : Function.Odd f) (_hi : Integrable f) :
    (∫ t, f t) = 0 := by
  have he := Measure.integral_comp_mul_left f (-1)
  have heq (t : ℝ) : f (-t) = -f t := hf t
  simp only [neg_one_mul, heq, integral_neg, inv_neg, inv_one, abs_neg, abs_one, one_smul] at he
  have hz : 2 * (∫ t, f t) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact he.symm
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem even_odd_product {T : Type*} [Neg T] {f g : Signal T K}
    (hf : Function.Even f) (hg : Function.Odd g) : Function.Odd (f * g) := by
  intro t
  rw [Pi.mul_apply, Pi.mul_apply, hf t, hg t, mul_neg]

theorem symmetric_energy_identity {T : Type*} [InvolutiveNeg T] (x : Signal T K) (t : T) :
    ‖evenPart x t‖ ^ 2 + ‖oddPart x t‖ ^ 2 = (‖x t‖ ^ 2 + ‖x (-t)‖ ^ 2) / 2 := by
  have ht : ‖(2 : K)‖ = 2 := by simp
  rw [evenPart, oddPart, norm_div, norm_div, ht, div_pow, div_pow, ← add_div,
    parallelogram_law_with_norm ℝ]
  ring

theorem HasDTEnergy.split_even_odd {x : DTSignal K} {E : ℝ} (h : HasDTEnergy x E) :
    ∃ A B, HasDTEnergy (evenPart x) A ∧ HasDTEnergy (oddPart x) B ∧ A + B = E := by
  have hs : HasSum (fun n => ‖x n‖ ^ 2) E := h
  have hr : HasSum (fun n => ‖x (-n)‖ ^ 2) E := h.reflected
  have he : HasSum (fun n => ‖evenPart x n‖ ^ 2 + ‖oddPart x n‖ ^ 2) E := by
    simp only [symmetric_energy_identity]
    simpa using (hs.add hr).div_const 2
  have ha := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖evenPart x n‖)
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)) he.summable
  have hb := Summable.of_nonneg_of_le (fun n => sq_nonneg ‖oddPart x n‖)
    (fun _ => le_add_of_nonneg_left (sq_nonneg _)) he.summable
  exact ⟨_, _, ha.hasSum, hb.hasSum, (ha.hasSum.add hb.hasSum).unique he⟩

/-- In continuous time measurability of the signal is explicit. Measurability
of its squared norm alone need not determine the phase. -/
theorem HasCTEnergy.split_even_odd [MeasurableSpace K] [BorelSpace K]
    {x : CTSignal K} {E : ℝ} (h : HasCTEnergy x E) (hx : Measurable x) :
    ∃ A B, HasCTEnergy (evenPart x) A ∧ HasCTEnergy (oddPart x) B ∧ A + B = E := by
  let a := fun t => ‖evenPart x t‖ ^ 2
  let b := fun t => ‖oddPart x t‖ ^ 2
  have he : (fun t => a t + b t) = fun t => (‖x t‖ ^ 2 + ‖reflect x t‖ ^ 2) / 2 :=
    funext (symmetric_energy_identity x)
  have hi : Integrable (fun t => a t + b t) := by
    rw [he]
    exact (h.1.add h.reflected.1).div_const _
  have ha : Integrable a := by
    apply hi.mono'
    · exact (((hx.add (hx.comp measurable_neg)).div_const 2).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ a t from sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hb : Integrable b := by
    apply hi.mono'
    · exact (((hx.sub (hx.comp measurable_neg)).div_const 2).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b t from sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨_, _, ⟨ha, rfl⟩, ⟨hb, rfl⟩, ?_⟩
  change (∫ t, a t) + (∫ t, b t) = E
  rw [← integral_add ha hb, he, integral_div, integral_add h.1 h.reflected.1, h.2, h.reflected.2]
  ring

end SignalProcessingLib
