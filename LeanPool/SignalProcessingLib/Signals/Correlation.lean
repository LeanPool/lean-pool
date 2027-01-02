/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.EnergyTransforms
public import Mathlib.Tactic.Linarith

/-!
# Cross-correlation of real waveforms

We use `x(u + τ) y(u)`. Thus a delay in the first argument moves the peak to
the right. The relation includes absolute integrability. For measurable waveforms
of finite energy we prove existence and a Cauchy–Schwarz bound at every lag.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

/-- Existence and value of the real, unnormalized cross-correlation at one lag. -/
def HasCorrelation (x y : CTSignal ℝ) (τ r : ℝ) : Prop :=
  Integrable (fun u => x (u + τ) * y u) ∧ (∫ u, x (u + τ) * y u) = r

variable {x y z : CTSignal ℝ} {E F r s τ : ℝ}

theorem HasCorrelation.unique (h : HasCorrelation x y τ r) (g : HasCorrelation x y τ s) :
    r = s := h.2.symm.trans g.2

theorem HasCTEnergy.correlation_zero (h : HasCTEnergy x E) : HasCorrelation x x 0 E := by
  have he : Integrable (fun t => x t ^ 2) ∧ (∫ t, x t ^ 2) = E := by
    simpa only [HasCTEnergy, Real.norm_eq_abs, sq_abs] using h
  simpa only [HasCorrelation, add_zero, sq] using he

theorem HasCorrelation.swap (h : HasCorrelation x y τ r) : HasCorrelation y x (-τ) r := by
  let f := fun u => x (u + τ) * y u
  have hi : Integrable f := h.1
  have he : (fun u => y (u + -τ) * x u) = fun u => f (u + -τ) := by
    funext u
    simp [f, mul_comm]
  rw [HasCorrelation, he, integral_add_right_eq_self]
  exact ⟨hi.comp_add_right _, h.2⟩

theorem HasCorrelation.shift_left (h : HasCorrelation x y τ r) (d : ℝ) :
    HasCorrelation (shift d x) y (τ + d) r := by
  simpa only [HasCorrelation, shift, ← add_assoc, add_sub_cancel_right] using h

theorem HasCorrelation.shift_right (h : HasCorrelation x y τ r) (d : ℝ) :
    HasCorrelation x (shift d y) (τ - d) r := by
  simpa only [neg_add, neg_neg, sub_eq_add_neg] using (h.swap.shift_left d).swap

theorem HasCorrelation.shift_both (h : HasCorrelation x y τ r) (d : ℝ) :
    HasCorrelation (shift d x) (shift d y) τ r := by
  simpa only [add_sub_cancel_right] using (h.shift_left d).shift_right d

theorem HasCorrelation.superposition_left (h : HasCorrelation x y τ r)
    (g : HasCorrelation z y τ s) (a b : ℝ) :
    HasCorrelation (a • x + b • z) y τ (a * r + b * s) := by
  simp only [HasCorrelation, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  have hi := h.1.const_mul a
  have hj := g.1.const_mul b
  exact ⟨hi.add hj, by rw [integral_add hi hj, integral_const_mul, integral_const_mul, h.2, g.2]⟩

theorem HasCorrelation.superposition_right (h : HasCorrelation x y τ r)
    (g : HasCorrelation x z τ s) (a b : ℝ) :
    HasCorrelation x (a • y + b • z) τ (a * r + b * s) := by
  simpa only [neg_neg] using (h.swap.superposition_left g.swap a b).swap

private theorem real_energy_square (h : HasCTEnergy x E) :
    Integrable (fun t => x t ^ 2) ∧ (∫ t, x t ^ 2) = E := by
  simpa only [HasCTEnergy, Real.norm_eq_abs, sq_abs] using h

private theorem translated_energy (h : HasCTEnergy x E) (t : ℝ) :
    HasCTEnergy (fun u => x (u + t)) E := by
  have he : shift (-t) x = fun u => x (u + t) := by funext u; simp [shift]
  rw [← he]
  exact h.shifted _

/-- Finite energies guarantee absolute integrability of the correlation integrand
at every lag. Signal measurability is a separate assumption. -/
theorem correlation_exists (hx : HasCTEnergy x E) (hy : HasCTEnergy y F)
    (mx : Measurable x) (my : Measurable y) (t : ℝ) : ∃ r, HasCorrelation x y t r := by
  have hi := (real_energy_square (translated_energy hx t)).1.add (real_energy_square hy).1
  refine ⟨_, ?_, rfl⟩
  apply hi.mono'
  · exact ((mx.comp (measurable_id.add_const t)).mul my).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (x (u + t) + y u), sq_nonneg (x (u + t) - y u),
      sq_nonneg (x (u + t)), sq_nonneg (y u)]

/-- The squared correlation cannot exceed the product of the two energies.
This statement includes zero energies. -/
theorem HasCorrelation.sq_le (h : HasCorrelation x y τ r)
    (hx : HasCTEnergy x E) (hy : HasCTEnergy y F) : r ^ 2 ≤ E * F := by
  obtain ⟨ix, ex⟩ := real_energy_square (translated_energy hx τ)
  obtain ⟨iy, ey⟩ := real_energy_square hy
  have hF : 0 ≤ F := ey ▸ integral_nonneg (fun t => sq_nonneg (y t))
  have quad (a b : ℝ) : 0 ≤ a ^ 2 * E + 2 * a * b * r + b ^ 2 * F := by
    have hi := ix.const_mul (a ^ 2)
    have hj := h.1.const_mul (2 * a * b)
    have hk := iy.const_mul (b ^ 2)
    have hij : Integrable (fun t => a ^ 2 * x (t + τ) ^ 2 + 2 * a * b * (x (t + τ) * y t)) :=
      hi.add hj
    rw [← ex, ← h.2, ← ey, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi hj, ← integral_add hij hk]
    apply integral_nonneg
    intro t
    change 0 ≤ a ^ 2 * x (t + τ) ^ 2 + 2 * a * b * (x (t + τ) * y t) + b ^ 2 * y t ^ 2
    nlinarith [sq_nonneg (a * x (t + τ) + b * y t)]
  rcases hF.eq_or_lt with he | hf
  · have hh := quad r (-(E + 1))
    rw [← he] at hh ⊢
    nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r)
      (show 0 ≤ E by rw [← ex]; exact integral_nonneg (fun t => sq_nonneg _))]
  · apply le_of_mul_le_mul_left _ hf
    nlinarith [quad F (-r)]

end SignalProcessingLib
