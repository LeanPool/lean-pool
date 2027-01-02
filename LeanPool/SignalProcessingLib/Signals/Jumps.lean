/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.ImpulseLimits

/-!
# Jumps and slopes in piecewise affine signals

A switched affine component adds a jump at its starting point and a constant
slope afterwards. Finite sums allow changes of slope and discontinuities at
any prescribed set of breakpoints. The derivative is specified by its action
on compactly supported, continuously differentiable tests.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory Filter
open scoped Topology

noncomputable section

/-- A function giving the action of the distributional derivative on tests. -/
def HasWeakDerivative (x : CTSignal ℝ) (D : CTSignal ℝ → ℝ) : Prop :=
  ∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    Integrable (fun t => x t * deriv φ t) ∧ -(∫ t, x t * deriv φ t) = D φ

theorem HasWeakDerivative.add {x y : CTSignal ℝ} {D E : CTSignal ℝ → ℝ}
    (hx : HasWeakDerivative x D) (hy : HasWeakDerivative y E) :
    HasWeakDerivative (x + y) (D + E) := by
  intro φ hφ hc
  obtain ⟨hi, he⟩ := hx φ hφ hc
  obtain ⟨hj, hf⟩ := hy φ hφ hc
  simp only [Pi.add_apply, add_mul]
  exact ⟨hi.add hj, by rw [integral_add hi hj, neg_add, he, hf]⟩

theorem HasWeakDerivative.sum {ι : Type*} (s : Finset ι) (x : ι → CTSignal ℝ)
    (D : ι → CTSignal ℝ → ℝ) (h : ∀ i ∈ s, HasWeakDerivative (x i) (D i)) :
    HasWeakDerivative (∑ i ∈ s, x i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasWeakDerivative]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Value `b` at the switch, then slope `m`. Before the switch the value is zero. -/
def switchedLine (a b m : ℝ) : CTSignal ℝ :=
  (Set.Ici a).indicator (fun t => b + m * (t - a))

theorem switchedLine_derivative (a b m : ℝ) :
    HasWeakDerivative (switchedLine a b m)
      (fun φ => b * φ a + m * ∫ t in Set.Ioi a, φ t) := by
  intro φ hφ hc
  let g : ℝ → ℝ := fun t => b + m * (t - a)
  have hd (t : ℝ) : HasDerivAt g m t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).sub_const a).const_mul m).const_add b
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Integrable (g * deriv φ) :=
    (hg.mul (hφ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hj : Integrable ((fun _ : ℝ => m) * φ) :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hzero : Tendsto (g * φ) (𝓝[>] a) (𝓝 (b * φ a)) := by
    have ha : (g * φ) a = b * φ a := by simp [g]
    rw [← ha]
    exact ((hg.mul hφ.continuous).continuousAt).continuousWithinAt
  have hi' : Tendsto (g * φ) atTop (𝓝 0) := by
    have hw : HasCompactSupport (g * φ) := hc.mul_left
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hw
    exact hw.filter_mono atTop_le_cocompact |>.tendsto
  have he := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => hd t) (fun t _ => (hφ.differentiable one_ne_zero t).hasDerivAt)
    hi.integrableOn hj.integrableOn hzero hi'
  have hfun : (fun t => switchedLine a b m t * deriv φ t) =
      (Set.Ici a).indicator (g * deriv φ) := by
    funext t
    simp only [switchedLine, Set.indicator, g, ite_mul, zero_mul, Pi.mul_apply]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  refine ⟨hi.indicator measurableSet_Ici, ?_⟩
  simp only [Pi.mul_apply]
  rw [he, integral_const_mul]
  ring

/-- The ramp is continuous at its start and contributes no point mass there. -/
theorem ramp_derivative (a : ℝ) :
    HasWeakDerivative (switchedLine a 0 1) (fun φ => ∫ t in Set.Ioi a, φ t) := by
  simpa only [zero_mul, one_mul, zero_add] using switchedLine_derivative a 0 1

end

end SignalProcessingLib
