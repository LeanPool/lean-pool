/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173PathwiseDrift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated bound for the C173 shifted path

The shifted ordinary differential equation has an energy bound on every time
interval where a coordinate solution exists and the forcing is continuous.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace C173.Pathwise

variable {ι : Type*} [Fintype ι]

/-- For every pre-explosion interval the shifted squared radius grows by at most
the integral of a fixed multiple of `1 + ∑ i, z i ^ 4`. -/
theorem shifted_energy_increment_le_integral (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 < g i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y z : ℝ → ι → ℝ) (a b : ℝ), a ≤ b →
      ContinuousOn z (Icc a b) →
      (∀ u ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ y s i) (drift K g h (y u + z u) i) u) →
      (∑ i, y b i ^ 2) - ∑ i, y a i ^ 2 ≤ ∫ u in a..b, C * (1 + ∑ i, z u i ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := shifted_drift_upper_bound K g h hg
  refine ⟨C, hC, fun y z a b hab hz hy ↦ ?_⟩
  let rate u := 2 * ∑ i, y u i * drift K g h (y u + z u) i
  let forcing u := C * (1 + ∑ i, z u i ^ 4)
  have hyc (i : ι) : ContinuousOn (fun u ↦ y u i) (Icc a b) := by
    intro u hu
    exact (hy u hu i).continuousAt.continuousWithinAt
  have hzc (i : ι) : ContinuousOn (fun u ↦ z u i) (Icc a b) := continuousOn_pi.1 hz i
  have hxc (i : ι) : ContinuousOn (fun u ↦ (y u + z u) i) (Icc a b) := by
    exact (hyc i).add (hzc i)
  have hdc (i : ι) : ContinuousOn (fun u ↦ drift K g h (y u + z u) i) (Icc a b) := by
    unfold drift
    have hlinear : ContinuousOn (fun u ↦ ∑ j, K i j * (y u + z u) j) (Icc a b) :=
      continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hxc j)
    exact (hlinear.neg.sub (continuousOn_const.mul ((hxc i).pow 3))).sub continuousOn_const
  have hratec : ContinuousOn rate (Icc a b) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ (hyc i).mul (hdc i))
  have hforcingc : ContinuousOn forcing (Icc a b) :=
    continuousOn_const.mul (continuousOn_const.add
      (continuousOn_finsetSum _ fun i _ ↦ (hzc i).pow 4))
  have hderiv u (hu : u ∈ Icc a b) : HasDerivAt (fun s ↦ ∑ i, y s i ^ 2) (rate u) u := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hy u hu i).pow 2)
    convert hsum using 1
    dsimp [rate]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hFTC : (∫ u in a..b, rate u) = (∑ i, y b i ^ 2) - ∑ i, y a i ^ 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hratec.intervalIntegrable_of_Icc hab)
    simpa only [uIcc_of_le hab] using hderiv
  rw [← hFTC]
  apply intervalIntegral.integral_mono_on hab (hratec.intervalIntegrable_of_Icc hab)
    (hforcingc.intervalIntegrable_of_Icc hab)
  intro u _
  simpa only [rate, forcing, Pi.add_apply, add_sub_cancel_right] using hbound (y u + z u) (z u)

/-- The unshifted path has a squared-radius bound in terms of initial squared radius,
time-integrated fourth powers of the forcing, and its endpoint squared radius. -/
theorem unshifted_energy_le_integral (K : ι → ι → ℝ) (g h : ι → ℝ)
    (hg : ∀ i, 0 < g i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y z : ℝ → ι → ℝ) (a b : ℝ), a ≤ b →
      ContinuousOn z (Icc a b) →
      (∀ u ∈ Icc a b, ∀ i, HasDerivAt (fun s ↦ y s i) (drift K g h (y u + z u) i) u) →
      (∑ i, (y b i + z b i) ^ 2) ≤
        2 * (∑ i, y a i ^ 2) + 2 * (∫ u in a..b, C * (1 + ∑ i, z u i ^ 4)) +
          2 * ∑ i, z b i ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := shifted_energy_increment_le_integral K g h hg
  refine ⟨C, hC, fun y z a b hab hz hy ↦ ?_⟩
  have hshift := hbound y z a b hab hz hy
  have hsquare : (∑ i, (y b i + z b i) ^ 2) ≤
      2 * (∑ i, y b i ^ 2) + 2 * ∑ i, z b i ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith only [sq_nonneg (y b i - z b i)]
  linarith only [hshift, hsquare]

end C173.Pathwise
