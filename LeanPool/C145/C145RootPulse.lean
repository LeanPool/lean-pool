/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C145.C145RootMoment
public import LeanPool.C145.C145CoordinatePermutation
public import LeanPool.C145.C145SignedGroundPulseCalibration
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FunProp

/-!
# C145 root detection from the coincident pulse

The derivative at time zero of the actual vertex-space pulse is the cubic
moment of the port. Consequently equal observed coincident pulses give equal
cubic moments even if different models are used.
-/

@[expose] public section

namespace C145.Pulse

open Filter
open scoped BigOperators Topology

private theorem hasDerivAt_intervalIntegral_from_zero
    (f : ℝ → ℝ → ℝ) (hf : Continuous f.uncurry) :
    HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, f t s) (f 0 0) 0 := by
  let avg (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, f t (s * t)
  have hcont : Continuous avg := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hscale : Continuous (fun p : ℝ × ℝ => (p.1, p.2 * p.1)) := by fun_prop
    exact hf.comp hscale
  have hzero : avg 0 = f 0 0 := by
    simp [avg]
  have hrescale (t : ℝ) : t * avg t = ∫ s in (0 : ℝ)..t, f t s := by
    simpa only [avg, smul_eq_mul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (f t) t
  have hlim : Tendsto avg (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 0)) := by
    rw [← hzero]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({(0 : ℝ)} : Set ℝ)ᶜ) (a := 0)] with t ht
  have ht0 : t ≠ 0 := ht
  rw [← hrescale t, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]

private theorem heatAction_time_zero {n : ℕ}
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ)
    (rates x : Fin (n + 1) → ℝ)
    (hQ : C145PhysicalFrame.ColumnOrthonormal Q) : heatAction Q rates 0 x = x := by
  funext v
  simpa only [heatAction, mul_zero, Real.exp_zero, mul_one, mul_comm] using
    C145CoordinatePermutation.frame_reconstruction Q hQ x v

/-- Equation (A1) for the native coincident pulse and any orthonormal frame. -/
theorem hasDerivAt_coincidentPulse_zero {n : ℕ}
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ)
    (rates b : Fin (n + 1) → ℝ)
    (hQ : C145PhysicalFrame.ColumnOrthonormal Q) :
    HasDerivAt (coincidentPulse Q rates b) (∑ v, b v ^ 3) 0 := by
  let f (t s : ℝ) : ℝ :=
    ∑ v, b v * heatAction Q rates (t - s) (fun u => (heatAction Q rates s b u) ^ 2) v
  have hf : Continuous f.uncurry := by
    dsimp [Function.uncurry, f, heatAction]
    fun_prop
  have hvalue : f 0 0 = ∑ v, b v ^ 3 := by
    dsimp only [f]
    simp only [sub_self, heatAction_time_zero Q rates _ hQ]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hpulse : coincidentPulse Q rates b =
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, f t s) := by
    funext t
    rfl
  rw [hpulse, ← hvalue]
  exact hasDerivAt_intervalIntegral_from_zero f hf

/-- Two actual coincident pulses equal at nonnegative times yield the same
cubic moment of their respective ports. -/
theorem sum_cube_eq_of_coincidentPulse_eq {m n : ℕ}
    (Q0 : Fin (m + 1) → Fin (m + 1) → ℝ)
    (Q1 : Fin (n + 1) → Fin (n + 1) → ℝ)
    (rates0 b0 : Fin (m + 1) → ℝ)
    (rates1 b1 : Fin (n + 1) → ℝ)
    (hQ0 : C145PhysicalFrame.ColumnOrthonormal Q0)
    (hQ1 : C145PhysicalFrame.ColumnOrthonormal Q1)
    (hB : ∀ t : ℝ, 0 ≤ t → coincidentPulse Q0 rates0 b0 t = coincidentPulse Q1 rates1 b1 t) :
    (∑ v, b0 v ^ 3) = ∑ v, b1 v ^ 3 := by
  have h0 := (hasDerivAt_coincidentPulse_zero Q0 rates0 b0 hQ0).hasDerivWithinAt
    (s := Set.Ici 0)
  have h1 := (hasDerivAt_coincidentPulse_zero Q1 rates1 b1 hQ1).hasDerivWithinAt
    (s := Set.Ici 0)
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h0.congr (fun t ht => (hB t ht).symm)
    (hB 0 le_rfl).symm) h1

end C145.Pulse
