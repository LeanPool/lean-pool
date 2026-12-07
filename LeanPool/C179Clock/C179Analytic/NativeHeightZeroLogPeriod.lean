/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeHeightZeroRegularization
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import LeanPool.C179Clock.C179Analytic.ComplexLogAnalyticCore
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.Ring

/-! # Native Height Zero Log Period

Support for the physical clock synchronization theorem. -/

open Complex Filter Metric
open scoped UpperHalfPlane Topology

namespace C179Analytic

/-- Continuous logarithmic lifts of both exact exponent branches on a
sufficiently small positively oriented height circle. These are based on
that circle itself, not on a continuation from the physical height. -/
public theorem native_heightCosh_local_log_period_at_zero (x : ℝ) (p : ℍ) :
    let Q := b1NativeHeightRegularization x p
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧ S 0 = Q 0 ∧
      (∀ z, S z ^ 2 = Q z ^ 2 - z ^ 2) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
        ∃ Lplus Lminus : ℝ → ℂ, Continuous Lplus ∧ Continuous Lminus ∧
          (∀ θ : ℝ, let z := circleMap 0 r θ
            exp (Lplus θ) = b1NativeHeightCosh x p z + S z / z ∧
            exp (Lminus θ) = b1NativeHeightCosh x p z - S z / z) ∧
          Lplus (2 * Real.pi) - Lplus 0 = -(2 * (Real.pi : ℂ) * I) ∧
          Lminus (2 * Real.pi) - Lminus 0 = 2 * (Real.pi : ℂ) * I := by
  intro Q
  obtain ⟨_, hQpos, _, _, S, hS, hS0, hSsq, _, hA, _, hbranches⟩ :=
    native_heightCosh_local_regularization_at_zero x p
  let A : ℂ → ℂ := fun z => Q z + S z
  change AnalyticAt ℂ A 0 at hA
  have hAslit : A 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    change 0 < (Q 0 + S 0).re
    rw [show S 0 = Q 0 from hS0, add_re]
    exact add_pos hQpos hQpos
  have hb : {z | AnalyticAt ℂ A z ∧ A z ∈ slitPlane} ∈ 𝓝 (0 : ℂ) := by
    have hApre : ∀ᶠ z in 𝓝 0, A z ∈ slitPlane :=
      hA.continuousAt.eventually (isOpen_slitPlane.mem_nhds hAslit)
    filter_upwards [hA.eventually_analyticAt, hApre] with z h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨S, hS, hS0, hSsq, ρ, hρ, ?_⟩
  intro r hr hrρ
  let z := circleMap 0 r
  have hzball (θ : ℝ) : z θ ∈ ball 0 ρ := by
    rw [mem_ball, dist_zero_right, show z θ = circleMap 0 r θ from rfl,
      norm_circleMap_zero, abs_of_pos hr]
    exact hrρ
  have hzneq (θ : ℝ) : z θ ≠ 0 := circleMap_ne_center hr.ne'
  let T : ℝ → ℂ := fun θ => (Real.log r : ℂ) + (θ : ℂ) * I
  let G : ℂ → ℂ := fun w => log (A w)
  let L : ℝ → ℂ := fun θ => G (z θ) - T θ
  have hG (w : ℂ) (hw : w ∈ ball 0 ρ) : AnalyticAt ℂ G w :=
    (hball hw).1.clog (hball hw).2
  have hT : Continuous T := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hz : Continuous z := by
    rw [show z = (fun θ : ℝ => (r : ℂ) * exp ((θ : ℂ) * I)) from
      funext (circleMap_zero r)]
    have hrot : Continuous (fun θ : ℝ => (θ : ℂ) * I) :=
      continuous_ofReal.mul continuous_const
    exact continuous_const.mul (continuous_exp.comp hrot)
  have hL : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact ((hG _ (hzball θ)).continuousAt.comp hz.continuousAt).sub hT.continuousAt
  have hTexp (θ : ℝ) : exp (T θ) = z θ := by
    rw [show T θ = (Real.log r : ℂ) + (θ : ℂ) * I from rfl,
      exp_add, ← ofReal_exp, Real.exp_log hr, show z θ = circleMap 0 r θ from rfl, circleMap_zero]
  have hLexp (θ : ℝ) : exp (L θ) = A (z θ) / z θ := by
    change exp (log (A (z θ)) - T θ) = _
    rw [exp_sub, hTexp, exp_log (slitPlane_ne_zero (hball (hzball θ)).2)]
  have hEnd : z (2 * Real.pi) = z 0 := by
    simpa only [z, zero_add] using periodic_circleMap 0 r 0
  have hPeriod : L (2 * Real.pi) - L 0 = -(2 * (Real.pi : ℂ) * I) := by
    change (G (z (2 * Real.pi)) - ((Real.log r : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I)) -
      (G (z 0) - ((Real.log r : ℂ) + ((0 : ℝ) : ℂ) * I)) = _
    rw [hEnd, ofReal_mul, ofReal_ofNat, ofReal_zero]
    ring
  refine ⟨L, fun θ => - L θ, hL, hL.neg, ?_, hPeriod, ?_⟩
  · intro θ
    change exp (L θ) = b1NativeHeightCosh x p (z θ) + S (z θ) / z θ ∧
      exp (-L θ) = b1NativeHeightCosh x p (z θ) - S (z θ) / z θ
    obtain ⟨hp₁, hp₂, _⟩ := hbranches (z θ) (hzneq θ)
    constructor
    · exact (hLexp θ).trans hp₁.symm
    · rw [exp_neg, hLexp]
      rw [inv_div]
      exact ((div_eq_mul_inv _ _)).trans hp₂.symm
  · change -L (2 * Real.pi) - -L 0 = _
    calc
      _ = -(L (2 * Real.pi) - L 0) := by ring
      _ = _ := by rw [hPeriod, neg_neg]

end C179Analytic
