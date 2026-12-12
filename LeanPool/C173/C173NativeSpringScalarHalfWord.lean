/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringBulkKernelDerivative
public import LeanPool.C173.C173NativeProfileDarkSpringTaylor
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Scalar Half Word -/

public section
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace C173.SpringBridge
open C173.Call47

/-- Exact scalar calculus of the original two-bump reduced spring
half-word after physical L2 and mixed-log pairings. The physical
plain kernel is differentiated with the *same* fixed bump functions.
The E1 first-shear square product cancels exactly against the mixed
root term. This adapter consumes the native B6 scalar word derivative
and true paired word readbacks; it does not prove those inputs. -/
theorem native_spring_two_bump_scalar_half_word
    {α T κ τ a b c p q r : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (Fuu : ℝ → ℝ) (Fkuu Fau Sgg Sag Saa : ℝ)
    (hB6 : HasDerivAt Fuu Fkuu κ)
    (hMix : Fau = Sag / 4)
    (hEq :
      let ν := physicalSpringTimeSquare τ
      let h₁ := brightBridgeCovariance α T a b c
      let h₂ := brightBridgeCovariance α T p q r
      let m (k : ℝ) := (18 / (16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2 *
        C173.SpringProfile.twoTimeKernel α |z.1 - z.2| k ∂ν
      let ε (k : ℝ) := 3 * (nativeProfileDarkVariance α k T - nativeProfileDarkVariance α κ T)
      Fuu =ᶠ[𝓝 κ] fun k => m k + (Sgg + 2 * ε k * Sag + (ε k) ^ 2 * Saa) / 4) :
    let ν := physicalSpringTimeSquare τ
    let h₁ := brightBridgeCovariance α T a b c
    let h₂ := brightBridgeCovariance α T p q r
    Fkuu/2-(3 * nativeProfileDarkSpringSlope α κ T) * Fau =
      (1/2 : ℝ) * ((18/(16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
        deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν) := by
  let ν := physicalSpringTimeSquare τ
  let h₁ := brightBridgeCovariance α T a b c
  let h₂ := brightBridgeCovariance α T p q r
  let m (k : ℝ) := (18/(16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
    C173.SpringProfile.twoTimeKernel α |z.1-z.2| k ∂ν
  let d := (18/(16 : ℝ) ^ 4) * ∫ z : ℝ × ℝ, h₁ z.1 ^ 2 * h₂ z.2 ^ 2*
    deriv (C173.SpringProfile.twoTimeKernel α |z.1-z.2|) κ ∂ν
  let ε (k : ℝ) := 3 * (nativeProfileDarkVariance α k T-nativeProfileDarkVariance α κ T)
  let δ := 3 * nativeProfileDarkSpringSlope α κ T
  let P (k : ℝ) := (Sgg + 2 * ε k * Sag + (ε k) ^ 2 * Saa)/4
  have ε0 : ε κ = 0 := by simp [ε]
  have hε : HasDerivAt ε δ κ :=
    ((nativeProfile_darkVariance_spring_deriv (T := T) hα hκ.le).sub_const
      (nativeProfileDarkVariance α κ T)).const_mul 3
  have hP : HasDerivAt P (δ * Sag/2) κ := by
    have h₀ := hasDerivAt_const κ Sgg
    have h₁' := (hε.const_mul 2).mul_const Sag
    have h₂' := (hε.fun_pow 2).mul_const Saa
    have z := ((h₀.fun_add h₁').fun_add h₂').div_const 4
    convert z using 1
    simp only [ε0]
    ring
  have hm : HasDerivAt m d κ :=
    native_spring_fixed_bridge_bulk_derivative
      (T := T) (τ := τ) (a := a) (b := b) (c := c) (p := p) (q := q) (r := r) hα hκ
  have E : Fuu =ᶠ[𝓝 κ] fun k => m k + P k := hEq
  have v := hB6.unique ((hm.fun_add hP).congr_of_eventuallyEq E)
  change Fkuu/2-δ * Fau = (1/2 : ℝ) * d
  rw [v, hMix]
  ring

end C173.SpringBridge
