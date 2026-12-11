/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NormNum

/-! # The observed root derivative induces the exact signed density tangent -/
@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C173.Call47

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

private theorem nativeHolderTwo : ENNReal.HolderTriple 2 2 1 :=
  ENNReal.HolderConjugate.of_toReal (by simpa using Real.HolderConjugate.two_two)

attribute [local instance] nativeHolderTwo

/-- Pointwise products of actual L² classes, as a norm-continuous
bilinear map to L¹. -/
def nativeRootMulL1 (ν : Measure Y) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν →L[ℝ] Lp ℝ 1 ν :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL ν 2 2 1

/-- The product retains the original underlying density representatives. -/
theorem nativeRootMulL1_ae (f g : Lp ℝ 2 ν) :
    nativeRootMulL1 ν f g =ᵐ[ν] (fun y ↦ f y*g y) :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g

/-- Strong differentiation of the exact L² square root implies strong
L¹ differentiation of its square. Valid at the physical one-sided
endpoint. No derivative of a law is assumed and no change of reference
measure is made. -/
theorem nativeRootSquare_hasDerivWithinAt {s : Set ℝ} {x : ℝ}
    {f : ℝ → Lp ℝ 2 ν} {g : Lp ℝ 2 ν} (h : HasDerivWithinAt f g s x) :
    HasDerivWithinAt (fun t ↦ nativeRootMulL1 ν (f t) (f t))
      ((2:ℝ) • nativeRootMulL1 ν (f x) g) s x := by
  have hcomm : nativeRootMulL1 ν g (f x) = nativeRootMulL1 ν (f x) g := by
    apply Lp.ext
    filter_upwards [nativeRootMulL1_ae g (f x),nativeRootMulL1_ae (f x) g] with y hy hz
    rw [hy,hz,mul_comm]
  simpa only [hcomm,two_smul] using (nativeRootMulL1 ν).hasDerivWithinAt_of_bilinear h h

private theorem nativeHolderTop : ENNReal.HolderTriple ∞ 1 1 :=
  ENNReal.HolderConjugate.top_one

attribute [local instance] nativeHolderTop

/-- Every bounded observation probe is a continuous linear functional
on the signed L¹ density, with exactly the original probability integral. -/
def nativeBoundedDensityProbe (φ : Lp ℝ ∞ ν) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  (L1.integralCLM (μ := ν)).comp ((ContinuousLinearMap.mul ℝ ℝ).holderL ν ∞ 1 1 φ)

/-- The bounded probe map evaluates the exact integral against the density. -/
theorem nativeBoundedDensityProbe_apply (φ : Lp ℝ ∞ ν) (g : Lp ℝ 1 ν) :
    nativeBoundedDensityProbe φ g = ∫ y, φ y*g y ∂ν := by
  unfold nativeBoundedDensityProbe
  rw [ContinuousLinearMap.comp_apply,← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder φ g)

/-- As a consequence, every bounded endpoint pullback probe differentiates
through the actual square root with the exact factor of two and the
same original signed L¹ tangent. -/
theorem nativeRootSquare_boundedProbe_deriv {s : Set ℝ} {x : ℝ}
    {f : ℝ → Lp ℝ 2 ν} {g : Lp ℝ 2 ν} (h : HasDerivWithinAt f g s x)
    (φ : Lp ℝ ∞ ν) :
    HasDerivWithinAt (fun t ↦ ∫ y, φ y*(f t y)^2 ∂ν)
      (2*(∫ y, φ y*(f x y*g y) ∂ν)) s x := by
  have hd := (nativeBoundedDensityProbe φ).hasFDerivAt.comp_hasDerivWithinAt x
    (nativeRootSquare_hasDerivWithinAt h)
  have he (a b : Lp ℝ 2 ν) : nativeBoundedDensityProbe φ (nativeRootMulL1 ν a b) =
      ∫ y, φ y*(a y*b y) ∂ν := by
    rw [nativeBoundedDensityProbe_apply]
    apply integral_congr_ae
    filter_upwards [nativeRootMulL1_ae a b] with y hy
    rw [hy]
  have hAll : (fun t ↦ nativeBoundedDensityProbe φ (nativeRootMulL1 ν (f t) (f t))) =
      fun t ↦ ∫ y, φ y*(f t y)^2 ∂ν := by
    funext t
    simp only [he,pow_two]
  change HasDerivWithinAt (fun t ↦ nativeBoundedDensityProbe φ (nativeRootMulL1 ν (f t) (f t)))
    (nativeBoundedDensityProbe φ ((2:ℝ) • nativeRootMulL1 ν (f x) g)) s x at hd
  rw [hAll,map_smul,he,smul_eq_mul] at hd
  exact hd

end C173.Call47
