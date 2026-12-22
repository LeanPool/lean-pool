/-
Copyright (c) 2026 Mingchen Xia, Jian Wang, and Siqi He. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mingchen Xia, Jian Wang, Siqi He
-/

-- Modified for Lean Pool.

module

public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.ConstantFormProducts
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalBedfordTaylorSmooth
public import LeanPool.NonpluripolarProducts.Foundations.Analysis.Pending.LocalCurrentLebesgue

/-! # First derivatives of compact tests -/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff

namespace SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorForms

open FirstPass FirstPass.MongeAmpere StronglyPositiveForms LocalProductCurrents
  CoordinateWedgeAssoc ClosedProductCurrents LocalBedfordTaylorProducts LocalBedfordTaylorSmooth
  LocalBedfordTaylorLocality LocalCurrentLebesgue ConstantFormProducts

attribute [local instance] LocalCurrentLebesgue.addCommGroupFormSpan

variable {n : ℕ}

local notation "E" => ComplexModel n

variable {U : Opens (ComplexModel n)}

/-- **The Leibniz rule** for the multiplication of test functions by a function smooth on `U`:
`∂_v(g φ) = g ∂_v φ + (∂_v g) φ`. -/
theorem dTest_mulSmoothOnCLM {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) (v : E) (φ : 𝓓(U, ℝ)) :
    dTest v (mulSmoothOnCLM hg φ) =
      mulSmoothOnCLM hg (dTest v φ) + mulSmoothOnCLM (contDiffOn_dFun hg v) φ := by
  ext x
  rw [dTest_apply, _root_.add_apply, mulSmoothOnCLM_apply, mulSmoothOnCLM_apply, dTest_apply]
  have hf : (mulSmoothOnCLM hg φ : E → ℝ) = fun y => φ y * g y :=
    funext (mulSmoothOnCLM_apply hg φ)
  rw [hf]
  by_cases hx : x ∈ tsupport φ
  · have hxU : x ∈ (U : Set E) := φ.tsupport_subset hx
    have hφd : DifferentiableAt ℝ (φ : E → ℝ) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt
    have hgd : DifferentiableAt ℝ g x :=
      (hg.differentiableOn (by simp)).differentiableAt (U.isOpen.mem_nhds hxU)
    have hd : HasFDerivAt (fun y => φ y * g y)
        (φ x • fderiv ℝ g x + g x • fderiv ℝ (φ : E → ℝ) x) x :=
      hφd.hasFDerivAt.mul hgd.hasFDerivAt
    rw [hd.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dFun]
    ring
  · have h0 : (φ : E → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have h1 : (fun y => φ y * g y) =ᶠ[𝓝 x] fun _ => 0 := h0.mono fun y hy => by
      simp only [Pi.zero_apply] at hy
      simp [hy]
    rw [h1.fderiv_eq, h0.fderiv_eq, image_eq_zero_of_notMem_tsupport hx]
    simp

theorem dTest_add (v : E) (φ ψ : 𝓓(U, ℝ)) : dTest v (φ + ψ) = dTest v φ + dTest v ψ :=
  map_add _ _ _

theorem dTest_sub (v : E) (φ ψ : 𝓓(U, ℝ)) : dTest v (φ - ψ) = dTest v φ - dTest v ψ :=
  map_sub _ _ _

end SGPT.Foundations.Analysis.Pending.LocalBedfordTaylorForms
