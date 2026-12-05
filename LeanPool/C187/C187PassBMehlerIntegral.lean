/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehler
public import Mathlib.Analysis.Calculus.ParametricIntegral

import Mathlib.Tactic

/-! Differentiation of the exact Pass B kernel against endpoint data. -/

@[expose] public section

namespace C187.PassB.Mehler

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- The endpoint integral of the normalized Mehler kernel against `f`. -/
def applyKernel (ωx ωy : ℝ) (f : ℝ × ℝ → ℝ) (t h z : ℝ) : ℝ :=
  ∫ p, kernel ωx ωy t h z p.1 p.2 * f p

/-- The printed anisotropic displacement generator. -/
def generator (ωx ωy : ℝ) (f : ℝ → ℝ → ℝ) (h z : ℝ) : ℝ :=
  deriv (deriv (fun x => f x z)) h + deriv (deriv (f h)) z
    - ωx * h * deriv (fun x => f x z) h - ωy * z * deriv (f h) z

/-- Local analytic hypotheses for exchanging a displacement or time derivative with
the Lebesgue integral. The majorant applies to derivatives of the specified integrand. -/
structure LocalIntegralControl (F : ℝ → ℝ × ℝ → ℝ) (x : ℝ) where
  /-- The neighborhood on which the local integral control applies. -/
  neighborhood : Set ℝ
  isNeighborhood : neighborhood ∈ 𝓝 x
  /-- The integrable majorant that controls the integrand near the given parameter. -/
  majorant : ℝ × ℝ → ℝ
  majorantIntegrable : Integrable majorant
  measurableNear : ∀ᶠ a in 𝓝 x, AEStronglyMeasurable (F a)
  integrableAt : Integrable (F x)
  derivativeMeasurable : AEStronglyMeasurable (fun p => deriv (F · p) x)
  derivativeBound : ∀ᵐ p, ∀ a ∈ neighborhood, ‖deriv (F · p) a‖ ≤ majorant p

private theorem LocalIntegralControl.integral_hasDerivAt {F : ℝ → ℝ × ℝ → ℝ} {x : ℝ}
    (hc : LocalIntegralControl F x)
    (hd : ∀ᶠ a in 𝓝 x, ∀ p, DifferentiableAt ℝ (F · p) a) :
    Integrable (fun p => deriv (F · p) x) ∧
      HasDerivAt (fun a => ∫ p, F a p) (∫ p, deriv (F · p) x) x := by
  have hN : hc.neighborhood ∩ {a | ∀ p, DifferentiableAt ℝ (F · p) a} ∈ 𝓝 x :=
    inter_mem hc.isNeighborhood hd
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hN hc.measurableNear hc.integrableAt
    (F' := fun a p => deriv (F · p) a) hc.derivativeMeasurable ?_ hc.majorantIntegrable ?_
  · exact hc.derivativeBound.mono (fun p hp a ha => hp a ha.1)
  · exact Eventually.of_forall (fun p a ha => (ha.2 p).hasDerivAt)

/-- Backward evolution of the exact endpoint convolution under explicit local
differentiation-under-the-integral bounds. No semigroup law or spectral generator is assumed. -/
theorem applyKernel_backward {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t)
    (f : ℝ × ℝ → ℝ) (h z : ℝ)
    (controlT : LocalIntegralControl (fun τ p => kernel ωx ωy τ h z p.1 p.2 * f p) t)
    (controlX : ∀ x, LocalIntegralControl
      (fun a p => kernel ωx ωy t a z p.1 p.2 * f p) x)
    (controlY : ∀ y, LocalIntegralControl
      (fun a p => kernel ωx ωy t h a p.1 p.2 * f p) y)
    (controlXX : LocalIntegralControl
      (fun a p => deriv (fun x => kernel ωx ωy t x z p.1 p.2 * f p) a) h)
    (controlYY : LocalIntegralControl
      (fun a p => deriv (fun y => kernel ωx ωy t h y p.1 p.2 * f p) a) z) :
    HasDerivAt (fun τ => applyKernel ωx ωy f τ h z)
      (generator ωx ωy (applyKernel ωx ωy f t) h z) t := by
  have hT := controlT.integral_hasDerivAt
    (Filter.Eventually.mono (Ioi_mem_nhds ht) (fun τ hτ p =>
      ((kernel_backward hx hy hτ h z p.1 p.2).mul_const (f p)).differentiableAt))
  have hX := fun x => (controlX x).integral_hasDerivAt
    (Eventually.of_forall (fun a p =>
      (((axis_space_hasDerivAt hx ht a p.1).mul_const (axis ωy t z p.2)).mul_const
          (f p)).differentiableAt))
  have hY := fun y => (controlY y).integral_hasDerivAt
    (Eventually.of_forall (fun a p =>
      (((axis_space_hasDerivAt hy ht a p.2).const_mul (axis ωx t h p.1)).mul_const
          (f p)).differentiableAt))
  have hXX := controlXX.integral_hasDerivAt (Eventually.of_forall (fun a p => by
    simp only [kernel, deriv_mul_const_field']
    exact (((axis_space_second_hasDerivAt hx ht a p.1).mul_const (axis ωy t z p.2)).mul_const
        (f p)).differentiableAt))
  have hYY := controlYY.integral_hasDerivAt (Eventually.of_forall (fun a p => by
    simp only [kernel, deriv_mul_const_field', deriv_const_mul_field']
    exact (((axis_space_second_hasDerivAt hy ht a p.2).const_mul (axis ωx t h p.1)).mul_const
        (f p)).differentiableAt))
  have eqX : deriv (fun a => applyKernel ωx ωy f t a z) =
      fun a => ∫ p, deriv (fun x => kernel ωx ωy t x z p.1 p.2 * f p) a :=
    funext (fun a => (hX a).2.deriv)
  have eqY : deriv (applyKernel ωx ωy f t h) =
      fun a => ∫ p, deriv (fun y => kernel ωx ωy t h y p.1 p.2 * f p) a :=
    funext (fun a => (hY a).2.deriv)
  unfold generator
  rw [eqX, eqY, hXX.2.deriv, hYY.2.deriv]
  convert hT.2 using 1
  · rfl
  have hsubX := integral_sub (hXX.1.add hYY.1) ((hX h).1.const_mul (ωx * h))
  have hsubY := integral_sub ((hXX.1.add hYY.1).sub ((hX h).1.const_mul (ωx * h)))
    ((hY z).1.const_mul (ωy * z))
  simp only [Pi.add_apply, Pi.sub_apply] at hsubX hsubY
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hXX.1 hYY.1, ← hsubX, ← hsubY]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [((kernel_backward hx hy ht h z p.1 p.2).mul_const (f p)).deriv]
  simp only [deriv_mul_const_field']
  ring

end

end C187.PassB.Mehler
