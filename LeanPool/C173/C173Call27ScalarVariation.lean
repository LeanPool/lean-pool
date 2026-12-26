/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call27VariationCore
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Ring

/-! Variation of constants for the native harmonic scalar mode.
Only ordinary time integrals are used; the additive forcing is continuous. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace C173.Call27

/-- Harmonic terminal kernel, read as a function of the source time. -/
def sourceKernel («λ» t s : ℝ) : ℝ := Real.exp (-«λ» * (t - s))

private theorem sourceKernel_continuous («λ» t : ℝ) : Continuous (sourceKernel «λ» t) := by
  unfold sourceKernel
  fun_prop

private theorem sourceKernel_hasDerivAt («λ» t s : ℝ) :
    HasDerivAt (sourceKernel «λ» t) («λ» * sourceKernel «λ» t s) s := by
  have hsub : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s :=
    (hasDerivAt_id' s).const_sub t
  have hlin : HasDerivAt (fun x : ℝ ↦ -«λ» * (t - x)) «λ» s := by
    simpa only [neg_mul_neg, mul_one] using hsub.const_mul (-«λ»)
  change HasDerivAt (fun x : ℝ ↦ Real.exp (-«λ» * (t - x)))
    («λ» * Real.exp (-«λ» * (t - s))) s
  rw [mul_comm «λ»]
  exact hlin.exp

/-- The source-time kernel has the positive derivative λ exp(-λ(t-s)).
This is a signed interval integral, also for reversed/nulled cells. -/
theorem sourceKernel_change («λ» t a b : ℝ) :
    (∫ s in a..b, «λ» * sourceKernel «λ» t s) = sourceKernel «λ» t b - sourceKernel «λ» t a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ sourceKernel_hasDerivAt «λ» t s)
    ((continuous_const.mul (sourceKernel_continuous «λ» t)).intervalIntegrable _ _)

/-- Variation of constants when the shifted mode is given in derivative form.
The additive forcing b need only be continuous; the proof differentiates
the product of the kernel with z, never z+b or b. -/
theorem scalar_mode_variation_of_shift_deriv {«λ» t : ℝ} (ht : 0 ≤ t)
    {z b : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt z (-(«λ» * (z s + b s))) s) :
    z t = Real.exp (-«λ» * t) * z 0 - ∫ s in 0..t, «λ» * sourceKernel «λ» t s * b s := by
  let k := sourceKernel «λ» t
  have hk := sourceKernel_continuous «λ» t
  have hg : ContinuousOn (fun s ↦ «λ» * k s * b s) (Icc 0 t) :=
    (continuous_const.mul hk).continuousOn.mul hb
  have hi : (∫ s in 0..t, -(«λ» * k s * b s)) = k t * z t - k 0 * z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hk.continuousOn.mul hz)
      (fun s hs ↦ ((sourceKernel_hasDerivAt «λ» t s).mul (hderiv s hs)).congr_deriv
        (integrating_factor_cancel «λ» (k s) (z s) (b s)))
      (hg.neg.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg] at hi
  have he : -(∫ s in 0..t, «λ» * k s * b s) =
      z t - Real.exp (-«λ» * t) * z 0 := by
    simpa [k, sourceKernel] using hi
  calc
    z t = (z t - Real.exp (-«λ» * t) * z 0) + Real.exp (-«λ» * t) * z 0 := by ring
    _ = _ := by rw [← he]; ring

/-- The same variation formula follows from the actual integral equation for
the shifted mode. The differentiable primitive is formed from a continuous
ordinary integrand, not from the additive forcing itself. -/
theorem scalar_mode_variation_of_shift_integral {«λ» t : ℝ} (ht : 0 ≤ t)
    {z b : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (heq : ∀ s ∈ Icc (0 : ℝ) t, z s = z 0 - ∫ u in 0..s, «λ» * (z u + b u)) :
    z t = Real.exp (-«λ» * t) * z 0 - ∫ s in 0..t, «λ» * sourceKernel «λ» t s * b s := by
  apply scalar_mode_variation_of_shift_deriv ht hz hb
  intro s hs
  let f : ℝ → ℝ := fun u ↦ «λ» * (z u + b u)
  have hf : ContinuousOn f (Icc 0 t) := continuous_const.continuousOn.mul (hz.add hb)
  let fext : ℝ → ℝ := fun u ↦ f (projIcc 0 t ht u).val
  have hc : Continuous fext :=
    (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hext {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) : fext u = f u := by
    simp only [fext, projIcc_of_mem ht hu]
  have hnear : z =ᶠ[𝓝 s] (fun v ↦ z 0 - ∫ u in 0..v, fext u) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with v hv
    rw [heq v hv]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hv.1] at hx
    exact (hext ⟨hx.1, hx.2.trans hv.2⟩).symm
  have hprim := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd := (hasDerivAt_const s (z 0)).sub hprim
  rw [zero_sub, hext ⟨hs.1.le, hs.2.le⟩] at hd
  exact hd.congr_of_eventuallyEq hnear

/-- For the unshifted mode the initial endpoint of the forcing is kept
exactly; it can be dropped only after using an actual zero-start driver. -/
theorem scalar_mode_state_of_shift_integral {«λ» t : ℝ} (ht : 0 ≤ t)
    {z b : ℝ → ℝ}
    (hz : ContinuousOn z (Icc 0 t)) (hb : ContinuousOn b (Icc 0 t))
    (heq : ∀ s ∈ Icc (0 : ℝ) t, z s = z 0 - ∫ u in 0..s, «λ» * (z u + b u)) :
    z t + b t = Real.exp (-«λ» * t) * (z 0 + b 0) + b t -
        Real.exp (-«λ» * t) * b 0 - ∫ s in 0..t, «λ» * sourceKernel «λ» t s * b s := by
  apply shift_back
  rw [add_sub_cancel_right]
  exact scalar_mode_variation_of_shift_integral ht hz hb heq

/-- Ordinary signed integration by parts for left-weighted increments of
a possibly nondifferentiable signal. The right-sampled correction uses
a signed ordinary kernel integral on every cell. -/
theorem sourceKernel_signed_cells («λ» t : ℝ) (p : Nat → ℝ) (b : ℝ → ℝ) (n : Nat) :
    cellAccum (fun j ↦ sourceKernel «λ» t (p j) * (b (p (j+1)) - b (p j))) n =
      sourceKernel «λ» t (p n) * b (p n) - sourceKernel «λ» t (p 0) * b (p 0) -
        cellAccum (fun j ↦ (∫ s in p j..p (j+1), «λ» * sourceKernel «λ» t s) * b (p (j+1))) n := by
  exact signed_weighted_cells (fun j ↦ sourceKernel «λ» t (p j)) (fun j ↦ b (p j))
    (fun j ↦ ∫ s in p j..p (j+1), «λ» * sourceKernel «λ» t s)
    (fun j ↦ sourceKernel_change «λ» t (p j) (p (j+1))) n

end C173.Call27
