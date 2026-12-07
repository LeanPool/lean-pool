/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.PocketLineVisibility
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! True Cartesian inverse Fourier synthesis with the exact 2π convention,
proved by Fubini from one global L¹ hypothesis, not spectral data. -/

@[expose] public section
noncomputable section
namespace C182Rank
open Set MeasureTheory FourierTransform U22V
open scoped Real FourierTransform
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Complex exponential of the real angle `t` with positive phase sign. -/
def angularKernel (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)

/-- Fourier integral of `q` in angular coordinates over the Cartesian product space. -/
def cartesianAngular (q : Z × ℝ → ℂ) (y : Z) (t : ℝ) : ℂ :=
   ∫ p, angularKernel (inner ℝ p.1 y + p.2*t) * q p ∂(volume : Measure Z).prod (volume : Measure ℝ)

theorem cartesian_inverse_fubini (q : Z × ℝ → ℂ)
    (hq : Integrable q ((volume : Measure Z).prod (volume : Measure ℝ))) (y : Z) (t : ℝ) :
    cartesianAngular q ((2*Real.pi) • y) ((2*Real.pi)*t) =
      𝓕⁻ (fun z => 𝓕⁻ (fun r : ℝ => q (z,r)) t) y := by
  let K (p : Z × ℝ) := angularKernel (inner ℝ p.1 ((2*Real.pi) • y) + p.2*((2*Real.pi)*t))
  have hk : Integrable (fun p => K p * q p) ((volume : Measure Z).prod (volume : Measure ℝ)) := by
    apply hq.bdd_mul (c := 1)
    · apply Continuous.aestronglyMeasurable
      unfold K angularKernel
      fun_prop
    · filter_upwards with p
      exact (Complex.norm_exp_ofReal_mul_I _).le
  change (∫ p, K p * q p ∂(volume : Measure Z).prod (volume : Measure ℝ)) = _
  rw [integral_prod _ hk, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with z
  rw [Real.fourierInv_eq', smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  change angularKernel _ * q (z,r) = _
  simp only [angularKernel, real_inner_smul_right, Real.inner_apply, smul_eq_mul]
  conv_rhs => rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem pocket_normal_classical (q : Z → Lp (α := ℝ) ℂ 1)
    (hq : Integrable (fun p : Z × ℝ => q p.1 p.2) ((volume : Measure Z).prod (volume : Measure ℝ)))
    (y : Z) (t : ℝ) :
    cartesianAngular (fun p => q p.1 p.2) ((2*Real.pi) • y) ((2*Real.pi)*t) =
      (𝓕⁻ (pocketNormalSlice q t : Z → ℂ) : Z → ℂ) y := by
  rw [cartesian_inverse_fubini _ hq]
  apply congrArg (fun f : Z → ℂ => (𝓕⁻ f : Z → ℂ) y)
  funext z
  exact (Real.Lp.fourierTransformInv_apply (q z) t).symm

end C182Rank
