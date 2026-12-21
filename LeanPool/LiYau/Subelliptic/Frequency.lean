/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import LeanPool.LiYau.Subelliptic.Resolve

/-! # Directional derivatives after passage to inner product coordinates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] (e : H ≃L[ℝ] E)
local notation "F" => ℝ → 𝓓_{K}(E, ℝ)
open FourierTransform

/-- Pull a real-valued function back along the coordinate map as a complex function. -/
def pull (f : E → ℝ) (x : H) : ℂ := f (e x)

/-- The smooth constant vector field with the given value. -/
def fixed (v : E) : VF E := ⟨fun _ => v,contDiff_const⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] in
theorem pull_diff (f : D) (v x : H) :
    pull e (diff (fixed (e v)) f) x = fderiv ℝ (pull e f) x v := by
  have t := Complex.ofRealCLM.hasFDerivAt.comp x
    ((f.contDiff.differentiable (by simp) (e x)).hasFDerivAt.comp x e.hasFDerivAt)
  change HasFDerivAt (pull e f) _ x at t
  rw [t.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem frequency (f : D) (v ξ : H) :
    ‖𝓕 (pull e (diff (fixed (e v)) f)) ξ‖ =
      (2 * π * |inner ℝ ξ v|) * ‖𝓕 (pull e f) ξ‖ := by
  have c : ContDiff ℝ ∞ (pull e f) :=
    Complex.ofRealCLM.contDiff.comp (f.contDiff.comp e.contDiff)
  have k : HasCompactSupport (pull e f) :=
    (f.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left (g := Complex.ofReal)
      Complex.ofReal_zero
  have i := c.continuous.integrable_of_hasCompactSupport k (μ := volume)
  have j := (c.fderiv_right (m := 1) (by simp)).continuous.integrable_of_hasCompactSupport
    (k.fderiv ℝ) (μ := volume)
  have l := congrArg (fun g : H → H →L[ℝ] ℂ => g ξ v)
    (Real.fourier_fderiv i (c.differentiable (by simp)) j)
  simp only [Real.fourier_eq,VectorFourier.fourierSMulRight_apply] at l
  rw [ContinuousLinearMap.integral_apply] at l
  · rw [Real.fourier_eq,Real.fourier_eq]
    simp only [Circle.smul_def, pull_diff, smul_apply] at l ⊢
    rw [l]
    simp [show innerSL ℝ ξ v = inner ℝ ξ v from rfl, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_assoc]
  · exact (Real.fourierIntegral_convergent_iff ξ).mpr j


/-- The family obtained by repeated differentiation in a fixed direction. -/
def repeatD (v : E) (u : F) : ℕ → (F)
  | 0 => u
  | n+1 => act (fixed v) (repeatD v u n)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem repeat_mem (v : E) {u : F} {W : Set (F)} (h : u ∈ W) (n : ℕ) :
    repeatD v u n ∈ tower W n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Derived.field ih _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem repeat_frequency (u : F) (v ξ : H) (r : ℝ) (n : ℕ) :
    ‖𝓕 (pull e (repeatD (e v) u n r)) ξ‖ =
      (2 * π * |inner ℝ ξ v|)^n * ‖𝓕 (pull e (u r)) ξ‖ := by
  induction n with
  | zero => simp [repeatD]
  | succ n ih => rw [repeatD,act,frequency,ih,pow_succ']; ring

end Localizer
end
end LiYau.Subelliptic
