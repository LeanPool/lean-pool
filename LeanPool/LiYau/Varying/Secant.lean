/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import LeanPool.LiYau.Varying.Limit
public import LeanPool.LiYau.Vector.StepTwo

/-! # Smooth extension of the directional difference quotient to radius zero -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,E × ℝ)
variable [FiniteDimensional ℝ E] {V : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {x : E} {A : ι → E → ℝ}

/-- The averaged derivative along the segment from the base point in the given direction. -/
def secant (f : E → E) (x v : E) (a : ℝ) :=
  ∫ t : ℝ in 0..1, fderiv ℝ f (x + t • a • v) v

omit [FiniteDimensional ℝ E] in
theorem secant_smooth {f : E → E} (c : ContDiff ℝ ∞ f)
    {g h : F → E} {r : F → ℝ} (j : ContDiff ℝ ∞ g) (k : ContDiff ℝ ∞ h)
    (p : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (fun z => secant f (g z) (h z) (r z)) := by
  let G (z : F × ℝ) := fderiv ℝ f (g z.1 + z.2 • r z.1 • h z.1) (h z.1)
  have m : ContDiff ℝ ∞ G :=
    ((c.fderiv_right (by simp)).comp ((j.comp contDiff_fst).add
      (contDiff_snd.smul ((p.comp contDiff_fst).smul (k.comp contDiff_fst))))).clm_apply
        (k.comp contDiff_fst)
  exact m.parametric_intervalIntegral

theorem secant_zero (f : E → E) (x v : E) :
    secant f x v 0 = fderiv ℝ f x v := by
  let _ := FiniteDimensional.completeSpace ℝ E
  simp [secant]

theorem secant_eq {f : E → E} (c : ContDiff ℝ ∞ f) (x v : E) (a : ℝ) :
    a • secant f x v a = f (x + a • v) - f x := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let g (t : ℝ) := x + t • a • v
  have d (t) : HasDerivAt g (a • v) t := by
    simpa [g] using ((hasDerivAt_id' t).smul_const (a • v)).const_add x
  have h (t) : HasDerivAt (f ∘ g) (a • fderiv ℝ f (g t) v) t := by
    simpa using (c.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (d t)
  have j : Continuous (fun t => a • fderiv ℝ f (g t) v) :=
    continuous_const.smul (((c.continuous_fderiv (by simp)).comp
      (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt)).clm_apply continuous_const)
  unfold secant
  rw [← intervalIntegral.integral_smul]
  simpa [g] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) (j.intervalIntegrable 0 1)
end
end LiYau.Varying
