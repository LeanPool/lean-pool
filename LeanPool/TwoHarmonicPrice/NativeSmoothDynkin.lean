/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import LeanPool.TwoHarmonicPrice.NativeSmoothProcess

/-! # Native Smooth Dynkin -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι) (g : Func)

theorem val_coeff {χ : Space} {θ : CellVector →L[ℝ] ℝ} {l : ℝ}
    (e : ∀ x, χ (projectPt x) = test θ l 0 x) (t : ℝ≥0) (x : World ι) :
    coeff χ (value R g t x) =
      g.cval χ 0 *
        (test θ l 0 (X R t x) -
          ∫ r in (0 : ℝ)..(t : ℝ), operator R (test θ l 0) (X R r.toNNReal x)) := by
  rw [value, map_sub, ← (coeff χ).intervalIntegral_comp_comm (intv R g t x), mul_sub, ←
    intervalIntegral.integral_const_mul]
  simp only [← X_proj, conv_op R g e]
  exact congrArg (· - _) (congrFun (g.coeff_wave e) (X R t x))

theorem val_zero (t : ℝ≥0) (x : World ι) :
    value R g t x 0 = g.f (X R t x) - ∫ u in 0..(t : ℝ), operator R g.f (X R u.toNNReal x) := by
  have a :=
    (ContinuousMap.evalCLM ℂ (0 : Pt) : Space →L[ℂ] ℂ).intervalIntegral_comp_comm
      (intv R g t x)
  rw [value, ContinuousMap.sub_apply]
  simp only [ContinuousMap.evalCLM_apply] at a
  rw [← a]
  simp only [← X_proj, zero_op, Func.shift, ContinuousMap.coe_mk, sub_zero, Func.read]

theorem dynkin (a : IsProbabilityMeasure R.ν) :
    Martingale
      (fun t x => g.f (X R t x) - ∫ r in 0..(t : ℝ), operator R g.f (X R r.toNNReal x))
      (filtration R) R.ν := by
  simp_rw [← val_zero]
  let E : Space →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ 0
  refine
    of_sets (fun t => E.continuous.measurable.comp (val_ad R g t))
      (fun t => E.integrable_comp (val_int R g a t)) ?_
  intro s t st A hA
  change (∫ x in A, E (value R g s x) ∂R.ν) = ∫ x in A, E (value R g t x) ∂R.ν
  rw [E.integral_comp_comm (val_int R g a s).integrableOn,
    E.integral_comp_comm (val_int R g a t).integrableOn]
  apply detect
  rintro χ ⟨θ, l, e⟩
  rw [← (coeff χ).integral_comp_comm (val_int R g a s).integrableOn, ←
    (coeff χ).integral_comp_comm (val_int R g a t).integrableOn]
  simp only [val_coeff R g e, integral_const_mul]
  exact congrArg _ ((generator_law R θ l a 0).setIntegral_eq st hA)

/-- Every smooth function of the three torus coordinates, expressed on the cover. -/
theorem generator_smooth (a : IsProbabilityMeasure R.ν) (f : CoverPt → ℂ) (c : ContDiff ℝ ∞ f)
    (d : ∀ x y, projectPt x = projectPt y → f x = f y) :
    Martingale (fun t x => f (X R t x) - ∫ r in 0..(t : ℝ), operator R f (X R r.toNNReal x))
      (filtration R) R.ν :=
  dynkin R ⟨f, c, fun {_ _} => d _ _⟩ a

end Smooth
end C201.AppendixB.Selector.Common.Restart
