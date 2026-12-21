/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import LeanPool.LiYau.Vector.Shear

/-! # A smooth local change of variables with prescribed Jacobian -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : E → ℝ} {v o x : E} {l : E →L[ℝ] ℝ}

/-- The displacement used to prescribe the local Jacobian of a shear. -/
def displacement (ρ : E → ℝ) (o v : E) (l : E →L[ℝ] ℝ) (x : E) :=
  ∫ s in (0:ℝ)..l (x-o), (ρ (x + (s-l (x-o)) • v) - 1)

theorem displacement_smooth (h : ContDiff ℝ ∞ ρ) (o v : E) (l : E →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (displacement ρ o v l) := by
  let g : E → ℝ → ℝ := fun x s => ρ (x + (l (x-o)*s-l (x-o)) • v) - 1
  have d : ContDiff ℝ ∞ g.uncurry := by
    unfold g Function.uncurry
    fun_prop
  have m := ContDiff.parametric_integral (μ:=volume) (isCompact_Icc (a:=(0:ℝ)) (b:=1))
    Ioc_subset_Icc_self (by simp) d
  have e : displacement ρ o v l =
      fun x => l (x-o) • ∫ s in Ioc (0:ℝ) 1, g x s := by
    funext x
    rw [← intervalIntegral.integral_of_le zero_le_one]
    by_cases q : l (x-o) = 0
    · simp [displacement,q]
    unfold g
    rw [intervalIntegral.integral_comp_mul_left
      (fun s => ρ (x + (s-l (x-o)) • v) - 1) q,mul_zero,mul_one,smul_inv_smul₀ q]
    rfl
  rw [e]
  exact (l.contDiff.comp (contDiff_id.sub contDiff_const)).smul m

theorem displacement_derivative (h : ContDiff ℝ ∞ ρ) (o x : E) (b : l v = 1) :
    fderiv ℝ (displacement ρ o v l) x v = ρ x - 1 := by
  let f := fun s => ρ (x + (s-l (x-o)) • v) - 1
  have c : Continuous f := by unfold f; fun_prop
  have d := intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable (0:ℝ) (l (x-o))) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have j : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have p :=
    ((displacement_smooth h o v l).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 j
  have m : HasDerivAt (fun t => l (x-o) + t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add _
  have g : HasDerivAt (fun t => ∫ s in (0:ℝ)..l (x-o)+t, f s) (ρ x - 1) 0 := by
    have d' : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f (l (x-o))) (l (x-o)+0) := by
      simpa using d
    simpa [f,Function.comp_def] using d'.comp 0 m
  have q : HasDerivAt (displacement ρ o v l ∘ fun t : ℝ => x + t • v) (ρ x - 1) 0 := by
    apply g.congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply,displacement,show x+t • v-o = x-o+t • v by abel,
      map_add,map_smul,smul_eq_mul,b,mul_one]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only [f]
    rw [add_assoc,← add_smul,show t+(s-(l (x-o)+t)) = s-l (x-o) by ring]
  simpa using p.unique q

theorem shear_volume [FiniteDimensional ℝ E] (h : ContDiff ℝ ∞ ρ) (o : E) (b : l v = 1) :
    let G := shear v (displacement ρ o v l)
    ContDiff ℝ ∞ G ∧ G o = o ∧ ∀ x, (fderiv ℝ G x).det = ρ x := by
  have d := displacement_smooth h o v l
  refine ⟨contDiff_id.add (d.smul contDiff_const),by simp [shear,displacement],fun x => ?_⟩
  rw [shear_jacobian v (d.differentiable (by simp) x),displacement_derivative h o x b]
  ring

end
end LiYau.VectorForm
