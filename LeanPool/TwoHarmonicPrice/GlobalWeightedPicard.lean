/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponentially weighted Picard iteration on a whole compact interval -/

@[expose] public section

noncomputable section

open Function Set MeasureTheory
open scoped NNReal Topology

namespace C201.AppendixB.GlobalIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {L : ℝ} (hL : 0 ≤ L)
variable (F : ℝ → E → E) (hF : Continuous (uncurry F))
variable (rate : ℝ) (g : C(Icc (0 : ℝ) L, E))

private def integrand (s : ℝ) : E :=
  F s (Real.exp (rate * s) • g (projIcc 0 L hL s))

omit [CompleteSpace E] in
include hF in
private theorem integrand_continuous : Continuous (integrand hL F rate g) := by
  have hg := g.continuous.comp (continuous_projIcc (a := 0) (b := L) (h := hL))
  exact
    hF.comp
      (continuous_id.prodMk
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hg))

private def primitive (z : E) (t : ℝ) : E :=
  z + ∫ s in 0..t, integrand hL F rate g s

include hF in
private theorem primitive_deriv (z : E) (t : ℝ) :
    HasDerivAt (primitive hL F rate g z) (integrand hL F rate g t) t :=
  ((integrand_continuous hL F hF rate g).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add z

private def weightedPicard (z : E) : C(Icc (0 : ℝ) L, E)
    where
  toFun t := Real.exp (-(rate * t.val)) • primitive hL F rate g z t
  continuous_toFun := by
    have hp : Continuous (primitive hL F rate g z) :=
      continuous_iff_continuousAt.mpr
        (fun t ↦ (primitive_deriv hL F hF rate g z t).continuousAt)
    exact
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtypeVal).neg).smul
        (hp.comp continuous_subtypeVal)

private theorem weighted_mass_bound {rate : ℝ} (hRate : 0 < rate) (t D : ℝ) (hD : 0 ≤ D) :
    Real.exp (-(rate * t)) * (∫ s in 0..t, Real.exp (rate * s) * D) ≤ rate⁻¹ * D := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_left Real.exp (ne_of_gt hRate), mul_zero, integral_exp,
    Real.exp_zero, smul_eq_mul, Real.exp_neg]
  have hp := Real.exp_pos (rate * t)
  calc
    _ = (1 - (Real.exp (rate * t))⁻¹) * (rate⁻¹ * D) := by field_simp [hp.ne', hRate.ne']
    _ ≤ 1 * (rate⁻¹ * D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [inv_pos.mpr hp]
    _ = _ := one_mul _

private theorem weightedPicard_dist (K : ℝ≥0) (hRate : 0 < rate)
    (hLip : ∀ s, LipschitzWith K (F s)) (z : E)
    (g₁ g₂ : C(Icc (0 : ℝ) L, E)) :
    dist (weightedPicard hL F hF rate g₁ z) (weightedPicard hL F hF rate g₂ z) ≤
      ((K : ℝ) / rate) * dist g₁ g₂ := by
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  let H₁ := integrand hL F rate g₁
  let H₂ := integrand hL F rate g₂
  have c₁ : Continuous H₁ := integrand_continuous hL F hF rate g₁
  have c₂ : Continuous H₂ := integrand_continuous hL F hF rate g₂
  change dist (Real.exp (-(rate * t.val)) • (z + ∫ s in 0..t.val, H₁ s))
    (Real.exp (-(rate * t.val)) • (z + ∫ s in 0..t.val, H₂ s)) ≤ _
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (c₁.intervalIntegrable _ _)
      (c₂.intervalIntegrable _ _)]
  have hpoint (s : ℝ) : ‖H₁ s - H₂ s‖ ≤ Real.exp (rate*s) * ((K : ℝ) * dist g₁ g₂) := by
    let p := projIcc 0 L hL s
    have h := (hLip s).dist_le_mul (Real.exp (rate*s) • g₁ p) (Real.exp (rate*s) • g₂ p)
    rw [dist_eq_norm] at h
    refine h.trans ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← dist_eq_norm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) p) K.val_nonneg) (Real.exp_pos _).le
  have hI : ‖∫ s in 0..t.val, H₁ s - H₂ s‖ ≤
      ∫ s in 0..t.val, Real.exp (rate*s) * ((K : ℝ) * dist g₁ g₂) := by
    apply (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
    apply intervalIntegral.integral_mono_on t.property.1 ((c₁.sub c₂).norm.intervalIntegrable _ _)
      ((show Continuous (fun s : ℝ ↦ Real.exp (rate*s) * ((K : ℝ) * dist g₁ g₂)) by
        fun_prop).intervalIntegrable _ _)
    exact fun s _ ↦ hpoint s
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    _ ≤ rate⁻¹ * ((K : ℝ) * dist g₁ g₂) := weighted_mass_bound hRate _ _ (by positivity)
    _ = _ := by ring

/-- A continuous, uniformly state-Lipschitz vector field admits a solution on the
whole prescribed interval. The globally defined primitive supplies actual derivatives
also at each endpoint. Values away from this interval need not solve the equation. -/
theorem exists_solution_of_uniform_lipschitz (hL : 0 ≤ L) (F : ℝ → E → E)
    (hF : Continuous (uncurry F)) (K : ℝ≥0) (hLip : ∀ s, LipschitzWith K (F s)) (z : E) :
    ∃ u : ℝ → E, u 0 = z ∧ ∀ t ∈ Icc 0 L, HasDerivAt u (F t (u t)) t := by
  let rate : ℝ := (K : ℝ) + 1
  have hRate : 0 < rate := by dsimp [rate]; positivity
  let q : ℝ≥0 := ⟨(K : ℝ) / rate, by positivity⟩
  let T := fun g ↦ weightedPicard hL F hF rate g z
  have hT : ContractingWith q T := by
    constructor
    · change (K : ℝ) / rate < 1
      exact (div_lt_one hRate).2 (by dsimp [rate]; linarith)
    · exact LipschitzWith.of_dist_le_mul (weightedPicard_dist hL F hF rate K hRate hLip z)
  let g := hT.fixedPoint T
  have hfixed : T g = g := hT.fixedPoint_isFixedPt
  let u := primitive hL F rate g z
  refine ⟨u, by simp [u, primitive], ?_⟩
  intro t ht
  have hval := congrArg (fun c : C(Icc (0 : ℝ) L, E) ↦ c ⟨t, ht⟩) hfixed
  change Real.exp (-(rate * t)) • u t = g ⟨t, ht⟩ at hval
  have hread : Real.exp (rate * t) • g ⟨t, ht⟩ = u t := by
    rw [← hval, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hd := primitive_deriv hL F hF rate g z t
  simpa only [integrand, projIcc_of_mem _ ht, hread] using hd

end C201.AppendixB.GlobalIVP
