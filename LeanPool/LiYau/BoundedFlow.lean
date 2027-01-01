/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Comparison of bounded dissipative flows -/

@[expose] public section

open Set NormedSpace
namespace LiYau
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The operator exponential at time `t` for a bounded linear generator `A`. -/
def flow (A : H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H := exp (t • A)

omit [CompleteSpace H] in
@[simp] theorem flow_zero (A : H →L[ℝ] H) (x : H) : flow A 0 x = x := by
  simp [flow]

theorem flow_add (A : H →L[ℝ] H) (s t : ℝ) (x : H) :
    flow A (s+t) x = flow A s (flow A t x) := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  unfold flow
  rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)]
  rfl

theorem flow_deriv (A : H →L[ℝ] H) (x : H) (t : ℝ) :
    HasDerivAt (fun s => flow A s x) (flow A t (A x)) t := by
  simpa only [flow, map_zero, add_zero, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply] using
    (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t x)

variable {A B : H →L[ℝ] H}

omit [CompleteSpace H] in
theorem flow_commute (h : Commute A B) (t : ℝ) (x : H) :
    A (flow B t x) = flow B t (A x) :=
  DFunLike.congr_fun (h.smul_right t).exp_right.eq x

theorem flow_contract (ha : ∀ x, inner ℝ x (A x) ≤ 0) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖flow A t x‖ ≤ ‖x‖ := by
  have d := fun s => (flow_deriv A x s).norm_sq
  have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_univ : Convex ℝ (univ : Set ℝ))
    (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt).continuousOn
    (fun s _ => (d s).hasDerivWithinAt) (fun s _ => by
      rw [← flow_commute (Commute.refl A)]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _))
  have b := m (mem_univ 0) (mem_univ t) ht
  simp only [flow_zero] at b
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b

theorem flow_compare (ha : ∀ x, inner ℝ x (A x) ≤ 0)
    (hb : ∀ x, inner ℝ x (B x) ≤ 0) (h : Commute A B)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖flow A t x - flow B t x‖ ≤ ‖A x - B x‖ * t := by
  let f (s : ℝ) := flow A s (flow B (t-s) x)
  let g (s : ℝ) := flow A s (flow B (t-s) (A x - B x))
  have d (s : ℝ) : HasDerivAt f (g s) s := by
    have e := (flow_deriv B x (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)
    have k := (hasDerivAt_exp_smul_const A s).clm_apply e
    have c := flow_commute h (t-s) x
    unfold flow at c
    rw [sub_eq_add_neg t s] at c
    simpa only [Function.comp_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      neg_smul, one_smul, map_neg, sub_eq_add_neg, map_add, f, g, flow, c] using k
  have b (s : ℝ) (hs : s ∈ Icc 0 t) : ‖g s‖ ≤ ‖A x - B x‖ :=
    (flow_contract ha hs.1 _).trans (flow_contract hb (sub_nonneg.mpr hs.2) _)
  have e := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (d s).hasDerivWithinAt) b (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [f, abs_of_nonneg ht] using e

end
end LiYau
