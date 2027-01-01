/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import LeanPool.LiYau.Operator.Transport

/-! # Small exponentials detect intertwining operators without a bound on the intertwiner -/

@[expose] public section

open Set Filter Topology Metric NormedSpace
namespace LiYau
noncomputable section
namespace SmallExp
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem small {x y : A} (hx : ‖x - 1‖ ≤ 1 / 5) (hy : ‖y - 1‖ ≤ 1 / 5) (d : A) :
    ‖x * d * y - d‖ ≤ ‖d‖ / 2 := by
  have t := (norm_mul_le (x-1) d).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have s := (norm_mul_le d (y-1)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have u := (norm_mul_le ((x-1)*d) (y-1)).trans (mul_le_mul t hy (norm_nonneg _) (by positivity))
  rw [show x*d*y-d = (x-1)*d*(y-1)+(x-1)*d+d*(y-1) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le ((x-1)*d*(y-1)) ((x-1)*d),norm_nonneg d]

private theorem intertwine {x y p : A} (h : exp x * p = p * exp y)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ‖exp (t • x) - 1‖ ≤ 1 / 5)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, ‖exp (t • -y) - 1‖ ≤ 1 / 5) : x*p = p*y := by
  let d := x*p - p*y
  let f := fun t : ℝ => exp (t • x)*p*exp (t • -y) - t • d
  let g := fun t : ℝ => exp (t • x)*d*exp (t • -y) - d
  have a (t : ℝ) : HasDerivAt f (g t) t := by
    have e := (((hasDerivAt_exp_smul_const x t).mul_const p).mul
      (hasDerivAt_exp_smul_const' (-y) t)).sub ((hasDerivAt_id' t).smul_const d)
    convert e using 1
    unfold g d
    rw [one_smul]
    noncomm_ring
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (a t).hasDerivWithinAt) (fun t m => small (hx t m) (hy t m) d)
    (convex_Icc (0:ℝ) 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simp only [f,one_smul,zero_smul,exp_zero,one_mul,mul_one,sub_zero,h,norm_one] at b
  let := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [mul_assoc,← exp_add_of_commute (Commute.neg_right (Commute.refl y)),add_neg_cancel,
    exp_zero,mul_one,sub_right_comm p d p,sub_self,zero_sub,norm_neg] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖d‖ = 0 by linarith [norm_nonneg d]))

/-- A conjugate close to the identity has a uniformly bounded infinitesimal
generator, provided the original generator is small. -/
theorem conjugate_bound (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    ∃ r > (0:ℝ), ∃ U ∈ 𝓝 (1:A), ∀ x p q : A, ‖x‖ < r → p*q = 1 →
      q*p = 1 → p*exp x*q ∈ U → ‖p*x*q‖ ≤ 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ A
  have a : Continuous (exp : A → A) := exp_continuous
  obtain ⟨r,hr,l⟩ := Metric.continuousAt_iff.mp (a.continuousAt (x:=0)) (1/5) (by norm_num)
  have e : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 :=
    hasStrictFDerivAt_exp_zero
  have m := e.map_nhds_eq_of_equiv
  rw [exp_zero] at m
  have k {x : A} (h : ‖x‖ < r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖exp (t • x) - 1‖ ≤ 1/5 := by
    rw [← dist_eq_norm,← exp_zero (𝔸:=A)]
    apply le_of_lt
    apply l
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt h
  refine ⟨r,hr,exp '' ball 0 (min r 1),?_,?_⟩
  · rw [← m]
    exact image_mem_map (ball_mem_nhds _ (by positivity))
  rintro x p q hx hp hq ⟨y,hy,ey⟩
  rw [mem_ball,dist_zero_right,lt_min_iff] at hy
  have u : exp y * p = p * exp x := by rw [ey,mul_assoc,hq,mul_one]
  have v := intertwine u (k hy.1) (k (by rwa [norm_neg]))
  rw [← v,mul_assoc,hp,mul_one]
  exact hy.2.le

end SmallExp
end
end LiYau
