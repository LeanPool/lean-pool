/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.CurvePacking
public import LeanPool.LiYau.Operator.ExpIntertwine

/-! # Polynomial bounds for conjugates of infinitesimal generators -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsHaarMeasure]
  [IsIsometricSMul X X] [ProperSpace X]

namespace PolynomialGrowth

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem conjugate (p : PolynomialGrowth μ 1) (F : X →* A) (c : Continuous F)
    (γ : ℝ → X) (j : Continuous γ) (D : A) (l : ∀ t, F (γ t) = NormedSpace.exp (t • D)) :
    ∃ C d : ℝ, 0 < C ∧ 0 ≤ d ∧
      ∀ x : X, ‖F x * D * F x⁻¹‖ ≤ C * (1 + dist x 1)^d := by
  obtain ⟨r,hr,U,hU,b⟩ := SmallExp.conjugate_bound A
  obtain ⟨s,hs,i⟩ := Metric.mem_nhds_iff.mp
    (c.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (F 1) by rwa [map_one]))
  obtain ⟨t,ht,k⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun u : ℝ => u • D) 0 by fun_prop) r hr
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=t/2)).exists_bound_of_continuousOn
    ((j.dist (continuous_const (y:=(1:X)))).continuousOn)
  have m : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,by positivity⟩)
  obtain ⟨C,d,hC,hd,h⟩ := p
  let L := M+s/2+2
  have lp : 0 < L := by unfold L; positivity
  have v : 0 < μ.real (ball (1:X) (s/2)) :=
    ENNReal.toReal_pos (measure_ball_pos μ 1 (by positivity)).ne' measure_ball_lt_top.ne
  refine ⟨C*L^d*4/(t*μ.real (ball (1:X) (s/2))),d,by positivity,hd,fun x => ?_⟩
  let f := fun u => x*γ u*x⁻¹
  let R := M+2*dist x 1+1
  have a (u) (hu : u ∈ Icc 0 (t/2)) : dist (f u) 1 ≤ R := by
    have e : dist (f u) (x*γ u) = dist x 1 := by
      unfold f
      rw [show dist (x*γ u*x⁻¹) (x*γ u) = dist x⁻¹ 1 by simpa using dist_mul_left (x*γ u) x⁻¹ 1]
      simpa [dist_comm] using (dist_mul_left x x⁻¹ 1).symm
    have g : dist (x*γ u) x = dist (γ u) 1 := by simpa using dist_mul_left x (γ u) 1
    have w := hM u hu
    rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg] at w
    unfold R
    linarith [dist_triangle (f u) (x*γ u) 1,dist_triangle (x*γ u) x 1]
  have z : t/2*‖F x * D * F x⁻¹‖/2 * μ.real (ball (1:X) (s/2)) ≤
      μ.real (ball 1 (R+s/2)) := by
    refine curve f (by positivity) (norm_nonneg _) a ?_
    intro u hu w hw h₁
    have h₂ : (f u)⁻¹*f w ∈ ball (1:X) s := by
      rw [mem_ball,← dist_mul_left (f u),mul_inv_cancel_left,mul_one,dist_comm]
      linarith
    have h₃ : F ((f u)⁻¹*f w) ∈ U := i h₂
    have h₄ : F ((f u)⁻¹*f w) = F x * NormedSpace.exp ((w-u) • D) * F x⁻¹ := by
      let := NormedAlgebra.restrictScalars ℚ ℝ A
      have q : F (γ u)⁻¹ = NormedSpace.exp (-(u • D)) := by
        have o : F (γ u) * NormedSpace.exp (-(u • D)) = 1 := by
          rw [l,← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
            add_neg_cancel,NormedSpace.exp_zero]
        rw [← mul_one (F (γ u)⁻¹),← o,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
      rw [show (f u)⁻¹*f w = x*((γ u)⁻¹*γ w)*x⁻¹ by unfold f;group,
        map_mul,map_mul,map_mul,q,l,← NormedSpace.exp_add_of_commute
          ((Commute.smul_left (Commute.smul_right (Commute.refl D) w) u).neg_left),
          sub_smul,sub_eq_neg_add]
    rw [h₄] at h₃
    have h₅ := k (show dist (w-u) 0 < t by
      rw [Real.dist_eq,sub_zero,abs_lt];constructor <;> linarith [hu.1,hu.2,hw.1,hw.2])
    rw [zero_smul,dist_zero_right] at h₅
    have h₆ := b _ (F x) (F x⁻¹) h₅ (by rw [← map_mul,mul_inv_cancel,map_one])
      (by rw [← map_mul,inv_mul_cancel,map_one]) h₃
    rwa [mul_smul_comm,smul_mul_assoc,norm_smul,Real.norm_eq_abs,abs_sub_comm] at h₆
  have e : 1 ≤ R+s/2 := by unfold R;linarith [dist_nonneg (x:=x) (y:=1)]
  have g : R+s/2 ≤ L*(1+dist x 1) := by
    unfold R L
    nlinarith [dist_nonneg (x:=x) (y:=1)]
  have y := z.trans ((h _ e).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by linarith) g hd) hC.le))
  rw [Real.mul_rpow lp.le (by positivity)] at y
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end PolynomialGrowth
end
end LiYau.FormData.IsDirichlet
