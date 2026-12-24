/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.VagueHeat
public import LeanPool.LiYau.InitialTrace

/-! # A single integrable weight for all sufficiently early heat averages -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped CompactlySupported
namespace LiYau.GradientKernel
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] (G : GradientKernel X) {A Λ δ t : ℝ}

variable [SecondCountableTopology X] [GeodesicSpace X] {c : ℝ}

omit [ProperSpace X] in
theorem test_bound (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : G.LY A Λ δ)
    (hc : 0 < c) (o : X) (f : C_c(X, ℝ)) :
    ∃ B : ℝ, ∀ t ∈ Ioo 0 (c/2), ∀ z,
      (∫ x, ‖G.p t z x * f x‖ ∂G.μ) ≤ B * G.p c o z := by
  have a := half_pos hc
  obtain ⟨C,hC,k⟩ := InitialTrace.dominated (G.p_cont a o) (G.pos _ a o) f
  refine ⟨C * (2:ℝ)^(A/δ) * Real.exp (Λ*c/δ),?_⟩
  intro t ht z
  have e : c/2 + t < c := by linarith [ht.2]
  have r := add_pos a ht.1
  have i : Integrable (fun x => G.p (c/2) o x * G.p t x z) G.μ :=
    Integrable.of_integral_ne_zero ((G.semigroup _ a _ ht.1 o z).symm.trans_ne
      (G.pos _ r o z).ne')
  calc
    _ ≤ ∫ x, C * (G.p (c/2) o x * G.p t x z) ∂G.μ := by
      apply integral_mono (G.test_integrable f ht.1 z).norm (i.const_mul _)
      intro x
      simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (G.pos _ ht.1 z x)]
      rw [G.symm t z x,← mul_assoc,mul_comm (G.p t x z)]
      exact mul_le_mul_of_nonneg_right (k x) (G.pos _ ht.1 x z).le
    _ = C * G.p (c/2+t) o z := by rw [integral_const_mul,← G.semigroup _ a _ ht.1]
    _ ≤ _ := by
      have j := G.kernel_harnack_of_LY hδ L r e o o z
      simp only [dist_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,add_zero] at j
      have q : (c/(c/2+t))^(A/δ) ≤ (2:ℝ)^(A/δ) :=
        Real.rpow_le_rpow (by positivity) ((div_le_iff₀ r).mpr (by linarith [ht.1])) (by positivity)
      have u := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self c r.le) hΛ) hδ.le)
      apply (mul_le_mul_of_nonneg_left j hC).trans
      have p := (G.pos _ hc o z).le
      convert mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left q p) u
          (Real.exp_pos _).le (by positivity)) hC using 1
      ring

end
end LiYau.GradientKernel
