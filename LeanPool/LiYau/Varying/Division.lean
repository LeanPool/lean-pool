/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.JointWord

/-! # Smooth division by a power of the radius from vanishing derivatives -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]


variable [FiniteDimensional ℝ F] {f : E → ℝ → F} {n : ℕ}

omit [FiniteDimensional ℝ F] in
theorem radial_derivative (c : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (fun z : E × ℝ => deriv (f z.1) z.2) := by
  simp only [deriv]
  exact (partial_joint c).clm_apply contDiff_const

omit [FiniteDimensional ℝ F] in
theorem radial_integral {g : E → ℝ → F} (c : ContDiff ℝ ∞ g.uncurry) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => ∫ t : ℝ in 0..1, t^n • g z.1 (t*z.2)) := by
  have h : ContDiff ℝ ∞ (fun z : (E × ℝ) × ℝ => z.2^n • g z.1.1 (z.2*z.1.2)) :=
    (contDiff_snd.pow n).smul (c.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))))
  exact h.parametric_intervalIntegral

theorem division (c : ContDiff ℝ ∞ f.uncurry)
    (j : ∀ x, ∀ k < n, iteratedDeriv k (f x) 0 = 0) :
    ∃ g : E → ℝ → F, ContDiff ℝ ∞ g.uncurry ∧ ∀ x a, f x a = a^n • g x a := by
  let _ := FiniteDimensional.completeSpace ℝ F
  induction n generalizing f with
  | zero => exact ⟨f,c,by simp⟩
  | succ n ih =>
    obtain ⟨g,b,k⟩ := ih (f:=fun x => deriv (f x)) (radial_derivative c)
      (fun x i l => by rw [← iteratedDeriv_succ']; exact j x (i+1) (by omega))
    refine ⟨fun x a => ∫ t : ℝ in 0..1, t^n • g x (t*a),radial_integral b n,?_⟩
    intro x a
    have d := (freeze (f:=f) x c).differentiable (by simp)
    have h (t : ℝ) : HasDerivAt (fun t => f x (t*a)) (a^(n+1) • t^n • g x (t*a)) t := by
      have l := (d (t*a)).hasDerivAt.scomp t ((hasDerivAt_id' t).mul_const a)
      rw [k,mul_pow,one_mul,smul_smul] at l
      rw [smul_smul,pow_succ]
      convert l using 2 <;> simp [mul_comm,mul_assoc]
    have u : Continuous (fun t : ℝ => a^(n+1) • t^n • g x (t*a)) :=
      continuous_const.smul ((continuous_id.pow n).smul
        (b.continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const))))
    have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => h t) (u.intervalIntegrable 0 1)
    have e : f x 0 = 0 := by simpa using j x 0 (Nat.succ_pos n)
    rw [intervalIntegral.integral_smul,zero_mul,one_mul,e,sub_zero] at v
    exact v.symm
end
end LiYau.Varying
