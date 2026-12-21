/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.OU.Form
public import LeanPool.LiYau.Book.WeakCut
public import LeanPool.LiYau.Book.Limit

/-! # Lifting smooth functions of finite Gaussian energy to the closed form -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped Manifold ContDiff
namespace LiYau.OU
noncomputable section
open VectorForm

/-- The real square-integrable functions for the reference Gaussian measure. -/
abbrev H := Lp ℝ 2 γ

theorem lift {f : ℝ → ℝ} (c : ContDiff ℝ ∞ f) (m : MemLp f 2 γ) (b : MemLp (deriv f) 2 γ) :
    ∃ u : Domain, ⇑(D.j u) =ᵐ[γ] f ∧ ⇑(grad u) =ᵐ[γ] deriv f := by
  obtain ⟨C,φ,h,g⟩ := Book.Sobolev.smooth_cutoffs ℝ
  choose w W using fun n => smooth_mem γ V (contMDiff_iff_contDiff.mpr ((h n).1.mul c))
    (h n).2.1.mul_right
  let z : Option Unit → H := fun i => match i with
    | none => m.toLp f
    | some _ => b.toLp (deriv f)
  have L (i : Option Unit) : Tendsto (fun n => (w n).val i) atTop (𝓝 (z i)) := by
    cases i with
    | none =>
      refine Book.dominated (f:=fun n => φ n * f) m.norm
        (Eventually.of_forall fun n => W n none) m.coeFn_toLp ?_ ?_
      · filter_upwards with n
        filter_upwards with x
        rw [Pi.mul_apply,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((h n).2.2.2 x)
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [g x] with n hn
      simp [hn.self_of_nhds]
    | some i =>
      have A (n) : ⇑((w n).val (some i)) =ᵐ[γ] deriv (φ n*f) := by
        rw [← horizontal_eq]
        exact W n (some i)
      refine Book.dominated (f:=fun n => deriv (φ n*f)) (b.norm.add (m.norm.const_mul (C:ℝ)))
        (Eventually.of_forall A) b.coeFn_toLp ?_ ?_
      · filter_upwards with n
        filter_upwards with x
        rw [deriv_mul ((h n).1.differentiable (by simp) x) (c.differentiable (by simp) x)]
        apply (norm_add_le _ _).trans
        rw [norm_mul,norm_mul,add_comm]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ((h n).2.2.2 x))
          (mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz (h n).2.2.1) (norm_nonneg _))
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [g x] with n hn
      have equalNear : φ n * f =ᶠ[𝓝 x] f := by
        simpa using hn.mul (EventuallyEq.rfl (f := f))
      exact (EventuallyEq.deriv_eq equalNear).symm
  have Y : Tendsto (fun n => (w n).val) atTop (𝓝 (WithLp.toLp 2 z)) :=
    (PiLp.continuous_toLp 2 (fun _ : Option Unit => H)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr L)
  have R : WithLp.toLp 2 z ∈ (VectorForm.core γ V).topologicalClosure :=
    (VectorForm.core γ V).isClosed_topologicalClosure.mem_of_tendsto Y
      (Eventually.of_forall fun n => (w n).property)
  exact ⟨⟨_,R⟩,m.coeFn_toLp,b.coeFn_toLp⟩
end
end LiYau.OU
