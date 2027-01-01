/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ParametricSolve
public import LeanPool.LiYau.Vector.CompressTime

/-! # Smooth local dependence for autonomous ODEs in Banach spaces -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace SmoothODE
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

local notation "K₀" => (ContinuousLinearMap.const ℝ (M:=E) Window)


theorem family (f : C(E, E)) (h : ContDiff ℝ ∞ f) (x : E) :
    ∃ (U : ℝ × E → PathSpace E) (r : ℝ), 0 < r ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ U z ∧ Solves f z (U z) ∧
        dist (U z) (K₀ x) < r ∧
        ∀ w, dist w (K₀ x) < r → Solves f z w → U z = w := by
  obtain ⟨G,r,p,e,j⟩ := solve _ (picard_smooth f h) (K₀ x)
  let A := fun z : ℝ × E => (z.1,K₀ z.2)
  have c : ContDiff ℝ ∞ A := contDiff_fst.prodMk ((K₀).contDiff.comp contDiff_snd)
  have d : ContinuousAt (G ∘ A) (0,x) :=
    j.self_of_nhds.1.continuousAt.comp (f:=A) (x:=(0,x)) c.continuous.continuousAt
  have b : G (A (0,x)) ∈ ball (K₀ x) r := e.symm ▸ mem_ball_self p
  refine ⟨G ∘ A,r,p,?_⟩
  filter_upwards [(c.continuous.tendsto (0,x)).eventually j,d.eventually
    (isOpen_ball.mem_nhds b)] with z k i
  exact ⟨k.1.comp z c.contDiffAt,k.2.1,i,k.2.2⟩

theorem flow (f : E → E) (h : ContDiff ℝ ∞ f) (x : E) :
    ∃ F : ℝ × E → E, (∀ y, F (0,y) = y) ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ F z ∧
        HasDerivAt (fun t => F (t,z.2)) (f (F z)) z.1 := by
  let g : C(E,E) := ⟨f,h.continuous⟩
  obtain ⟨U,ρ,_,j⟩ := family g h x
  obtain ⟨δ,p,m⟩ := Metric.mem_nhds_iff.mp j
  let r := δ/2
  have q : 0 < r := half_pos p
  have b (y : E) (i : dist y x < δ) : (r,y) ∈ ball ((0:ℝ),x) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos q]
    exact ⟨half_lt_self p,i⟩
  let F := fun z : ℝ × E =>
    if dist z.2 x < δ then U (r,z.2) (clamp (z.1/r)) else z.2
  refine ⟨F,fun y => ?_,?_⟩
  · by_cases i : dist y x < δ
    · simp only [F,i,ite_true,zero_div]
      exact (m (b y i)).2.1.at_zero
    simp [F,i]
  let a : Window := ⟨1,by norm_num [Window]⟩
  have l : F =ᶠ[𝓝 ((0:ℝ),x)] fun z => U z a := by
    filter_upwards [ball_mem_nhds ((0:ℝ),x) q] with z v
    have H := m (ball_subset_ball (half_le_self p.le) v)
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at v
    have i := v.2.trans (half_lt_self p)
    have D := m (b z.2 i)
    let u : Window := ⟨z.1/r,scale_mem v.1⟩
    have S := D.2.1.compress_time u
    have Z : (r*u.val,z.2) = z := Prod.ext (mul_div_cancel₀ _ q.ne') rfl
    rw [Z] at S
    have T := H.2.2.2 _ ((compress_dist _ _ x).trans_lt D.2.2.1) S
    rw [T]
    simp [F,i,compress,a,u]
  filter_upwards [eventually_eventually_nhds.mpr l,j,ball_mem_nhds ((0:ℝ),x) q] with z k J v
  have evaluation := ((ContinuousMap.evalCLM ℝ (M := E) a).contDiff.contDiffAt).comp z J.1
  refine ⟨evaluation.congr_of_eventuallyEq k, ?_⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at v
  have i := v.2.trans (half_lt_self p)
  simp only [F,i,ite_true]
  exact (m (b z.2 i)).2.1.time_deriv v.1

end SmoothODE
end
end LiYau.VectorForm
