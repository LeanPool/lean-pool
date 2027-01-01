/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import LeanPool.LiYau.Vector.Joint

/-! # Mixed time and space derivatives at a single point -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {t s R : ℝ} {u w : ℝ → X → ℝ} {A : ι → X → ℝ}
local notation "P" => ModelWithCorners.prod 𝓘(ℝ,ℝ) I
local notation "S" => 𝓘(ℝ,ℝ)


theorem mixed_at {F : ℝ × ℝ → ℝ} (l : ContDiffAt ℝ ∞ F (t, 0)) :
    HasDerivAt (fun s => deriv (fun r => F (s,r)) 0)
      (deriv (fun r => deriv (fun s => F (s,r)) t) 0) t := by
  have b := (l.fderiv_right (m:=1) (by simp)).differentiableAt one_ne_zero
  have a (s r : ℝ) := (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)
  have d (s r : ℝ) := (hasDerivAt_const r s).prodMk (hasDerivAt_id' r)
  have p := (b.hasFDerivAt.comp_hasDerivAt (f:=fun s => (s,0)) t (a t 0)).clm_apply
    (hasDerivAt_const t ((0:ℝ),(1:ℝ)))
  have q := (b.hasFDerivAt.comp_hasDerivAt (f:=fun r => (t,r)) 0 (d t 0)).clm_apply
    (hasDerivAt_const 0 ((1:ℝ),(0:ℝ)))
  have e := (l.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have w : (fun r => deriv (fun s => F (s,r)) t) =ᶠ[𝓝 0]
      fun r => fderiv ℝ F (t,r) (1,0) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0:ℝ)).eventually e]
      with r hr
    exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (a t r)).deriv
  erw [w.deriv_eq,q.deriv]
  simp only [map_zero,add_zero] at p ⊢
  rw [l.isSymmSndFDerivAt (by simp) (0,1) (1,0)]
  apply p.congr_of_eventuallyEq
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto t).eventually e] with s h
  exact ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (d s 0)).deriv

theorem testing_line [I.Boundaryless] (v : Field I X) (x : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ ContMDiffAt S I ∞ γ 0 ∧
      ∀ f : X → ℝ, CMDiffAt ∞ f x → deriv (f ∘ γ) 0 = horizontal v f x := by
  let e := extChartAt I x
  let u := mvfderiv I e x (v.val x)
  let a := fun t : ℝ => e x + t • u
  have b : a 0 = e x := by simp [a]
  have c : ContMDiffAt S I ∞ (e.symm ∘ a) 0 := by
    have d : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (a 0) := by
      rw [b]
      exact (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt
        (extChartAt_target_mem_nhds x)
    exact d.comp 0 (show ContDiffAt ℝ ∞ a 0 by unfold a; fun_prop).contMDiffAt
  have j := e.left_inv (mem_extChartAt_source (I:=I) x)
  refine ⟨e.symm ∘ a,by rw [Function.comp_apply,b,j],c,?_⟩
  intro f h
  have l : f ∘ e.symm ∘ e =ᶠ[𝓝 x] f := by
    filter_upwards [chart_source_mem_nhds H x] with y hy
    exact congrArg f (e.left_inv (show y ∈ (extChartAt I x).source by rwa [extChartAt_source]))
  have t : ContMDiffAt 𝓘(ℝ,E) S ∞ (f ∘ e.symm) (e x) :=
    (show CMDiffAt ∞ f (e.symm (e x)) from j.symm ▸ h).comp _
      ((contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt (extChartAt_target_mem_nhds x))
  have p := horizontal_congr v l
  change mvfderiv I ((f ∘ e.symm) ∘ e) x (v.val x) = _ at p
  rw [mvfderiv_comp_apply _ (t.mdifferentiableAt (by simp))
    ((contMDiffAt_extChartAt (n:=∞)).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv] at p
  have m : HasDerivAt a u 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add (e x)
  have r : DifferentiableAt ℝ (f ∘ e.symm) (a 0) := b.symm ▸ t.contDiffAt.differentiableAt (by simp)
  exact ((r.hasFDerivAt.comp_hasDerivAt 0 m).deriv).trans (by rw [b]; exact p)


theorem Joint.exchange [I.Boundaryless] (h : Joint I u t x) (v : Field I X) :
    HasDerivAt (fun s => horizontal v (u s) x) (horizontal v (VectorForm.dt u t) x) t := by
  obtain ⟨γ,e,c,b⟩ := testing_line v x
  let F : ℝ × ℝ → ℝ := fun q => u q.1 (γ q.2)
  have l : ContDiffAt ℝ ∞ F (t,0) := by
    have j : ContMDiffAt P S ∞ u.uncurry (t,γ 0) := by rw [e]; exact h.self_of_nhds
    have y : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) P ∞ (fun q : ℝ × ℝ => (q.1,γ q.2)) (t,0) :=
      (contDiffAt_fst.contMDiffAt).prodMk (c.comp (t,0) contDiffAt_snd.contMDiffAt)
    exact (j.comp (f:=fun q : ℝ × ℝ => (q.1,γ q.2)) (t,0) y).contDiffAt
  have q := mixed_at l
  rw [← b _ h.dt.space]
  apply q.congr_of_eventuallyEq
  have m : ∀ᶠ s in 𝓝 t, Joint I u s x :=
    ((continuous_id.prodMk continuous_const).tendsto t).eventually h.eventually_nhds
  filter_upwards [m] with s hs
  exact (b _ hs.space).symm

end VectorForm
end
end LiYau
