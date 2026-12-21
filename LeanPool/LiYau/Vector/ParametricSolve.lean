/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Std.Tactic.BVDecide.Normalize.Prop

/-! # A parameter-dependent fixed point near zero time -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace SmoothODE
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

theorem inverse_smooth (G : E → E) (x : E) (g : ContDiff ℝ ∞ G)
    (d : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x) :
    ∃ e : OpenPartialHomeomorph E E, (⇑e = G) ∧ x ∈ e.source ∧
      ∀ᶠ z in 𝓝 (G x), z ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm z := by
  let e := g.contDiffAt.toOpenPartialHomeomorph G d (by simp)
  have i : x ∈ e.source := g.contDiffAt.mem_toOpenPartialHomeomorph_source d (by simp)
  have j := e.map_source i
  have b : (fderiv ℝ G x).IsInvertible := ⟨_,d.fderiv.symm⟩
  have c := (contDiff_infty_iff_fderiv.mp g).2.continuous
  have m := (c.tendsto x).eventually b.eventually_nhds
  rw [← e.left_inv i] at m
  refine ⟨e,rfl,i,?_⟩
  filter_upwards [e.open_target.mem_nhds j,(e.continuousAt_symm j).eventually m] with z k l
  obtain ⟨L,h⟩ := l
  have p := (g.differentiable (by simp) (e.symm z)).hasFDerivAt
  rw [← h] at p
  exact ⟨k,e.contDiffAt_symm k (f₀':=L) p g.contDiffAt⟩

/-- Solve w = y + t • P w. Uniqueness holds in a fixed ball around a. -/
theorem solve (P : E → E) (h : ContDiff ℝ ∞ P) (a : E) :
    ∃ (U : ℝ × E → E) (r : ℝ), 0 < r ∧ U (0,a) = a ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),a), ContDiffAt ℝ ∞ U z ∧ U z = z.2 + z.1 • P (U z) ∧
        ∀ w, dist w a < r → w = z.2 + z.1 • P w → U z = w := by
  let G := fun z : ℝ × E => (z.1,z.2 - z.1 • (P z.2 - P a))
  have g : ContDiff ℝ ∞ G :=
    contDiff_fst.prodMk (contDiff_snd.sub
      (contDiff_fst.smul ((h.comp contDiff_snd).sub contDiff_const)))
  let x := ((0:ℝ),a)
  have q : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ (ℝ × E) : ℝ × E →L[ℝ] ℝ × E) x := by
    have d := ((h.comp (contDiff_snd (E:=ℝ))).sub (contDiff_const (c:=P a))).differentiable
      (by simp) x
    convert hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hasFDerivAt_fst.smul d.hasFDerivAt))
      using 1
    · rfl
    ext z <;> simp [x]
  obtain ⟨e,l,i,m⟩ := inverse_smooth G x g q
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds i)
  let A := fun z : ℝ × E => (z.1,z.2 + z.1 • P a)
  have c : ContDiff ℝ ∞ A := contDiff_fst.prodMk
    (contDiff_snd.add (contDiff_fst.smul contDiff_const))
  have j : A x = G x := by simp [A,G,x]
  rw [← j] at m
  refine ⟨Prod.snd ∘ e.symm ∘ A,r,p,?_,?_⟩
  · change (e.symm (A x)).2 = a
    rw [j,← l,e.left_inv i]
  filter_upwards [(c.continuous.tendsto x).eventually m,ball_mem_nhds x p] with z u v
  refine ⟨contDiffAt_snd.comp _ (u.2.comp _ c.contDiffAt),?_,?_⟩
  · have R : G (e.symm (A z)) = A z := by rw [← l,e.right_inv u.1]
    have t := congr_arg Prod.fst R
    change (e.symm (A z)).1 = z.1 at t
    have w := congr_arg Prod.snd R
    simp only [G,A,t,smul_sub] at w
    simp only [Function.comp_apply,A] at *
    linear_combination (norm := abel) w
  intro w f b
  have y : (z.1,w) ∈ e.source := k (by
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at v ⊢
    exact ⟨v.1,f⟩)
  have d : A z = e (z.1,w) := by
    rw [l]
    simp only [A,G,smul_sub,Prod.mk.injEq,true_and]
    linear_combination (norm := abel) -b
  simp only [Function.comp_apply,d,e.left_inv y]

end SmoothODE
end
end LiYau.VectorForm
