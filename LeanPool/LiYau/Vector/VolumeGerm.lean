/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import LeanPool.LiYau.Vector.VolumeShear

/-! # Local volume coordinates for a smooth positive density -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ρ : E → ℝ} {v o x : E} {l : E →L[ℝ] ℝ}
variable [FiniteDimensional ℝ E] {U : Set E}

theorem smooth_density_germ (k : IsOpen U) (i : o ∈ U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 o] ρ := by
  obtain ⟨r,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (k.mem_nhds i)
  let χ : ContDiffBump o := ⟨r/2,r,half_pos p,half_lt_self p⟩
  refine ⟨fun x => χ x * ρ x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases j : x ∈ closedBall o r
    · exact χ.contDiff.contDiffAt.mul (h x (b j))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds j] with y m
    change y ∉ closedBall o r at m
    rw [mem_closedBall,not_le] at m
    simp [χ.zero_of_le_dist m.le]
  filter_upwards [closedBall_mem_nhds o (half_pos p)] with x j
  simp [χ.one_of_mem_closedBall j]

theorem invertible_derivative {G : E → E} (g : ContDiff ℝ ∞ G) (x : E)
    (b : (fderiv ℝ G x).det ≠ 0) : ∃ L : E ≃L[ℝ] E, HasFDerivAt G (L : E →L[ℝ] E) x :=
  ⟨((fderiv ℝ G x).toLinearMap.equivOfDetNeZero b).toContinuousLinearEquiv,
    (g.differentiable (by simp) x).hasFDerivAt⟩

theorem volume_germ [Nontrivial E] (k : IsOpen U) (i : o ∈ U)
    (h : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (p : ∀ x ∈ U, 0 < ρ x) :
    ∃ e : OpenPartialHomeomorph E E, o ∈ e.source ∧ e.source ⊆ U ∧ e o = o ∧
      ContDiff ℝ ∞ e ∧ (∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y) ∧
      ∀ x ∈ e.source, (fderiv ℝ e x).det = ρ x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨v,j⟩ := exists_ne (0:E)
  obtain ⟨l,_,u⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr j)
  let L := ‖v‖⁻¹ • l
  have t : L v = 1 := by simp [L,u,inv_mul_cancel₀ (norm_ne_zero_iff.mpr j)]
  obtain ⟨g,c,a⟩ := smooth_density_germ k i h
  obtain ⟨S,m,r,w⟩ := _root_.mem_nhds_iff.mp (a.and (k.mem_nhds i))
  let G := shear v (displacement g o v L)
  obtain ⟨d,f,q⟩ := shear_volume c o t
  have y (x) (z : x ∈ S) : (fderiv ℝ G x).det = ρ x := (q x).trans (m z).1
  have b (x) (z : x ∈ S) : (fderiv ℝ G x).det ≠ 0 := by
    rw [y x z]; exact (p x (m z).2).ne'
  obtain ⟨T,e⟩ := invertible_derivative d o (b o w)
  let F := d.contDiffAt.toOpenPartialHomeomorph G e (by simp)
  have z : o ∈ F.source := d.contDiffAt.mem_toOpenPartialHomeomorph_source e (by simp)
  let R := F.restrOpen S r
  have sub : R.source ⊆ S := fun _ h => h.2
  refine ⟨R,⟨z,w⟩,fun x i => (m (sub i)).2,f,d,?_,fun x i => y x (sub i)⟩
  intro x i
  obtain ⟨T,e⟩ := invertible_derivative d _ (b _ (sub (R.map_target i)))
  exact R.contDiffAt_symm i (f₀':=T) e d.contDiffAt

end
end LiYau.VectorForm
