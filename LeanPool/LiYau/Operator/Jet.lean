/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Operator.Bound

/-! # Differentiating a family of bounded operators evaluation by evaluation -/

@[expose] public section

open Set Filter Topology Metric
open scoped ContDiff
namespace LiYau.OperatorSmooth
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Set E} {x : E}
  {f : E → F →L[ℝ] G} (o : IsOpen s) (h : ∀ v, ContDiffOn ℝ ∞ (fun x => f x v) s)
include o h

theorem jet (i : x ∈ s) :
    ∃ D : F →L[ℝ] E →L[ℝ] G, ∀ v, D v = fderiv ℝ (fun y => f y v) x := by
  have d (v : F) : DifferentiableAt ℝ (fun y => f y v) x :=
    ((h v).differentiableOn (by simp)).differentiableAt (o.mem_nhds i)
  let L : F →ₗ[ℝ] E →L[ℝ] G := {
    toFun := fun v => fderiv ℝ (fun y => f y v) x
    map_add' := by
      intro v w
      simp only [map_add]; exact ((d v).hasFDerivAt.add (d w).hasFDerivAt).fderiv
    map_smul' := by
      intro c v
      simp only [map_smul,RingHom.id_apply]; exact ((d v).hasFDerivAt.const_smul c).fderiv }
  obtain ⟨C,c,a⟩ := bound o h i
  have b (v : F) : ‖L v‖ ≤ C * ‖v‖ := by
    apply (d v).hasFDerivAt.le_of_lip' (by positivity)
    filter_upwards [a] with y hy
    refine ((f y - f x).le_opNorm v).trans ?_
    rw [mul_right_comm C]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  exact ⟨L.mkContinuous C b,fun _ => rfl⟩

theorem jets :
    ∃ D : E → F →L[ℝ] E →L[ℝ] G,
      (∀ y ∈ s, ∀ v, D y v = fderiv ℝ (fun z => f z v) y) ∧
      ∀ v, ContDiffOn ℝ ∞ (fun y => D y v) s := by
  classical
  let D := fun y => if i : y ∈ s then (jet o h i).choose else 0
  have a (y : E) (i : y ∈ s) (v : F) : D y v = fderiv ℝ (fun z => f z v) y := by
    simp only [D,dite_eq_left i]
    exact (jet o h i).choose_spec v
  exact ⟨D,a,fun v => ((h v).fderiv_of_isOpen o (m:=∞) (by simp)).congr (fun y i => a y i v)⟩

end
end LiYau.OperatorSmooth
