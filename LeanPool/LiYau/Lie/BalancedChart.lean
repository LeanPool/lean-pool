/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Balanced.Chart
public import LeanPool.LiYau.Lie.ProductChart

/-! # Small square roots and strict midpoint costs on Lie groups -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
namespace Horizontal
variable [I.Boundaryless] [FiniteDimensional ℝ E]
open FormData.IsDirichlet
omit [Fintype ι]
local notation "T" => tangentSpaceCastModel I (1:X)

open LiYau.Balanced
local notation "φ" => extChartAt I (1:X)
local notation "o" => (extChartAt I (1:X)) 1

theorem local_cost (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X]
    [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless] [IsTopologicalGroup X] :
    LocalCost X ∧ ∀ U ∈ 𝓝 (1:X), (fun z => z*z) '' U ∈ 𝓝 (1:X) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : F ≃L[ℝ] E :=
    (EuclideanSpace.equiv _ ℝ).trans (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm
  let e := extChartAt I (1:X)
  let a := e 1
  let P := fun v : F => e.symm (L v + a)
  let Q := fun x => L.symm (e x - a)
  have p : P 0 = 1 := by
    simp only [P,map_zero,zero_add,a]
    exact e.left_inv (mem_extChartAt_source _)
  have q : Q 1 = 0 := by simp [Q,a]
  have h : ContMDiffAt 𝓘(ℝ,F) I ∞ P 0 := by
    have d : ContMDiffAt 𝓘(ℝ,E) I ∞ e.symm (L 0 + a) := by
      rw [map_zero,zero_add]
      exact (contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _)
    exact d.comp (f:=fun v => L v + a) _ (L.contDiff.contDiffAt.add contDiffAt_const).contMDiffAt
  have m : ContMDiffAt I 𝓘(ℝ,F) ∞ Q 1 :=
    L.symm.contDiff.contDiffAt.contMDiffAt.comp (f:=fun x => e x-a) _
      ((contMDiffAt_extChartAt (I:=I) (x:=(1:X))).sub contMDiffAt_const)
  refine Balanced.chart p q h.continuousAt ?_ ?_ ?_
  · filter_upwards [extChartAt_source_mem_nhds (I:=I) (1:X)] with x i
    have chartContinuous : ContinuousAt e x :=
      (contMDiffAt_extChartAt' (I := I) (n := ∞) (by simpa using i)).continuousAt
    refine ⟨L.symm.continuous.continuousAt.comp (f := fun x => e x - a)
      (chartContinuous.sub continuousAt_const), ?_⟩
    simp only [P,Q,ContinuousLinearEquiv.apply_symm_apply,sub_add_cancel,e.left_inv i]
  · have t : Tendsto (fun v => L v + a) (𝓝 0) (𝓝 a) := by
      simpa using (L.continuous.continuousAt (x:=0)).tendsto.add_const a
    filter_upwards [t.eventually (extChartAt_target_mem_nhds (I:=I) (1:X))] with v i
    simp only [P,Q,e.right_inv i,add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply]
  let R := fun w : F × F × F => P w.2.1 * (P w.1)⁻¹ * P w.2.2
  have D (g : F × F × F → F) (s : g 0 = 0) (t : ContDiff ℝ ∞ g) :
      ContMDiffAt 𝓘(ℝ,F × F × F) I ∞ (fun w => P (g w)) 0 :=
    (show ContMDiffAt 𝓘(ℝ,F) I ∞ P (g 0) by rwa [s]).comp 0 t.contDiffAt.contMDiffAt
  have c : ContMDiffAt 𝓘(ℝ,F × F × F) I ∞ R 0 :=
    ((D (fun w => w.2.1) rfl (by fun_prop)).mul (D Prod.fst rfl (by fun_prop)).inv).mul
      (D (fun w => w.2.2) rfl (by fun_prop))
  have r : R 0 = 1 := by simp [R,p]
  exact ((show ContMDiffAt I 𝓘(ℝ,F) ∞ Q (R 0) by rwa [r]).comp 0 c).contDiffAt

end Horizontal
end
end LiYau
