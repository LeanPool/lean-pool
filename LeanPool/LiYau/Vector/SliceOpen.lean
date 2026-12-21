/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import LeanPool.LiYau.Vector.BracketTangent

/-! # Full-dimensional smooth slices are open at regular points -/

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
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}
variable [FiniteDimensional ℝ E] {P : Submodule ℝ E} {u w : E} {ψ : E → X}
open VectorField
local notation "J" => 𝓘(ℝ,E)
local instance : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le (n:=∞) (by simp)

omit [FiniteDimensional ℝ E] in
theorem slice_start [I.Boundaryless] (x : X) :
    ∃ (ψ : E → X) (u : E), ψ u = x ∧ (mfderiv J I ψ u).IsInvertible ∧
      ∀ᶠ z in 𝓝 u, ContMDiffAt J I ∞ ψ z := by
  let e := extChartAt I x
  refine ⟨e.symm,e x,e.left_inv (mem_extChartAt_source x),?_,?_⟩
  · have h := isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target (I:=I) x)
    rwa [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at h
  filter_upwards [extChartAt_target_mem_nhds (I:=I) x] with z i
  exact (contMDiffOn_extChartAt_symm x).contMDiffAt ((isOpen_extChartAt_target x).mem_nhds i)

theorem slice_open (d : ContMDiffAt J I ∞ ψ u) (b : (mfderiv J I ψ u).IsInvertible) :
    𝓝 (ψ u) ≤ map ψ (𝓝 u) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := extChartAt I (ψ u)
  have h : ContMDiffAt I J ∞ e (ψ u) := contMDiffAt_extChartAt
  have c := (h.comp u d).contDiffAt
  have k : (mfderiv J J (e ∘ ψ) u).IsInvertible := by
    rw [mfderiv_comp u (h.mdifferentiableAt (by simp)) (d.mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).comp b
  rw [mfderiv_eq_fderiv] at k
  change (fderiv ℝ (e ∘ ψ) u).IsInvertible at k
  obtain ⟨L,q⟩ := k
  have a := (c.differentiableAt (by simp)).hasFDerivAt
  rw [← q] at a
  have m := (c.hasStrictFDerivAt a (by simp)).map_nhds_eq_of_equiv
  intro U i
  have n : e '' (U ∩ e.source) ∈ 𝓝 (e (ψ u)) := by
    rw [show e (ψ u) = (e ∘ ψ) u from rfl,← m]
    have l := d.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I:=I) (ψ u))
    change (e ∘ ψ) ⁻¹' (e '' (U ∩ e.source)) ∈ 𝓝 u
    exact mem_of_superset (inter_mem (show ψ ⁻¹' U ∈ 𝓝 u from i) l) (fun v hv => ⟨ψ v,hv,rfl⟩)
  filter_upwards [h.continuousAt.preimage_mem_nhds n,extChartAt_source_mem_nhds (I:=I) (ψ u)]
    with y hy ey
  obtain ⟨z,⟨a,b⟩,w⟩ := hy
  exact e.injOn b ey w ▸ a

end VectorForm
end
end LiYau
