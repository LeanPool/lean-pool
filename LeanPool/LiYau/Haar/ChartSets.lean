/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Haar.ChartDerivative

/-! # Nested coordinate neighborhoods for averaging translates -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff Pointwise
namespace LiYau
noncomputable section
namespace HaarChart
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X] [I.Boundaryless]
  [FiniteDimensional ℝ E]
variable [IsTopologicalGroup X] [LocallyCompactSpace X]

theorem compact_inside {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    {x : Y} {U : Set Y} (p : U ∈ 𝓝 x) :
    ∃ C, IsCompact C ∧ C ∈ 𝓝 x ∧ C ⊆ U := by
  obtain ⟨C,k,i,l⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr p)
  exact ⟨C,k,mem_interior_iff_mem_nhds.mp i,l.trans interior_subset⟩

theorem sets {U : Set E} {W : Set X} (u : U ∈ 𝓝 (extChartAt I (1 : X) 1)) (w : W ∈ 𝓝 1) :
    let e := extChartAt I (1:X)
    ∃ B C D N, IsCompact B ∧ B ∈ 𝓝 (e 1) ∧ B ⊆ U ∧ IsCompact C ∧ C ∈ 𝓝 (1:X) ∧ C ⊆ W ∧
      IsCompact D ∧ D ∈ 𝓝 (1:X) ∧ D ⊆ C ∧ N ∈ 𝓝 (e 1) ∧ N ⊆ B ∧
      (∀ z ∈ B, ∀ y ∈ N, e.symm z * (e.symm y)⁻¹ ∈ C) ∧
      (∀ x ∈ D, ∀ y ∈ N, shift I x y ∈ B) := by
  intro e
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨C,k,i,l⟩ := compact_inside w
  have a : e.symm (e 1) = 1 := e.left_inv (mem_extChartAt_source _)
  have b : ContinuousAt e.symm (e 1) :=
    (contMDiffOn_extChartAt_symm (n:=∞) _).contMDiffAt (extChartAt_target_mem_nhds _)
    |>.continuousAt
  have h : ContinuousAt (fun z : E × E => e.symm z.1 * (e.symm z.2)⁻¹) (e 1,e 1) :=
    (b.comp (f:=Prod.fst) _root_.continuousAt_fst).mul (b.comp (f:=Prod.snd) continuousAt_snd).inv
  have y := h.preimage_mem_nhds (show C ∈ 𝓝 (e.symm (e 1) * (e.symm (e 1))⁻¹) by simpa using i)
  rw [nhds_prod_eq] at y
  obtain ⟨L,p,R,q,f⟩ := mem_prod_iff.mp y
  obtain ⟨B,m,n,s⟩ := compact_inside (inter_mem u p)
  have r : ContinuousAt e (1 * e.symm (e 1)) := by
    rw [one_mul,a]
    exact (contMDiffAt_extChartAt (n:=∞)).continuousAt
  have t : ContinuousAt (fun z : X × E => e (z.1 * e.symm z.2)) (1,e 1) :=
    r.comp_of_eq (continuousAt_fst.mul (b.comp (f:=Prod.snd) continuousAt_snd)) rfl
  have j := t.preimage_mem_nhds (show B ∈ 𝓝 (e (1 * e.symm (e 1))) by simpa [a] using! n)
  rw [nhds_prod_eq] at j
  obtain ⟨P,g,Q,d,v⟩ := mem_prod_iff.mp j
  obtain ⟨D,o,z,mD⟩ := compact_inside (inter_mem i g)
  refine ⟨B,C,D,B ∩ R ∩ Q,m,n,s.trans inter_subset_left,k,i,l,o,z,
    mD.trans inter_subset_left,inter_mem (inter_mem n q) d,
    inter_subset_left.trans inter_subset_left,?_,?_⟩
  · exact fun x hx y hy => f (show (x,y) ∈ L ×ˢ R from ⟨(s hx).2,hy.1.2⟩)
  exact fun x hx y hy => v (show (x,y) ∈ P ×ˢ Q from ⟨(mD hx).2,hy.2⟩)

end HaarChart
end
end LiYau
