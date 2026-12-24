/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.ArcMeasure
public import LeanPool.LiYau.Tree.Local

/-! # A countable cover of the entire skeleton -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}


/-- The union of all open metric segments in the space. -/
def skeleton (X : Type*) [MetricSpace X] := ⋃ A : Segment X, A.inside

/-- A countable family of metric segments whose interiors cover the skeleton. -/
structure Atlas (X : Type*) [MetricSpace X] where
  /-- The enumerated segments of the atlas. -/
  seg : ℕ → Segment X
  covers : skeleton X ⊆ ⋃ n, (seg n).inside

theorem LocalTree.atlas [Nontrivial X] [GeodesicSpace X] [SecondCountableTopology X]
    (p : LocalTree X) : Nonempty (Atlas X) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne X
  obtain ⟨B,_⟩ := Segment.join h
  let d := TopologicalSpace.denseSeq X
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq X
  have t (w : ℕ × ℕ) : ∃ A : Segment X, d w.1 ≠ d w.2 →
      A.γ 0 = d w.1 ∧ A.γ A.len = d w.2 := by
    by_cases q : d w.1 = d w.2
    · exact ⟨B,fun ne => (ne q).elim⟩
    obtain ⟨A,i⟩ := Segment.join q
    exact ⟨A,fun _ => i⟩
  choose F hF using t
  let e := Denumerable.eqv (ℕ × ℕ)
  refine ⟨⟨fun n => F (e.symm n),?_⟩⟩
  intro x hx
  obtain ⟨A,hA⟩ := mem_iUnion.mp hx
  obtain ⟨r,hr,l⟩ := p x
  obtain ⟨s,u,v,i,j,k,m,n⟩ := sides hA hr
  obtain ⟨y,hy⟩ := hd.exists_dist_lt u (show 0 < s/2 by positivity)
  obtain ⟨z,hz⟩ := hd.exists_dist_lt v (show 0 < s/2 by positivity)
  obtain ⟨q,g⟩ := perturb l i j k m n hy hz
  obtain ⟨f,w⟩ := hF (y,z) q
  refine mem_iUnion.mpr ⟨e (y,z),?_⟩
  rw [Equiv.symm_apply_apply]
  exact g _ f w

variable [MeasurableSpace X] [BorelSpace X]
theorem Segment.measurable_inside (A : Segment X) : MeasurableSet A.inside := by
  have e : A.inside = A.carrier ∩ A.param ⁻¹' Ioo 0 A.len := by
    ext x
    constructor
    · rintro ⟨t,h,rfl⟩
      refine ⟨⟨t, Ioo_subset_Icc_self h, rfl⟩, ?_⟩
      rw [mem_preimage, A.coord (Ioo_subset_Icc_self h)]
      exact h
    exact fun h => ⟨_,h.2,(A.inv h.1).2⟩
  rw [e]
  exact A.compact.measurableSet.inter (A.param_lip.continuous.measurable measurableSet_Ioo)

theorem Segment.ae_inside {μ : Measure X} (A : Segment X) (m : μ = μH[1]) :
    ∀ᵐ x ∂μ.restrict A.carrier, x ∈ A.inside := by
  rw [A.ae_iff m,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ⟨t,ht,rfl⟩

end Tree
end
end LiYau
