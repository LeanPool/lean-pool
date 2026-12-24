/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartUniform

/-! # Density in the subspace L² space -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}
namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]

omit [LocallyCompactSpace X] [CompleteSpace F] [SecondCountableTopology X] in
theorem subMeasure_local (μ : Measure X) [IsLocallyFiniteMeasure μ] (o : IsOpen U) :
    IsLocallyFiniteMeasure (subMeasure μ U) := by
  constructor
  intro x
  obtain ⟨V,i,j⟩ := μ.finiteAt_nhds x.val
  refine ⟨Subtype.val ⁻¹' V,continuous_subtype_val.continuousAt i,?_⟩
  rw [subMeasure,comap_subtype_coe_apply o.measurableSet]
  exact (measure_mono (image_preimage_subset _ _)).trans_lt j

include h in
theorem part_dense_compact (o : IsOpen U) {v : U → ℝ} (c : Continuous v)
    (k : HasCompactSupport v) (b : MemLp v 2 (subMeasure μ U)) :
    b.toLp v ∈ closure (range (D.part o.measurableSet).j) := by
  obtain ⟨w,χ,e,_,i⟩ := h.part_uniform_bound o c k
  let L := (D.part o.measurableSet).j
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have p : 0 < ε / (‖L w‖ + 1) := by positivity
  obtain ⟨a,g,_,_,j,k,_⟩ := i _ p
  refine ⟨L a,⟨a,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε / (‖L w‖+1)) (g := L w) ?_) ?_
  · filter_upwards [e,j,b.coeFn_toLp,Lp.coeFn_sub (L a) (b.toLp v)] with x he hj hx hy
    change L w x = _ at he
    change L a x = _ at hj
    rw [hy,Pi.sub_apply,hj,hx,he,Real.norm_eq_abs,Real.norm_eq_abs]
    exact k x
  exact (mul_lt_mul_of_pos_left (lt_add_one _) p).trans_eq (div_mul_cancel₀ _ (by positivity))

include h in
theorem part_dense (o : IsOpen U) : DenseRange (D.part o.measurableSet).j := by
  let : LocallyCompactSpace U := o.locallyCompactSpace
  let : IsLocallyFiniteMeasure (subMeasure μ U) := subMeasure_local μ o
  intro f
  rw [← closure_closure]
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).mpr fun ε hε => ?_
  obtain ⟨g,k,l,c,b⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε.ne'
  refine ⟨b.toLp g,h.part_dense_compact o c k b,?_⟩
  rwa [Metric.mem_closedEBall',← Lp.toLp_coeFn f (Lp.memLp f),Lp.edist_toLp_toLp]

end IsDirichlet
end
end LiYau.FormData
