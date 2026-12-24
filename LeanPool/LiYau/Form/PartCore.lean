/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartSpace

/-! # The continuous core and strong locality on an open subspace -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}

theorem partCore_rep (i : MeasurableSet U) (v : D.partSpace U) (a : v.val ∈ D.partCore U) :
    ∃ g : U → ℝ, Continuous g ∧ HasCompactSupport g ∧
      ⇑((D.part i).j v) =ᵐ[subMeasure μ U] g := by
  obtain ⟨f,c,j,K,k,l,r⟩ := a
  refine ⟨f ∘ Subtype.val,c.comp continuous_subtype_val,?_,(part_ae i v).trans ?_⟩
  · have t : IsCompact ((Subtype.val : U → X) ⁻¹' K) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
      · exact k
      rwa [Subtype.range_coe]
    apply HasCompactSupport.of_support_subset_isCompact t
    intro x hx
    by_contra he
    exact hx (r x.val he)
  exact (ae_restrict_iff_subtype i).mp (ae_restrict_of_ae j)

theorem part_core (D : FormData μ F) (i : MeasurableSet U) :
    Dense {v : D.partSpace U | ∃ g : U → ℝ, Continuous g ∧ HasCompactSupport g ∧
      ⇑((D.part i).j v) =ᵐ[subMeasure μ U] g} := by
  intro v
  obtain ⟨a,j,k⟩ := part_seq v.property
  let w (n) : D.partSpace U := ⟨a n,partCore_le D U (j n)⟩
  exact mem_closure_iff_seq_limit.mpr ⟨w,fun n => partCore_rep i _ (j n),
    tendsto_subtype_rng.mpr k⟩

theorem part_transfer {P : X → ℝ → Prop} (i : MeasurableSet U) (v : D.partSpace U)
    (j : ∀ᵐ x ∂subMeasure μ U, P x.val ((D.part i).j v x)) :
    ∀ᵐ x ∂μ, x ∈ U → P x (D.j v.val x) := by
  apply (ae_restrict_iff' i).mp
  apply (ae_restrict_iff_subtype i).mpr
  filter_upwards [part_ae i v,j] with x hx hy
  rwa [← hx]

theorem part_test (i : MeasurableSet U) {O : Set U} (v : D.partSpace U)
    (j : (D.part i).Test O v) : D.Test (Subtype.val '' O) v.val := by
  obtain ⟨K,k,l,e⟩ := j
  refine ⟨Subtype.val '' K,k.image continuous_subtype_val,image_mono l,?_⟩
  have t := part_transfer (P := fun x z => x ∉ Subtype.val '' K → z = 0) i v (by
    filter_upwards [e] with x hx h'
    exact hx fun h => h' ⟨x,h,rfl⟩)
  filter_upwards [t,part_zero v.property] with x hx hy h'
  by_cases a : x ∈ U
  · exact hx a h'
  exact hy a

namespace IsDirichlet
variable [OpensMeasurableSpace X] (h : D.IsDirichlet)
include h in
theorem part_local (o : IsOpen U) (O : Set U) (b : IsOpen O) (v : D.partSpace U)
    (j : (D.part o.measurableSet).Test O v) (w : D.partSpace U) (c : ℝ)
    (k : ∀ᵐ x ∂subMeasure μ U, x ∈ O → (D.part o.measurableSet).j w x = c) :
    (D.part o.measurableSet).energy w v = 0 := by
  apply h.stronglyLocal _ (o.isOpenEmbedding_subtypeVal.isOpenMap O b) _ (part_test _ v j) _ c
  have i := part_transfer (P := fun x z => x ∈ Subtype.val '' O → z = c) o.measurableSet w (by
    filter_upwards [k] with x hx
    rintro ⟨y,hy,he⟩
    exact hx ((Subtype.ext he : y = x) ▸ hy))
  filter_upwards [i] with x hx h'
  exact hx (by obtain ⟨y,_,rfl⟩ := h'; exact y.property) h'

end IsDirichlet
end
end LiYau.FormData
