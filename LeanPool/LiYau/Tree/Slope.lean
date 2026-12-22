/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Measure.Support
public import LeanPool.LiYau.Tree.Skeleton

/-! # Absolute arclength derivative on overlapping segments -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Segment
variable (A : Segment X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- The derivative of a function pulled back along the segment, evaluated at the point's
parameter. -/
def tangent (f : X → ℝ) (x : X) := deriv (f ∘ A.γ) (A.param x)

theorem measurable_tangent (f : X → ℝ) : Measurable (A.tangent f) :=
  (measurable_deriv _).comp A.param_lip.continuous.measurable

variable {f : X → ℝ} {K : ℝ≥0}
theorem tangent_ae (m : μ = μH[1]) (l : LipschitzWith K f) :
    ∀ᵐ x ∂μ.restrict A.carrier, HasDerivAt (f ∘ A.γ) (A.tangent f x) (A.param x) := by
  rw [A.ae_iff m]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (l.comp A.lip).ae_differentiableAt_real] with t ht h
  rw [tangent,A.coord ht]
  exact h.hasDerivAt

omit [MeasurableSpace X] [BorelSpace X] in
theorem slope_limit {S : Set X} (i : S ⊆ A.carrier) (j : x ∈ S)
    (d : HasDerivAt (f ∘ A.γ) (A.tangent f x) (A.param x)) :
    Tendsto (fun z => |f z - f x| / dist z x) (𝓝[S \ {x}] x) (𝓝 |A.tangent f x|) := by
  have t : Tendsto A.param (𝓝[S \ {x}] x) (𝓝[≠] A.param x) := by
    refine tendsto_inf.mpr ⟨A.param_lip.continuous.continuousWithinAt,tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    intro e
    apply hz.2
    exact (A.inv (i hz.1)).2.symm.trans ((congrArg A.γ (show A.param z = A.param x from e)).trans
      (A.inv (i j)).2)
  apply (d.tendsto_slope.abs.comp t).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply,slope_def_field,abs_div,(A.inv (i hz.1)).2,(A.inv (i j)).2,
    ← Real.dist_eq (A.param z),A.isom (i hz.1) (i j)]


theorem ae_ne (m : μ = μH[1]) (x : X) : ∀ᵐ z ∂μ.restrict A.carrier, z ≠ x := by
  rw [A.ae_iff m]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne (A.param x))] with t ht h e
  exact h ((A.coord ht).symm.trans (congrArg A.param e))

theorem overlap [SecondCountableTopology X] (B : Segment X) (m : μ = μH[1])
    (l : LipschitzWith K f) :
    ∀ᵐ x ∂μ.restrict (A.carrier ∩ B.carrier), |A.tangent f x| = |B.tangent f x| := by
  let S := A.carrier ∩ B.carrier
  have i : S ⊆ A.carrier := inter_subset_left
  have j : S ⊆ B.carrier := inter_subset_right
  have b : MeasurableSet S := A.compact.measurableSet.inter B.compact.measurableSet
  have w : ∀ᵐ x ∂μ.restrict S, x ∈ (μ.restrict S).support := Measure.support_mem_ae
  filter_upwards [w,ae_restrict_mem b,(A.tangent_ae m l).filter_mono
    (ae_mono (Measure.restrict_mono_set μ i)),(B.tangent_ae m l).filter_mono
    (ae_mono (Measure.restrict_mono_set μ j))] with x hx h a c
  have : (𝓝[S \ {x}] x).NeBot := by
    refine (frequently_iff_neBot (p := fun z => z ∈ S \ {x})).mp ?_
    intro g
    apply ((Measure.mem_support_iff_forall x).mp hx _ g).ne'
    refine MeasureTheory.ae_iff.mp (show ∀ᵐ z ∂μ.restrict S, z ∈ S \ {x} from ?_)
    filter_upwards [ae_restrict_mem b,(A.ae_ne m x).filter_mono
      (ae_mono (Measure.restrict_mono_set μ i))] with z u v
    exact ⟨u,v⟩
  exact tendsto_nhds_unique (A.slope_limit i h a) (B.slope_limit j h c)

end Segment
end Tree
end
end LiYau
