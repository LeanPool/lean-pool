/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Slope

/-! # Measurable orientation and arclength gradient on the skeleton -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable (T : Atlas X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  {f g : X → ℝ} {K L : ℝ≥0}

theorem measurable_skeleton (T : Atlas X) : MeasurableSet (skeleton X) := by
  have e : skeleton X = ⋃ n, (T.seg n).inside := Subset.antisymm T.covers
    (iUnion_subset fun _ => subset_iUnion Segment.inside _)
  rw [e]
  exact MeasurableSet.iUnion fun n => (T.seg n).measurable_inside

open Classical in
/-- The first atlas segment whose interior contains the point, with a default off the skeleton. -/
def index (x : X) := Nat.find (show ∃ n, x ∈ (T.seg n).inside ∨ x ∉ skeleton X from by
  by_cases h : x ∈ skeleton X
  · obtain ⟨n,i⟩ := mem_iUnion.mp (T.covers h)
    exact ⟨n,.inl i⟩
  exact ⟨0,.inr h⟩)

omit [MeasurableSpace X] [BorelSpace X] in
theorem index_mem (h : x ∈ skeleton X) : x ∈ (T.seg (T.index x)).inside := by
  unfold index
  classical
  exact Or.resolve_right (Nat.find_spec (p := fun n => x ∈ (T.seg n).inside ∨ x ∉ skeleton X) _)
    (not_not.mpr h)

/-- The segmentwise derivative on the first qualifying atlas segment, extended by zero. -/
def grad (f : X → ℝ) := (skeleton X).indicator fun x => (T.seg (T.index x)).tangent f x

theorem measurable_grad (f : X → ℝ) : Measurable (T.grad f) := by
  classical
  apply Measurable.indicator _ T.measurable_skeleton
  unfold index
  exact Measurable.find (p := fun n x => x ∈ (T.seg n).inside ∨ x ∉ skeleton X) (f := fun n =>
    (T.seg n).tangent f)
    (fun n => (T.seg n).measurable_tangent _) (fun n =>
      (T.seg n).measurable_inside.union T.measurable_skeleton.compl) _

omit [MeasurableSpace X] [BorelSpace X] in
theorem grad_of_mem (h : x ∈ skeleton X) :
    T.grad f x = (T.seg (T.index x)).tangent f x := indicator_of_mem h _

omit [MeasurableSpace X] [BorelSpace X] in
theorem grad_of_notMem (h : x ∉ skeleton X) : T.grad f x = 0 := indicator_of_notMem h _

theorem grad_ae (m : μ = μH[1]) (l : LipschitzWith K f) :
    ∀ᵐ x ∂μ, x ∈ skeleton X → HasDerivAt (f ∘ (T.seg (T.index x)).γ) (T.grad f x)
      ((T.seg (T.index x)).param x) := by
  filter_upwards [ae_all_iff.mpr (fun n => (ae_restrict_iff' (T.seg n).compact.measurableSet).mp
    ((T.seg n).tangent_ae m l))] with x hx h
  rw [T.grad_of_mem h]
  exact hx _ (image_mono Ioo_subset_Icc_self (T.index_mem h))

theorem grad_abs [SecondCountableTopology X] (m : μ = μH[1]) (l : LipschitzWith K f)
    (A : Segment X) :
    ∀ᵐ x ∂μ.restrict A.carrier, |T.grad f x| = |A.tangent f x| := by
  have w (n : ℕ) : ∀ᵐ x ∂(μ.restrict A.carrier).restrict (T.seg n).carrier,
      |A.tangent f x| = |(T.seg n).tangent f x| := by
    rw [Measure.restrict_restrict (T.seg n).compact.measurableSet,inter_comm]
    exact A.overlap (T.seg n) m l
  filter_upwards [A.ae_inside m,ae_all_iff.mpr fun n =>
    (ae_restrict_iff' (T.seg n).compact.measurableSet).mp (w n)] with x hx h
  have i : x ∈ skeleton X := mem_iUnion.mpr ⟨A,hx⟩
  rw [T.grad_of_mem i]
  exact (h _ (image_mono Ioo_subset_Icc_self (T.index_mem i))).symm

end Atlas
end Tree
end
end LiYau
