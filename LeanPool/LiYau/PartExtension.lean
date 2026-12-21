/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartCore

/-! # Extension by zero from the open subspace -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}

open scoped Classical in
/-- Extend a real function on a subtype by zero outside its defining set. -/
def extendZero (U : Set X) (v : U → ℝ) (x : X) := if h : x ∈ U then v ⟨x,h⟩ else 0

omit [MetricSpace X] [MeasurableSpace X] in
@[simp] theorem extendZero_val (v : U → ℝ) (x : U) : extendZero U v x.val = v x := by
  simp [extendZero,x.property]

omit [MetricSpace X] [MeasurableSpace X] in
theorem extendZero_out (v : U → ℝ) {x : X} (hx : x ∉ U) : extendZero U v x = 0 := by
  simp [extendZero,hx]

omit [MeasurableSpace X] in
theorem support_extendZero (v : U → ℝ) :
    Function.support (extendZero U v) ⊆ Subtype.val '' tsupport v := by
  intro x hx
  by_cases a : x ∈ U
  · have j : v ⟨x,a⟩ ≠ 0 := by simpa [Function.mem_support,extendZero,a] using hx
    exact ⟨⟨x,a⟩,subset_tsupport v j,rfl⟩
  exact False.elim (hx (extendZero_out v a))

omit [MeasurableSpace X] in
theorem compact_extendZero {v : U → ℝ} (k : HasCompactSupport v) :
    HasCompactSupport (extendZero U v) ∧ tsupport (extendZero U v) ⊆ U := by
  have t := k.isCompact.image (continuous_subtype_val (p := (· ∈ U)))
  refine ⟨.of_support_subset_isCompact t (support_extendZero v),?_⟩
  apply (closure_minimal (support_extendZero v) t.isClosed).trans
  rintro _ ⟨x,_,rfl⟩
  exact x.property

omit [MeasurableSpace X] in
theorem continuous_extendZero (o : IsOpen U) {v : U → ℝ} (c : Continuous v)
    (k : HasCompactSupport v) : Continuous (extendZero U v) := by
  have a : ContinuousOn (extendZero U v) U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : U => extendZero U v x.val)
    simpa using c
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact (a x hx).continuousAt (o.mem_nhds hx)
  have e := mt (@(compact_extendZero k).2 x) hx
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [isClosed_tsupport _ |>.isOpen_compl |>.mem_nhds e] with y hy
  exact (image_eq_zero_of_notMem_tsupport hy)

end
end LiYau.FormData
