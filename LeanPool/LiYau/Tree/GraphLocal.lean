/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Closable

/-! # Strong locality and the product rule for graph elements -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

namespace Atlas
variable {T : Atlas X} [MeasurableSpace X] [BorelSpace X]
  {f g : X → ℝ} {K L : ℝ≥0}
local notation "ℓ" => (μH[1] : Measure X)
variable {a : T.Space} [SecondCountableTopology X]
variable [GeodesicSpace X] [Nontrivial X]

theorem zero_on {U : Set X} (a : T.Space) (o : IsOpen U) (r : ℝ)
    (e : ∀ᵐ x ∂ℓ, x ∈ U → T.form.j a x = r) :
    ∀ᵐ x ∂ℓ, x ∈ U → T.slopeL a x = 0 := by
  let : Measure.IsOpenPosMeasure ℓ := full_support
  obtain ⟨f,c,j,p⟩ := version a
  have b : EqOn f (fun _ => r) U := by
    refine Measure.eqOn_of_ae_eq (μ := ℓ) ?_ c.continuousOn continuousOn_const
      (by rw [o.interior_eq];exact subset_closure)
    rw [EventuallyEq,ae_restrict_iff' o.measurableSet]
    filter_upwards [e,j] with x hx h i
    exact h.symm.trans (hx i)
  filter_upwards [p.identify] with x h i
  rw [h]
  by_cases m : x ∈ skeleton X
  · rw [T.grad_of_mem m,Segment.tangent]
    let A := T.seg (T.index x)
    have q : x ∈ A.carrier := image_mono Ioo_subset_Icc_self (T.index_mem m)
    have l : Tendsto A.γ (𝓝 (A.param x)) (𝓝 x) := by
      simpa only [(A.inv q).2] using A.lip.continuous.tendsto (A.param x)
    exact ((hasDerivAt_const _ r).congr_of_eventuallyEq
      ((l.eventually (o.mem_nhds i)).mono fun _ ht => b ht)).deriv
  exact T.grad_of_notMem m

theorem local_energy {U : Set X} (o : IsOpen U) {a b : T.Space}
    (t : T.form.Test U b) (r : ℝ) (e : ∀ᵐ x ∂ℓ, x ∈ U → T.form.j a x = r) :
    T.form.energy a b = 0 := by
  obtain ⟨K,k,s,y⟩ := t
  rw [energy,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [zero_on a o r e,zero_on b k.isClosed.isOpen_compl 0 y] with x hx hy
  rw [Real.inner_apply]
  by_cases j : x ∈ K
  · simp [hx (s j)]
  simp [hy j]

omit [SecondCountableTopology X] [GeodesicSpace X] [Nontrivial X] in
theorem Primitive.product {b c : T.Space} (p : Primitive a f) (q : Primitive b g)
    (w : Primitive c (f * g)) :
    ∀ᵐ x ∂ℓ, T.slopeL c x = T.slopeL a x * g x + f x * T.slopeL b x := by
  filter_upwards [p.chosen,q.chosen,w.identify,slope_off a,slope_off b,slope_off c]
    with x e j h i l m
  by_cases t : x ∈ skeleton X
  · rw [h,T.grad_of_mem t]
    have s := (T.seg (T.index x)).inv (image_mono Ioo_subset_Icc_self (T.index_mem t))
    have y := ((e t).mul (j t)).deriv
    simp only [Function.comp_apply,s.2] at y
    exact y
  simp [i t,l t,m t]

end Atlas
end Tree
end
end LiYau
