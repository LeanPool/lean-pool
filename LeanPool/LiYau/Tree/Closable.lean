/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Absolute

/-! # Identification and uniqueness of the closed arclength derivative -/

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

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem sign_index (T : Atlas X) (i : x ∈ skeleton X) :
    T.grad (T.seg (T.index x)).param x = 1 := by
  let A := T.seg (T.index x)
  have h : x ∈ A.inside := T.index_mem i
  have t : A.param x ∈ Ioo 0 A.len := by
    obtain ⟨r,j,e⟩ := h
    rw [← e,A.coord (Ioo_subset_Icc_self j)]
    exact j
  have d : HasDerivAt (A.param ∘ A.γ) 1 (A.param x) := by
    refine (hasDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds t] with r hr
    exact A.coord (Ioo_subset_Icc_self hr)
  rw [T.grad_of_mem i]
  exact d.deriv

omit [SecondCountableTopology X] in
theorem slope_off (a : T.Space) : ∀ᵐ x ∂ℓ, x ∉ skeleton X → T.slopeL a x = 0 := by
  obtain ⟨u,h,t⟩ := seq a
  obtain ⟨k,_,j⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((T.slopeL.continuous.tendsto a).comp t)).exists_seq_tendsto_ae
  have e (n : ℕ) : ∀ᵐ x ∂ℓ, x ∉ skeleton X → T.slopeL (u n) x = 0 := by
    obtain ⟨f,_,_,_,(q : ⇑(T.slopeL (u n)) =ᵐ[ℓ] T.grad f)⟩ := h n
    exact q.mono fun x hx i => hx.trans (T.grad_of_notMem i)
  filter_upwards [j,ae_all_iff.mpr e] with x hx h i
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (h (k n) i).symm))

omit [SecondCountableTopology X] in
theorem Primitive.chosen (p : Primitive a f) :
    ∀ᵐ x ∂ℓ, x ∈ skeleton X → HasDerivAt (f ∘ (T.seg (T.index x)).γ) (T.slopeL a x)
      ((T.seg (T.index x)).param x) := by
  filter_upwards [ae_all_iff.mpr fun n => (ae_restrict_iff' (T.seg n).compact.measurableSet).mp
    (p.derivative (T.seg n))] with x h i
  have t := h (T.index x) (image_mono Ioo_subset_Icc_self (T.index_mem i))
  rwa [T.sign_index i,one_mul] at t

omit [SecondCountableTopology X] in
theorem Primitive.identify (p : Primitive a f) : ⇑(T.slopeL a) =ᵐ[ℓ] T.grad f := by
  filter_upwards [p.chosen,slope_off a] with x h q
  by_cases i : x ∈ skeleton X
  · rw [T.grad_of_mem i]; exact (h i).deriv.symm
  rw [q i,T.grad_of_notMem i]

theorem injective [GeodesicSpace X] [Nontrivial X] (T : Atlas X) : Function.Injective T.form.j := by
  intro a b e
  obtain ⟨f,c,j,p⟩ := version a
  have q := primitive_of_continuous (a := b) c (e ▸ j)
  apply Subtype.ext
  apply PiLp.ext
  rintro (_|⟨⟩)
  · exact e
  exact Lp.ext (p.identify.trans q.identify.symm)

end Atlas
end Tree
end
end LiYau
