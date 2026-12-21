/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import LeanPool.LiYau.Tree.Version

/-! # Absolute continuity and the derivative on each compact segment -/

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

omit [SecondCountableTopology X] in
theorem Primitive.absolute (p : Primitive a f) (A : Segment X) :
    AbsolutelyContinuousOnInterval (f ∘ A.γ) 0 A.len ∧
    ∀ᵐ t ∂A.line, HasDerivAt (f ∘ A.γ) (A.velocity T (T.slopeL a) t) t := by
  let v := A.velocity T (T.slopeL a)
  have h : IntervalIntegrable v volume 0 A.len := A.velocity_integrable _ _
  let g (t : ℝ) := (∫ s in (0:ℝ)..t, v s) + f (A.γ 0)
  have e : EqOn g (f ∘ A.γ) (Icc 0 A.len) := by
    intro t ht
    have q := p A t ht
    rw [A.increment T _ ht] at q
    exact (sub_eq_iff_eq_add.mp q).symm
  constructor
  · have k : AbsolutelyContinuousOnInterval (fun _ => f (A.γ 0)) 0 A.len :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    exact ((h.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)).add k).congr
      (by rw [uIcc_of_le A.pos.le];exact e)
  rw [Segment.line,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae h.ae_hasDerivAt_integral]
    with t ht j
  have b : HasDerivAt g (v t) t :=
    (j (by rw [uIcc_of_le A.pos.le];exact Ioo_subset_Icc_self ht) 0 left_mem_uIcc).add_const _
  refine b.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (e (Ioo_subset_Icc_self hr)).symm

omit [SecondCountableTopology X] in
theorem Primitive.derivative (p : Primitive a f) (A : Segment X) :
    ∀ᵐ x ∂(ℓ).restrict A.carrier,
      HasDerivAt (f ∘ A.γ) (T.grad A.param x * T.slopeL a x) (A.param x) := by
  rw [A.ae_iff rfl]
  filter_upwards [(p.absolute A).2,ae_restrict_mem measurableSet_Icc] with t h j
  rw [A.coord j]
  exact h

theorem primitive_of_continuous [Nontrivial X] [GeodesicSpace X] (c : Continuous f)
    (j : ⇑(T.form.j a) =ᵐ[ℓ] f) : Primitive a f := by
  let : Measure.IsOpenPosMeasure ℓ := full_support
  obtain ⟨g,b,e,h⟩ := version a
  rwa [Measure.eq_of_ae_eq (j.symm.trans e) c b]

end Atlas
end Tree
end
end LiYau
