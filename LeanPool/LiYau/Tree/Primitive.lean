/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import LeanPool.LiYau.Tree.Increment
public import LeanPool.LiYau.Tree.Graph

/-! # A weak fundamental theorem on the closed graph -/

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

/-- A representative whose increments along segments are the integrals of its oriented slope. -/
def Primitive (a : T.Space) (f : X → ℝ) : Prop :=
  ∀ (A : Segment X) (s : ℝ), s ∈ Icc 0 A.len →
    f (A.γ s) - f (A.γ 0) = inner ℝ (A.test T s) (A.pull (T.slopeL a))

theorem primitive_lip (c : LipschitzWith K f) (j : ⇑(T.slopeL a) =ᵐ[ℓ] T.grad f) :
    Primitive a f := by
  intro A s i
  have h : AbsolutelyContinuousOnInterval (f ∘ A.γ) 0 s :=
    (c.comp A.lip).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [A.increment T _ i,← show (∫ t in (0:ℝ)..s, deriv (f ∘ A.γ) t) = f (A.γ s) - f (A.γ 0)
    from h.integral_deriv_eq_sub, intervalIntegral.integral_of_le i.1,
    intervalIntegral.integral_of_le i.1]
  apply integral_congr_ae
  apply ae_restrict_of_ae_restrict_of_subset (show Ioc 0 s ⊆ Icc 0 A.len from
    fun _ e => ⟨e.1.le,e.2.trans i.2⟩)
  filter_upwards [ae_restrict_mem measurableSet_Icc,(A.ae_iff rfl).mp (T.oriented rfl c A),
    (A.ae_iff rfl).mp (ae_restrict_of_ae j)] with t ht w q
  have e := w.2
  rw [Segment.tangent,A.coord ht] at e
  rw [Segment.velocity,Segment.sign,q,e]

omit [SecondCountableTopology X] in
theorem Primitive.limit {u : ℕ → T.Space} {v : ℕ → X → ℝ} (p : ∀ n, Primitive (u n) (v n))
    (l : Tendsto u atTop (𝓝 a)) (j : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    Primitive a f := by
  intro A s i
  refine tendsto_nhds_unique ((j _).sub (j _)) ?_
  exact (tendsto_const_nhds.inner ((A.pull.continuous.tendsto _).comp
    ((T.slopeL.continuous.tendsto _).comp l))).congr'
      (Eventually.of_forall fun n => (p n A s i).symm)

theorem Primitive.bound (p : Primitive a f) (A : Segment X) :
    (f (A.γ A.len) - f (A.γ 0))^2 ≤ A.len * ‖A.pull (T.slopeL a)‖^2 := by
  rw [p A A.len (right_mem_Icc.mpr A.pos.le),← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans_eq
    (by rw [mul_pow,A.test_norm])

end Atlas
end Tree
end
end LiYau
