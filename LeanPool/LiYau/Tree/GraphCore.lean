/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Graph

/-! # Compact Lipschitz functions in the graph and contractions of their gradients -/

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

omit [MeasurableSpace X] [BorelSpace X] in
theorem off (T : Atlas X) (h : x ∉ tsupport f) : T.grad f x = 0 := by
  by_cases b : x ∈ skeleton X
  · rw [T.grad_of_mem b,Segment.tangent]
    let A := T.seg (T.index x)
    have i : x ∈ A.carrier := image_mono Ioo_subset_Icc_self (T.index_mem b)
    have t : Tendsto A.γ (𝓝 (A.param x)) (𝓝 x) := by
      simpa only [(A.inv i).2] using A.lip.continuous.tendsto (A.param x)
    exact ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp h).comp_tendsto t)).deriv
  exact T.grad_of_notMem b

variable [IsFiniteMeasureOnCompacts (μH[1] : Measure X)]

theorem lip_mem (T : Atlas X) (c : LipschitzWith K f) (k : HasCompactSupport f) :
    ∃ a : T.Space, ⇑(T.form.j a) =ᵐ[ℓ] f ∧ ⇑(T.slopeL a) =ᵐ[ℓ] T.grad f := by
  have p : MemLp f 2 ℓ := c.continuous.memLp_of_hasCompactSupport k
  have q : MemLp (T.grad f) 2 ℓ := by
    refine (memLp_indicator_const 2 k.isCompact.measurableSet.nullMeasurableSet
      (K : ℝ) (.inr k.isCompact.measure_lt_top.ne)).mono'
      (T.measurable_grad f).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases h : x ∈ tsupport f
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      exact T.grad_bound c x
    simp [indicator_of_notMem h,T.off h]
  let a : Ambient X := WithLp.toLp 2 fun j => Option.elim j (p.toLp _) (fun _ => q.toLp _)
  have s : a ∈ T.core := ⟨f,⟨K,c⟩,k,p.coeFn_toLp,q.coeFn_toLp⟩
  exact ⟨⟨a,T.core.le_topologicalClosure s⟩,p.coeFn_toLp,q.coeFn_toLp⟩

omit [IsFiniteMeasureOnCompacts (μH[1] : Measure X)] in
theorem contract (T : Atlas X) (c : LipschitzWith K f) {P : ℝ → ℝ} (p : LipschitzWith 1 P) :
    ∀ᵐ x ∂ℓ, |T.grad (P ∘ f) x| ≤ |T.grad f x| := by
  filter_upwards [T.grad_ae rfl c,T.grad_ae rfl (p.comp c)] with x a b
  by_cases h : x ∈ skeleton X
  · apply le_of_tendsto_of_tendsto (b h).tendsto_slope.abs (a h).tendsto_slope.abs
    filter_upwards with t
    rw [slope_def_field,slope_def_field,abs_div,abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    simpa only [Function.comp_apply,Real.dist_eq,NNReal.coe_one,one_mul] using
      p.dist_le_mul (f ((T.seg (T.index x)).γ t)) (f ((T.seg (T.index x)).γ
        ((T.seg (T.index x)).param x)))
  simp [T.grad_of_notMem h]

end Atlas
end Tree
end
end LiYau
