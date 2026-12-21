/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Book.Graph

/-! # The Lipschitz core and the normal truncation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem lip_mem (c : LipschitzWith K f) (k : HasCompactSupport f) :
    ∃ a : Space N d, ⇑((form N d).j a) =ᵐ[μ N d] f ∧ ⇑(slopeL N d a) =ᵐ[μ N d] grad f := by
  have p : MemLp f 2 (μ N d) := c.continuous.memLp_of_hasCompactSupport k
  have q : MemLp (grad f) 2 (μ N d) := by
    refine (memLp_indicator_const 2 k.isCompact.measurableSet.nullMeasurableSet
      (K : ℝ) (.inr k.isCompact.measure_lt_top.ne)).mono'
      (grad_measurable f).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases h : x ∈ tsupport f
    · rw [indicator_of_mem h];exact grad_bound c x
    simp [indicator_of_notMem h,grad_off h]
  let a : Ambient N d := toLp 2 (p.toLp _,q.toLp _)
  have s : a ∈ core N d := ⟨f,⟨K,c⟩,k,p.coeFn_toLp,q.coeFn_toLp⟩
  exact ⟨⟨a,(core N d).le_topologicalClosure s⟩,p.coeFn_toLp,q.coeFn_toLp⟩

/-- The normal contraction that clamps real values to the unit interval. -/
def clamp (r : ℝ) := min 1 (max 0 r)

theorem clamp_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} (c : Continuous φ) (x : E) :
    ‖gradient (clamp ∘ φ) x‖ ≤ ‖gradient φ x‖ := by
  rcases le_or_gt (φ x) 0 with i|i
  · have h : IsLocalMin (clamp ∘ φ) x := by
      filter_upwards with y
      simp only [Function.comp_apply,clamp,max_eq_left i,min_eq_right zero_le_one]
      exact le_min zero_le_one (le_max_left _ _)
    simp [gradient,h.fderiv_eq_zero]
  rcases le_or_gt 1 (φ x) with j|j
  · have h : IsLocalMax (clamp ∘ φ) x := by
      filter_upwards with y
      simp only [Function.comp_apply,clamp,min_eq_left (j.trans (le_max_right 0 _))]
      exact min_le_left _ _
    simp [gradient,h.fderiv_eq_zero]
  have e : clamp ∘ φ =ᶠ[𝓝 x] φ := by
    filter_upwards [c.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show φ x ∈ Ioo (0:ℝ) 1 from ⟨i,j⟩))] with y hy
    exact (min_eq_right (max_le zero_le_one hy.2.le)).trans (max_eq_right hy.1.le)
  rw [e.gradient_eq]

end
end LiYau.Book
