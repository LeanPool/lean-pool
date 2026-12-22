/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PatchOperator
public import LeanPool.LiYau.Vector.TravelMetric

/-! # Transfer short control paths through a region of agreement -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : ι → Field I X} {W : ι ⊕ β → Field I X} {U : Set X} {x : X}


variable [Fintype ι] [Fintype β] {y : X} {r : ℝ}

theorem Travel.transfer {Z : β → Field I X} (h : Travel V x y r)
    (k : ∀ z t, Travel V x z t → t ≤ r → z ∈ U)
    (d : ∀ (γ : ℝ → X) s, γ s ∈ U → ∀ a : ι → ℝ, (∑ i, a i^2) ≤ 1 →
      Velocity V γ s a → ∃ b : β → ℝ, (∑ i, b i^2) ≤ 1 ∧ Velocity Z γ s b) :
    Travel Z x y r := by
  induction h with
  | @arc r γ p c v =>
    refine Travel.arc p c ?_
    intro s i
    have j : Travel V (γ 0) (γ s) s :=
      Travel.arc i.1.le (c.mono (Icc_subset_Icc le_rfl i.2.le))
        fun t l => v _ ⟨l.1,l.2.trans i.2⟩
    obtain ⟨a,b,w⟩ := v s i
    exact d γ s (k _ _ j i.2.le) a b w
  | @join x y z r s h g ih ig =>
    exact (ih (fun u t e l => k _ _ e (l.trans (le_add_of_nonneg_right g.nonneg))))
      |>.join (ig (fun u t e l => k _ _ (h.join e) (add_le_add_right l _)))

theorem Agrees.extend (h : Agrees V W U) (t : Travel V x y r)
    (k : ∀ z s, Travel V x z s → s ≤ r → z ∈ U) : Travel W x y r := by
  apply t.transfer k
  intro γ s i a j v
  refine ⟨Sum.elim a (fun _ => 0),by simpa [Fintype.sum_sum_type] using j,?_⟩
  simpa [Velocity,Fintype.sum_sum_type,(h _ i).1] using v

theorem Agrees.restrict (h : Agrees V W U) (t : Travel W x y r)
    (k : ∀ z s, Travel W x z s → s ≤ r → z ∈ U) : Travel V x y r := by
  apply t.transfer k
  intro γ s i a j v
  refine ⟨fun l => a (.inl l),?_,?_⟩
  · rw [Fintype.sum_sum_type] at j
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans j
  simpa [Velocity,Fintype.sum_sum_type,(h _ i).1,(h _ i).2] using v

end
end LiYau.VectorForm
