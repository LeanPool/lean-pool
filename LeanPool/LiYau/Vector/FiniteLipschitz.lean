/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TravelPath

/-! # A uniform derivative bound away from finitely many joining times -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}

open scoped NNReal
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℝ → F} {C : ℝ≥0} {S : Set ℝ}

theorem finite_gap (k : S.Finite) (p : r ≤ s) (c : ContinuousOn u (Icc r s))
    (d : ∀ t ∈ Ioo r s, t ∉ S → DifferentiableAt ℝ u t ∧ ‖deriv u t‖₊ ≤ C) :
    dist (u r) (u s) ≤ C * (s-r) := by
  induction S, k using Set.Finite.induction_on generalizing r s with
  | empty =>
    rcases p.eq_or_lt with rfl|p
    · simp
    have l := Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t i => (d t i (notMem_empty _)).1) (fun t i => (d t i (notMem_empty _)).2)
      (convex_Ioo r s)
    have m := l.closure (by rw [closure_Ioo p.ne]; exact c)
    rw [closure_Ioo p.ne] at m
    simpa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr p.le),dist_comm (u s)] using
      m.dist_le_mul s (right_mem_Icc.mpr p.le) r (left_mem_Icc.mpr p.le)
  | @insert t S _ _ ih =>
    by_cases h : t ∈ Ioo r s
    · have a := ih h.1.le (c.mono (Icc_subset_Icc le_rfl h.2.le))
        (fun v i o => d v ⟨i.1,i.2.trans h.2⟩ (by simp [i.2.ne,o]))
      have b := ih h.2.le (c.mono (Icc_subset_Icc h.1.le le_rfl))
        (fun v i o => d v ⟨h.1.trans i.1,i.2⟩ (by simp [i.1.ne',o]))
      exact (dist_triangle _ (u t) _).trans (by linarith)
    apply ih p c
    intro v i o
    have e : v ≠ t := fun w => h (w ▸ i)
    exact d v i (by simp [e,o])

theorem finite_lipschitz (k : S.Finite) (c : ContinuousOn u (Icc r s))
    (d : ∀ t ∈ Ioo r s, t ∉ S → DifferentiableAt ℝ u t ∧ ‖deriv u t‖₊ ≤ C) :
    LipschitzOnWith C u (Icc r s) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x i y j
  wlog p : x ≤ y generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this y j x i (le_of_not_ge p)
  rw [dist_comm x,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr p)]
  exact finite_gap k p (c.mono (Icc_subset_Icc i.1 j.2))
    (fun t ht => d t (Ioo_subset_Ioo i.1 j.2 ht))

end VectorForm
end
end LiYau
