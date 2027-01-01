/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.PatchTravel

/-! # Coincidence of small closed control balls, locally uniformly in the center -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {V : ι → Field I X} {W : ι ⊕ β → Field I X} {U : Set X} {x : X}


variable [Fintype ι] [Fintype β] [PreconnectedSpace X] {y : X} {r : ℝ}

theorem Accessible.compare {Z : β → Field I X} (A : Accessible V)
    (k : ∀ z, duration V x z < r → z ∈ U)
    (d : ∀ {s}, Travel V x y s → (∀ z t, Travel V x z t → t ≤ s → z ∈ U) →
      Travel Z x y s) (j : duration V x y < r) : duration Z x y ≤ duration V x y := by
  by_contra! b
  apply (lt_min j b).not_ge
  apply (A.infimum x y).2
  intro s i
  by_cases a : s < r
  · exact (min_le_right _ _).trans
      (d i (fun z t v l => k _ (v.lower.trans_lt (l.trans_lt a)))).lower
  exact (min_le_left _ _).trans (le_of_not_gt a)

variable [LocallyCompactSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ E]

theorem Accessible.window (A : Accessible V) (o : IsOpen U) (i : x ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ z, duration V y z < r → z ∈ U := by
  obtain ⟨a,p,l⟩ := A.separate o i
  refine ⟨_,half_pos p,?_⟩
  filter_upwards [A x _ (half_pos p)] with y j
  obtain ⟨s,q,t⟩ := j
  intro z b
  apply l
  exact (A.duration_triangle x y z).trans_lt
    ((add_lt_add (t.lower.trans_lt q) b).trans_eq (add_halves _))

theorem Agrees.balls (h : Agrees V W U) (A : Accessible V) (B : Accessible W)
    (o : IsOpen U) (i : x ∈ U) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ s < r,
      {z | duration V y z ≤ s} = {z | duration W y z ≤ s} ∧
        {z | duration V y z ≤ s} ⊆ U := by
  obtain ⟨a,p,f⟩ := A.window o i
  obtain ⟨b,q,g⟩ := B.window o i
  refine ⟨_,lt_min p q,?_⟩
  filter_upwards [f,g] with y u v
  intro s l
  obtain ⟨m,n⟩ := lt_min_iff.mp l
  refine ⟨Set.ext (fun z => ?_),fun z w => u z (lt_of_le_of_lt w m)⟩
  constructor
  · intro j
    exact (A.compare u (fun t => h.extend t) (lt_of_le_of_lt j m)).trans j
  intro j
  exact (B.compare v (fun t => h.restrict t) (lt_of_le_of_lt j n)).trans j

end
end LiYau.VectorForm
