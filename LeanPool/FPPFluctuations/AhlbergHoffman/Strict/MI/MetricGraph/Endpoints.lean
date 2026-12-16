/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.MetricGraph.Walks

/-!
# Endpoint decomposition of fractional walks

A walk between points on distinct edges contains, in order, an endpoint of each edge. Its
middle subwalk has at most the original cost. No maximum edge weight enters.
-/

@[expose] public noncomputable section

open Set
open scoped NNReal

namespace AhlbergHoffman.Strict.MetricGraph

/-- Ordered list of metric-graph points visited by the walk. -/
def support {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : List MetricGraphPoint :=
  match p with
  | .nil x => [x]
  | @MetricGraphWalk.cons x _ _ _ tail => x :: support tail

theorem start_mem_support {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : x ∈ support p := by
  cases p <;> simp [support]

theorem end_mem_support {x y : MetricGraphPoint} (p : MetricGraphWalk x y) : y ∈ support p := by
  induction p with
  | nil => simp [support]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem mem_support_append {x y z w : MetricGraphPoint}
    (p : MetricGraphWalk x y) (q : MetricGraphWalk y z) :
    w ∈ support (append p q) ↔ w ∈ support p ∨ w ∈ support q := by
  induction p with
  | nil =>
    simp only [append, support, List.mem_singleton]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact start_mem_support q
      · exact h
  | cons _ _ ih => simp only [append, support, List.mem_cons, ih, or_assoc]

theorem support_reverse_subset {x y : MetricGraphPoint} (p : MetricGraphWalk x y) :
    support (reverse p) ⊆ support p := by
  induction p with
  | nil => exact fun _ h => h
  | @cons x y z step tail ih =>
    intro w hw
    rw [reverse, mem_support_append] at hw
    rcases hw with hw | hw
    · exact List.mem_cons_of_mem _ (ih hw)
    · simp only [support, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact List.mem_cons_of_mem _ (start_mem_support tail)
      · exact start_mem_support (.cons step tail)

/-- Splitting at a visited point is an actual decomposition of the walk. -/
theorem exists_split {x y z : MetricGraphPoint} (p : MetricGraphWalk x y) (hz : z ∈ support p) :
    ∃ pre : MetricGraphWalk x z, ∃ post : MetricGraphWalk z y, p = append pre post := by
  induction p with
  | nil =>
    simp only [support, List.mem_singleton] at hz
    subst z
    exact ⟨.nil _, .nil _, rfl⟩
  | @cons x y w step tail ih =>
    simp only [support, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨.nil _, .cons step tail, rfl⟩
    · obtain ⟨pre, post, h⟩ := ih hz
      exact ⟨.cons step pre, post, by rw [h]; rfl⟩

theorem segment_eq_of_edge_eq {u v a b : ℤ × ℤ} (h : s(u, v) = s(a, b)) :
    segment ℝ (toPlane u) (toPlane v) = segment ℝ (toPlane a) (toPlane b) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

/-- Before leaving an edge, a walk visits one of its endpoints. -/
theorem endpoint_or_end_mem {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    {u v : ℤ × ℤ} (huv : grid.Adj u v)
    (hx : x.val ∈ segment ℝ (toPlane u) (toPlane v)) :
    y.val ∈ segment ℝ (toPlane u) (toPlane v) ∨
      ∃ z : ℤ × ℤ, (z = u ∨ z = v) ∧ vertex z ∈ support p := by
  induction p with
  | nil => exact Or.inl hx
  | @cons x w y step tail ih =>
    by_cases h0 : x.val = toPlane u
    · exact Or.inr ⟨u, Or.inl rfl, by
        have he : vertex u = x := Subtype.ext h0.symm
        rw [he]
        exact start_mem_support (.cons step tail)⟩
    by_cases h1 : x.val = toPlane v
    · exact Or.inr ⟨v, Or.inr rfl, by
        have he : vertex v = x := Subtype.ext h1.symm
        rw [he]
        exact start_mem_support (.cons step tail)⟩
    have hs : x.val ∈ segment ℝ (toPlane step.startVertex) (toPlane step.endVertex) := by
      rw [(startRepresentation step).point_eq]
      exact lineMap_mem_segment ℝ _ _ step.startFraction.property
    have he := segment_eq_of_edge_eq (edge_eq_of_interior huv step.adjacent hx hs h0 h1)
    have hw : w.val ∈ segment ℝ (toPlane u) (toPlane v) := by
      rw [he, (endRepresentation step).point_eq]
      exact lineMap_mem_segment ℝ _ _ step.endFraction.property
    rcases ih hw with hy | ⟨z, hz, hmem⟩
    · exact Or.inl hy
    · exact Or.inr ⟨z, hz, List.mem_cons_of_mem _ hmem⟩

/-- Distinct incident edges force a visit to an endpoint of the starting edge. -/
theorem exists_startEndpoint {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    {u v a b : ℤ × ℤ} (huv : grid.Adj u v) (hab : grid.Adj a b)
    (hx : x.val ∈ segment ℝ (toPlane u) (toPlane v))
    (hy : y.val ∈ segment ℝ (toPlane a) (toPlane b)) (hne : s(u, v) ≠ s(a, b)) :
    ∃ z : ℤ × ℤ, (z = u ∨ z = v) ∧ vertex z ∈ support p := by
  rcases endpoint_or_end_mem p huv hx with hm | hm
  · by_cases h0 : y.val = toPlane u
    · exact ⟨u, Or.inl rfl, by
        have he : vertex u = y := Subtype.ext h0.symm
        rw [he]; exact end_mem_support p⟩
    by_cases h1 : y.val = toPlane v
    · exact ⟨v, Or.inr rfl, by
        have he : vertex v = y := Subtype.ext h1.symm
        rw [he]; exact end_mem_support p⟩
    exact False.elim (hne (edge_eq_of_interior huv hab hm hy h0 h1))
  · exact hm

/-- A route from a vertex to an edge visits an endpoint of that edge. -/
theorem exists_endEndpoint {z : ℤ × ℤ} {y : MetricGraphPoint}
    (p : MetricGraphWalk (vertex z) y) {a b : ℤ × ℤ} (hab : grid.Adj a b)
    (hy : y.val ∈ segment ℝ (toPlane a) (toPlane b)) :
    ∃ w : ℤ × ℤ, (w = a ∨ w = b) ∧ vertex w ∈ support p := by
  rcases endpoint_or_end_mem (reverse p) hab hy with hz | ⟨w, hw, hmem⟩
  · exact ⟨z, (vertex_mem_segment_iff hab).1 hz, start_mem_support p⟩
  · exact ⟨w, hw, support_reverse_subset p hmem⟩

/-- The ordered endpoint decomposition, including literal prefix, middle and suffix walks. -/
theorem exists_endpoint_decomposition {x y : MetricGraphPoint} (p : MetricGraphWalk x y)
    {u v a b : ℤ × ℤ} (huv : grid.Adj u v) (hab : grid.Adj a b)
    (hx : x.val ∈ segment ℝ (toPlane u) (toPlane v))
    (hy : y.val ∈ segment ℝ (toPlane a) (toPlane b)) (hne : s(u, v) ≠ s(a, b)) :
    ∃ z w : ℤ × ℤ, (z = u ∨ z = v) ∧ (w = a ∨ w = b) ∧
      ∃ pre : MetricGraphWalk x (vertex z),
      ∃ middle : MetricGraphWalk (vertex z) (vertex w),
      ∃ post : MetricGraphWalk (vertex w) y,
        p = append pre (append middle post) := by
  obtain ⟨z, hz, hmem⟩ := exists_startEndpoint p huv hab hx hy hne
  obtain ⟨pre, tail, hp⟩ := exists_split p hmem
  obtain ⟨w, hw, hmem'⟩ := exists_endEndpoint tail hab hy
  obtain ⟨middle, post, ht⟩ := exists_split tail hmem'
  exact ⟨z, w, hz, hw, pre, middle, post, by rw [hp, ht]⟩

/-- Endpoint passage times bound the cost of every fractional route from below. -/
theorem exists_endpoint_passageTime_le (ω : Config) {x y : MetricGraphPoint}
    (p : MetricGraphWalk x y) {u v a b : ℤ × ℤ} (huv : grid.Adj u v) (hab : grid.Adj a b)
    (hx : x.val ∈ segment ℝ (toPlane u) (toPlane v))
    (hy : y.val ∈ segment ℝ (toPlane a) (toPlane b)) (hne : s(u, v) ≠ s(a, b)) :
    ∃ z w : ℤ × ℤ, (z = u ∨ z = v) ∧ (w = a ∨ w = b) ∧
      passageTime ω z w ≤ metricGraphWalkCost ω p := by
  obtain ⟨z, w, hz, hw, pre, middle, post, rfl⟩ :=
    exists_endpoint_decomposition p huv hab hx hy hne
  refine ⟨z, w, hz, hw, ?_⟩
  rw [walkCost_append, walkCost_append]
  have ht : passageTime ω z w ≤ metricGraphWalkCost ω middle := by
    rw [← passageTime_vertex]
    exact passageTime_le_walkCost ω middle
  calc passageTime ω z w ≤ metricGraphWalkCost ω middle := ht
    _ ≤ metricGraphWalkCost ω middle + metricGraphWalkCost ω post := le_self_add
    _ ≤ metricGraphWalkCost ω pre +
        (metricGraphWalkCost ω middle + metricGraphWalkCost ω post) := le_add_self

/-- The minimum over the four endpoint pairs is a lower bound on passage time. -/
theorem min_endpoint_passageTime_le (ω : Config) {x y : MetricGraphPoint}
    {u v a b : ℤ × ℤ} (huv : grid.Adj u v) (hab : grid.Adj a b)
    (hx : x.val ∈ segment ℝ (toPlane u) (toPlane v))
    (hy : y.val ∈ segment ℝ (toPlane a) (toPlane b)) (hne : s(u, v) ≠ s(a, b)) :
    min (min (passageTime ω u a) (passageTime ω u b))
      (min (passageTime ω v a) (passageTime ω v b)) ≤ metricGraphPassageTime ω x y := by
  apply le_ciInf
  intro p
  obtain ⟨z, w, hz, hw, hcost⟩ := exists_endpoint_passageTime_le ω p huv hab hx hy hne
  apply le_trans ?_ hcost
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

end AhlbergHoffman.Strict.MetricGraph
