/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Length

/-! # Edges, finite walks and the path metric of a metric graph -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace MetricGraph
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}

variable {ι : Type*} {a b c d : ℝ}

/-- The extension of the parameter map outside its domain can always be taken
constant past each endpoint. Edge length is measured in the coordinate. -/
structure Edge (X : Type*) [MetricSpace X] where
  /-- The closed parameter interval or ray of the edge. -/
  dom : Set ℝ
  shape : (∃ L > 0, dom = Icc 0 L) ∨ dom = Ici 0
  /-- The edge parametrization on the real line. -/
  γ : ℝ → X
  lip : LipschitzWith 1 γ

namespace Edge
variable (E : Edge X)

/-- A parameter in the edge domain outside the interior of that domain. -/
def tip (s : ℝ) := s ∈ E.dom ∧ s ∉ interior E.dom

theorem start : E.tip 0 := by
  unfold tip
  rcases E.shape with ⟨L,h,e⟩|e <;> simp [e]; linarith

theorem nonneg (h : s ∈ E.dom) : 0 ≤ s := by
  rcases E.shape with ⟨L,_,e⟩|e
  · rw [e] at h; exact h.1
  rwa [e,mem_Ici] at h

theorem tip_cases (h : E.tip s) : s = 0 ∨ ∃ L > 0, E.dom = Icc 0 L ∧ s = L := by
  unfold tip at h
  rcases E.shape with ⟨L,p,e⟩|e
  · simp only [e,interior_Icc,mem_Icc,mem_Ioo] at h
    by_cases q : s = 0
    · exact .inl q
    exact .inr ⟨L,p,e,by by_contra j;exact h.2 ⟨lt_of_le_of_ne h.1.1 (Ne.symm q),
      lt_of_le_of_ne h.1.2 j⟩⟩
  simp only [e,interior_Ici,mem_Ici,mem_Ioi,not_lt] at h
  exact .inl (le_antisymm h.2 h.1)

theorem bound (s t : ℝ) : dist (E.γ s) (E.γ t) ≤ |s-t| := by
  simpa [Real.dist_eq] using E.lip.dist_le_mul s t

end Edge

/-- A finite sequence of admissible edge traversals with a recorded total length. -/
inductive Walk (E : ι → Edge X) : X → X → ℝ → Prop
  | stay (x : X) : Walk E x x 0
  | step {y : X} {r : ℝ} (i : ι) {s t : ℝ} (a : s ∈ (E i).dom) (b : t ∈ (E i).dom)
      (w : Walk E ((E i).γ t) y r) : Walk E ((E i).γ s) y (|s-t| + r)

/-- Distinct edges are glued only at endpoints. The walk condition says
that the given metric is the infimum of lengths of connecting walks. -/
structure Network (ι X : Type*) [MetricSpace X] where
  /-- The indexed family of edges covering the network. -/
  edge : ι → Edge X
  cover : ∀ x : X, ∃ i t, t ∈ (edge i).dom ∧ (edge i).γ t = x
  glue : ∀ {i j : ι} {s t : ℝ}, s ∈ interior (edge i).dom → t ∈ (edge j).dom →
    (edge i).γ s = (edge j).γ t → i = j ∧ s = t
  approach : ∀ x y : X, ∀ r > dist x y, ∃ l < r, Walk edge x y l

variable {E : ι → Edge X}
theorem Walk.bound (w : Walk E x y r) : dist x y ≤ r := by
  induction w with
  | stay => simp
  | @step y r i s t a b w h =>
    exact (dist_triangle _ ((E i).γ t) _).trans (add_le_add ((E i).bound s t) h)

end MetricGraph
end
end LiYau
