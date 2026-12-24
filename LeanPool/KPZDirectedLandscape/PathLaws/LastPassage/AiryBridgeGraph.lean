/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! The finite observation graph of DOV Definition D:bridge-graph. Physical row
one and cell one are represented by index zero. -/

@[expose] public section

open MeasureTheory
open PathLaws.BrownianBridgeGibbs

namespace PathLaws.LastPassage.AiryBridgeGraph
noncomputable section

/-- The physical grid time in DOV Definition D:bridge-graph. -/
def meshTime (t : ℝ) (ℓ : ℕ) (r : Fin (ℓ + 1)) : ℝ :=
  (r.val : ℝ) * t / ℓ

/-- Each cell in DOV Definition D:bridge-graph has strictly ordered endpoints. -/
theorem meshTime_lt (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) (r : Fin ℓ) :
    meshTime t ℓ ⟨r.val, by omega⟩ < meshTime t ℓ ⟨r.val + 1, by omega⟩ := by
  -- Multiplication by the positive mesh size preserves the order of indices.
  unfold meshTime
  have hd : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  apply (div_lt_div_iff_of_pos_right hd).2
  have hr : (r.val : ℝ) < (r.val + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self r.val
  exact mul_lt_mul_of_pos_right hr ht

/-- The vertices of the finite graph in DOV Definition D:bridge-graph. -/
abbrev Vertex (n ℓ : ℕ) := Fin n × Fin ℓ

/-- The finite endpoint observations in DOV Definition D:bridge-graph. -/
def observations (n ℓ : ℕ) (t : ℝ) (L : LineEnsemble) : Fin n → Fin (ℓ + 1) → ℝ :=
  fun i r => L i.val (meshTime t ℓ r)

/-- Grid observations of the continuous ensemble are measurable, as used in DOV
Definition D:bridge-graph. -/
theorem measurable_observations (n ℓ : ℕ) (t : ℝ) : Measurable (observations n ℓ t) := by
  -- Every coordinate is a continuous-path evaluation at a fixed mesh time.
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro r
  exact (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i.val)

/-- The adjacency indicator of DOV Definition D:bridge-graph, expressed in the
actual finite grid observations. -/
noncomputable def adjacency {n ℓ : ℕ} (δ : ℝ)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (u v : Vertex n ℓ) : Bool :=
  decide (u.2 = v.2 ∧
    ((u.1.val + 1 = v.1.val ∧
       (|x u.1 ⟨u.2.val, by omega⟩ - x v.1 ⟨u.2.val, by omega⟩| ≤ δ ∨
        |x u.1 ⟨u.2.val + 1, by omega⟩ - x v.1 ⟨u.2.val + 1, by omega⟩| ≤ δ)) ∨
     (v.1.val + 1 = u.1.val ∧
       (|x v.1 ⟨u.2.val, by omega⟩ - x u.1 ⟨u.2.val, by omega⟩| ≤ δ ∨
        |x v.1 ⟨u.2.val + 1, by omega⟩ - x u.1 ⟨u.2.val + 1, by omega⟩| ≤ δ))))

/-- An edge of the graph in DOV Definition D:bridge-graph stays in its cell. -/
theorem adjacency_same_cell {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    (u v : Vertex n ℓ) (h : adjacency δ x u v = true) : u.2 = v.2 := by
  -- The cell equality is part of the edge criterion.
  exact (of_decide_eq_true h).1

/-- Adjacency in DOV Definition D:bridge-graph is symmetric. -/
theorem adjacency_symm {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    (u v : Vertex n ℓ) : adjacency δ x u v = adjacency δ x v u := by
  -- Equal cells have the same endpoint indices; reverse the two rank cases.
  rcases u with ⟨i, r⟩
  rcases v with ⟨j, s⟩
  by_cases h : r = s
  · subst s
    simp only [adjacency, true_and, or_comm]
  · simp [adjacency, h, Ne.symm h]

/-- The graph of DOV Definition D:bridge-graph has no loops. -/
theorem adjacency_irrefl {n ℓ : ℕ} (δ : ℝ) (x : Fin n → Fin (ℓ + 1) → ℝ)
    (u : Vertex n ℓ) : adjacency δ x u u = false := by
  -- A rank cannot be its own successor.
  simp [adjacency]

/-- The graph of DOV Definition D:bridge-graph is measurable in the grid. -/
theorem measurable_adjacency {n ℓ : ℕ} (δ : ℝ) :
    Measurable (adjacency (n := n) (ℓ := ℓ) δ) := by
  -- Both endpoint gap tests are measurable and the remaining tests are fixed.
  apply Measurable.of_eval
  intro u
  apply Measurable.of_eval
  intro v
  unfold adjacency
  apply measurable_to_bool
  simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  measurability

/-- Incident vertices in a cell, as in DOV Proposition P:edge-spread. -/
noncomputable def incident {n ℓ : ℕ} (δ : ℝ)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (u : Vertex n ℓ) : Bool :=
  decide (∃ v, adjacency δ x u v = true)

/-- The incident-vertex indicator of DOV Proposition P:edge-spread is
measurable in the finite grid observations. -/
theorem measurable_incident {n ℓ : ℕ} (δ : ℝ) :
    Measurable (incident (n := n) (ℓ := ℓ) δ) := by
  -- A vertex is incident precisely when one of finitely many edges occurs.
  apply Measurable.of_eval
  intro u
  unfold incident
  apply measurable_to_bool
  simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro v
  exact ((measurable_pi_apply v).comp ((measurable_pi_apply u).comp
    (measurable_adjacency δ))) (measurableSet_singleton true)

end

end PathLaws.LastPassage.AiryBridgeGraph
