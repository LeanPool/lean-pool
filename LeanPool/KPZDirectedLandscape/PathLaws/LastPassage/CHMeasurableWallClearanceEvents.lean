/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # CH measurable wall clearance events -/

@[expose] public section

namespace PathLaws.DL

/-- The weak wall-clearance event is an intersection of closed evaluation
half-spaces; the wall itself need not be continuous. This is the measurable
barrier setup of Corwin–Hammond Definition 2.3 and Lemma 5.10. -/
theorem isClosed_continuousMap_weak_wall_clearance
    {X : Type*} [TopologicalSpace X] (S : Set X) (f : X → ℝ) :
    IsClosed {p : C(X, ℝ) | ∀ t ∈ S, f t ≤ p t} := by
  -- Express simultaneous clearance as an intersection indexed by times.
  have h :
      {p : C(X, ℝ) | ∀ t ∈ S, f t ≤ p t} =
        ⋂ t ∈ S, {p : C(X, ℝ) | f t ≤ p t} := by
    ext p
    simp
  rw [h]
  -- Each evaluation half-space is closed by continuity of evaluation.
  exact isClosed_biInter fun t _ =>
    isClosed_le continuous_const (continuous_eval_const t)

/-- Uniformly positive wall clearance is a measurable inner bound for the
pointwise strict bottom-wall test in Corwin–Hammond Definition 2.3 and
Lemma 5.10. The weak clearance event is the corresponding closed outer bound.
Identifying these bounds almost surely is a further obligation of the
downstream argument. -/
theorem measurableSet_continuousMap_uniform_wall_clearance
    {X : Type*} [TopologicalSpace X] (S : Set X) (f : X → ℝ) :
    MeasurableSet {p : C(X, ℝ) | ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p t} := by
  -- Enumerate positive clearance by a reciprocal shift.
  let A : ℕ → Set C(X, ℝ) := fun n =>
    {p | ∀ t ∈ S, f t + (1 / (n + 1 : ℝ)) ≤ p t}
  have h_eq :
      {p : C(X, ℝ) | ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, f t + δ ≤ p t} =
        ⋃ n, A n := by
    ext p
    constructor
    · rintro ⟨δ, hδ, hp⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change ∀ t ∈ S, f t + (1 / (n + 1 : ℝ)) ≤ p t
      intro t ht
      calc
        f t + (1 / (n + 1 : ℝ)) = (1 / (n + 1 : ℝ)) + f t := by ring
        _ ≤ δ + f t := add_le_add_left hn.le (f t)
        _ = f t + δ := by ring
        _ ≤ p t := hp t ht
    · intro hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      change ∀ t ∈ S, f t + (1 / (n + 1 : ℝ)) ≤ p t at hn
      have hnpos : (0 : ℝ) < n + 1 := by positivity
      exact ⟨1 / (n + 1 : ℝ), one_div_pos.mpr hnpos, hn⟩
  rw [h_eq]
  -- Each member of the countable union is closed by the first result.
  refine MeasurableSet.iUnion fun n => ?_
  exact (isClosed_continuousMap_weak_wall_clearance S
    (fun t => f t + (1 / (n + 1 : ℝ)))).measurableSet

end PathLaws.DL
