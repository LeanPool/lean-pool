/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.BK.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Countable

/-! Countable reduction for strict finite-edge witnesses, preserving the edge set of
each individual witness. -/

public section

namespace FPPLattice

open CurvatureVariance Set MeasureTheory
open scoped NNReal BigOperators

/-- Countably many original witnesses suffice to test strict cheapness on each edge set. -/
theorem exists_countable_witnesses (W : Set (Finset (Edge 1) × ℝ)) :
    ∃ V ⊆ W, V.Countable ∧
      ∀ p ∈ W, ∀ t : ℝ, t < p.2 → ∃ b, (p.1, b) ∈ V ∧ t < b := by
  classical
  let I := {i : Finset (Edge 1) × ℚ // ∃ b : ℝ, (i.1, b) ∈ W ∧ (i.2 : ℝ) < b}
  let threshold (i : I) := Classical.choose i.property
  have hthreshold (i : I) : (i.val.1, threshold i) ∈ W ∧ (i.val.2 : ℝ) < threshold i :=
    Classical.choose_spec i.property
  refine ⟨range (fun i : I => (i.val.1, threshold i)), ?_, countable_range _, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hthreshold i).1
  · intro p hp t ht
    obtain ⟨r, htr, hrp⟩ := exists_rat_btwn ht
    let i : I := ⟨(p.1, r), p.2, hp, hrp⟩
    exact ⟨threshold i, ⟨i, rfl⟩, htr.trans (hthreshold i).2⟩

/-- Replacing each witness family with a countable subfamily preserves both events. -/
theorem exists_countable_witness_reduction {q : ℕ} (W : Fin q → Set (Finset (Edge 1) × ℝ)) :
    ∃ V : Fin q → Set (Finset (Edge 1) × ℝ), (∀ k, (V k).Countable) ∧
      (∀ k, witnessEvent (V k) = witnessEvent (W k)) ∧
      disjointWitnessEvent V = disjointWitnessEvent W := by
  classical
  choose V hsub hc hrefine using fun k => exists_countable_witnesses (W k)
  refine ⟨V, hc, ?_, ?_⟩
  · intro k
    ext ω
    constructor
    · rintro ⟨p, hp, ht⟩
      exact ⟨p, hsub k hp, ht⟩
    · rintro ⟨p, hp, ht⟩
      obtain ⟨b, hb, hlt⟩ := hrefine k p hp _ ht
      exact ⟨(p.1, b), hb, hlt⟩
  · ext ω
    constructor
    · rintro ⟨w, hw, hd, ht⟩
      exact ⟨w, fun k => hsub k (hw k), hd, ht⟩
    · rintro ⟨w, hw, hd, ht⟩
      choose b hb hlt using fun k => hrefine k (w k) (hw k) _ (ht k)
      exact ⟨fun k => ((w k).1, b k), hb, hd, hlt⟩

end FPPLattice
