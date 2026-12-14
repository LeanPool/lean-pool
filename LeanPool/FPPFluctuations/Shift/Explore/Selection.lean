/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Northcott

/-! Selection by cell arrival time with a fixed enumeration for breaking ties. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace FPPFluctuations.Shift

variable {J Ω : Type*} [MeasurableSpace Ω]

/-- The selected candidate has minimal score and, among ties, minimal rank. On histories
where the scores have no minimum, the rank alone gives a measurable default. -/
def explorationIsPick (rank : J → ℕ) (avail : J → Prop) (score : J → ℝ) (i : J) : Prop :=
  avail i ∧
    ((∀ j, avail j → score i ≤ score j) ∧
        (∀ j, avail j → score i = score j → rank i ≤ rank j) ∨
      (¬ ∃ j, avail j ∧ ∀ k, avail k → score j ≤ score k) ∧
        ∀ j, avail j → rank i ≤ rank j)

theorem exploration_existsUnique_pick (rank : J → ℕ) (hr : Function.Injective rank)
    (avail : J → Prop) (ha : ∃ j, avail j) (score : J → ℝ) :
    ∃! i, explorationIsPick rank avail score i := by
  have : Northcott rank := ⟨fun b => (finite_Iic b).preimage hr.injOn⟩
  by_cases h : ∃ j, avail j ∧ ∀ k, avail k → score j ≤ score k
  · let w := fun j => avail j ∧ ∀ k, avail k → score j ≤ score k
    obtain ⟨i, hi, hmin⟩ := Northcott.exists_min_image rank {j | w j} (by exact h)
    refine ⟨i, ⟨hi.1, Or.inl ⟨hi.2, ?_⟩⟩, ?_⟩
    · intro j hj he
      exact hmin j ⟨hj, fun k hk => he ▸ hi.2 k hk⟩
    · rintro j ⟨hj, ⟨hjmin, hjrank⟩ | ⟨hn, _⟩⟩
      · exact hr (le_antisymm (hjrank i hi.1 ((hjmin i hi.1).antisymm (hi.2 j hj)))
          (hmin j ⟨hj, hjmin⟩))
      · exact (hn h).elim
  · obtain ⟨i, hi, hmin⟩ := Northcott.exists_min_image rank {j | avail j} (by exact ha)
    refine ⟨i, ⟨hi, Or.inr ⟨h, hmin⟩⟩, ?_⟩
    rintro j ⟨hj, ⟨hjmin, _⟩ | ⟨_, hjrank⟩⟩
    · exact (h ⟨j, hj, hjmin⟩).elim
    · exact hr (le_antisymm (hjrank i hi) (hmin j hj))

/-- The uniquely specified minimum with enumeration as tie breaker. -/
def explorationPick (rank : J → ℕ) (hr : Function.Injective rank)
    (avail : J → Prop) (ha : ∃ j, avail j) (score : J → ℝ) : J :=
  (exploration_existsUnique_pick rank hr avail ha score).choose

theorem explorationPick_spec (rank : J → ℕ) (hr : Function.Injective rank)
    (avail : J → Prop) (ha : ∃ j, avail j) (score : J → ℝ) :
    explorationIsPick rank avail score (explorationPick rank hr avail ha score) :=
  (exploration_existsUnique_pick rank hr avail ha score).choose_spec.1

theorem explorationPick_min_of_finite (rank : J → ℕ) (hr : Function.Injective rank)
    (avail : J → Prop) (ha : ∃ j, avail j) (score : J → ℝ)
    (hf : ∀ t, {j | avail j ∧ score j ≤ t}.Finite) (j : J) (hj : avail j) :
    score (explorationPick rank hr avail ha score) ≤ score j := by
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ score (hf (score j))
    ⟨j, hj, le_rfl⟩
  have he : ∃ i, avail i ∧ ∀ j, avail j → score i ≤ score j := by
    refine ⟨i, hi.1, fun k hk => ?_⟩
    by_cases h : score k ≤ score j
    · exact hmin k ⟨hk, h⟩
    · exact hi.2.trans (le_of_not_ge h)
  rcases (explorationPick_spec rank hr avail ha score).2 with hm | hf
  · exact hm.1 j hj
  · exact (hf.1 he).elim

theorem explorationPick_measurableSet [Countable J] (rank : J → ℕ) (hr : Function.Injective rank)
    (avail : Ω → J → Prop) (ha : ∀ x, ∃ j, avail x j) (score : Ω → J → ℝ)
    (hav : ∀ j, MeasurableSet {x | avail x j}) (hs : ∀ j, Measurable (fun x => score x j))
    (i : J) : MeasurableSet {x | explorationPick rank hr (avail x) (ha x) (score x) = i} := by
  have hmin (j : J) : MeasurableSet {x | ∀ k, avail x k → score x j ≤ score x k} := by
    simpa only [ofPred_forall] using
      (MeasurableSet.iInter fun k => (hav k).imp (measurableSet_le (hs j) (hs k)))
  have hrank : MeasurableSet {x | ∀ j, avail x j → score x i = score x j → rank i ≤ rank j} := by
    simpa only [ofPred_forall] using
      (MeasurableSet.iInter fun j => (hav j).imp ((measurableSet_eq_fun (hs i) (hs j)).imp
        (MeasurableSet.const (rank i ≤ rank j))))
  have hrank' : MeasurableSet {x | ∀ j, avail x j → rank i ≤ rank j} :=
    by simpa only [ofPred_forall] using
      (MeasurableSet.iInter fun j => (hav j).imp (MeasurableSet.const (rank i ≤ rank j)))
  have he : {x | explorationPick rank hr (avail x) (ha x) (score x) = i} =
      {x | explorationIsPick rank (avail x) (score x) i} := by
    ext x
    have hu := (exploration_existsUnique_pick rank hr (avail x) (ha x) (score x)).choose_spec
    exact ⟨fun h => h ▸ hu.1, fun h => (hu.2 i h).symm⟩
  rw [he]
  have hn : MeasurableSet {x | ¬ ∃ j, avail x j ∧ ∀ k, avail x k → score x j ≤ score x k} := by
    have hn' : MeasurableSet {x | ∃ j, avail x j ∧ ∀ k, avail x k → score x j ≤ score x k} := by
      rw [ofPred_exists]
      exact MeasurableSet.iUnion fun j => (hav j).inter (hmin j)
    exact hn'.compl
  exact (hav i).inter (((hmin i).inter hrank).union (hn.inter hrank'))

end FPPFluctuations.Shift
