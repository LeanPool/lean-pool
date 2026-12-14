/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Explore.Selection
public import LeanPool.FPPFluctuations.Explore.Defs
public import Mathlib.Probability.ProductMeasure
import LeanPool.FPPFluctuations.Explore.ReadLaw
import LeanPool.FPPFluctuations.Explore.Product
import Mathlib.Data.Set.Finite.Range

/-! Recursion of the predictable search through finite reading histories. -/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace FPPFluctuations.Shift

variable {I Ξ : Type*}

/-- Score functions indexed by the finite history of explored sites and observed values. -/
abbrev ExplorationScores (I Ξ : Type*) :=
  (k : ℕ) → (Fin k → I) → (Fin k → Ξ) → I × Bool → ℝ

theorem exploration_exists_fresh [Infinite I] {k : ℕ} (prev : Fin k → I) :
    ∃ p : I × Bool, p.1 ∉ range prev := by
  obtain ⟨i, hi⟩ := (finite_range prev).infinite_compl.nonempty
  exact ⟨(i, true), hi⟩

/-- At step `k` all earlier decisions are computed from the corresponding prefixes. -/
def explorationStep [Infinite I] (rank : I × Bool → ℕ) (hr : Function.Injective rank)
    (score : ExplorationScores I Ξ) :
    (k : ℕ) → (Fin k → Ξ) → I × Bool
  | k, v =>
    let prev := fun j : Fin k =>
      (explorationStep rank hr score j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))).1
    explorationPick rank hr (fun p => p.1 ∉ range prev) (exploration_exists_fresh prev) (score k
      prev v)
termination_by k => k
decreasing_by exact j.isLt

/-- The selected indices preceding step `k`. -/
def explorationPrev [Infinite I] (rank : I × Bool → ℕ) (hr : Function.Injective rank)
    (score : ExplorationScores I Ξ) (k : ℕ) (v : Fin k → Ξ) : Fin k → I :=
  fun j => (explorationStep rank hr score j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))).1

theorem explorationStep_eq [Infinite I] (rank : I × Bool → ℕ) (hr : Function.Injective rank)
    (score : ExplorationScores I Ξ) (k : ℕ) (v : Fin k → Ξ) :
    explorationStep rank hr score k v =
      explorationPick rank hr (fun p => p.1 ∉ range (explorationPrev rank hr score k v))
        (exploration_exists_fresh (explorationPrev rank hr score k v))
        (score k (explorationPrev rank hr score k v) v) := by
  conv_lhs => rw [explorationStep]
  rfl

theorem explorationStep_fresh [Infinite I] (rank : I × Bool → ℕ) (hr : Function.Injective rank)
    (score : ExplorationScores I Ξ) (k : ℕ) (v : Fin k → Ξ) :
    (explorationStep rank hr score k v).1 ∉ range (explorationPrev rank hr score k v) := by
  rw [explorationStep_eq]
  let prev := explorationPrev rank hr score k v
  exact (explorationPick_spec rank hr (fun p => p.1 ∉ range prev)
    (exploration_exists_fresh prev) (score k prev v)).1

theorem explorationStep_measurableSet [Countable I] [Infinite I] [MeasurableSpace Ξ]
    (rank : I × Bool → ℕ) (hr : Function.Injective rank)
    (score : ExplorationScores I Ξ)
    (hs : ∀ k prev p, Measurable (fun v => score k prev v p)) (k : ℕ) (p : I × Bool) :
    MeasurableSet {v | explorationStep rank hr score k v = p} := by
  induction k using Nat.strong_induction_on generalizing p with
  | ind k ih =>
    have hprev (prev : Fin k → I) :
        MeasurableSet {v | explorationPrev rank hr score k v = prev} := by
      have he : {v | explorationPrev rank hr score k v = prev} =
          ⋂ j : Fin k, ⋃ l : Bool,
            {v | explorationStep rank hr score j
              (fun i => v (Fin.castLE (le_of_lt j.isLt) i)) = (prev j, l)} := by
        ext v
        simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
        constructor
        · intro h j
          refine ⟨(explorationStep rank hr score j
            (fun i => v (Fin.castLE (le_of_lt j.isLt) i))).2, Prod.ext ?_ rfl⟩
          exact congrFun h j
        · intro h
          funext j
          obtain ⟨l, hl⟩ := h j
          exact congrArg Prod.fst hl
      rw [he]
      refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun l => ?_
      let f (v : Fin k → Ξ) (i : Fin j) := v (Fin.castLE (le_of_lt j.isLt) i)
      have hf : Measurable f := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      exact hf (ih j j.isLt (prev j, l))
    have he : {v | explorationStep rank hr score k v = p} =
        ⋃ prev : Fin k → I, {v | explorationPrev rank hr score k v = prev} ∩
          {v | explorationPick rank hr (fun q => q.1 ∉ range prev)
            (exploration_exists_fresh prev) (score k prev v) = p} := by
      ext v
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      rw [explorationStep_eq]
      constructor
      · exact fun h => ⟨_, rfl, h⟩
      · rintro ⟨prev, rfl, h⟩
        exact h
    rw [he]
    exact MeasurableSet.iUnion fun prev => (hprev prev).inter
      (explorationPick_measurableSet rank hr (fun _ q => q.1 ∉ range prev)
        (fun _ => exploration_exists_fresh prev) _ (fun _ => MeasurableSet.const _) (hs k prev) p)

theorem exploration_measurePreserving_readPrefix [Countable I] [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (R : Explore.ReadingRule I Ξ) (k : ℕ) :
    MeasurePreserving (fun W => Explore.readPrefix R W k)
      (Measure.infinitePi fun _ : I => ν) (Measure.infinitePi fun _ : Fin k => ν) := by
  have hr : MeasurePreserving (Explore.readValues R)
      (Measure.infinitePi fun _ : I => ν) (Measure.infinitePi fun _ : ℕ => ν) :=
    ⟨Explore.measurable_readValues R, Explore.map_readValues ν R⟩
  exact (Explore.measurePreserving_array_project ν Fin.val Fin.val_injective).comp hr

/-- The contents in a realized history are the old contents at its selected indices. -/
theorem exploration_readPrefix_eq [MeasurableSpace Ξ] (R : Explore.ReadingRule I Ξ)
    (W : I → Ξ) (k : ℕ) :
    Explore.readPrefix R W k = fun j : Fin k => W (Explore.readIndex R W j) := by
  funext j
  exact Explore.readValues_eq R W j

end FPPFluctuations.Shift
