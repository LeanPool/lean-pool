/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.ClosePair
public import Mathlib.Data.Finset.Image

/-!
# Common masks under a promise of at least two hits

A mask is a predicate on the integers. Only tested positions inside the finite pattern matter.
The same mask must work at every candidate start.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- For every allowed pair of words and candidate, passing the mask implies a hit. -/
def reliable (α : Type u) (n D K : Nat) (S : Int → Prop) : Prop :=
  ∀ (X Y : Int → α) (f : Nat), f ≤ D → manyCopies X Y n D K →
    reads X Y n f S → copyAt X Y n f

theorem forced_position {S : Int → Prop} {n D K f : Nat} {t : Int}
    (correct : reliable α n D K S) (x y : α) (ne : x ≠ y)
    (ok : f ≤ D) (tl : 0 ≤ t) (tu : t < (n : Int))
    (enough : ∃ H : Finset Nat, K ≤ H.card ∧ ∀ i ∈ H, i ≤ D ∧
       ((i : Int) + n ≤ f + t ∨ f + t < (i : Int))) : S t := by
  apply Classical.byContradiction
  intro blind
  let X := fun _ : Int => x
  let Y := fun j : Int => if j = (f : Int) + t then y else x
  have occurrences : manyCopies X Y n D K := by
    obtain ⟨H, sz, sep⟩ := enough
    refine ⟨H, sz, fun i ih => ⟨(sep i ih).1, ?_⟩⟩
    intro j l r
    have := (sep i ih).2
    exact (ite_eq_right (show (i : Int) + j ≠ (f : Int) + t by omega)).symm
  have test : reads X Y n f S := by
    intro i _ _ seen
    have : i ≠ t := fun e => blind (e ▸ seen)
    exact (ite_eq_right (show (f : Int) + i ≠ (f : Int) + t by omega)).symm
  have z := correct X Y f ok occurrences test t tl tu
  exact ne ((show x = Y ((f : Int) + t) from z).trans (ite_eq_left rfl))

/-- With at least two hits, a fixed query mask works for every start iff
    it includes the two boundary intervals. The positive length assumption
    is unnecessary. K>D+1 gives a vacuous guarantee on both sides. -/
theorem optimal_mask (α : Type u) (diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (two : 2 ≤ K) (S : Int → Prop) :
    reliable α n D K S ↔ coversEnds n (D + 1 - K) S := by
  obtain ⟨x, y, ne⟩ := diff
  constructor
  · intro correct t tl tu hit
    rcases hit with l | r
    · apply forced_position correct x y ne (f := 0) (by omega) tl tu
      let off := t.toNat + 1
      refine ⟨(Finset.range K).image (fun i => off + i), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (by intro i j h; dsimp only at h; omega),
          Finset.card_range]
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have := Finset.mem_range.mp ha
      unfold off
      omega
    · apply forced_position correct x y ne (f := D) (by omega) tl tu
      refine ⟨Finset.range K, ?_, ?_⟩
      · rw [Finset.card_range]
      intro i hi
      have := Finset.mem_range.mp hi
      omega
  · exact fun cover _ _ _ ok enough seen => end_suffices two ok enough cover seen

end DiscreteTheory.Rows
