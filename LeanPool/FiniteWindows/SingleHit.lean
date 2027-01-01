/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Masks

/-!
# Common masks under a promise of zero or one hit

With two distinct letters and D ≥ 1, a unit shift witnesses every omitted position under
a one-hit promise. When D = 0, one promised hit suffices for any mask. The zero-promise
case includes a window with just one possible start.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

/-- Every position of the finite pattern is tested. -/
def coversAll (n : Nat) (S : Int → Prop) : Prop :=
  ∀ i : Int, 0 ≤ i → i < (n : Int) → S i

/-- With at most one promised hit and K ≤ D, all positions are necessary. -/
theorem weak_mask (α : Type u) (diff : ∃ x y : α, x ≠ y)
    (n D K : Nat) (few : K ≤ 1) (space : K ≤ D) (S : Int → Prop) :
    reliable α n D K S ↔ coversAll n S := by
  constructor
  · obtain ⟨x, y, ne⟩ := diff
    intro correct t l r
    by_cases none : K = 0
    · apply forced_position correct x y ne (f := 0) (by omega) l r
      refine ⟨∅, by omega, ?_⟩
      simp
    let X := fun j : Int => if j < t then x else y
    let Y := fun j : Int => X (j - 1)
    have enough : manyCopies X Y n D K := by
      refine ⟨{1}, by simpa using few, ?_⟩
      intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      refine ⟨by omega, ?_⟩
      intro j _ _
      unfold Y
      rw [show (↑(1 : Nat) : Int) + j - 1 = j by omega]
    apply Classical.byContradiction
    intro blind
    have seen : reads X Y n 0 S := by
      intro i _ _ test
      have : i ≠ t := fun e => blind (e ▸ test)
      unfold Y X
      split <;> split <;> first | rfl | omega
    have bad := correct X Y 0 (by omega) enough seen t l r
    unfold Y X at bad
    simp only [ite_eq_right (show ¬ t < t by omega),
      ite_eq_left (show (↑(0 : Nat) : Int) + t - 1 < t by omega)] at bad
    exact ne bad.symm
  · intro all _ _ _ _ _ test i l r
    exact test i l r (all i l r)

/-- A promised hit at the only possible start makes every mask reliable. -/
theorem fixed_start (α : Type u) (n : Nat) (S : Int → Prop) :
    reliable α n 0 1 S := by
  intro X Y f ok count _
  obtain ⟨H, num, h⟩ := count
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
  have bound := (h i hi).1
  rw [show f = i by omega]
  exact (h i hi).2

end DiscreteTheory.Rows
