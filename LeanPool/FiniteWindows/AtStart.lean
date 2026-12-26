/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.StartTest

/-!
# The alternating obstruction at the midpoint

The mask can depend on the proposed start. When the mandatory positions leave the odd midpoint
obstruction, one tested position in the pattern suffices.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

theorem midpoint (x y : α) (ne : x ≠ y) (k n : Nat) (odd : k % 2 = 1)
    (nonempty : 0 < n) (S : Int → Prop)
    (safe : reliableAt α n (2 * k) (k + 1) k S) :
    ∃ j : Int, 0 ≤ j ∧ j < n ∧ S j := by
  let X := fun t : Int => if t % 2 = 0 then x else y
  have copies : manyCopies X X n (2 * k) (k + 1) := by
    refine ⟨(Finset.range (k + 1)).image (fun i => 2 * i), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (by intro i j h; dsimp only at h; omega),
        Finset.card_range]
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have := Finset.mem_range.mp ha
    refine ⟨by omega, ?_⟩
    intro j _ _
    unfold X
    rw [show (↑(2 * a) + j) % 2 = j % 2 by omega]
  apply Classical.byContradiction
  intro empty
  have checked : reads X X n k S :=
    fun j l r s => False.elim (empty ⟨j, l, r, s⟩)
  have bad := safe X X copies checked 0 (by omega) (by omega)
  unfold X at bad
  simp only [ite_eq_left (show (0 : Int) % 2 = 0 by omega),
    ite_eq_right (show ¬((k : Int) + 0) % 2 = 0 by omega)] at bad
  exact ne bad

/-- Exact masks when the proposed start is allowed to affect the choice of
    positions. There are k+1 promised hits among D+1 starts, with k ≥ 2. -/
theorem optimal_at (α : Type u) (diff : ∃ x y : α, x ≠ y) (n D k f : Nat)
    (two : 2 ≤ k) (space : k ≤ D) (ok : f ≤ D) (S : Int → Prop) :
    reliableAt α n D (k + 1) f S ↔ localRule n D k f S := by
  obtain ⟨x, y, ne⟩ := diff
  refine ⟨fun correct => ⟨local_mandatory x y ne space correct, ?_⟩,
    local_suffices two ok⟩
  intro long diag centre odd
  subst D f
  exact midpoint x y ne k n odd (by omega) S correct

end DiscreteTheory.Rows
