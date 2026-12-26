/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.EqualBlocks

/-!
# Isolating one colour

Each row has a spare position. Rows without the chosen colour use it, so one depth marks
exactly the requested class.
-/

@[expose] public section

namespace FactorBound.Many
noncomputable section

variable {I A : Type} {n : ℕ} {p : I → ℕ}

/-- The cycle position assigned to one entry. -/
def phase (p : I → ℕ) (row : Fin n → I) (j : Fin n → ℕ) (x : Fin n) : Cyclic p :=
  ⟨row x, (j x : ZMod (p (row x)))⟩

lemma mark_class [Finite I]
    (p : I → ℕ) (cop : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (row : Fin n → I) (j : Fin n → ℕ) (room : ∀ x, j x + 1 < p (row x))
    (inj : ∀ x y, row x = row y → j x = j y → x = y)
    (f : Fin n → A) (distinct : ∀ x y, row x = row y → f x = f y → x = y)
    (a : A) :
    ∃ r, ∀ x, red (phase p row j x) r = true ↔ f x = a := by
  classical
  let active (i : I) := ∃ x, row x = i ∧ f x = a
  let choice (i : I) := if e : active i then j e.choose else p i - 1
  obtain ⟨r, hr⟩ := common p choice cop
  refine ⟨r, fun x => ?_⟩
  have b := room x
  change decide ((j x : ZMod (p (row x))) = (r : ZMod (p (row x)))) = true ↔ f x = a
  rw [decide_eq_true_iff, ZMod.natCast_eq_natCast_iff]
  by_cases h : active (row x)
  · let y := h.choose
    obtain ⟨e, w⟩ : row y = row x ∧ f y = a := h.choose_spec
    have pick : r ≡ j y [MOD p (row x)] := by
      simpa only [choice, dite_eq_left h] using hr (row x)
    have d := room y
    rw [e] at d
    constructor
    · intro t
      have same : x = y := inj x y e.symm
        ((t.trans pick).eq_of_lt_of_lt (by omega) (by omega))
      exact (congrArg f same).trans w
    · intro t
      have same := distinct x y e.symm (t.trans w.symm)
      rw [← same] at pick
      exact pick.symm
  · have pick : r ≡ p (row x) - 1 [MOD p (row x)] := by
      simpa only [choice, dite_eq_right h] using hr (row x)
    constructor
    · intro t
      have e := (t.trans pick).eq_of_lt_of_lt (by omega) (by omega)
      omega
    · intro t
      exact (h ⟨x, rfl, t⟩).elim

/-- Choose one representative for each colour that occurs. -/
def reprOf (f : Fin n → A) (x : Fin n) : Fin n :=
  Classical.choose (show ∃ y, f y = f x from ⟨x, rfl⟩)

lemma repr_label (f : Fin n → A) (x : Fin n) : f (reprOf f x) = f x :=
  Classical.choose_spec (show ∃ y, f y = f x from ⟨x, rfl⟩)

lemma repr_eq (f : Fin n → A) (x y : Fin n) (h : f x = f y) :
    reprOf f x = reprOf f y := by
  unfold reprOf
  generalize_proofs e d
  revert e
  rw [h]
  intro e
  rfl

end
end FactorBound.Many
