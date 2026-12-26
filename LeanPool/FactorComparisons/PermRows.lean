/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Partitions

/-!
# Permutations relative to a fixed row

Fix one row of labels. Each further row may carry any permutation, and comparisons with the
fixed row recover all those permutations.
-/

@[expose] public section

namespace FactorBound.Many

theorem rows (l t : ℕ) (ht : 0 < t)
    (p : Option (Fin l) → ℕ) (room : ∀ i, t < p i)
    (cop : ∀ i j, i ≠ j → (p i).Coprime (p j)) :
    let n := (l + 1) * t
    let b := 1 + n + n * (t.factorial ^ l)
    let m := (∑ i, p i) + 1
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin b → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (v : ℕ) (s : Fin v) (f : Fin v → Col b → Option (Fin v)) (out : Fin v → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → t.factorial ^ l ≤ v := by
  obtain ⟨P, different, inj⟩ := Witness.arrangements t
  let E : Fin ((l + 1) * t) ≃ (Option (Fin l) × Fin t) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin l) × Fin t) = (l + 1) * t)).symm
  let C : Fin (t.factorial ^ l) ≃ (Fin l → Fin t.factorial) :=
    (Fintype.equivFinOfCardEq (by simp :
      Fintype.card (Fin l → Fin t.factorial) = t.factorial ^ l)).symm
  let label (d : Fin (t.factorial ^ l)) : Option (Fin l) → Fin t → Fin t
    | none => id
    | some i => P (C d i)
  let paint (d : Fin (t.factorial ^ l)) (x : Fin ((l + 1) * t)) := label d (E x).1 (E x).2
  have hit (d : Fin (t.factorial ^ l)) (i : Option (Fin l)) (j : Fin t) :
      paint d (E.symm (i, j)) = label d i j := by simp [paint]
  apply partitions inferInstance (Nat.mul_pos (Nat.succ_pos _) ht) p
    (fun i => ht.trans (room i)) cop
    (fun x => (E x).1) (fun x => (E x).2.val)
    (fun x => lt_of_le_of_lt (E x).2.isLt (room _))
    (fun _ _ h e => E.injective (Prod.ext h (Fin.ext e))) paint
  · intro d x y h same
    have im (i : Option (Fin l)) : Function.Injective (label d i) := by
      cases i with
      | none => exact Function.injective_id
      | some i => exact inj (C d i)
    unfold paint at same
    rw [h] at same
    exact E.injective (Prod.ext h (im _ same))
  · intro d e h
    apply C.injective
    funext i
    apply different
    funext j
    have test := h (E.symm (some i, j)) (E.symm (none, P (C d i) j))
    rw [hit, hit, hit, hit] at test
    exact (test.mp rfl).symm

end FactorBound.Many
