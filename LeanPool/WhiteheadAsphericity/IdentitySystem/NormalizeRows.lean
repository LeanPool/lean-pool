/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.IdentitySystem.Normalize
public import LeanPool.WhiteheadAsphericity.IdentitySystem.Colored

/-!
# From arbitrary systems to indexed rows

Each word with a nonzero exponent is represented by a cyclic reading with
an explicit path to its first letter. The construction uses only coefficient
conjugation and preserves the exponent of every variable.
-/

@[expose] public section

namespace IdentitySystem.Diagrams
noncomputable section

open Monoid Normalize

universe u

variable {G : Type u} [Group G] {m : ℕ}

/-- Turn a nonempty list of signed occurrences into an indexed disk. -/
theorem exists_row_of_list (l : List (Letter G m)) (hl : l ≠ []) :
    ∃ r : Row G m, r.word = readLetters l := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons d t =>
    let l := d :: t
    let r : Row G m := {
      n := t.length
      color := fun i => (l.get i).color
      sign := fun i => (l.get i).sign
      coeff := fun i => (l.get i).coeff
      unit := fun i => (l.get i).unit }
    exact ⟨r, read_finRange l⟩

theorem exists_row (x : Word G m) {j : Fin m} (h : exponent x j ≠ 0) :
    ∃ (r : Row G m) (g : G), r.word = (Coprod.inl g)⁻¹ * x * Coprod.inl g := by
  obtain ⟨g, l, hl, he⟩ := exists_cyclic_reading x h
  obtain ⟨r, hr⟩ := exists_row_of_list l hl
  exact ⟨r, g, hr.trans he⟩

/-- Choose one cyclic reading of each relator. -/
theorem exists_rows (w : Fin m → Word G m)
    (hw : ∀ i j, exponent (w i) j = if i = j then 1 else 0) :
    ∃ (rows : Fin m → Row G m) (a : Fin m → G), ∀ i,
      (rows i).word = (Coprod.inl (a i))⁻¹ * w i * Coprod.inl (a i) := by
  have hn (i : Fin m) : exponent (w i) i ≠ 0 := by simp [hw]
  choose rows a ha using fun i => exists_row (w i) (hn i)
  exact ⟨rows, a, ha⟩

/-- The diagram theorem for rows suffices for arbitrary words. -/
theorem target_of_rows
    (h : ∀ rows : Fin m → Row G m, target (fun i => (rows i).word))
    (w : Fin m → Word G m) : target w := by
  intro hw
  obtain ⟨rows, a, ha⟩ := exists_rows w hw
  have he : (fun i => (rows i).word) =
      fun i => (Coprod.inl (a i))⁻¹ * w i * ((Coprod.inl (a i))⁻¹)⁻¹ := by
    funext i
    rw [inv_inv, ha]
  have hr := h rows
  rw [he] at hr
  exact ((target_conj_iff w (fun i => (Coprod.inl (a i))⁻¹)).mp hr) hw

end
end IdentitySystem.Diagrams
