/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: ListAux, ListAuxLemmas, Rotation
module

@[expose] public section

/-! ### Section: `ListAux` -/
section
namespace Kepler.Graphs

/-- `ListAux.thy: replace`. Replaces the FIRST occurrence of `x` by the list `ys`. -/
def replace {α : Type _} [BEq α] (x : α) (ys : List α) : List α → List α
  | [] => []
  | z :: zs => if z == x then ys ++ zs else z :: replace x ys zs

/-- `ListAux.thy: mapAt`. Applies `f` to the elements at positions `ns`
(indices out of range are skipped). -/
def mapAt {α : Type _} : List Nat → (α → α) → List α → List α
  | [], _, as => as
  | n :: ns, f, as =>
    if h : n < as.length then mapAt ns f (as.set n (f as[n]))
    else mapAt ns f as

end Kepler.Graphs
end

/-! ### Section: `ListAuxLemmas` -/
section
namespace Kepler.Graphs

variable {α β : Type _}

/-! ### length decomposition -/

/-! ### splitAt -/

section SplitAt

variable [BEq α] [LawfulBEq α]

end SplitAt

/-! ### distinct splitting lemmas -/

section SplitAtDistinct

variable [BEq α] [LawfulBEq α]

end SplitAtDistinct

/-! ### between -/

section Between

variable [BEq α]

variable [LawfulBEq α]

end Between

/-! ### minimal and min_list -/

/-! ### replace -/

section Replace

variable [BEq α] [LawfulBEq α]

/-- ListAux.thy: replace_id -/
@[simp]
theorem replace_id {x : α} {xs : List α} : replace x [x] xs = xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    by_cases h : z = x
    · subst h
      simp [replace]
    · simp [replace, h, ih]

/-- ListAux.thy: length_replace1 -/
@[simp]
theorem length_replace1 {x y : α} {xs : List α} : (replace x [y] xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    by_cases h : z = x
    · subst h
      simp [replace]
    · simp [replace, h, ih]

end Replace

/-! ### mapAt -/

/-- ListAux.thy: length_mapAt -/
@[simp]
theorem length_mapAt {ns : List Nat} {f : α → α} :
    ∀ {as : List α}, (mapAt ns f as).length = as.length := by
  induction ns with
  | nil => intro as; rfl
  | cons n ns ih =>
    intro as
    simp only [mapAt]
    by_cases hn : n < as.length
    · rw [dite_eq_left hn, ih, List.length_set]
    · rw [dite_eq_right hn, ih]

/-! ### removeKey / removeKeyList -/

/-! ### More `splitAt`/`replace` lemmas (ported for `FaceDivisionProps1`) -/

section SplitAtMore

variable [BEq α] [LawfulBEq α]

end SplitAtMore

section FilterReplace

variable [BEq α] [LawfulBEq α]

end FilterReplace

/-! ### distinct replace -/

section DistinctReplace

end DistinctReplace

/-! ### `splitAt` over ranges and reversals (for the `Seed` invariants) -/

section SplitAtRange

/-- Auxiliary (Mathlib `List.nodup_reverse`), reproved here to keep this
file's imports minimal. -/
theorem nodup_reverse {xs : List α} : xs.reverse.Nodup ↔ xs.Nodup := by
  induction xs with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨h2, -, h3⟩ := List.nodup_append.mp h
      refine ⟨?_, ih.mp h2⟩
      intro hx
      exact h3 x (List.mem_reverse.mpr hx) x List.mem_cons_self rfl
    · rintro ⟨hx, hd⟩
      refine List.nodup_append.mpr ⟨ih.mpr hd,
        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro hab
      exact hx (List.mem_reverse.mp (hab ▸ ha))

end SplitAtRange

end Kepler.Graphs
end

/-! ### Section: `Rotation` -/
section
namespace Kepler.Graphs

end Kepler.Graphs
end
