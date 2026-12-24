/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PauseTime

/-!
# Common time change for a family of projections
-/
@[expose] public section

open scoped unitInterval
noncomputable section
namespace WhiteheadDirect

/-- Boundary reparametrizations for collapsing the discarded positions of cyclic words. -/
structure Scale {J R : Type} (w : J → List R) (keep : R → Bool) where
  /-- The time change for a particular boundary word. -/
  time : J → C(I, I)
  ne : ∀ j, (w j).filter keep ≠ []
  mono : ∀ j, Monotone (time j)
  zero : ∀ j, time j 0 = 0
  one : ∀ j, time j 1 = 1
  scale : ∀ j u p v, w j = u ++ p :: v → ∀ s t : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    (time j s : ℝ) * (((w j).filter keep).length : ℝ) =
      ((v.filter keep).length : ℝ) + (if keep p then (t : ℝ) else 0)

/-- A nonempty projected word supplies the same time change on source and target. -/
def Scale.build {J R Q : Type} {w : J → List R} {keep : R → Bool} {v : J → List Q}
    {inc : Q → R} (eq : ∀ j, (w j).filter keep = (v j).map inc)
    (ne : ∀ j, v j ≠ []) : Scale w keep :=
  have h : ∀ j, (w j).filter keep ≠ [] :=
    fun j => by simpa only [eq, ne_eq, List.map_eq_nil_iff] using ne j
  let ht := fun j => pauseTime _ _ (h j)
  ⟨fun j => (ht j).choose, h, fun j => (ht j).choose_spec.1,
    fun j => (ht j).choose_spec.2.1, fun j => (ht j).choose_spec.2.2.1,
    fun j => (ht j).choose_spec.2.2.2⟩

private theorem split_map {R Q : Type} (inc : Q → R) (w : List Q) (p : R)
    (u v : List R) (eq : w.map inc = u ++ p :: v) :
    ∃ q x y, inc q = p ∧ w = x ++ q :: y ∧ y.map inc = v := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => simp at eq
    | cons q y => exact ⟨q, [], y, (List.cons.inj eq).1, rfl, (List.cons.inj eq).2⟩
  | cons a u ih =>
    cases w with
    | nil => simp at eq
    | cons b w =>
      obtain ⟨q, x, y, h, rfl, k⟩ := ih w (List.cons.inj eq).2
      exact ⟨q, b :: x, y, h, rfl, k⟩

theorem keep_interval {R Q : Type} {l : List R} {w : List Q} {keep : R → Bool}
    (inc : Q → R) (he : l.filter keep = w.map inc) (p : R) (u v : List R)
    (word : l = u ++ p :: v) (hp : keep p = true) (t s : I)
    (time : (s : ℝ) * ((l.filter keep).length : ℝ) = ((v.filter keep).length : ℝ) + (t : ℝ)) :
    ∃ q x y, inc q = p ∧ w = x ++ q :: y ∧ (s : ℝ) * (w.length : ℝ) = (y.length : ℝ) + (t : ℝ) := by
  have eq : w.map inc = u.filter keep ++ p :: v.filter keep := by
    rw [← he, word, List.filter_append, List.filter_cons_of_pos hp]
  obtain ⟨q, x, y, h, hx, hy⟩ := split_map _ _ _ _ _ eq
  rw [he, ← hy, List.length_map, List.length_map] at time
  exact ⟨q, x, y, h, hx, time⟩

end WhiteheadDirect
