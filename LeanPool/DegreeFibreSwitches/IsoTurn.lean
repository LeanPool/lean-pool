/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoRoute
public import LeanPool.DegreeFibreSwitches.BoxRotate

/-!
# Moving the start of an alternating trail

Both operations keep the same background and the same length. An odd shift
exchanges the two colours. Reversing a closed odd prefix keeps each copy
in its original colour.
-/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat} {c : Caps n} {a b : Fin n} {u v w : List (Fin n)}

/- Adapted from BoxTransport.lean in the finite-box proof. Here the gap
concerns the number of switches, so changing colours uses the length-preserving
reversal supplied by Gap.flip. -/
private theorem rotate_edges {U P Q : Graph n}
    (h : Gap c U (evens (P ++ Q)) (odds (P ++ Q)))
    (len : (P.length + Q.length) % 2 = 0) :
    Gap c U (evens (Q ++ P)) (odds (Q ++ P)) := by
  by_cases hp : P.length % 2 = 0
  · have hq : Q.length % 2 = 0 := by omega
    rw [evens_append_even _ _ hp, odds_append_even _ _ hp] at h
    rw [evens_append_even _ _ hq, odds_append_even _ _ hq]
    exact h.reorder List.perm_append_comm List.perm_append_comm
  · have op : P.length % 2 = 1 := by omega
    have oq : Q.length % 2 = 1 := by omega
    rw [evens_append_odd _ _ op, odds_append_odd _ _ op] at h
    rw [evens_append_odd _ _ oq, odds_append_odd _ _ oq]
    exact h.flip.reorder List.perm_append_comm List.perm_append_comm

/-- Start at the selected occurrence of b without changing the failed budget. -/
theorem Hard.rotate (h : Hard c a (u ++ b :: v)) : Hard c b (v ++ a :: u) := by
  obtain ⟨len,U,gap⟩ := h
  simp only [List.length_append, List.length_cons] at len
  refine ⟨by simp only [List.length_append, List.length_cons]; omega, U, ?_⟩
  rw [walk_split] at gap ⊢
  exact rotate_edges gap (by simp only [walk_length]; omega)

/-- Reverse an odd segment returning to a. No shorter-walk hypothesis is needed. -/
theorem Hard.reflect (h : Hard c a (u ++ a :: v)) (hu : u.length % 2 = 0) :
    Hard c a (u.reverse ++ a :: v) := by
  obtain ⟨len,U,gap⟩ := h
  refine ⟨by simpa using len, U, ?_⟩
  have odd : (walk a u a).length % 2 = 1 := by rw [walk_length]; omega
  have rev : (walk a u a).reverse.length % 2 = 1 := by simpa using odd
  rw [walk_split, evens_append_odd _ _ odd, odds_append_odd _ _ odd] at gap
  rw [walk_split, walk_reverse, evens_append_odd _ _ rev, odds_append_odd _ _ rev,
    evens_reverse_odd _ odd, odds_reverse_odd _ odd]
  exact gap.reorder ((List.reverse_perm _).symm.append_right _)
    ((List.reverse_perm _).symm.append_right _)

-- This positional form of rotation follows BoxRotate.lean in the finite-box proof.
/-- Restart at any indicated occurrence, retaining a permutation of the whole edge list. -/
theorem Hard.restart (h : Hard c a w) (eq : a :: w = u ++ b :: v) :
    Hard c b (v ++ u) ∧ (walk a w a).Perm (walk b (v ++ u) b) := by
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [List.append_nil]
    exact ⟨h,List.Perm.refl _⟩
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨h.rotate, ?_⟩
    rw [walk_split, walk_split b v]
    exact List.perm_append_comm

end DegreeBox.Upper
