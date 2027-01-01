/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxCore

/-!
# Saturating one shore of an even cycle

The background uses the actual capacity on each increasing pair inside
the chosen shore. No truncation is applied.
-/

@[expose] public section
namespace DegreeBox.HoleProof

variable {n : Nat} {S : List (Fin n)} {U R : Graph n} {c : Caps n}

/-- All pairs inside the chosen shore are full, with no other copies. -/
def Full (c : Caps n) (S : List (Fin n)) (U : Graph n) : Prop :=
  ∀ e, U.count e =
    if e.1.val < e.2.val ∧ e.1 ∈ S ∧ e.2 ∈ S then c e else 0

private theorem realize (f : Caps n) (xs : Graph n) :
    ∃ U : Graph n, ∀ e, U.count e = if e ∈ xs then f e else 0 := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨U, h⟩ := ih
    by_cases hx : x ∈ xs
    · refine ⟨U, ?_⟩
      intro e
      by_cases eq : e = x
      · subst e
        simp [h, hx]
      · simp [h, eq]
    · refine ⟨List.replicate (f x) x ++ U, ?_⟩
      intro e
      by_cases eq : e = x
      · subst e
        simp [List.count_append, h, hx]
      · simp [List.count_append, List.count_replicate, h, eq, Ne.symm eq]

theorem full_exists (c : Caps n) (S : List (Fin n)) : ∃ U, Full c S U := by
  let f : Caps n := fun e =>
    if e.1.val < e.2.val ∧ e.1 ∈ S ∧ e.2 ∈ S then c e else 0
  let xs : Graph n := (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j => (i,j)
  obtain ⟨U, h⟩ := realize f xs
  refine ⟨U, ?_⟩
  intro e
  have mem : e ∈ xs := List.mem_flatMap.mpr
    ⟨e.1, List.mem_finRange _, List.mem_map.mpr ⟨e.2, List.mem_finRange _, rfl⟩⟩
  exact (h e).trans (ite_eq_left mem)

theorem Full.inside (h : Full c S U) {e : Edge n} (he : e ∈ U) :
    e.1.val < e.2.val ∧ e.1 ∈ S ∧ e.2 ∈ S := by
  have pos := List.count_pos_iff.mpr he
  rw [h e] at pos
  split at pos
  · assumption
  · omega

theorem Full.fits (h : Full c S U) (other : Fits c R) (dis : Apart U R) :
    Fits c (U ++ R) := by
  constructor
  · intro e he
    rcases List.mem_append.mp he with hu | hr
    · exact (h.inside hu).1
    · exact other.1 e hr
  · intro e
    rw [List.count_append]
    by_cases hu : e ∈ U
    · have gone : R.count e = 0 := List.count_eq_zero_of_not_mem (dis e hu)
      rw [gone, Nat.add_zero, h e, ite_eq_left (h.inside hu)]
      exact Nat.le_refl _
    · rw [List.count_eq_zero_of_not_mem hu, Nat.zero_add]
      exact other.2 e

theorem separate {α : Type} {x y : List α} (nd : (x ++ y).Nodup) : Apart x y := by
  induction x with
  | nil => intro e he; cases he
  | cons a x ih =>
    obtain ⟨first, tail⟩ := List.nodup_cons.mp nd
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · exact fun hy => first (List.mem_append.mpr (.inr hy))
    · exact ih tail e h

/-- Inserting a fresh pair requires strictly more room than the background uses. -/
theorem room {V Y : Graph n} {p q r s : Edge n}
    (old : (U ++ R).Perm (p :: q :: V)) (new : Y.Perm (r :: s :: V))
    (fits : Fits c Y) (rp : r ≠ p) (rq : r ≠ q) : U.count r < c r := by
  have before := old.count_eq r
  have after := fits.2 r
  rw [new.count_eq] at after
  simp [Ne.symm rp, Ne.symm rq] at before
  simp [List.count_cons] at after
  omega

theorem different {B : Graph n} {e : Edge n} (U : Graph n) (he : e ∈ R)
    (apart : Apart R B) : ¬ (U ++ R).Perm (U ++ B) := by
  intro same
  have eq := same.count_eq e
  have pos := List.count_pos_iff.mpr he
  rw [List.count_append, List.count_append, List.count_eq_zero_of_not_mem (apart e he)] at eq
  omega

theorem trapped {P : Graph n → Prop} {F X Y : Graph n}
    (stop : ∀ V W, F.Perm V → P W → Switch V W → False) (r : Reach P X Y) :
    F.Perm X → F.Perm Y := by
  induction r with
  | perm _ _ h => exact fun e => e.trans h
  | step _ hy h => exact fun e => False.elim (stop _ _ e hy h)
  | trans _ _ l r => exact fun e => r (l e)

end DegreeBox.HoleProof
end
