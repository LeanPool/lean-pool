/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxFacts

/-! # Reorder the two colour classes and change the starting point -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {U R B S T : Graph n}

theorem Minimal.reorder (h : Minimal c U R B) (p : R.Perm S) (q : B.Perm T) :
    Minimal c U S T := by
  have x := (fits_perm (p.append_left U)).mp h.left
  have y := (fits_perm (q.append_left U)).mp h.right
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [← deg_perm p, ← deg_perm q]
    exact h.same v
  · exact fun e he hf => h.apart e (p.mem_iff.mpr he) (q.mem_iff.mpr hf)
  · intro link
    exact h.bad (.trans (.perm h.left x (p.append_left U))
      (.trans link (.perm y h.right (q.append_left U).symm)))
  · rw [← p.length_eq, ← q.length_eq]
    exact h.shorter

theorem Minimal.flip (h : Minimal c U R B) : Minimal c U B R := by
  refine ⟨h.right, h.left, fun v => (h.same v).symm, apart_symm h.apart, ?_, ?_⟩
  · exact fun path => h.bad (reach_symm path)
  · rw [Nat.add_comm]; exact h.shorter

variable {a b : Fin n} {u v w : List (Fin n)}

private theorem rotate_edges (h : Minimal c U (evens (R ++ B)) (odds (R ++ B)))
    (hl : (R.length + B.length) % 2 = 0) :
    Minimal c U (evens (B ++ R)) (odds (B ++ R)) := by
  by_cases he : R.length % 2 = 0
  · have he' : B.length % 2 = 0 := by omega
    rw [evens_append_even _ _ he, odds_append_even _ _ he] at h
    rw [evens_append_even _ _ he', odds_append_even _ _ he']
    exact h.reorder List.perm_append_comm List.perm_append_comm
  · have ho : R.length % 2 = 1 := by omega
    have ho' : B.length % 2 = 1 := by omega
    rw [evens_append_odd _ _ ho, odds_append_odd _ _ ho] at h
    rw [evens_append_odd _ _ ho', odds_append_odd _ _ ho']
    exact h.flip.reorder List.perm_append_comm List.perm_append_comm

theorem Critical.rotate (h : Critical c a (u ++ b :: v)) :
    Critical c b (v ++ a :: u) := by
  obtain ⟨hl, U, hm⟩ := h
  simp only [List.length_append, List.length_cons] at hl
  refine ⟨by simp only [List.length_append, List.length_cons]; omega, U, ?_⟩
  rw [walk_split] at hm ⊢
  exact rotate_edges hm (by simp only [walk_length]; omega)

theorem Critical.reflect (h : Critical c a (u ++ a :: v)) (hu : u.length % 2 = 0) :
    Critical c a (u.reverse ++ a :: v) := by
  obtain ⟨hl, U, hm⟩ := h
  refine ⟨by simpa using hl, U, ?_⟩
  have hn : (walk a u a).length % 2 = 1 := by rw [walk_length]; omega
  have hr : (walk a u a).reverse.length % 2 = 1 := by simpa using hn
  rw [walk_split, evens_append_odd _ _ hn, odds_append_odd _ _ hn] at hm
  rw [walk_split, walk_reverse, evens_append_odd _ _ hr, odds_append_odd _ _ hr,
    evens_reverse_odd _ hn, odds_reverse_odd _ hn]
  exact hm.reorder ((List.reverse_perm _).symm.append_right _)
    ((List.reverse_perm _).symm.append_right _)

end DegreeBox
