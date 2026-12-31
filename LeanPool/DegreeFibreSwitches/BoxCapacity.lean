/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxRegularDef
public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-! # Minimum length and edge multiplicities of a critical walk -/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a : Fin n} {w : List (Fin n)}

/-- A two-edge walk repeats a pair in opposite colours. A four-edge walk
    either does the same or gives a legal switch on the common background. -/
theorem Critical.long (h : Critical c a w) : 6 ≤ w.length + 1 := by
  obtain ⟨hw, U, m⟩ := h
  rcases w with _ | ⟨b, w⟩
  · simp at hw
  rcases w with _ | ⟨d, w⟩
  · change Minimal c U [edge a b] [edge b a] at m
    exact False.elim (m.apart (edge a b) (by simp) (by simp [edge_comm b a]))
  rcases w with _ | ⟨e, w⟩
  · simp at hw
  rcases w with _ | ⟨f, t⟩
  · change Minimal c U [edge a b, edge d e] [edge b d, edge e a] at m
    have red := (fits_right m.left).1
    have blue := (fits_right m.right).1
    have ab : a ≠ b := edge_lt_iff.mp (red (edge a b) (by simp))
    have de : d ≠ e := edge_lt_iff.mp (red (edge d e) (by simp))
    have bd : b ≠ d := edge_lt_iff.mp (blue (edge b d) (by simp))
    have ea : e ≠ a := edge_lt_iff.mp (blue (edge e a) (by simp))
    have ad : a ≠ d := by
      intro eq
      subst d
      exact m.apart (edge a b) (by simp) (by simp [edge_comm b a])
    have be : b ≠ e := by
      intro eq
      subst e
      exact m.apart (edge a b) (by simp) (by simp [edge_comm b a])
    apply False.elim
    apply m.bad
    refine .step m.left m.right ⟨a, b, d, e, U, ?_, List.perm_append_comm,
      List.perm_append_comm⟩
    simp [ab, ad, ea.symm, bd, be, de]
  · simp only [List.length_cons] at hw ⊢
    omega

/-- Each vertex occurs at most once per parity. All copies of a given pair
    have the same colour, so their number is bounded by the number of visits
    to either endpoint as well as by the original capacity. -/
theorem Critical.cap (h : Critical c a w) (r : Regular c a w) :
    Fits (fun e => min (c e) 2) (walk a w a) := by
  obtain ⟨hw, U, m⟩ := h
  have red := fits_right m.left
  have blue := fits_right m.right
  have p := alt_perm (walk a w a)
  have hc := (clean_perm p).mp (clean_append.mpr ⟨red.1, blue.1⟩)
  refine ⟨hc, fun e => ?_⟩
  have visits : (a :: w).count e.1 ≤ 2 := by
    rw [← (alt_perm (a :: w)).count_eq e.1, List.count_append]
    have once (xs : List (Fin n)) (nd : xs.Nodup) : xs.count e.1 ≤ 1 := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
        by_cases eq : x = e.1
        · subst x
          simp [List.count_eq_zero_of_not_mem hn]
        · simpa [List.count_cons, eq] using ih ht
    exact Nat.add_le_add (once _ r.even) (once _ r.odd)
  obtain ⟨dr, db⟩ := closed_even hc hw e.1
  rw [← p.count_eq e, List.count_append]
  by_cases he : e ∈ evens (walk a w a)
  · rw [List.count_eq_zero_of_not_mem (m.apart e he), Nat.add_zero]
    rw [← dr] at visits
    exact Nat.le_min.mpr ⟨red.2 e, Nat.le_trans (count_le_deg _ e) visits⟩
  · rw [List.count_eq_zero_of_not_mem he, Nat.zero_add]
    rw [← db] at visits
    exact Nat.le_min.mpr ⟨blue.2 e, Nat.le_trans (count_le_deg _ e) visits⟩

end DegreeBox
