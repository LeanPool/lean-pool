/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.FineWilf
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntervals
public import Mathlib.Data.Nat.ModEq

/-! # Translating an actual periodic interval with both neighbouring letters -/

@[expose] public section

namespace ART

/-- An indexed letter of a displayed middle retains its actual offset. -/
theorem getElem?_literal_middle {α : Type*} (w L u R : List α)
    (hword : w = L ++ u ++ R) (i : ℕ) (hi : i < u.length) :
    w[L.length + i]? = u[i]? := by
  rw [hword, List.append_assoc,
    List.getElem?_append_right (show L.length ≤ L.length + i by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- Equal residues give equal letters at actual positions in a finite
periodic word. Both positions remain within that same word. -/
theorem periodic_getElem?_eq_of_mod_eq {α : Type*} (w : List α) (p i j : ℕ)
    (hperiod : List.HasPeriod w p) (hi : i < w.length) (hj : j < w.length)
    (hphase : i % p = j % p) : w[i]? = w[j]? := by
  rw [← List.HasPeriod.getElem?_mod p i w hperiod hi, hphase,
    List.HasPeriod.getElem?_mod p j w hperiod hj]

/-- Move a displayed middle to any actual interval at the same period phase.
The new contexts have the specified offset, rather than an arbitrary infix
witness for a possibly repeated copy of the word. -/
theorem exists_periodic_interval_translation {α : Type*}
    (w L u R : List α) (p t : ℕ) (hperiod : List.HasPeriod w p)
    (hword : w = L ++ u ++ R) (hphase : L.length % p = t % p)
    (hinside : t + u.length ≤ w.length) :
    ∃ L' R' : List α, w = L' ++ u ++ R' ∧ L'.length = t := by
  obtain ⟨L', v, R', hword', hL', hv⟩ :=
    exists_literal_interval_decomposition w t (t + u.length) (by omega) hinside
  have hvlen : v.length = u.length := by omega
  have heq : v = u := by
    apply List.ext_getElem hvlen
    intro i hi hiu
    have hsource : L.length + i < w.length := by
      rw [hword, List.length_append, List.length_append]
      omega
    have htarget : L'.length + i < w.length := by rw [hL']; omega
    have hmod : (L'.length + i) % p = (L.length + i) % p := by
      rw [hL', Nat.add_mod, Nat.add_mod L.length, ← hphase]
    have hletters := periodic_getElem?_eq_of_mod_eq w p _ _ hperiod htarget hsource hmod
    rw [getElem?_literal_middle w L' v R' hword' i hi,
      getElem?_literal_middle w L u R hword i hiu] at hletters
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiu,
      Option.some.injEq] using hletters
  exact ⟨L', R', by rw [hword', heq], hL'⟩

/-- Strictly interior translations preserve BOTH actual adjacent letters.
The extended interval is translated first, and only then cropped. -/
theorem exists_periodic_occurrence_translation_with_neighbors {α : Type*}
    (w L u R : List α) (p t : ℕ) (hperiod : List.HasPeriod w p)
    (hword : w = L ++ u ++ R) (hL : L ≠ []) (hR : R ≠ [])
    (hphase : L.length % p = t % p) (ht : 0 < t)
    (hinside : t + u.length < w.length) :
    ∃ L' R' : List α, w = L' ++ u ++ R' ∧ L'.length = t ∧
      L.getLast? = L'.getLast? ∧ R.head? = R'.head? := by
  obtain ⟨L₀, c, hLword⟩ : ∃ L₀ : List α, ∃ c : α, L = L₀ ++ [c] := by
    cases hlast : L.getLast? with
    | none => exact False.elim (hL (List.getLast?_eq_none_iff.mp hlast))
    | some c =>
      obtain ⟨L₀, hL₀⟩ := List.getLast?_eq_some_iff.mp hlast
      exact ⟨L₀, c, hL₀⟩
  cases R with
  | nil => exact False.elim (hR rfl)
  | cons d R₀ =>
    have hLlen : L.length = L₀.length + 1 := by
      rw [hLword, List.length_append, List.length_singleton]
    have hphase' : L₀.length % p = (t - 1) % p := by
      have h := Nat.ModEq.sub_right (show 1 ≤ L.length by omega)
        (show 1 ≤ t by omega) hphase
      simpa only [Nat.ModEq, hLlen, Nat.add_sub_cancel] using h
    have hword' : w = L₀ ++ ([c] ++ u ++ [d]) ++ R₀ := by
      simpa only [hLword, List.append_assoc, List.singleton_append,
        List.cons_append, List.nil_append] using hword
    obtain ⟨P, Q, hnew, hP⟩ := exists_periodic_interval_translation
      w L₀ ([c] ++ u ++ [d]) R₀ p (t - 1) hperiod hword' hphase' (by
        simp only [List.length_append, List.length_singleton]
        omega)
    refine ⟨P ++ [c], d :: Q, ?_, ?_, ?_, rfl⟩
    · simpa only [List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using hnew
    · rw [List.length_append, List.length_singleton, hP]
      omega
    · rw [hLword, List.getLast?_concat, List.getLast?_concat]

end ART
