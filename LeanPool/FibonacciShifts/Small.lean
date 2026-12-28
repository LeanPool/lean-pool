/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Conjecture

/-!
# The two exceptional shifts

Direct witnesses and short distinguishing words give the minima for shifts zero
and one. The shift-zero witness also rejects every illegal word.
-/

@[expose] public section

namespace FibShift

lemma read_end (w : Word) (h : OK w) : bit (value w) ↔ last w = true := by
  rw [bit_iff]
  have t := phase0 h
  have h' := avoid (value w) 0
  rw [base] at h'
  cases e : last w
  · exact iff_of_false (not_lt_of_ge (t.mp e).le) (by decide)
  · refine iff_of_true (lt_of_le_of_ne (le_of_not_gt ?_) (Ne.symm h')) rfl
    intro k
    have := t.mpr k
    simp_all

lemma equal_outputs {n s : ℕ} {A : Machine n} (a : Computes A s)
    {u v : Word} (h : OK u) (k : OK v) (e : run A u = run A v) :
    (bit (value u + s) ↔ bit (value v + s)) := by
  obtain ⟨p, f, r⟩ := a u h
  obtain ⟨q, g, t⟩ := a v k
  rw [f, g] at e
  cases e
  exact r.symm.trans t

theorem strict_zero : ∃ A : Machine 2, Computes A 0 ∧ Rejects A := by
    let A : Machine 2 := { start := 0, step := fun q b =>
        if b then (if q = 0 then some 1 else none) else some 0, output := fun q => decide (q = 1) }
    have trace (w : Word) (h : OK w) :
        run A w = some (if last w then 1 else 0) := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        rw [run, ih h.1]
        cases b
        · rfl
        · rw [h.2 rfl]; rfl
    refine ⟨A, (fun w h => ⟨_, trace w h, ?_⟩), ?_⟩
    · rw [Nat.add_zero, read_end w h]
      cases last w <;> decide
    · apply rejects_of
      intro w h t
      rw [run, trace w h, t]
      rfl

theorem shift_zero : Exact 0 2 := by
  constructor
  · obtain ⟨A, h, _⟩ := strict_zero
    exact ⟨A, h⟩
  · intro n A h
    obtain ⟨p, p', _⟩ := h [] trivial
    obtain ⟨q, q', _⟩ := h [true] (by simp [OK, last])
    have : p ≠ q := by
      intro e
      have t :=
        equal_outputs h (u := []) (v := [true]) trivial (by simp [OK, last]) (by rw [p', q', e])
      rw [Nat.add_zero, Nat.add_zero, read_end [] trivial,
        read_end [true] (by simp [OK, last])] at t
      simp [last] at t
    omega

theorem shift_one : Exact 1 3 := by
  constructor
  · have ex := upper_orbit 0
    have f : (cuts 0).card + 1 = 3 := by
      have t : orbit 1 = insert 1 (orbit (T 1)) := by rw [orbit]
      rw [cuts, zero_add, t, tone, orbit]; decide
    rw [f] at ex
    exact ex
  · intro n A h
    have h1 : bit 1 := (read_end [true] (by simp [OK, last])).mpr rfl
    have h2 : ¬ bit 2 :=
      fun a => Bool.false_ne_true ((read_end [false, true] (by simp [OK, last])).mp a)
    have h3 : ¬ bit 3 :=
      fun a => Bool.false_ne_true ((read_end [false, false, true] (by simp [OK, last])).mp a)
    have h4 : bit 4 := (read_end [true, false, true] (by simp [OK, last])).mpr rfl
    have a : OK [true] := by simp [OK, last]
    have b : OK [false, true] := by simp [OK, last]
    have c : OK [false, false, true] := by simp [OK, last]
    obtain ⟨p, p', _⟩ := h [] trivial
    obtain ⟨q, q', _⟩ := h [true] a
    obtain ⟨r, r', _⟩ := h [false, true] b
    have pq : p ≠ q := fun e => h2 ((equal_outputs h (u := []) trivial a (by rw [p', q', e])).mp h1)
    have pr : p ≠ r := fun e => h3 ((equal_outputs h (u := []) trivial b (by rw [p', r', e])).mp h1)
    have qr : q ≠ r := by
      intro e
      have eq : run A [true] = run A [false, true] := by rw [q', r', e]
      exact h3 ((equal_outputs h b c (extendRun eq)).mpr h4)
    omega

end FibShift
