/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Distinct

/-!
# State counts when two and three coincide

In a nontrivial commutative semiring all legal shift words then have the same nonzero value.
Checking legality still costs a coordinate if illegal shift words must score zero.
-/

@[expose] public section

namespace FibShift.Over
open Nat

variable {R : Type*} [CommSemiring R] [Nontrivial R]

lemma count_ge (s n : ℕ) (hn : IsLeast {k : ℕ | ∃ A : Machine k, Generates A s} n) :
    2 ≤ n := by
  by_cases h : 2 ≤ s
  · have ge : 3 ≤ greatestFib s := le_greatestFib.mpr h
    rw [hn.unique (exact_msd s h)]
    omega
  · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact (hn.unique small_msd.1).ge
    · rw [hn.unique small_msd.2]; decide

omit [Nontrivial R] in
lemma sat_val (hs : (2 : R) = 3) (n : ℕ) (h : 2 ≤ n) : (n : R) = 2 := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih => rw [Nat.cast_succ, ih, show (2 : R) + 1 = 3 by norm_num, ← hs]

lemma sat_ne (hs : (2 : R) = 3) : (2 : R) ≠ 0 := by
  intro h
  have e : (2 : R) + 1 = 2 := by rw [show (2 : R) + 1 = 3 by norm_num, ← hs]
  rw [h, zero_add] at e
  exact one_ne_zero e

omit [Nontrivial R] in
lemma sat_rep {m : ℕ} (hs : (2 : R) = 3) (M : Bool → Fin m → Fin m → R)
    (v t : Fin m → R) : Represents M v t ↔ ∀ w, OK w → score M v t w = 2 := by
  constructor
  · intro h w hw
    obtain ⟨n, hn, e⟩ := h w hw
    exact e.trans (sat_val hs n (count_ge _ _ hn))
  · intro h w hw
    have c := ZeroExtension.correct w hw
    exact ⟨_, c, (h w hw).trans (sat_val hs _ (count_ge _ _ c)).symm⟩

theorem legal_saturated (R : Type*) [CommSemiring R] [Nontrivial R]
    (hs : (2 : R) = 3) : IsLeast (LegalDimensions R) 1 := by
  constructor
  · refine ⟨fun _ _ _ => 1, fun _ => 1, fun _ => 2, (sat_rep hs _ _ _).mpr ?_⟩
    intro w _
    have unit (u : Word) (j : Fin 1) :
        applyDigits (R := R) (m := 1) (fun _ _ _ => 1) (fun _ => 1) u j = 1 := by
      induction u generalizing j <;> simp_all [applyDigits]
    simp [score, unit]
  · rintro m ⟨M, v, t, h⟩
    by_contra! e
    obtain rfl : m = 0 := by omega
    have a := (sat_rep hs _ _ _).mp h [] trivial
    exact sat_ne hs (by simpa [score] using a.symm)

/-- Two-coordinate legality test, tracking whether the previous digit was one. -/
def checkStep (R : Type*) [CommSemiring R] (b : Bool) : Fin 2 → Fin 2 → R :=
  if b then ![![0, 0], ![1, 0]] else ![![1, 1], ![0, 0]]

open Classical in
lemma checkVec (R : Type*) [CommSemiring R] (w : Word) :
    applyDigits (checkStep R) ![1, 0] w =
      if OK w then (if last w then ![0, 1] else ![1, 0]) else ![0, 0] := by
  classical
  induction w with
  | nil => simp [OK, last, applyDigits]
  | cons b w ih =>
    rw [show applyDigits (checkStep R) ![1, 0] (b :: w) =
        fun i => ∑ j, checkStep R b i j * applyDigits (checkStep R) ![1, 0] w j from rfl, ih]
    rw [show OK (b :: w) = (OK w ∧ (b = true → last w = false)) from rfl,
        show last (b :: w) = b from rfl]
    funext i
    by_cases h : OK w <;> cases b <;> cases g : last w <;> fin_cases i <;>
      simp [h, checkStep, Fin.sum_univ_two]

theorem zero_saturated (R : Type*) [CommSemiring R] [Nontrivial R]
    (hs : (2 : R) = 3) : IsLeast (ZeroDimensions R) 2 := by
  constructor
  · refine ⟨checkStep R, ![1, 0], fun _ => 2, (sat_rep hs _ _ _).mpr ?_, ?_⟩
    · intro w hw
      cases e : last w <;> simp [score, checkVec, hw, e, Fin.sum_univ_two]
    · intro w hw
      simp [score, checkVec, hw]
  · rintro m ⟨M, v, t, h, hz⟩
    have c := (sat_rep hs _ _ _).mp h
    by_contra! e
    have u := c [true, false, true] (by simp [OK, last])
    have z := hz [false, true, true] (by simp [OK, last])
    apply sat_ne hs
    rw [← u, ← z]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;>
      simp [score, applyDigits, mul_comm, mul_left_comm]

end FibShift.Over
