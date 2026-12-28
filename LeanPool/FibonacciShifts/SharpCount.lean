/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Threshold

/-!
# Sharp dimension bounds for early saturation

Over a nontrivial commutative semiring the legal minimum is one exactly when three equals four.
The zero extension has minimum two whenever four equals five.
-/

@[expose] public section

namespace FibShift.Over

variable {R : Type*} [CommSemiring R]

lemma two_possible (R : Type*) [CommSemiring R] (e : (4 : R) = 5) : 2 ∈ ZeroDimensions R := by
  have h : ((4 : ℕ) : R) + 1 = ((4 : ℕ) : R) := by norm_num; rw [← e]
  refine ⟨read2 R, ![1, 0], ![2, 3], ?_, ?_⟩
  · intro w ok
    refine ⟨_, ZeroExtension.correct w ok, ?_⟩
    rw [score2]
    obtain ⟨a, g, m, n, q⟩ := tiny_legal w ok
    rw [g]
    rcases (show value w = 0 ∨ value w = 1 ∨ 2 ≤ value w by omega) with z | z | z
    · rw [count_two ok z, (m z).1, (m z).2]; rfl
    · rw [count_three ok z, (n z).1, (n z).2]; rfl
    · have ha := q z
      rw [stable h _ (large_count z (ZeroExtension.correct w ok))]
      apply stable h
      cases last w <;> simp <;> omega
  · intro w bad
    simp [score2, tiny_bad w bad]

lemma no_null [Nontrivial R] {r : ℕ} (e : (r : R) + 1 = r) (m : ℕ)
    (h : m ∈ LegalDimensions R) : 1 ≤ m := by
  by_contra! l
  obtain rfl : m = 0 := by omega
  obtain ⟨M, v, t, g⟩ := h
  have a := sample M v t g [] trivial small_msd.1
  exact not_zero e 2 (by decide) (by simpa [score] using a.symm)

theorem zero_low (R : Type*) [CommSemiring R] [Nontrivial R] (e : (4 : R) = 5) :
    IsLeast (ZeroDimensions R) 2 := by
  refine ⟨two_possible R e, ?_⟩
  have h : ((4 : ℕ) : R) + 1 = ((4 : ℕ) : R) := by norm_num; rw [← e]
  rintro m ⟨M, v, t, hg, hz⟩
  by_contra! l
  have p := no_null h m ⟨M, v, t, hg⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨n, hn, c⟩ := hg [true, false, true] (by simp [OK, last])
  have a := count_ge _ _ hn
  apply not_zero h n (by omega)
  rw [← c, ← hz [false, true, true] (by simp [OK, last])]
  simp [score, applyDigits, mul_comm, mul_left_comm]

lemma one_implies (R : Type*) [CommSemiring R] (h : 1 ∈ LegalDimensions R) : (3 : R) = 4 := by
  obtain ⟨M, v, t, g⟩ := h
  have u := sample M v t g [true, false] (by simp [OK, last])
    (ZeroExtension.correct _ (by simp [OK, last]))
  have z := sample M v t g [false, true] (by simp [OK, last])
    (ZeroExtension.correct _ (by simp [OK, last]))
  rw [show ZeroExtension.answer [true, false] = 3 by decide] at u
  rw [show ZeroExtension.answer [false, true] = 4 by decide] at z
  have a : score M v t [true, false] = score M v t [false, true] := by
    simp [score, applyDigits, mul_left_comm, mul_comm]
  rw [u, z] at a
  norm_num at a
  exact a

/-- Double on a one and leave the state unchanged on a zero. -/
def scalar (R : Type*) [CommSemiring R] (b : Bool) (_ _ : Fin 1) : R := if b then 2 else 1

lemma one_possible (R : Type*) [CommSemiring R] (e : (3 : R) = 4) : 1 ∈ LegalDimensions R := by
  have h : ((3 : ℕ) : R) + 1 = ((3 : ℕ) : R) := by norm_num; rw [← e]
  let f (w : Word) := score (scalar R) (fun _ => 2) (fun _ => 1) w
  have step (b : Bool) (w : Word) :
      f (b :: w) = (if b then 2 else 1) * f w := by simp [f, score, applyDigits, scalar]
  have eq (w : Word) (ok : OK w) : f w = if value w = 0 then 2 else 3 := by
    induction w with
    | nil => simp [f, score, applyDigits, value, ev]
    | cons b w ih =>
      rw [step, ih ok.1]
      by_cases t : value w = 0
      · rw [(raise_class ok.1 b).1 t]
        cases b
        · simp [t, digit]
        · have two : (2 : R) * 2 = 3 := by rw [show (2 : R) * 2 = 4 by norm_num, ← e]
          simp [t, digit, two]
      · have p := (raise_class ok.1 b).2 (by omega)
        rw [ite_eq_right t, ite_eq_right (show value (b :: w) ≠ 0 by omega)]
        cases b
        · simp
        · norm_num
          simpa using (stable h 6 (by decide))
  refine ⟨scalar R, fun _ => 2, fun _ => 1, ?_⟩
  intro w ok
  refine ⟨_, ZeroExtension.correct w ok, ?_⟩
  rw [show score _ _ _ w = _ from eq w ok]
  by_cases z : value w = 0
  · simp [z, count_two ok z]
  · rw [ite_eq_right z]
    have t : 3 ≤ ZeroExtension.answer w := by
      by_cases q : value w = 1
      · rw [count_three ok q]
      · have := large_count (by omega : 2 ≤ value w) (ZeroExtension.correct w ok)
        omega
    simpa using (stable h _ t).symm

theorem one_iff (R : Type*) [CommSemiring R] [Nontrivial R] :
    IsLeast (LegalDimensions R) 1 ↔ (3 : R) = 4 := by
  refine ⟨fun u => one_implies R u.1, fun e => ⟨one_possible R e, ?_⟩⟩
  have h : ((3 : ℕ) : R) + 1 = ((3 : ℕ) : R) := by norm_num; rw [← e]
  exact fun _ p => no_null h _ p

theorem legal_two (R : Type*) [CommSemiring R] [Nontrivial R]
    (e : (4 : R) = 5) (ne : (3 : R) ≠ 4) : IsLeast (LegalDimensions R) 2 := by
  obtain ⟨M, v, t, g, _⟩ := two_possible R e
  refine ⟨⟨M, v, t, g⟩, ?_⟩
  have h : ((4 : ℕ) : R) + 1 = ((4 : ℕ) : R) := by norm_num; rw [← e]
  intro m p
  have := no_null h m p
  by_contra! l
  obtain rfl : m = 1 := by omega
  exact ne (one_implies R p)

end FibShift.Over
