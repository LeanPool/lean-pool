/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Primitive

/-! # A primitive reduced word has no nontrivial cyclic period -/

@[expose] public section

namespace ART

/-- A proper positive rotation fixing a word would give two complementary
periods. Fine--Wilf makes their gcd a literal root of the entire word,
contradicting primitivity in the free group. -/
theorem IsPrimitive.not_rotate_eq_self_of_pos_of_lt {m : ℕ}
    {a : FreeGroup (Fin m)} (ha : IsPrimitive a) (i : ℕ)
    (hi : 0 < i) (hilength : i < a.toWord.length) : a.toWord.rotate i ≠ a.toWord := by
  intro hrotate
  let P := a.toWord.take i
  let Q := a.toWord.drop i
  have hPQ : P ++ Q = a.toWord := List.take_append_drop _ _
  have hQP : Q ++ P = a.toWord := by
    simpa only [List.rotate_eq_drop_append_take hilength.le] using hrotate
  have hPlen : P.length = i := by simp only [P, List.length_take, min_eq_left hilength.le]
  have hQlen : Q.length = a.toWord.length - i := by simp only [Q, List.length_drop]
  have htakeP : a.toWord.take P.length = P := by rw [← hPQ, List.take_left]
  have htakeQ : a.toWord.take Q.length = Q := by rw [← hQP, List.take_left]
  have hp : a.toWord.HasPeriod P.length := by
    change a.toWord <+: a.toWord.take P.length ++ a.toWord
    rw [htakeP]
    refine ⟨P, ?_⟩
    calc
      a.toWord ++ P = (P ++ Q) ++ P := by rw [hPQ]
      _ = P ++ (Q ++ P) := List.append_assoc _ _ _
      _ = P ++ a.toWord := by rw [hQP]
  have hq : a.toWord.HasPeriod Q.length := by
    change a.toWord <+: a.toWord.take Q.length ++ a.toWord
    rw [htakeQ]
    refine ⟨Q, ?_⟩
    calc
      a.toWord ++ Q = (Q ++ P) ++ Q := by rw [hQP]
      _ = Q ++ (P ++ Q) := List.append_assoc _ _ _
      _ = Q ++ a.toWord := by rw [hPQ]
  have hlength : a.toWord.length = P.length + Q.length := by rw [← List.length_append, hPQ]
  have hgcd := hp.gcd hq (by omega :
    P.length + Q.length - Nat.gcd P.length Q.length ≤ a.toWord.length)
  have hdvd : Nat.gcd P.length Q.length ∣ a.toWord.length := by
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_left P.length Q.length
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right P.length Q.length
    refine ⟨u + v, ?_⟩
    calc
      a.toWord.length = P.length + Q.length := hlength
      _ = Nat.gcd P.length Q.length * u + Nat.gcd P.length Q.length * v :=
        congrArg₂ (· + ·) hu hv
      _ = Nat.gcd P.length Q.length * (u + v) := (Nat.mul_add _ _ _).symm
  obtain ⟨k, hk⟩ := hdvd
  have hword := eq_replicate_take_of_hasPeriod hgcd
    (show a.toWord.length = k * Nat.gcd P.length Q.length by simpa only [Nat.mul_comm] using hk)
  have hpow : (FreeGroup.mk (a.toWord.take (Nat.gcd P.length Q.length))) ^ k = a := by
    rw [FreeGroup.pow_mk, ← hword, FreeGroup.mk_toWord]
  have hkone := ha.exponent_eq_one hpow
  have hsmall := Nat.gcd_le_left Q.length (show 0 < P.length by omega)
  rw [hkone, Nat.mul_one] at hk
  omega

end ART
