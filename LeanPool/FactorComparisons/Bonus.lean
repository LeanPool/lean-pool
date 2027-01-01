/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Moving

/-!
# Additional pairs separated by length probes

A second pair in every layer, distinguished at width zero or by the length test.
-/

@[expose] public section

namespace MarkerWindows

open FactorBound FactorBound.PowerTests
variable {p Q n t a b : ℕ}

/-- A pair with an oriented success and a later failing length test. -/
def extra (p Q n a b : ℕ) :=
  changes p Q n a b ∧ ans p Q (query a b n) 1 0 0 ∧ ¬ans p Q (query b a n) 1 0 0 ∧
  (starts p a b n ∨ ans p Q (query a b n) 0 0 0) ∧
  ∃ z < Q, ¬ans p Q (query a b n) 0 0 z

theorem Gap.shorter (h : Gap p Q n t) : 2 * n < p := by
  have := Nat.mul_le_mul_right n h.q
  have := h.eq
  have := h.low
  omega

theorem Gap.zeroFails (h : Gap p Q n t) : ¬starts p 0 (opp p n) n := by
  have := h.shorter
  have := h.pos
  rw [starts_iff, avoids_iff h.pp h.pos, Nat.zero_mod, opp,
    Nat.mod_eq_of_lt (show n < p by omega), Nat.mod_eq_of_lt (show p-n < p by omega)]
  omega

theorem Gap.second (h : Gap p Q n t) : ∃ a b, extra p Q n a b := by
  have pp := h.pp
  have := h.eq
  have := h.pos
  have := h.shorter
  have := h.q
  have := h.low
  have := h.len
  have f : Q*opp p n+0 ≡ t [MOD p] := by simpa using h.reflect
  by_cases cp : p.Coprime Q
  · have g1 : g p Q = 1 := cp
    obtain ⟨a, e⟩ := realize pp Q 0 ((t-1)%modn p Q) (Nat.mod_lt _ (mp pp _))
    have m := (signal pp Q 0 a (t-1)).mpr e.symm
    have q : Q*a+0 ≡ t-1 [MOD p] := by simpa only [g1, Nat.one_mul, Nat.mul_zero,
      Nat.add_zero] using m.symm
    have q1 : Q*a+1 ≡ t [MOD p] := by
      have em := q.add_right 1
      rwa [Nat.add_zero, Nat.sub_add_cancel (show 1 ≤ t by omega)] at em
    have w := h.read q f (by omega) (by omega)
    have good : ans p Q (query a (opp p n) n) 0 0 0 := (w _).mpr (by omega)
    have bad : ¬ans p Q (query a (opp p n) n) 0 0 1 := fun z => by have := (w _).mp z; omega
    refine ⟨a, opp p n, ⟨0, by omega, 0, by omega, 0, by omega, good, bad⟩, ?_, ?_, Or.inr good,
      1, by omega, bad⟩
    · rw [h.read q1 f (by omega) (by omega)]
      omega
    rw [h.read (h.reflect.add_right 1) q (by omega) (by omega)]
    omega
  have bound := mod_small (show 3 ≤ p by omega) cp
  have ma := mp pp Q
  have e : Q*modn p Q ≡ 0 [MOD p] := by
    rw [← Nat.mul_zero Q, full pp]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have e1 : Q*modn p Q+1 ≡ 1 [MOD p] := by simpa using e.add_right 1
  have e0 : Q*modn p Q+0 ≡ 0 [MOD p] := by simpa using e
  refine ⟨modn p Q, opp p n, h.edge (by omega) (by omega) e1 f
    (by omega) (by omega) (by omega) (by omega), ?_, ?_, Or.inl ?_, 0, by omega, ?_⟩
  · rw [h.read e1 f (by omega) (by omega)]
    omega
  · rw [h.read (h.reflect.add_right 1) e0 (by omega) (by omega)]
    omega
  · rw [opp, Nat.mod_eq_of_lt (show n < p by omega)]
    exact small_starts (by omega) h.pos _ _ ma (by omega) (by omega) (by omega)
  rw [h.read e0 f (by omega) (by omega)]
  omega

end MarkerWindows
