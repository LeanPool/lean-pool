/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Scale
public import LeanPool.FactorComparisons.Realize
import Mathlib.Tactic.Ring

/-!
# A quartic-size total comparator

One finite description for a full suffix language, uniformly in the base.
-/

@[expose] public section

namespace FactorBound.PowerTests

variable {k : ℕ}

lemma coordinates (v : List (Col k)) :
    ∃ x y z : ℕ, x < k ^ v.length ∧ y < k ^ v.length ∧ z < k ^ v.length ∧
    ∀ q : Query, (v.foldl extend q).pos false = k ^ v.length * q.pos false + x ∧
      (v.foldl extend q).pos true = k ^ v.length * q.pos true + y ∧
      (v.foldl extend q).len = k ^ v.length * q.len + z := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | append_singleton v d ih =>
    obtain ⟨x, y, z, hx, hy, hz, h⟩ := ih
    have small {a} (ha : a < k^v.length) (u : Fin k) :
        a*k+u.val < k^(v.length+1) := by
      have e := Nat.mul_le_mul_right k ha
      rw [Nat.succ_mul] at e
      rw [pow_succ]
      omega
    have norm (a b c : ℕ) : (k^v.length*a+b)*k+c =
        k^(v.length+1)*a + (b*k+c) := by
      rw [Nat.add_mul, Nat.add_assoc, pow_succ]
      ac_rfl
    simp only [List.length_append, List.length_singleton]
    refine ⟨_, _, _, small hx (d.1 false), small hy (d.1 true), small hz d.2, ?_⟩
    intro q
    obtain ⟨u, w, l⟩ := h q
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, extend, u, w, l, norm, and_self]

lemma suffixes (hk : 2 ≤ k) (s : ℕ) (q r : Query) (e : describe k s q = describe k s r)
    (v : List (Col k)) :
    equalAt (mark (k ^ s)) (v.foldl extend q) ↔ equalAt (mark (k ^ s)) (v.foldl extend r) := by
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := coordinates v
  obtain ⟨qa, qb, qn⟩ := h q
  obtain ⟨ra, rb, rn⟩ := h r
  unfold equalAt
  rw [qa, qb, qn, ra, rb, rn]
  exact scale hk e v.length hx hy hz

lemma size (s : ℕ) : Fintype.card (Summary s) = 8192 * (s + 1) ^ 4 := by
  simp [Summary, Track]
  ring

/-- Total deterministic recognizer, with a bound independent of the radix. -/
theorem upper (k s : ℕ) (hk : 2 ≤ k) :
    let N := 8192 * (s+1)^4
    ∃ (start : Fin N) (step : Fin N → Col k → Fin N) (out : Fin N → Bool),
      ∀ w : List (Col k), out (w.foldl step start) = true ↔
        equalAt (mark (k^s)) (w.foldl extend initial) :=
  recognize (mark (k^s)) (describe k s) (size s) (suffixes hk s)

end FactorBound.PowerTests
