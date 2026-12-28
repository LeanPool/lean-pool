/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PairTools
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Stabilization along returns of an unordered pair

For a pair returned by a word of length q, compare the admissible binary codings at lengths
that differ by q. Counting the resulting profiles bounds the number of strict changes.
-/

@[expose] public section

namespace LayerCount
open LengthRows

variable {Q A : Type} {step : Q → A → Q} {x y : Q} {q : ℕ}

/-- Returning along a word need only preserve the unordered pair. -/
def Return (step : Q → A → Q) (x y : Q) (q : ℕ) : Prop :=
  ∃ u : List A, u.length = q ∧
    ((u.foldl step x = x ∧ u.foldl step y = y) ∨
     (u.foldl step x = y ∧ u.foldl step y = x))

theorem via_return (h : Return step x y q) {c : Q → Bool} {n : ℕ}
    (hs : Same step c (n + q) x y) : Same step c n x y := by
  obtain ⟨u, hu, hp⟩ := h
  intro w hw
  have z := hs (u ++ w) (by rw [List.length_append, hu, hw, Nat.add_comm])
  unfold eval at z ⊢
  rw [List.foldl_append, List.foldl_append] at z
  rcases hp with ⟨a, b⟩ | ⟨a, b⟩
  · rwa [a, b] at z
  · rw [a, b] at z
    exact z.symm

theorem end_letter (c : Q → Bool) (n : ℕ) :
    Same step c (n + 1) x y ↔ ∀ a, Same step (fun z => c (step z a)) n x y := by
  constructor
  · intro h a w hw
    have t := h (w ++ [a]) (by simp [hw])
    simpa [eval] using t
  · intro h w
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u a _ =>
      intro hlen
      simpa [eval] using h a u (by simpa using hlen)

/-- Every admissible coding at length n also works at length n + q. -/
def Fixed (step : Q → A → Q) (x y : Q) (q n : ℕ) : Prop :=
  ∀ c, Same step c n x y → Same step c (n + q) x y

theorem forward {n j : ℕ} (h : Fixed step x y q n) (le : n ≤ j) :
    Fixed step x y q j := by
  induction le with
  | refl => exact h
  | @step i _ ih =>
    intro c hc
    rw [Nat.succ_add]
    exact (end_letter ..).mpr fun a => ih _ ((end_letter ..).mp hc a)

/-- An admissible binary coding assigns true to the given letter. -/
def test (step : Q → A → Q) (x y : Q) (n : ℕ) (z : Q) : (Q → Bool) → Prop :=
  fun c => Same step c n x y ∧ c z = true

theorem agree (n : ℕ) (z t : Q) :
    test step x y n z = test step x y n t ↔
      ∀ c : Q → Bool, Same step c n x y → c z = c t := by
  constructor
  · intro h c hc
    simpa [test, hc] using congrFun h c
  · intro h
    funext c
    by_cases hc : Same step c n x y
    · simp [test, hc, h c hc]
    · simp [test, hc]

/-- At level zero, every admissible binary coding identifies the returning pair.
Each nonstationary step of length `q` merges at least two classes of letter tests. -/
theorem rank_bound [Fintype Q] (ne : x ≠ y) (h : Return step x y q) :
    Fixed step x y q ((Fintype.card Q - 2) * q) := by
  have : Nonempty Q := ⟨x⟩
  let f := test step x y
  let m := Fintype.card Q
  apply stationary (m := m) (fun k => Fixed step x y q (k * q))
    (fun k => m - count (f (k * q)))
  · simp only [Nat.zero_mul]
    have lt : count (f 0) < count (id : Q → Q) := by
      apply count_split
      · exact fun a b e => congrArg _ (show a = b from e)
      · exact ⟨x, y, (agree ..).mpr fun c hc => hc [] rfl, ne⟩
    exact Nat.sub_pos_of_lt (lt.trans_le (count_le _))
  · intro i
    have lo := count_pos (f (i * q))
    have hi : count (f (i * q)) ≤ m := count_le _
    omega
  · intro i bad
    rw [Nat.succ_mul]
    have lt : count (f (i * q + q)) < count (f (i * q)) := by
      apply count_split
      · intro a b t
        exact (agree ..).mpr fun c hc => (agree ..).mp t c (via_return h hc)
      · unfold Fixed Same at bad
        simp only [not_forall] at bad
        obtain ⟨c, hc, u, hu, hn⟩ := bad
        exact ⟨u.foldl step x, u.foldl step y, (agree ..).mpr fun _ he => he u hu,
          fun eq => hn ((agree ..).mp eq c hc)⟩
    have hi : count (f (i * q)) ≤ m := count_le _
    omega
  · exact fun _ _ hf hab => forward hf (Nat.mul_le_mul_right q hab)

end LayerCount
