/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PairLoop

/-!
# Uniform bounds for exact-length output agreement

A return inside a distinguishing word bounds the length needed for periodicity. Binary
projections extend the conclusion to arbitrary output types.
-/

@[expose] public section

namespace LayerCount
open LengthRows

variable {Q A C : Type} {step : Q → A → Q} {x y : Q} {r n j : ℕ}

/-- Combinatorial bound valid without the special edge conditions. -/
def threshold (Q : Type) [Fintype Q] : ℕ :=
  max 1 (Fintype.card Q - 2) * slots Q

/-- After the rank bound, equality for a returning pair is invariant
    under any multiple of the return length. -/
theorem along [Fintype Q] (ne : x ≠ y) (h : Return step x y r)
    (lo : (Fintype.card Q - 2) * r ≤ n) (c : Q → Bool) (k : ℕ) :
    Same step c n x y ↔ Same step c (n + r * k) x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ih]
    exact ⟨forward (rank_bound ne h) (by omega) c, via_return h⟩

theorem enough [Fintype Q] {i : ℕ} (he : i + r ≤ slots Q) (hn : threshold Q ≤ n) :
    i ≤ n ∧ (Fintype.card Q - 2) * r ≤ n - i := by
  let l := max 1 (Fintype.card Q - 2)
  have hp : 0 < l := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hi := Nat.le_mul_of_pos_left i hp
  have hu := Nat.mul_le_mul_right r (show Fintype.card Q - 2 ≤ l from le_max_right _ _)
  have ht := (Nat.mul_le_mul_left l he).trans hn
  rw [Nat.mul_add] at ht
  omega

/-- Cut a purported counterexample at a recurrent pair. The same proof
    handles either order of the two lengths. -/
theorem cut [Fintype Q] {c : Q → Bool} (hn : threshold Q ≤ n)
    (hj : threshold Q ≤ j)
    (diff : ∀ q : ℕ, 0 < q → q ≤ slots Q →
      ∃ k, n + q * k = j ∨ j + q * k = n)
    (good : Same step c n x y) : Same step c j x y := by
  intro w len
  by_contra bad
  have big := Nat.le_mul_of_pos_left (slots Q)
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Fintype.card Q - 2)))
  have long : slots Q ≤ w.length := big.trans (hj.trans_eq len.symm)
  obtain ⟨i, q, pos, he, ne, h⟩ := crossing (step := step) (x := x) (y := y) long
    (fun e => bad (congrArg c e))
  let a := (w.take i).foldl step x
  let b := (w.take i).foldl step y
  have ⟨il, lo⟩ := enough he hn
  have ⟨ir, ro⟩ := enough he hj
  have start : Same step c (n - i) a b := by
    intro u hu
    have hc := good (w.take i ++ u) (by
      rw [List.length_append, List.length_take, hu, min_eq_left (by omega)]
      omega)
    simpa only [eval, a, b, List.foldl_append] using hc
  have finish : Same step c (j - i) a b := by
    obtain ⟨k, hk | hk⟩ := diff q pos (by omega)
    · rw [show j - i = n - i + q * k by omega]
      exact (along ne h lo c k).mp start
    · rw [show n - i = j - i + q * k by omega] at start
      exact (along ne h ro c k).mpr start
  apply bad
  have eq := finish (w.drop i) (by rw [List.length_drop, len])
  simpa only [eval, a, b, ← List.foldl_append, List.take_append_drop] using eq

/-- Agreement of the two output values after every word of length n. -/
def Rel (step : Q → A → Q) (c : Q → C) (n : ℕ) (x y : Q) : Prop :=
  ∀ w : List A, w.length = n → c (w.foldl step x) = c (w.foldl step y)

theorem projection (c : Q → C) :
    Rel step c n x y ↔ ∀ f : C → Bool, Same step (f ∘ c) n x y := by
  classical
  constructor
  · exact fun h f w hw => congrArg f (h w hw)
  · intro h w hw
    have e := h (fun z => decide (z = c (w.foldl step y))) w hw
    simpa [eval] using e

theorem common_shift [Fintype Q] (step : Q → A → Q) (c : Q → C)
    {d : ℕ} (hd : ∀ q : ℕ, 0 < q → q ≤ slots Q → q ∣ d)
    (hn : threshold Q ≤ n) (x y : Q) :
    Rel step c n x y ↔ Rel step c (n + d) x y := by
  have hj : threshold Q ≤ n + d := by omega
  rw [projection, projection]
  apply forall_congr'
  intro f
  constructor
  · apply cut hn hj
    intro q pos le
    obtain ⟨k, h⟩ := hd q pos le
    exact ⟨k, Or.inl (by rw [h])⟩
  · apply cut hj hn
    intro q pos le
    obtain ⟨k, h⟩ := hd q pos le
    exact ⟨k, Or.inr (by rw [h])⟩

theorem any_shift [Fintype Q] (step : Q → A → Q) (c : Q → C)
    (s d : ℕ) (per : ∀ t, s ≤ t → ∀ x y, Rel step c t x y ↔ Rel step c (t + d) x y)
    (hn : threshold Q ≤ n) (x y : Q) :
    Rel step c n x y ↔ Rel step c (n + d) x y := by
  let e := (slots Q).factorial * s
  have he (q : ℕ) (pos : 0 < q) (le : q ≤ slots Q) : q ∣ e :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial pos le) _
  have long : s ≤ e := Nat.le_mul_of_pos_left s (Nat.factorial_pos _)
  rw [common_shift step c he hn x y, common_shift step c he
    (show threshold Q ≤ n + d by omega) x y, Nat.add_right_comm n d e]
  exact per (n + e) (by omega) x y

end LayerCount
