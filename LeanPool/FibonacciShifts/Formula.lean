/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Jump

/-!
# The orbit count from the digits of the deficit

A zero digit keeps both orbits in the recursion. A one digit makes their tails
coincide, reducing the calculation to the height of a single orbit.
-/

@[expose] public section

namespace FibShift
open Nat Finset
noncomputable section

lemma in_block (r n : ℕ) (w : Word) (h : OK w) (l : w.length = r)
    (e : n + 1 + value w = fib (r + 4)) : fib (r + 3) ≤ n ∧ n < fib (r + 4) := by
  have t := bound w h 2 (by omega)
  rw [l, add_comm 2 r] at t
  change value w + 1 ≤ fib (r + 2) at t
  have f : fib (r + 4) = fib (r + 2) + fib (r + 3) := fib_add_two
  omega

lemma digits_count (w : Word) (h : OK w) (n : ℕ)
    (e : n + 1 + value w = fib (w.length + 4)) :
    (cuts (n - 1)).card + 1 = w.length + 2 + low w := by
  induction w generalizing n with
  | nil =>
    change n + 1 + 0 = 3 at e
    have E : n = 2 := by omega
    subst n
    have t : T 2 = 1 := by have := posT 2 le_rfl; have := drop 2 (by decide); omega
    change (orbit 1 ∪ orbit 2).card + 1 = 4
    have eq : orbit 2 = insert 2 (orbit 1) := by rw [orbit, t]
    have eq1 (i : ℕ) : orbit (i + 1) = insert (i + 1) (orbit (T (i + 1))) := by rw [orbit]
    have t1 := eq1 0
    simp only [zero_add, tone] at t1
    rw [eq, t1, orbit]; decide
  | cons b w ih =>
    let r := w.length
    have e' : n + 1 + value (b :: w) = fib (r + 1 + 4) := e
    obtain ⟨l, _⟩ := in_block (r + 1) n (b :: w) h rfl e'
    have ge := fib_mono (show 4 ≤ r + 1 + 3 by omega)
    have n3 : 3 ≤ n := le_trans (show 3 ≤ fib 4 by decide) (ge.trans l)
    let y := top (r + 2) - value w
    have q := bound w h.1 2 (by omega)
    rw [add_comm 2 w.length] at q
    change value w + 1 ≤ fib (r + 2) at q
    have f : fib (r + 4) = fib (r + 2) + fib (r + 3) := fib_add_two
    have a : top (r + 2) + 1 = fib (r + 4) := topF _
    have yf : y + 1 + value w = fib (r + 4) := by unfold y; omega
    have L := (in_block r y w h.1 rfl yf).1
    have yl : 2 ≤ y :=
      (show 2 ≤ fib 3 by decide).trans ((fib_mono (show 3 ≤ r + 3 by omega)).trans L)
    rw [vc] at e'
    have rel : n + digit b + 1 + raise w = fib (r + 5) := by
      change n + 1 + (digit b + raise w) = fib (r + 5) at e'
      omega
    obtain ⟨z, p, q'⟩ := jump r (n + digit b) y w h.1 rfl rel yf (by omega) (by omega)
    rw [join_size _ (by omega), show n - 1 + 1 = n by omega]
    cases b with
    | false =>
      simp only [digit, Bool.false_eq_true, ite_false, add_zero] at z p
      rw [z, p, ← show cuts (y - 1) = orbit (y - 1) ∪ orbit y by
        unfold cuts; rw [show y - 1 + 1 = y by omega]]
      have t := ih h.1 y yf
      simp only [low, List.length_cons]
      omega
    | true =>
      have t := q' (h.2 rfl)
      simp only [digit, ite_true, add_tsub_cancel_right] at p t
      rw [show n + 1 - 2 = n - 1 by omega] at t
      have k : top (r + 1) + 1 = fib (r + 3) := topF _
      have u := height (r + 1) (y - 1) (by omega) (by change y - 1 < top (r + 2); omega)
      rw [p, t, union_idempotent, u]
      simp only [low, List.length_cons]
      unfold r; omega

end
end FibShift
