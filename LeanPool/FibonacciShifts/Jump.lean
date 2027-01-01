/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Count

/-!
# Removing a digit from the deficit

The error estimate for the rotation determines the floors needed for the orbit
recursion. The block endpoints then give the height of a single orbit.
-/

@[expose] public section

namespace FibShift
noncomputable section
open Real Nat Finset

lemma jump (r s y : ℕ) (w : Word) (h : OK w) (l : w.length = r)
    (e : s + 1 + raise w = fib (r + 5))
    (a : y + 1 + value w = fib (r + 4)) (sy : 2 ≤ s) (py : 0 < y) :
    T s = y ∧ T (s - 1) = y - 1 ∧ (last w = false → T (s - 2) = y - 1) := by
  obtain ⟨p, q, z⟩ := offset r w h l
  have e' : (s : ℝ) + 1 + raise w = fib (r + 5) := by exact_mod_cast e
  have a' : (y : ℝ) + 1 + value w = fib (r + 4) := by exact_mod_cast a
  have f := fib_succ_sub_goldenRatio_mul_fib (r + 4)
  rw [← a', show r + 4 + 1 = r + 5 by omega, ← e'] at f
  have g : goldenRatio = 1 + B := by unfold B; linarith [goldenRatio_add_goldenConj]
  rw [g] at f
  have r1 : (s : ℝ) - (1 + B) * y = 1 - (x (value w) - goldenConj ^ (r + 4)) := by
    rw [coord h]; unfold raw; linarith
  have q1 : (s : ℝ) * B - y = B * (1 - (x (value w) - goldenConj ^ (r + 4))) := by
    linarith only [congrArg (fun a : ℝ => a * B) r1, congrArg (fun a : ℝ => a * y) bs]
  have lo := mul_pos bp (sub_pos.mpr q)
  have up := mul_pos bp p
  refine ⟨floor_of _ _ (by linarith) (by linarith [bu]), ?_, fun zero => ?_⟩
  · apply floor_of <;> rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] <;>
      push_cast <;> linarith [bu]
  · have t := mul_lt_mul_of_pos_left (z zero) bp
    apply floor_of <;> rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] <;>
      push_cast <;> linarith [bs, bp]

/-- The largest integer representable with r digits. -/
def top (r : ℕ) := fib (r + 2) - 1

lemma topF (r : ℕ) : top r + 1 = fib (r + 2) := by
  have := fib_pos.mpr (show 0 < r + 2 by omega)
  unfold top; omega

lemma grows (r : ℕ) : top r < top (r + 1) := by
  have t := topF (r + 1)
  rw [fib_add_two, show r + 1 + 1 = r + 2 by omega] at t
  have := topF r
  have p := fib_pos.mpr (show 0 < r + 1 by omega)
  change fib (r + 1) > 0 at p
  omega

lemma top_mono : StrictMono top := strictMono_nat_of_lt_succ grows

lemma topjump (r : ℕ) : T (top (r + 1)) = top r ∧ T (top (r + 1) - 1) = top r - 1 := by
  have u : top 0 = 0 := by decide
  have i : top 1 = 1 := by decide
  have j : top 2 = 2 := by decide
  match r with
  | 0 => rw [i, u]; exact ⟨tone, tz⟩
  | 1 =>
    rw [i, j]; have t := posT 2 le_rfl
    have q := drop 2 (by omega)
    exact ⟨by omega, tone⟩
  | r + 2 =>
    have m := top_mono.monotone (show 2 ≤ r + 2 by omega)
    have n := grows (r + 2)
    have z : ∃ w, OK w ∧ w.length = r ∧ value w = 0 ∧ raise w = 0 := by
      suffices H : ∀ t : ℕ, ∃ w, OK w ∧ w.length = t ∧ value w = 0 ∧ raise w = 0 from H r
      intro t; induction t with
      | zero => exact ⟨[], trivial, rfl, rfl, rfl⟩
      | succ t ih =>
        obtain ⟨w, h, l, s, u⟩ := ih
        exact ⟨false :: w, ⟨h, by simp⟩, by simp [l],
          by simp [vc, digit, u], by simp [rc, digit, s, u]⟩
    obtain ⟨w, h, l, s, q⟩ := z
    have e := jump r (top (r + 2 + 1)) (top (r + 2)) w h l
      (by rw [q, add_zero]; exact topF _) (by rw [s, add_zero]; exact topF _) (by omega) (by omega)
    exact ⟨e.1, e.2.1⟩

lemma Tmono : Monotone T := by
  intro a b h
  apply Nat.le_floor
  exact (tl _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) bp.le)

lemma height (r n : ℕ) (p : top r ≤ n) (q : n < top (r + 1)) : (orbit n).card = r + 1 := by
  induction r generalizing n with
  | zero =>
    rw [show top 1 = 1 by decide] at q
    have : n = 0 := by omega
    simp [this, orbit]
  | succ r ih =>
    have l := Tmono p
    rw [(topjump r).1] at l
    have u := Tmono (show n ≤ top (r + 1 + 1) - 1 by omega)
    rw [(topjump (r + 1)).2] at u
    have a := grows r
    rw [level n (by omega), ih _ l (by omega)]

end
end FibShift
