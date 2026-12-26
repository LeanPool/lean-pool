/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.RepeatBlock

/-!
# Intervals with two compatible periods

A pair of overlapping rows gives two local periods. Keep the periods at both ends explicit so
that the shifts stay within the allowed range.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {α : Type u}

/-- A common periodic extension agreeing on the enlarged interval [a − p, b + q). -/
def envelope (f : Int → α) (a b p q : Int) : Prop :=
  ∃ g : Int → α, repeats g p ∧ repeats g q ∧
    ∀ i, a - p ≤ i → i < b + q → g i = f i

theorem join {f : Int → α} {a b c p q r s : Int}
    (hq : 0 < q) (hr : 0 < r) (left : a - p ≤ b - r) (right : b + q ≤ c + s)
    (x : envelope f a b p q) (y : envelope f b c r s) :
    envelope f a c p s := by
  obtain ⟨g, gp, gq, ag⟩ := x
  obtain ⟨k, kr, ks, ak⟩ := y
  have e : g = k := glue hq hr gq kr (b - r) (fun i l u =>
    (ag i (by omega) (by omega)).trans (ak i l (by omega)).symm)
  subst k
  refine ⟨g, gp, ks, ?_⟩
  intro i l u
  by_cases z : i < b + q
  · exact ag i l z
  · exact ak i (by omega) u

theorem tile {f : Int → α} {a d t p q : Int}
    (hp : 0 < p) (hq : 0 < q) (pl : p ≤ t) (ql : q ≤ d)
    (x : segment f a d p) (y : segment f (a + d) t q) :
    envelope f a (a + (d + t)) p q := by
  rw [← Int.add_assoc]
  have single {i j r : Int} (hj : 0 ≤ j) (hr : 0 < r)
      (seg : segment f i j r) : envelope f i (i + j) r r := by
    obtain ⟨g, hg, h⟩ := extend hr hj seg
    exact ⟨g, hg, hg, h⟩
  exact join hp hq (by omega) (by omega) (single (by omega) hp x) (single (by omega) hq y)

/-- An envelope whose periods fit the two pieces of a width-Q row. -/
def band (f : Int → α) (a b t Q : Int) : Prop :=
  ∃ p q : Int, 0 < p ∧ p ≤ t ∧ 0 < q ∧ q ≤ Q - t ∧ envelope f a b p q

/-- Left endpoint of row i at width Q. -/
def start (Q : Int) (i : Nat) : Int := (i : Int) * Q

theorem next_start (Q : Int) (i : Nat) : start Q (i + 1) = start Q i + Q := by
  unfold start
  rw [Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem start_nonneg {Q : Int} (pos : 0 < Q) (i : Nat) : 0 ≤ start Q i :=
  Int.mul_nonneg (by omega) (by omega)

theorem start_mono {Q : Int} (pos : 0 < Q) {i j : Nat} (ij : i ≤ j) : start Q i ≤ start Q j :=
  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)

theorem concatenate {f : Int → α} {t Q : Int} {N : Nat} (pos : 0 < Q) (many : 0 < N)
    (pieces : ∀ i : Nat, i < N → band f (t + start Q i) (t + start Q (i + 1)) t Q) :
    band f t (t + start Q N) t Q := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases ne : n = 0
    · subst n
      have e := pieces 0 (by omega)
      simpa only [start, Int.natCast_zero, Int.zero_mul, Int.add_zero] using e
    obtain ⟨p, q, hp, pl, hq, ql, e⟩ := ih (by omega) (fun i h => pieces i (by omega))
    obtain ⟨r, s, hr, rl, hs, sl, v⟩ := pieces n (by omega)
    have bound := start_mono pos (show 1 ≤ n by omega)
    have one : start Q 1 = Q := by simp [start]
    rw [one] at bound
    refine ⟨p, s, hp, pl, hs, sl, join hq hr (by omega) ?_ e v⟩
    rw [next_start]
    omega

end DiscreteTheory.Rows
