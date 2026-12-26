/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Minimal

/-!
# Counting the union of two inverse orbits

Remove the two top indices and estimate the distance from a word coordinate
to the nearest phase boundary.
-/

@[expose] public section

namespace FibShift
noncomputable section
open Nat Finset Real

lemma orbit_le (m : ℕ) : ∀ i ∈ orbit m, i ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [orbit]
    | succ n =>
      intro i hi
      rw [orbit] at hi
      rcases mem_insert.mp hi with rfl | f
      · exact le_rfl
      have d := drop (n + 1) (by omega)
      exact (ih _ d i f).trans d.le

lemma level (n : ℕ) (h : 0 < n) : (orbit n).card = (orbit (T n)).card + 1 := by
  have a := drop n h.ne'
  have p : n ∉ orbit (T n) := fun e => a.not_ge (orbit_le _ _ e)
  cases n
  · omega
  rw [orbit, card_insert_of_notMem p]

lemma drop2 (i : ℕ) (p : 3 ≤ i) : T i + 1 < i := by
  have t : (3 : ℝ) ≤ i := by exact_mod_cast p
  have y : B + B - 1 < 1 - B := by nlinarith [bs, bp, bu]
  have e : (T i : ℝ) + 1 < i := by
    linarith [tl i, mul_le_mul_of_nonneg_right t (sub_nonneg.mpr bu.le)]
  exact_mod_cast e

lemma join_size (m : ℕ) (p : 2 ≤ m) :
    (cuts m).card = (orbit (T m) ∪ orbit (T (m + 1))).card + 2 := by
  let S := orbit (T m) ∪ orbit (T (m + 1))
  have e : cuts m = insert (m + 1) (insert m S) := by
    obtain _ | i := m
    · omega
    unfold cuts S
    rw [orbit, orbit]
    ext j
    simp only [mem_union, mem_insert]
    tauto
  have a (j : ℕ) (h : j ∈ S) : j < m := by
    rcases mem_union.mp h with h | h
    · exact (orbit_le _ _ h).trans_lt (drop m (by omega))
    · have := orbit_le _ _ h
      have := drop2 (m + 1) (by omega)
      omega
  have b : m ∉ S := fun z => (a _ z).false
  have c : m + 1 ∉ insert m S := by
    intro z
    rcases mem_insert.mp z with z | z
    · omega
    · have := a _ z; omega
  rw [e, card_insert_of_notMem c, card_insert_of_notMem b]

lemma margin (w : Word) (h : OK w) :
    B ^ (w.length + 2) ≤ x (value w) ∧ B ^ (w.length + 2) ≤ 1 - x (value w) ∧
    (last w = false → B ^ (w.length + 2) ≤ B - x (value w) ∨ w = []) := by
  induction w with
  | nil =>
    change B ^ (0 + 2) ≤ x 0 ∧ B ^ (0 + 2) ≤ 1 - x 0 ∧ _
    unfold x; rw [base]
    exact ⟨by norm_num [pow_two, bs], by norm_num [pow_two]; linarith [bs, b2], fun _ => Or.inr rfl⟩
  | cons b w ih =>
    obtain ⟨l, r, _⟩ := ih h.1
    have L := mul_le_mul_of_nonneg_left l bp.le
    have R := mul_le_mul_of_nonneg_left r bp.le
    have p := rangeX (value w)
    have v := mul_pos bp p.1
    have q := mul_pos bp (sub_pos.mpr p.2)
    rw [List.length_cons, show w.length + 1 + 2 = w.length + 2 + 1 by omega, pow_succ, child h]
    cases b with
    | false =>
      rw [H0]
      have A : B ^ (w.length + 2) ≤ B ^ 2 :=
        pow_le_pow_of_le_one bp.le bu.le (by omega)
      have C := mul_le_mul_of_nonneg_left A bp.le
      rw [pow_two, bs] at C
      exact ⟨by linarith,
        by linarith [bs, b2, show B + B - 1 < 1 - B by nlinarith [bs, bp, bu]],
        fun _ => Or.inl (by linarith)⟩
    | true =>
      have A := mul_lt_mul_of_pos_left ((phase0 h.1).mp (h.2 rfl)) bp
      rw [H1]
      exact ⟨by linarith [bs, b2], by linarith, by simp [last]⟩

lemma offset (r : ℕ) (w : Word) (h : OK w) (l : w.length = r) :
    0 < x (value w) - goldenConj ^ (r + 4) ∧ x (value w) - goldenConj ^ (r + 4) < 1 ∧
    (last w = false → x (value w) - goldenConj ^ (r + 4) < B) := by
  obtain ⟨a, b, c⟩ := margin w h
  rw [l] at a b c
  have small : |goldenConj ^ (r + 4)| < B ^ (r + 3) := by
    rw [abs_pow, abs_of_neg goldenConj_neg]
    change B ^ (r + 3 + 1) < B ^ (r + 3)
    rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos bp _) bu
  have t := abs_lt.mp small
  have u := pow_le_pow_of_le_one bp.le bu.le (show r + 2 ≤ r + 3 by omega)
  refine ⟨by linarith, by linarith, fun f => ?_⟩
  rcases c f with c | rfl
  · linarith
  change 0 = r at l; subst r
  change x 0 - _ < _
  unfold x; rw [base]
  have b3 : B ^ 3 = 2 * B - 1 := by rw [pow_succ, pow_two, bs]; linarith [bs]
  norm_num at t ⊢; linarith

end
end FibShift
