/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Lower

/-!
# Reachable intervals

Approximate a point in each open interval by the coordinate of a legal word.
Counting cuts strictly below that point gives a state number.
-/

@[expose] public section

namespace FibShift
noncomputable section
open Finset

lemma approx (n : ℕ) (y : ℝ) (l : 0 ≤ y) (u : y ≤ 1) :
    ∃ w, OK w ∧ (y ≤ B → last w = false) ∧
     y - B ^ n ≤ x (value w) ∧ x (value w) ≤ y + B ^ n := by
  induction n generalizing y with
  | zero =>
    refine ⟨[], trivial, fun _ => rfl, ?_⟩
    rw [pow_zero]; constructor <;> linarith [(rangeX (value [])).1, (rangeX (value [])).2]
  | succ n ih =>
    by_cases e : y ≤ B
    · let z := 1 - y/B
      have a : z * B = B - y := by unfold z; rw [sub_mul, div_mul_cancel₀ _ bp.ne', one_mul]
      have t : 0 ≤ z := le_of_mul_le_mul_right (by linarith : 0 * B ≤ z * B) bp
      have r : z ≤ 1 := le_of_mul_le_mul_right (by linarith : z * B ≤ 1 * B) bp
      obtain ⟨w, h, _, p, q⟩ := ih z t r
      have f : OK (false :: w) := ⟨h, by simp⟩
      refine ⟨false :: w, f, fun _ => rfl, ?_⟩
      rw [child f, H0, pow_succ]
      constructor <;> linarith [mul_le_mul_of_nonneg_right p bp.le,
        mul_le_mul_of_nonneg_right q bp.le]
    · let z := (1 - y)/B
      have a : z * B = 1 - y := div_mul_cancel₀ _ bp.ne'
      have t : 0 ≤ z := le_of_mul_le_mul_right (by linarith : 0 * B ≤ z * B) bp
      have r : z ≤ B := le_of_mul_le_mul_right (by linarith [bs] : z * B ≤ B * B) bp
      obtain ⟨w, h, t, p, q⟩ := ih z t (r.trans bu.le)
      have f : OK (true :: w) := ⟨h, fun _ => t r⟩
      refine ⟨true :: w, f, fun g => (e g).elim, ?_⟩
      rw [child f, H1, pow_succ]
      constructor <;> linarith [mul_le_mul_of_nonneg_right p bp.le,
        mul_le_mul_of_nonneg_right q bp.le]

lemma reach (a b : ℝ) (l : 0 ≤ a) (u : b ≤ 1) (f : a < b) :
    ∃ w, OK w ∧ a < x (value w) ∧ x (value w) < b := by
  obtain ⟨n, t⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < (b - a)/2) bu
  obtain ⟨w, h, _, p, q⟩ := approx n ((a + b)/2) (by linarith) (by linarith)
  exact ⟨w, h, by linarith, by linarith⟩

/-- Number of cuts strictly below the coordinate. -/
def rank (S : Finset ℕ) (w : Word) := (S.filter fun i => cut i < x (value w)).card

lemma rank_surj (S : Finset ℕ) (a : ℝ) (p : 0 ≤ a) (u : a < 1)
    (h : ∀ i ∈ S, a < cut i) (j : ℕ) (e : j ≤ S.card) :
    ∃ w, OK w ∧ a < x (value w) ∧ rank S w = j := by
  induction S using Finset.strongInductionOn generalizing j a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | f
    · obtain ⟨w, t, y, _⟩ := reach a 1 p le_rfl u
      exact ⟨w, t, y, by symm; simpa [rank] using e⟩
    obtain ⟨i, hi, m⟩ := exists_min_image S cut f
    have r := h i hi
    have s := (rangeC i).2
    cases j with
    | zero =>
      obtain ⟨w, t, y, z⟩ := reach a (cut i) p s.le r
      refine ⟨w, t, y, ?_⟩
      unfold rank
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun k hk => not_lt.mpr (z.le.trans (m k hk))
    | succ j =>
      have g : ∀ k ∈ S.erase i, cut i < cut k := by
        intro k hk
        obtain ⟨ne, d⟩ := mem_erase.mp hk
        exact lt_of_le_of_ne (m k d) (fun e => ne (inj e.symm))
      obtain ⟨w, t, y, z⟩ :=
        ih _ (erase_ssubset hi) _ (rangeC i).1.le s g j (by rw [card_erase_of_mem hi]; omega)
      refine ⟨w, t, r.trans y, ?_⟩
      unfold rank at *
      rw [← insert_erase hi, filter_insert, ite_eq_left y, card_insert_of_notMem, z]
      simp

/-- The interval index as an element of the finite state type. -/
def state (S : Finset ℕ) (w : Word) : Fin (S.card + 1) :=
  ⟨rank S w, Nat.lt_succ_of_le (card_filter_le _ _)⟩

lemma state_surj (S : Finset ℕ) (j : Fin (S.card + 1)) :
    ∃ w, OK w ∧ state S w = j := by
  obtain ⟨w, h, _, e⟩ :=
    rank_surj S 0 le_rfl zero_lt_one (fun i _ => (rangeC i).1) j (Nat.le_of_lt_succ j.isLt)
  exact ⟨w, h, Fin.ext e⟩

lemma state_eq (S : Finset ℕ) (u v : Word) :
    state S u = state S v ↔ ∀ i ∈ S, Same u v i := by
  have sub (w z : Word) (h : x (value w) ≤ x (value z)) :
      (S.filter fun i => cut i < x (value w)) ⊆ (S.filter fun i => cut i < x (value z)) :=
    fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1, (mem_filter.mp e).2.trans_le h⟩
  have flip (w : Word) (i : ℕ) : x (value w) < cut i ↔ ¬ cut i < x (value w) :=
    ⟨fun t => t.not_gt, fun t => lt_of_le_of_ne (not_lt.mp t) (avoid _ _)⟩
  constructor
  · intro e i hi
    have d : rank S u = rank S v := congrArg Fin.val e
    have he : (S.filter fun i => cut i < x (value u))
        = (S.filter fun i => cut i < x (value v)) := by
      rcases le_total (x (value u)) (x (value v)) with h | h
      · exact eq_of_subset_of_card_le (sub u v h) d.ge
      · exact (eq_of_subset_of_card_le (sub v u h) d.le).symm
    unfold Same; rw [flip, flip]
    have t := Finset.ext_iff.mp he i
    simp only [mem_filter, hi, true_and] at t
    exact not_congr t
  · intro e
    apply Fin.ext
    change rank S u = rank S v
    unfold rank
    congr 1
    ext i
    simp only [mem_filter]
    by_cases h : i ∈ S
    · have s := e i h
      unfold Same at s; rw [flip, flip] at s
      exact and_congr_right fun _ => not_iff_not.mp s
    · simp [h]

end
end FibShift
