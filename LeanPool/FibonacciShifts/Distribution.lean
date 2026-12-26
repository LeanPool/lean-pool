/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Solution

/-!
# State counts on a complete Fibonacci block

Shifts of a fixed unpadded length form a half-open interval. Counting the shifts
above each threshold gives the frequencies, extrema and sum of the minima.
-/

@[expose] public section

namespace FibShift.Distribution
open Nat Finset

/-- Least number of states for a partial machine generating the shift. -/
noncomputable def states (s : ℕ) := sInf {n : ℕ | ∃ A : Machine n, Generates A s}

lemma by_block {s k : ℕ} (hk : 2 ≤ k) (l : fib (k + 1) ≤ s) (u : s < fib (k + 2)) :
    states s = k + nu k (fib (k + 2) - 1 - s) := by
  have hs : 2 ≤ s := (show 2 ≤ fib 3 by decide).trans ((fib_mono (show 3 ≤ k + 1 by omega)).trans l)
  have a : k + 1 ≤ s.greatestFib := le_greatestFib.mpr l
  have b : s.greatestFib < k + 2 := greatestFib_lt.mpr u
  have h := exact_msd s hs
  dsimp only at h
  rw [show s.greatestFib - 1 = k by omega] at h
  exact h.csInf_eq

lemma reindex (w : Word) (i r : ℕ) :
    (indices (i + r) w).map (fun x => x - r) = indices i w := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [indices, show i + r + 1 = (i + 1) + r by omega, ih]

lemma cancel_eval {v w : Word} (hv : OK v) (hw : OK w) (j : ℕ) (hj : 2 ≤ j)
    (e : ev j v = ev j w) : value v = value w := by
  have f (z : Word) (h : OK z) : zeckendorf (ev j z) = indices j z := by
    have a := zeckendorf_sum_fib (rep_indices z h j hj)
    rwa [ind_sum] at a
  have i : indices j v = indices j w := by rw [← f v hv, ← f w hw, e]
  have h : 2 + (j - 2) = j := by omega
  rw [← h] at i
  have g := congrArg (List.map (fun x : ℕ => x - (j - 2))) i
  rw [reindex, reindex] at g
  unfold value
  rw [← ind_sum, ← ind_sum, g]

lemma drop_low (w : Word) (h : OK w) (r : ℕ) (hr : r + 2 ≤ low w) (le : r ≤ w.length) (i : ℕ) :
    ∃ z, OK z ∧ z.length + r = w.length ∧ ev (i + r) z = ev i w := by
  induction r generalizing w i with
  | zero => exact ⟨w, h, rfl, rfl⟩
  | succ r ih =>
    cases w with
    | nil => simp at le
    | cons a w =>
      cases a with
      | true => simp only [low] at hr; omega
      | false =>
        -- Offset also increases when the next low digit is removed.
        simp only [low] at hr
        simp only [List.length_cons] at le ⊢
        obtain ⟨z, hz, eq, evz⟩ := ih w h.1 (by omega) (by omega) (i + 1)
        refine ⟨z, hz, by omega, ?_⟩
        simpa only [ev, digit, Bool.false_eq_true, ite_false, zero_mul, zero_add,
          show i + r.succ = i + 1 + r by omega] using evz

lemma tail_image (k j s : ℕ) (hj : 2 ≤ j) (le : j ≤ k) :
    (s ∈ Ico (fib (k + 1)) (fib (k + 2)) ∧ k + j ≤ states s) ↔
    ∃ w, OK w ∧ w.length = k - j ∧ s + 1 + ev j w = fib (k + 2) := by
  have a : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
  have p := fib_pos.mpr (show 0 < j - 1 by omega)
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨l, u⟩ := mem_Ico.mp hs
    rw [by_block (by omega) l u] at h
    obtain ⟨w, hw, n, e⟩ :=
      repr (k - 2) (fib (k + 2) - 1 - s) (by rw [show k - 2 + 2 = k by omega]; omega)
    have loweq : nu k (value w) = low w := by
      unfold nu
      rw [convert w hw]
      have t := ind_low w 2
      rw [show w.length + 2 = k by omega] at t
      omega
    rw [← e, loweq] at h
    obtain ⟨v, hv, q, b⟩ := drop_low w hw (j - 2) (by omega) (by omega) 2
    rw [show 2 + (j - 2) = j by omega] at b
    exact ⟨v, hv, by omega, by unfold value at e; omega⟩
  · rintro ⟨w, hw, n, e⟩
    have t := bound w hw j hj
    rw [show j + w.length = k by omega] at t
    have l : fib (k + 1) ≤ s := by omega
    have u : s < fib (k + 2) := by omega
    refine ⟨mem_Ico.mpr ⟨l, u⟩, ?_⟩
    rw [by_block (by omega) l u]
    unfold nu
    have z := zeckendorf_sum_fib (rep_indices w hw j hj)
    rw [ind_sum, show ev j w = fib (k + 2) - 1 - s by omega] at z
    rw [z]
    have q := ind_low w j
    rw [show w.length + j = k by omega] at q
    have lower (w : Word) : 2 ≤ low w := by
      induction w with
      | nil => exact le_rfl
      | cons b w ih => cases b <;> simp only [low] <;> omega
    have := lower w
    omega

theorem tail (k j : ℕ) (hj : 2 ≤ j) (le : j ≤ k) :
    ((Ico (fib (k + 1)) (fib (k + 2))).filter (fun s => k + j ≤ states s)).card =
      fib (k - j + 2) := by
  classical
  have inv (s : ℕ) (hs : s ∈ (Ico (fib (k + 1)) (fib (k + 2))).filter
      (fun s => k + j ≤ states s)) := (tail_image k j s hj le).mp (mem_filter.mp hs)
  choose word good len eq using inv
  rw [← card_range (fib (k - j + 2))]
  refine card_bij (fun s hs => value (word s hs)) ?_ ?_ ?_
  · intro s hs
    have q := bound _ (good s hs) 2 le_rfl
    rw [len, add_comm 2, show fib (2 - 1) = 1 by decide] at q
    exact mem_range.mpr q
  · intro x hx y hy h
    have e := congrArg zeckendorf h
    rw [convert _ (good x hx), convert _ (good y hy)] at e
    have high (w : Word) (i r : ℕ) :
        indices (i + r) w = (indices i w).map (fun a => a + r) := by
      induction w generalizing i with
      | nil => rfl
      | cons b w ih => cases b <;> simp [indices, show i + r + 1 = (i + 1) + r by omega, ih]
    have a : ev j (word x hx) = ev j (word y hy) := by
      rw [← ind_sum, ← ind_sum]
      have u := high (word x hx) 2 (j - 2)
      have v := high (word y hy) 2 (j - 2)
      rw [show 2 + (j - 2) = j by omega, e] at u
      rw [show 2 + (j - 2) = j by omega] at v
      rw [u, v]
    have := eq x hx
    have := eq y hy
    omega
  · intro d hd
    obtain ⟨w, h, n, e⟩ := repr (k - j) d (mem_range.mp hd)
    have b := bound w h j hj
    rw [show j + w.length = k by omega] at b
    have p := fib_pos.mpr (show 0 < j - 1 by omega)
    have a : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
    let s := fib (k + 2) - 1 - ev j w
    have l : s + 1 + ev j w = fib (k + 2) := by unfold s; omega
    have hs : s ∈ (Ico (fib (k + 1)) (fib (k + 2))).filter (fun a => k + j ≤ states a) :=
      mem_filter.mpr ((tail_image k j s hj le).mpr ⟨w, h, n, l⟩)
    refine ⟨s, hs, ?_⟩
    have u := eq s hs
    exact (cancel_eval (good s hs) h j hj (by omega)).trans e

/-- Every shift has a minimum in this block. Its excess ranges from two to k. -/
theorem bounds (k s : ℕ) (hk : 2 ≤ k)
    (hs : s ∈ Ico (fib (k + 1)) (fib (k + 2))) :
    k + 2 ≤ states s ∧ states s ≤ 2 * k := by
  have above : k + 2 ≤ states s := by
    refine ((tail_image k 2 s le_rfl hk).mpr ?_).2
    obtain ⟨l, u⟩ := mem_Ico.mp hs
    have t := fib_add_two (n := k)
    obtain ⟨w, h, n, e⟩ := repr (k - 2) (fib (k + 2) - 1 - s)
      (by rw [show k - 2 + 2 = k by omega]; omega)
    exact ⟨w, h, n, by unfold value at e; omega⟩
  refine ⟨above, ?_⟩
  by_contra! h
  obtain ⟨w, _, n, e⟩ := (tail_image k k s hk le_rfl).mp ⟨hs, by omega⟩
  have z : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [z, ev] at e
  obtain ⟨l, u⟩ := mem_Ico.mp hs
  rw [by_block hk l u, show fib (k + 2) - 1 - s = 0 by omega] at h
  simp [nu, two_mul] at h

/-- The unique maximum is at the final shift of each block. -/
theorem last_iff (k s : ℕ) (hk : 2 ≤ k)
    (hs : s ∈ Ico (fib (k + 1)) (fib (k + 2))) :
    states s = 2 * k ↔ s = fib (k + 2) - 1 := by
  constructor
  · intro h
    obtain ⟨w, _, n, e⟩ := (tail_image k k s hk le_rfl).mp ⟨hs, by omega⟩
    have z : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [z, ev] at e
    omega
  · intro h
    obtain ⟨l, u⟩ := mem_Ico.mp hs
    rw [by_block hk l u, show fib (k + 2) - 1 - s = 0 by omega]
    simp [nu, two_mul]

theorem frequency (k j : ℕ) (hj : 2 ≤ j) (lt : j < k) :
    ((Ico (fib (k + 1)) (fib (k + 2))).filter (fun s => states s = k + j)).card = fib (k - j) := by
  let I := Ico (fib (k + 1)) (fib (k + 2))
  have eq := card_filter_add_card_filter_not
    (s := I.filter (fun s => k + j ≤ states s)) (fun s => k + (j + 1) ≤ states s)
  have a : (I.filter (fun s => k + j ≤ states s)).filter (fun s => k + (j + 1) ≤ states s) =
      I.filter (fun s => k + (j + 1) ≤ states s) := by
    ext s
    simp only [mem_filter, and_assoc]
    apply and_congr_right
    intro
    omega
  have b : (I.filter (fun s => k + j ≤ states s)).filter (fun s => ¬ k + (j + 1) ≤ states s) =
      I.filter (fun s => states s = k + j) := by
    ext s
    simp only [mem_filter, and_assoc]
    apply and_congr_right
    intro
    omega
  rw [a, b] at eq
  unfold I at eq
  rw [tail k j hj lt.le, tail k (j + 1) (by omega) lt, fib_add_two (n := k - j),
    show k - (j + 1) + 2 = k - j + 1 by omega] at eq
  omega

theorem endpoints (k : ℕ) (hk : 2 ≤ k) :
    (∃ s ∈ Ico (fib (k + 1)) (fib (k + 2)), states s = k + 2) ∧
    states (fib (k + 2) - 1) = 2 * k := by
  have t := fib_add_two (n := k)
  have p := fib_pos.mpr (show 0 < k by omega)
  have m : fib (k + 2) - 1 ∈ Ico (fib (k + 1)) (fib (k + 2)) := mem_Ico.mpr (by omega)
  have e := (last_iff k _ hk m).mpr rfl
  refine ⟨?_, e⟩
  rcases hk.eq_or_lt with h | h
  · exact ⟨_, m, by omega⟩
  have r := frequency k 2 le_rfl h
  have d := fib_pos.mpr (show 0 < k - 2 by omega)
  rw [← r, card_pos] at d
  obtain ⟨s, hs⟩ := d
  exact ⟨s, mem_filter.mp hs⟩

lemma tail_total (r : ℕ) :
    (∑ i ∈ range r, fib (r + 1 - i)) + 2 = fib (r + 3) := by
  induction r with
  | zero => simp [fib_add_two]
  | succ r ih =>
    rw [sum_range_succ']
    simp only [show ∀ i, r.succ + 1 - (i + 1) = r + 1 - i from fun i => by omega, Nat.sub_zero]
    rw [show r.succ + 3 = r + 2 + 2 by omega, fib_add_two (n := r + 2)]
    change (∑ i ∈ range r, fib (r + 1 - i)) + fib (r + 2) + 2 = fib (r + 2) + fib (r + 3)
    omega

lemma sum_steps (x a r : ℕ) (l : a ≤ x) (u : x ≤ a + r) :
    x = a + ∑ i ∈ range r, if a + 1 + i ≤ x then 1 else 0 := by
  rw [sum_boole]
  have b : ((range r).filter (fun i => a + 1 + i ≤ x)) = range (x - a) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [b, card_range, Nat.cast_id]
  omega

/-- The sum identity for the exact arithmetic mean, with denominators cleared. -/
theorem total (k : ℕ) (hk : 2 ≤ k) :
    (∑ s ∈ Ico (fib (k + 1)) (fib (k + 2)), states s) + 2 =
      (k + 2) * fib k + fib (k + 1) := by
  let I := Ico (fib (k + 1)) (fib (k + 2))
  have count : I.card = fib k := by
    unfold I
    rw [Nat.card_Ico, fib_add_two]
    omega
  have add (s) (hs : s ∈ I) :
      states s = k + 2 + ∑ i ∈ range (k - 2), if k + 2 + 1 + i ≤ states s then 1 else 0 := by
    have h := bounds k s hk hs
    exact sum_steps _ _ _ h.1 (by omega)
  rw [sum_congr (rfl : I = I) add, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
      count, Nat.mul_comm (fib k), sum_comm, add_assoc]
  congr 1
  have u := tail_total (k - 2)
  rw [show k - 2 + 3 = k + 1 by omega] at u
  rw [← u]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have e := mem_range.mp hi
  rw [sum_boole, Nat.cast_id, show k + 2 + 1 + i = k + (3 + i) by omega]
  exact (tail k (3 + i) (by omega) (by omega)).trans (congrArg fib (by omega))

end FibShift.Distribution
