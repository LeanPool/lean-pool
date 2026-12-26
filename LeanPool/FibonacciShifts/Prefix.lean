/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Distribution

/-!
# Tail counts for arbitrary cutoffs

Deleting low digits of the deficit accounts for the part of the last block beyond
the cutoff. The excess for each shift uses its own unpadded length.
-/

@[expose] public section

namespace FibShift.Distribution
open Finset Nat

lemma drop_ok (v : ℕ) {w : Word} (h : OK w) : OK (w.drop v) := by
  induction v generalizing w with
  | zero => exact h
  | succ v ih =>
    cases w with
    | nil => exact trivial
    | cons a w => exact ih h.1

lemma raise_order {w z : Word} (hw : OK w) (hz : OK z) (h : value w ≤ value z) :
    raise w ≤ raise z := by
  rw [raised hw, raised hz]
  exact Nat.add_le_add (Nat.floor_mono (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.add_le_add_right h 1) bp.le)) h

lemma no_tie {w z : Word} (hw : OK w) (hz : OK (true :: z)) :
    value (false :: w) ≠ value (true :: z) := by
  intro h
  have h₀ : OK (false :: w) := ⟨hw, by simp⟩
  have e := congrArg zeckendorf h
  rw [convert _ h₀, convert _ hz] at e
  have t := ind_bound (false :: w) 2 2 (by rw [e]; simp [indices])
  exact lt_irrefl _ (t.2 rfl)

lemma one_down {w z : Word} (hw : OK w) (hz : OK z) :
    value (false :: w) ≤ value z ↔ value w ≤ value (z.drop 1) := by
  have h₀ : value (false :: w) = raise w := by simp [vc, digit]
  cases z with
  | nil =>
    rw [h₀, raised hw]
    change _ ≤ 0 ↔ value w ≤ 0
    constructor
    · omega
    · intro h
      rw [Nat.eq_zero_of_le_zero h, tone]
  | cons b z =>
    change _ ↔ value w ≤ value z
    constructor
    · intro h
      by_contra! he
      have h' : T (value z + 1) ≤ T (value w + 1) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.add_le_add_right he.le 1) bp.le)
      cases b with
      | false =>
        simp only [vc, digit, Bool.false_eq_true, ite_false, zero_add, raised hw, raised hz.1] at h
        omega
      | true =>
        have t := lt_of_le_of_ne h (no_tie hw hz)
        simp only [vc, digit, Bool.false_eq_true, ite_false, ite_true, zero_add, raised hw,
          raised hz.1] at t
        omega
    · intro h
      rw [h₀, vc]
      exact (raise_order hw hz.1 h).trans (Nat.le_add_left _ _)

/-- A zero-padded extension is the least completion of its prefix. -/
lemma cutoff (v : ℕ) {w z : Word} (hw : OK w) (hz : OK z) :
    ev (2 + v) w ≤ value z ↔ value w ≤ value (z.drop v) := by
  induction v generalizing w with
  | zero => simp [value]
  | succ v ih =>
    have h₀ : OK (false :: w) := ⟨hw, by simp⟩
    rw [show ev (2 + v.succ) w = ev (2 + v) (false :: w) by simp [ev, digit, Nat.add_assoc],
      ih h₀, one_down hw (drop_ok v hz), List.drop_drop]

lemma eval_same (j : ℕ) {w z : Word} (hw : OK w) (hz : OK z) (h : value w = value z) :
    ev (2 + j) w = ev (2 + j) z := by
  have high (a : Word) (i r : ℕ) :
      indices (i + r) a = (indices i a).map (fun x => x + r) := by
    induction a generalizing i with
    | nil => rfl
    | cons b a ih => cases b <;> simp [indices, show i + r + 1 = (i + 1) + r by omega, ih]
  rw [← ind_sum, ← ind_sum, high, high, ← convert _ hw, ← convert _ hz, h]

/-- The number of omitted shifts for a cutoff inside the final block.
The legal word z represents the greatest deficit omitted. -/
lemma omitted (K j : ℕ) (hj : 2 ≤ j) (le : j ≤ K)
    (z : Word) (hz : OK z) (n : z.length = K - 2) :
    ((Ico (fib (K + 2) - 1 - value z) (fib (K + 2))).filter
      (fun s => K + j ≤ states s)).card = value (z.drop (j - 2)) + 1 := by
  have t := fib_add_two (n := K)
  have bz := bound z hz 2 le_rfl
  rw [show 2 + z.length = K by omega, show fib (2 - 1) = 1 by decide] at bz
  change value z + 1 ≤ fib K at bz
  have E : 2 + (j - 2) = j := by omega
  let P := (Ico (fib (K + 2) - 1 - value z) (fib (K + 2))).filter (fun s => K + j ≤ states s)
  have inv (s : ℕ) (hs : s ∈ P) : ∃ w, OK w ∧ w.length = K - j ∧ s + 1 + ev j w = fib (K + 2) := by
    obtain ⟨a, h⟩ := mem_filter.mp hs
    obtain ⟨l, u⟩ := mem_Ico.mp a
    exact (tail_image K j s hj le).mp ⟨mem_Ico.mpr (by omega), h⟩
  choose word good len eq using inv
  rw [← card_range (value (z.drop (j - 2)) + 1)]
  refine card_bij (fun s hs => value (word s hs)) ?_ ?_ ?_
  · intro s hs
    have b := (mem_Ico.mp (mem_filter.mp hs).1).1
    have c := cutoff (j - 2) (good s hs) hz
    rw [E] at c
    have := eq s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (c.mp (by omega)))
  · intro x hx y hy h
    have u := eval_same (j - 2) (good x hx) (good y hy) h
    rw [E] at u
    have := eq x hx
    have := eq y hy
    omega
  · intro d hd
    have b := bound _ (drop_ok (j - 2) hz) 2 le_rfl
    rw [List.length_drop, n, show 2 + (K - 2 - (j - 2)) = K - j + 2 by omega,
      show fib (2 - 1) = 1 by decide] at b
    have q := Nat.le_of_lt_succ (mem_range.mp hd)
    obtain ⟨w, h, n, e⟩ := repr (K - j) d (by unfold value at q; omega)
    have r := (cutoff (j - 2) h hz).mpr (by omega)
    rw [E] at r
    let s := fib (K + 2) - 1 - ev j w
    have l : s + 1 + ev j w = fib (K + 2) := by unfold s; omega
    have hs : s ∈ P := mem_filter.mpr ⟨mem_Ico.mpr (by omega),
      ((tail_image K j s hj le).mpr ⟨w, h, n, l⟩).2⟩
    have u := eq s hs
    exact ⟨s, hs, (cancel_eval (good s hs) h j hj (by omega)).trans e⟩

/-- Number of states above the unpadded shift length. -/
noncomputable def excess (s : ℕ) := states s - (s.greatestFib - 1)

/-- Number of shifts from two up to, but excluding, the bound with excess at least j. -/
noncomputable def counts (n j : ℕ) :=
  ((Ico 2 n).filter (fun s => j ≤ excess s)).card

lemma counts_split (a b j : ℕ) (l : 2 ≤ a) (u : a ≤ b) :
    counts b j = counts a j + ((Ico a b).filter (fun s => j ≤ excess s)).card := by
  have e : Ico 2 b = Ico 2 a ∪ Ico a b := by
    ext x
    simp only [mem_union, mem_Ico]
    omega
  unfold counts
  rw [e, filter_union, card_union_of_disjoint]
  exact disjoint_left.mpr fun s h i => by
    have t := mem_Ico.mp (mem_filter.mp h).1
    have t' := mem_Ico.mp (mem_filter.mp i).1
    omega

lemma k_val (k s : ℕ) (l : fib (k + 1) ≤ s) (u : s < fib (k + 2)) :
    s.greatestFib - 1 = k := by
  have a : k + 1 ≤ s.greatestFib := le_greatestFib.mpr l
  have b : s.greatestFib < k + 2 := greatestFib_lt.mpr u
  omega

lemma excess_le (k s : ℕ) (_hk : 2 ≤ k) (l : 2 ≤ s) (u : s < fib (k + 2)) :
    excess s ≤ k := by
  have a : 3 ≤ s.greatestFib := le_greatestFib.mpr l
  have b : s.greatestFib < k + 2 := greatestFib_lt.mpr u
  have t := bounds (s.greatestFib - 1) s (by omega)
    (mem_Ico.mpr ⟨le_greatestFib.mp (by omega), greatestFib_lt.mp (by omega)⟩)
  unfold excess
  omega

lemma tail_replace (k j a : ℕ) (hj : 2 ≤ j) (l : fib (k + 1) ≤ a) :
    (Ico a (fib (k + 2))).filter (fun s => j ≤ excess s) =
      (Ico a (fib (k + 2))).filter (fun s => k + j ≤ states s) := by
  ext s
  simp only [mem_filter, mem_Ico]
  apply and_congr_right
  intro h
  unfold excess
  rw [k_val k s (l.trans h.1) h.2]
  omega

lemma base_count (j : ℕ) (hj : 2 ≤ j) : counts (fib (j + 1)) j = 0 := by
  unfold counts
  rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨a, e⟩ := mem_filter.mp hx
  obtain ⟨l, u⟩ := mem_Ico.mp a
  by_cases h : j = 2
  · subst j; rw [show fib (2 + 1) = 2 by decide] at u; omega
  have t := excess_le (j - 1) x (by omega) l (by rwa [show j - 1 + 2 = j + 1 by omega])
  omega

theorem complete_count (k j : ℕ) (hj : 2 ≤ j) (le : j ≤ k) :
    counts (fib (k + 2)) j + 2 = fib (k - j + 4) := by
  have f (i) (hi : j ≤ i) : counts (fib (i + 2)) j =
      counts (fib (i + 1)) j + fib (i - j + 2) := by
    have a : 2 ≤ fib (i + 1) := (show 2 ≤ fib 3 by decide).trans (fib_mono (by omega))
    rw [counts_split (fib (i + 1)) _ j a (fib_mono (by omega)), tail_replace i j _ hj le_rfl,
      tail i j hj hi]
  induction k, le using Nat.le_induction with
  | base =>
    rw [f j le_rfl, base_count j hj, Nat.sub_self]
    decide
  | succ k le ih =>
    rw [f _ (by omega)]
    have b := fib_add_two (n := k - j + 3)
    rw [show k - j + 3 + 1 = k - j + 4 by omega] at b
    rw [show k.succ - j + 4 = k - j + 3 + 2 by omega, show k.succ - j + 2 = k - j + 3 by omega]
    change (counts (fib (k + 2)) j + _ + 2) = _
    omega

/-- For a partial final block write X+2+value z = F_(K+2). -/
theorem prefix_count (K j X : ℕ) (hj : 2 ≤ j) (le : j ≤ K)
    (z : Word) (hz : OK z) (n : z.length = K - 2)
    (l : fib (K + 1) ≤ X) (e : X + 2 + value z = fib (K + 2)) :
    counts (X + 1) j + 3 + value (z.drop (j - 2)) = fib (K - j + 4) := by
  have t := complete_count K j hj le
  have a : 2 ≤ X := (show 2 ≤ fib 3 by decide).trans ((fib_mono (by omega)).trans l)
  have o := omitted K j hj le z hz n
  rw [show fib (K + 2) - 1 - value z = X + 1 by omega] at o
  rw [counts_split (X + 1) _ j (by omega) (by omega), tail_replace K j _ hj (by omega), o] at t
  omega

end FibShift.Distribution
