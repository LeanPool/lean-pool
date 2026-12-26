/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Prefix
public import LeanPool.FibonacciShifts.DigitTotals
public import LeanPool.FibonacciShifts.DigitWeights

/-!
# Excess sums and tail counts up to an inclusive cutoff

The two cases distinguish a complete block from a partial one. The correction word
in the partial case determines both the tail counts and their sum.
-/

@[expose] public section

namespace FibShift.Distribution
open Nat Finset

/-- Sum of the excesses over shifts from two through the cutoff, inclusive. -/
noncomputable def mass (X : ℕ) := ∑ s ∈ Ico 2 (X + 1), excess s

lemma decompose (X K : ℕ) (l : 2 ≤ X) (u : X < fib (K + 2)) :
    mass X = 2 * (X - 1) + ∑ i ∈ range (K - 2), counts (X + 1) (3 + i) := by
  have pt (s) (hs : s ∈ Ico 2 (X + 1)) :
      excess s = 2 + ∑ i ∈ range (K - 2), if 3 + i ≤ excess s then 1 else 0 := by
    obtain ⟨a, b⟩ := mem_Ico.mp hs
    have p : 3 ≤ s.greatestFib := le_greatestFib.mpr a
    have g : s.greatestFib < K + 2 := greatestFib_lt.mpr (by omega)
    have t := bounds (s.greatestFib - 1) s (by omega)
      (mem_Ico.mpr ⟨le_greatestFib.mp (by omega), greatestFib_lt.mp (by omega)⟩)
    exact sum_steps _ _ _ (by unfold excess; omega) (by unfold excess; omega)
  unfold mass
  rw [sum_congr rfl pt, sum_add_distrib, sum_const_nat (fun _ _ => rfl), Nat.card_Ico,
    show X + 1 - 2 = X - 1 by omega, Nat.mul_comm (X - 1), sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, Nat.cast_id]
  rfl

theorem outside (X j : ℕ) (l : 2 ≤ X) (hj : X.greatestFib - 1 < j) :
    counts (X + 1) j = 0 := by
  have p : 3 ≤ X.greatestFib := le_greatestFib.mpr l
  unfold counts
  rw [Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨e, v⟩ := mem_filter.mp hs
  obtain ⟨a, b⟩ := mem_Ico.mp e
  have r : X < fib (X.greatestFib - 1 + 2) := greatestFib_lt.mp (by omega)
  have h := excess_le (X.greatestFib - 1) s (by omega) a (by omega)
  omega

/-- K is the unpadded digit length. The two branches distinguish only
whether the last block was completed. Digits of z are stored low first. -/
theorem all_prefixes (X : ℕ) (l : 2 ≤ X) :
    let K := X.greatestFib - 1
    (X + 1 = fib (K + 2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X + 1) j + 2 = fib (K - j + 4)) ∧
      mass X + 2 * K + 1 = 2 * (X - 1) + fib (K + 3)) ∨
    (∃ z : Word, OK z ∧ z.length = K - 2 ∧ X + 2 + value z = fib (K + 2) ∧
      (∀ j, 2 ≤ j → j ≤ K → counts (X + 1) j + 3 + value (z.drop (j - 2)) = fib (K - j + 4)) ∧
      mass X + 3 * (K - 2) + ev 3 z + 5 =
        2 * (X - 1) + fib (K + 3) + 2 * (z.filter id).length) := by
  let K := X.greatestFib - 1
  have p : 3 ≤ X.greatestFib := le_greatestFib.mpr l
  have hk : 2 ≤ K := by unfold K; omega
  have a : fib (K + 1) ≤ X := le_greatestFib.mp (by unfold K; omega)
  have b : X < fib (K + 2) := greatestFib_lt.mp (by unfold K; omega)
  have d := decompose X K l b
  by_cases h : X + 1 = fib (K + 2)
  · have t (j) (hj : 2 ≤ j) (le : j ≤ K) :
        counts (X + 1) j + 2 = fib (K - j + 4) := h.symm ▸ complete_count K j hj le
    have s := complete_count_mass K hk (counts (X + 1)) t
    exact Or.inl ⟨h, t, by change mass X + 2 * K + 1 = 2 * (X - 1) + fib (K + 3); omega⟩
  · have r : fib (K + 2) = fib K + fib (K + 1) := fib_add_two
    obtain ⟨z, hz, n, e⟩ :=
      repr (K - 2) (fib (K + 2) - 2 - X) (by rw [show K - 2 + 2 = K by omega]; omega)
    have m : X + 2 + value z = fib (K + 2) := by omega
    have t := fun j hj le => prefix_count K j X hj le z hz n a m
    have s := digit_count_mass K hk (counts (X + 1)) z n t
    refine Or.inr ⟨z, hz, n, m, t, ?_⟩
    change mass X + 3 * (K - 2) + raise z + 5 = 2 * (X - 1) + fib (K + 3) + 2 * (z.filter id).length
    omega

lemma min_weight (w : Word) (hw : OK w) :
    fib (2 * (w.filter id).length + 1) ≤ value w + 1 ∧
    fib (2 * (w.filter id).length + 2) ≤ raise w + 1 := by
  match w with
  | [] => decide
  | false :: w =>
    have i := min_weight w hw.1
    rw [vc, rc]
    have le := fib_mono (show 2 * (w.filter id).length + 1 ≤ 2 * (w.filter id).length + 2 by omega)
    simp [digit]
    omega
  | [true] => decide
  | true :: true :: w => exact False.elim (by simpa [last] using hw.2 rfl)
  | true :: false :: w =>
    have i := min_weight w hw.1.1
    let h := (w.filter id).length
    have a : fib (2 * h + 3) = fib (2 * h + 1) + fib (2 * h + 2) := fib_add_two
    have b : fib (2 * h + 4) = fib (2 * h + 2) + fib (2 * h + 3) := fib_add_two
    rw [vc, rc, rc, vc, rc]
    simp only [id_eq, List.filter_cons_of_pos, Bool.false_eq_true, not_false_eq_true,
      List.filter_cons_of_neg, List.length_cons]
    change fib (2 * (h + 1) + 1) ≤ _ ∧ fib (2 * (h + 1) + 2) ≤ _
    rw [show 2 * (h + 1) + 1 = 2 * h + 3 by omega, show 2 * (h + 1) + 2 = 2 * h + 4 by omega]
    rw [show digit true = 1 by rfl, show digit false = 0 by rfl]
    unfold h at *
    omega

/-- The feasible digit counts in the partial-block correction are exact. -/
theorem cutoff_weights (k h : ℕ) (hk : 3 ≤ k) :
    (∃ X ∈ Ico (fib (k + 1)) (fib (k + 2)), ∃ z : Word, OK z ∧ z.length = k - 2 ∧
        X + 2 + value z = fib (k + 2) ∧ (z.filter id).length = h) ↔ 2 * h + 2 ≤ k := by
  have f : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
  constructor
  · rintro ⟨X, hx, z, hz, _, e, rfl⟩
    have a := (mem_Ico.mp hx).1
    have b := (min_weight z hz).1
    by_contra! h
    have r := fib_mono (show k ≤ 2 * (z.filter id).length + 1 by omega)
    omega
  · intro h'
    obtain ⟨z, hz, n, r, v, _⟩ := weight_word (k - 2) h (by omega)
    have f' : fib k = fib (k - 2) + fib (k - 1) := by
      have a := fib_add_two (n := k - 2)
      rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at a
    have b := fib_pos.mpr (show 0 < k - 2 by omega)
    have a := fib_mono (show 2 * h + 1 ≤ k - 1 by omega)
    exact ⟨fib (k + 2) - 2 - value z, mem_Ico.mpr (by omega), z, hz, n, by omega, r⟩

end FibShift.Distribution
