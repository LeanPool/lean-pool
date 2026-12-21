/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Matching
public import LeanPool.SlotTrees.Roles

/-!
# Specifying the list length

Add disjoint intervals *before* grouping, in blocks of t. They lie to
the right of the entire slot tree and are longer than its window.
They therefore cancel in the long-versus-late count used by View.
-/
@[expose] public section

namespace SlotTree
open ThreeLists
noncomputable section

private theorem extra (w a n : ℕ) :
    ∃ S : Rows, S.length = n ∧
      (∀ x ∈ S, a ≤ x.start ∧ x.duration = w + 1) ∧
      (∀ x ∈ S, x.finish ≤ a + n * (w + 2)) ∧
      ∀ y, count S (live y) ≤ 1 := by
  induction n generalizing a with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨S, hs, hh, bound, cap⟩ := ih (a + w + 2)
    refine ⟨slot a (w + 1) :: S, by simp [hs], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨le_rfl, rfl⟩
      · have := hh x hx
        omega
    · intro x hx
      rw [Nat.succ_mul]
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [slot]; omega
      · have := bound x hx; omega
    · intro y
      rw [count_cons]
      split
      · rename_i h
        have hy : y < a + (w + 1) := h.2
        rw [count_zero (R := S) (p := live y) (by
          intro x hx h'
          have := (hh x hx).1
          have := h'.1
          omega)]
      · simpa using cap y

/-- Every representative is an actual coordinate, even with ties. -/
private theorem merged_scale {k t : ℕ} {R : Rows} (ht : 0 < t)
    (he : R.length = k * t) (bound : ∀ x ∈ R, x.finish ≤ 2 ^ (6 * k + 1)) :
    Strong (merge ht he) (2 ^ (6 * k + 3)) := by
  refine ⟨Nat.pow_pos (by decide), fun i => ?_⟩
  have one (u : Fin R.length) :
      3 * (R.get u).start < 2 ^ (6 * k + 3) ∧ 3 * (R.get u).duration < 2 ^ (6 * k + 3) ∧
        3 * (R.get u).finish < 2 ^ (6 * k + 3) := by
    have := bound _ (List.get_mem R u)
    have := (R.get u).fits
    rw [show 6 * k + 3 = (6 * k + 1) + 2 by omega, pow_add]
    have := Nat.pow_pos (n := 6 * k + 1) (show 0 < 2 by decide)
    rw [show (2 : ℕ) ^ 2 = 4 by decide]
    omega
  exact ⟨(one (grouped he Slot.start (i, ⟨0, ht⟩))).1,
    (one (grouped he Slot.duration (i, ⟨0, ht⟩))).2.1,
    (one (grouped he ends (i, ⟨0, ht⟩))).2.2⟩

private theorem padded_width {k t j q w N : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (count : t * q ≤ N) (size : N ≤ k * t)
    (width : t ≤ q + 1 → w + 2 ≤ 2 ^ (4 * (N / t)) * (0 + 2)) :
    (k * t + 1) * (w + 2) ≤ 2 ^ (6 * k + 1) := by
  have hj : 0 < j := by
    by_contra! h
    simp [show j = 0 by omega] at height
    omega
  have tq : t ≤ q + 1 := by
    have := Nat.mul_le_mul_right (t - 1) (show 1 ≤ j from hj)
    rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at this
    omega
  have qk : q ≤ k := Nat.le_of_mul_le_mul_right
    (by rw [mul_comm q t]; exact count.trans size) ht
  have d : N / t ≤ k := by
    have : N / t ≤ k * t / t := Nat.div_le_div_right size
    rwa [Nat.mul_div_cancel _ ht] at this
  have left : k * t + 1 ≤ 2 ^ (2 * k) := by
    calc
      _ ≤ (k + 1) ^ 2 := by
        nlinarith only [Nat.mul_le_mul_left k (show t ≤ k + 1 by omega), Nat.zero_le k]
      _ ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = _ := by rw [← pow_mul, mul_comm k 2]
  have right : w + 2 ≤ 2 ^ (4 * k) * 2 :=
    (width tq).trans (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ d)))
  have hh := Nat.mul_le_mul left right
  rwa [← mul_assoc, ← pow_add, ← pow_succ, show 2 * k + 4 * k = 6 * k by omega] at hh

theorem prescribed_bounded {t q j k : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t) :
    ∃ P : ThreeLists k, Strong P (2 ^ (6 * k + 3)) ∧ P.Plan t ∧ P.deficit q := by
  obtain ⟨w, width, hw⟩ := build ht hq (j * t) (j * t + 1) 0 0
  obtain ⟨R, hn, T⟩ := hw 0
  simp only [Nat.zero_add] at hn width
  obtain ⟨S, hs, hS, hsz, hcap⟩ := extra w (w + 1) (k * t - R.length)
  have he : (R ++ S).length = k * t := by rw [List.length_append]; omega
  have div : t ∣ S.length := by
    have d := T.blocks 0
    rw [count_all (R := R) (p := long 0) (fun x _ => Nat.zero_le x.duration)] at d
    rw [hs]
    exact Nat.dvd_sub (dvd_mul_left _ _) d
  have mult (l) : t ∣ count (R ++ S) (long l) := by
    rw [count_append]
    apply dvd_add (T.blocks l)
    by_cases h : l ≤ w + 1
    · rw [count_all (R := S) (p := long l) fun x hx => h.trans_eq (hS x hx).2.symm]
      exact div
    · rw [count_zero (R := S) (p := long l) fun x hx h' => h (h'.trans_eq (hS x hx).2)]
      exact dvd_zero _
  refine ⟨merge ht he, merged_scale ht he ?_, plan ht he, ?_⟩
  · have hh := padded_width ht hq height
      (by rw [slots]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) size width
    rw [Nat.succ_mul] at hh
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := (T.range x hx).2.1; omega
    · have := hsz x hx
      have := Nat.mul_le_mul_right (w + 2) (Nat.sub_le (k * t) R.length)
      omega
  intro r M
  by_contra! few
  have cp (y) : count (R ++ S) (live y) ≤ j * t + 1 := by
    rw [count_append]
    by_cases h : y ≤ w
    · rw [count_zero (R := S) (p := live y) (by
        intro x hx hh
        have := (hS x hx).1
        have := hh.1
        omega)]
      simpa using T.overlap y
    · rw [count_zero (R := R) (p := live y) (by
        intro x hx hh
        have := (T.range x hx).2.1
        have := hh.2
        omega)]
      have := hcap y
      omega
  have cap := overlap ht he M cp height few
  have V := root_view ht he M few mult (0 + w)
  have V' : View t q M.jobs R 0 0 (0 + w) := by
    apply V.restrict (E := S) le_rfl le_rfl le_rfl (count_append _ _)
    intro x hx
    have := hS x hx
    omega
  obtain ⟨y, _, _, hp⟩ := T.force M.jobs V' cap
    (by simp [count_zero (R := M.jobs) (p := before 0 0)
          (fun x _ h => (Nat.not_lt_zero _) h.2)])
  exact (Nat.not_succ_le_self _) (hp.trans
      ((count_le fun _ _ h => h.1).trans (cap y)))

theorem prescribed {t q j k : ℕ} (ht : 0 < t) (hq : 0 < q)
    (height : j + q = j * t) (size : slots (1 + t * (j * t + 1)) (j * t + 1) (t * q) ≤ k * t) :
    ∃ P : ThreeLists k, P.Plan t ∧ P.deficit q := by
  obtain ⟨P, _, plan, loss⟩ := prescribed_bounded ht hq height size
  exact ⟨P, plan, loss⟩

end
end SlotTree
