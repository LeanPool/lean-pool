/-
Copyright (c) 2026 Vis Virial. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vis Virial
-/

module

public import LeanPool.Collatz.Cycle

/-!
# Kernel-friendly verification

Checkers written with `Nat.rec` and `Bool` operations so that `decide +kernel` can evaluate
them efficiently (the kernel has GMP-accelerated `Nat` literals). Each checker is proved
sound, so large verifications can be split into many small kernel-checked chunk theorems.

* `resCheck k M fuel r`: residue `r` mod `2^k` is fine for all `n = 2^k m + r`, `m < M`.
* `kdesc`, `kall`, `kallFrom`: the building blocks, with `kallFrom_append` for chunking.
  (The cycle check `cycCheck2` is in `Collatz.CycleBound`.)
-/

@[expose] public section

namespace Collatz

/-- One accelerated step is one or two Collatz steps. -/
lemma kstepT_iter (x : ℕ) : ∃ j, 1 ≤ j ∧ step^[j] x = kstepT x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact ⟨1, le_rfl, by simp [kstepT, step_even h, h]⟩
  · refine ⟨2, by norm_num, ?_⟩
    have h2 : (3 * x + 1) % 2 = 0 := by omega
    simp [kstepT, h, step_odd h, step_even h2]

lemma kdesc_spec {n0 : ℕ} :
    ∀ {fuel x : ℕ}, kdesc n0 fuel x = true → ∃ j, 1 ≤ j ∧ step^[j] x < n0
  | 0, x, h => by
    have : kdesc n0 0 x = false := rfl
    simp [this] at h
  | f + 1, x, h => by
    have e : kdesc n0 (f + 1) x = ((kstepT x).blt n0 || kdesc n0 f (kstepT x)) := rfl
    rw [e, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨j0, hj0, he0⟩ := kstepT_iter x
    rcases h with h | h
    · exact ⟨j0, hj0, he0 ▸ h⟩
    · obtain ⟨j, hj, he⟩ := kdesc_spec h
      exact ⟨j + j0, by omega, by rw [Function.iterate_add_apply, he0]; exact he⟩

lemma kall_spec {f : ℕ → Bool} : ∀ {n : ℕ}, kall f n = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have e : kall f (n + 1) = (f n && kall f n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact kall_spec h.2 i hi
    · exact h.1

theorem descends_of_resCheck {k M fuel : ℕ} (h : ∀ r < 2 ^ k, resCheck k M fuel r = true) :
    ∀ n, 2 ≤ n → n < 2 ^ k * M → Descends n := by
  intro n hn2 hnN
  have hK : 0 < 2 ^ k := by positivity
  set r := n % 2 ^ k with hr
  set m := n / 2 ^ k with hm
  have hnm : 2 ^ k * m + r = n := Nat.div_add_mod n (2 ^ k)
  have hmM : m < M := (Nat.div_lt_iff_lt_mul hK).2 (by rw [mul_comm]; exact hnN)
  have hrc := h r (Nat.mod_lt _ hK)
  unfold resCheck at hrc
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hrc
  rcases hrc with ⟨hc, hsmall⟩ | hall
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · have hnr : n = r := by rw [h0, mul_zero, zero_add] at hnm; exact hnm.symm
      rcases hsmall with hs | hs
      · omega
      · rw [hnr]; exact kdesc_spec hs
    · exact descends_of_cert hc rfl
        (by have := Nat.mul_le_mul_left (2 ^ k) hpos; omega)
  · have := kall_spec hall m hmM
    rw [Bool.or_eq_true, Nat.blt_eq, hnm] at this
    rcases this with hs | hs
    · omega
    · exact kdesc_spec hs

lemma kallFrom_spec {f : ℕ → Bool} {lo len : ℕ} (h : kallFrom f lo len = true) :
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
  intro i h1 h2
  have := kall_spec h (i - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

lemma kallFrom_append {f : ℕ → Bool} {lo l1 l2 : ℕ} (h1 : kallFrom f lo l1 = true)
    (h2 : kallFrom f (lo + l1) l2 = true) : kallFrom f lo (l1 + l2) = true := by
  have s1 := kallFrom_spec h1
  have s2 := kallFrom_spec h2
  unfold kallFrom
  suffices ∀ n, n ≤ l1 + l2 → kall (fun i => f (lo + i)) n = true from this _ le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have e : kall (fun i => f (lo + i)) (n + 1) = (f (lo + n) && kall (fun i => f (lo + i)) n) :=
      rfl
    rw [e, Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rcases Nat.lt_or_ge n l1 with h | h
    · exact s1 _ (by omega) (by omega)
    · exact s2 _ (by omega) (by omega)

lemma kall_of_kallFrom {f : ℕ → Bool} {n : ℕ} (h : kallFrom f 0 n = true) :
    ∀ i < n, f i = true := fun i hi => kallFrom_spec h i (Nat.zero_le _) (by omega)

lemma kall_of_kallFrom_zero {f : ℕ → Bool} {n : ℕ} (h : kallFrom f 0 n = true) :
    kall f n = true := by
  simpa [kallFrom] using h

end Collatz
