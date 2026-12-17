/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ScaleFactor

/-!
# Evaluation on canonical states

Expose the natural numbers in each key before querying the previous
table. The kernel can then reuse reductions for repeated states, including
those reached by different sequences of cuts and joins. States of lower
order use the result from the earlier table.
-/

public section

namespace Lieb.Tableau
namespace Machine

open Equiv LiebAll.Cycles

variable {n H t l : ℕ} {p : Nat.Partition n} {z : ℂ} {v : Table} {u : Input}

/-- Evaluates a function at a natural index through a kernel-friendly case split. -/
@[expose] def withNat {α : Type} (i : ℕ) (f : ℕ → α) : α := Nat.casesOn (i+1) (f 0) f

/-- Evaluates a function at a list after forcing its natural-number entries. -/
@[expose] def withList {α : Type} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | x :: xs, f => withNat x fun m => withList xs fun ys => f (m :: ys)

theorem withList_eq {α : Type} (xs : List ℕ) (f : List ℕ → α) : withList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (fun ys => f (x :: ys))

/-- Indexes the coefficient table by sorted cycle lengths and evaluated natural indices. -/
@[expose] def canonical (v : Table) : Table := fun r q d =>
  withNat r fun i => withNat d fun j => withList (q.insertionSort (· ≤ ·)) fun a => v i a j

theorem canonical_eq (v : Table) : canonical v = sorted v := by
  funext r q d
  change withList _ (fun a => v r a d) = v r (q.mergeSort (fun a b => decide (a ≤ b))) d
  rw [withList_eq, List.mergeSort_eq_insertionSort]

/-- Keeps entries below support t and computes the new layer using the recurrence. -/
@[expose] def extend (u : Input) (t : ℕ) (v : Table) : Table := fun r q d =>
  if r + q.sum < t then v r q d else step u v r q d

/-- Iterates the interval recurrence to build the coefficient table through a support cutoff. -/
@[expose] def run (u : Input) : ℕ → Table
  | 0 => fun _ _ _ => (Box.zero, Box.zero)
  | t+1 => canonical (extend u t (run u t))

theorem Admissible.run (hu : Admissible u p z H) (t : ℕ) : Sound p z H t (run u t) := by
  induction t with
  | zero => intro _ _ _ _ _ _ _ ht; omega
  | succ t ih =>
    rw [Machine.run, canonical_eq]
    apply Sound.sorted
    intro i xs cs d h hb hd ht
    by_cases h' : xs.length + cs.flatten.length < t
    · simpa only [Encloses, extend, lengths_sum, ite_eq_left h'] using ih i xs cs d h hb hd h'
    · simpa only [Encloses, extend, lengths_sum, ite_eq_right h'] using hu.step ih i xs cs d h hb
        hd ht

/-- A rational majorant for the absolute normalized character. -/
@[expose] def bound (m : ℕ) (v : Table) : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | r :: q => factor m (r+q.sum) (q.length+1) (v (r-1) q 0).1.magnitude

theorem bound_pos (hm : 0 < n) (q : List ℕ) (hq : q.sum ≤ n) :
    0 < (bound n v q).2 := by
  cases q with
  | nil => exact Nat.one_pos
  | cons r q => exact factor_pos hm (by simpa using hq : r+q.sum ≤ n) _ _

theorem bound_sound (hv : Sound p (invRoot n) H H v) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hl : l ≤ H) (hlm : l ≤ m) (σ : Perm (Fin l)) (q : List ℕ)
    (hq : q.sum = l) (hb : ∀ a ∈ q, 2 ≤ a) (ht : σ.cycleType = (q : Multiset ℕ)) :
    charNorm p (hlm.trans hmn) σ ≤ ratio (bound m v q) := by
  obtain ⟨cs, he, hn, hc, hσ⟩ := representative p (hlm.trans hmn) σ q hq hb ht
  have hsum : cs.flatten.length = l := by rw [← lengths_sum, he, hq]
  have hk : cs.length = q.length := by rw [← he, lengths, List.length_map]
  have hkl : q.length ≤ l := by
    rw [← hq]
    clear ht he hsum hk hq
    induction q with
    | nil => simp
    | cons r q ih =>
      have h₁ := hb r (by simp)
      have h₂ := ih (fun _ h => hb _ (List.mem_cons_of_mem _ h))
      rw [List.length_cons, List.sum_cons]
      omega
  rw [charNorm, hσ]
  cases q with
  | nil =>
    have he' : cs = [] := by simpa [lengths] using he
    simp [he', bound, ratio, div_self (spechtChar_one_ne_zero' p)]
  | cons r q =>
    have hv' := hv.unmarked hn hc (hsum.trans_le hl) (hsum.trans_le hl) he
    have h := char_le_factor p hm hmn cs hsum hk hkl hlm _ hv'
    simpa only [bound, List.length_cons, ← hq, List.sum_cons] using h

end Machine

end Lieb.Tableau
