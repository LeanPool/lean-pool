/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.LayerBound
public import LeanPool.DBonacciShifts.MultiCut

/-!
# State lower bounds for padded inputs

Pointwise lower bounds for partial MSD machines of every order d ≥ 2.
-/

@[expose] public section

namespace Multinacci
open Finset

variable {d s n : ℕ} (m : Machine n)

/-- The optional state reached after reading a prefix from the start. -/
def reach (p : List Bool) := run m (some m.start) p

theorem run_join (q : Option (Fin n)) (p u : List Bool) :
    run m q (p ++ u) = run m (run m q p) u := by
  induction p generalizing q with
  | nil => rfl
  | cons bit p ih => exact ih _

theorem residual (ok : ∀ w, observe m w = shiftedBy d s w) (p u : List Bool) :
    response m (reach m p) u = shiftedBy d s (p ++ u) := by
  rw [← ok, observe, run_join]
  rfl

theorem defined (hd : 2 ≤ d) (i : ℕ) : letterAt d i ≠ none := by
  have h : i < (block d (i + 1) 0).length := by have := grow hd (i + 1); omega
  simp [letterAt, List.getElem?_eq_getElem h]

theorem zeros (j : ℕ) : legal d 0 (List.replicate j false) = true := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ]; exact ih

theorem phases (hd : 2 ≤ d) (ok : ∀ w, observe m w = shiftedBy d s w) (k : ℕ) :
    d + 1 ≤ (layer m k).card := by
  classical
  let p := fun i : Fin (d + 1) => List.replicate i.val true
  let q := fun i => signatureAt m k (reach m (p i))
  have apart (i j : Fin (d + 1)) (lt : i.val < j.val) : q i ≠ q j := by
    let v := List.replicate (d - j.val) true ++ false :: List.replicate k false
    have long : k ≤ v.length := by simp only [v, List.length_append,
      List.length_replicate, List.length_cons]; omega
    have leg (r : Fin (d + 1)) :
        legal d 0 (p r ++ v) = if r.val + (d - j.val) < d then true else false := by
      unfold p v
      rw [← List.append_assoc, List.replicate_append_replicate,
        legal_prefix _ _ (by omega), Nat.zero_add, zeros]
    intro eq
    have h := congrFun eq v
    have left := leg i
    have right := leg j
    rw [ite_eq_left (by omega)] at left
    rw [ite_eq_right (by omega)] at right
    simp only [q, signatureAt, restrictTo, ite_eq_left long, residual m ok, shiftedBy,
      left, right, Bool.false_eq_true, ↓reduceIte] at h
    exact defined hd _ h
  have inj : Function.Injective q := by
    intro i j h
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (apart i j lt h)
    · exact Fin.ext eq
    exact False.elim (apart j i gt h.symm)
  have sub : univ.image q ⊆ layer m k := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact at_layer m k _
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using card_le_card sub

theorem interval (hd : 2 ≤ d) {k : ℕ} (lo : cut d k < s) (hi : s ≤ cut d (k + 1))
    (ok : ∀ w, observe m w = shiftedBy d s w) : d + (d - 1) * (k + 1) ≤ n := by
  obtain ⟨u, rfl, diff, same⟩ := last_split hd s k lo hi
  have h := many m hd u (fun x => reach m (access x.val))
    (by simpa only [residual m ok] using diff)
    (by simpa only [residual m ok] using same)
  have := phases m hd ok (u.length + 1)
  have := at_zero m
  omega

theorem bracket (d : ℕ) (h : 0 < s) :
    ∃ j, cut d j < s ∧ s ≤ cut d (j + 1) := by
  have aux (k : ℕ) (hk : s ≤ cut d k) : ∃ j, cut d j < s ∧ s ≤ cut d (j + 1) := by
    induction k with
    | zero => simp [cut] at hk; omega
    | succ k ih =>
      by_cases lo : cut d k < s
      · exact ⟨k, lo, hk⟩
      exact ih (by omega)
  exact aux s (cut_ge d s)

theorem lower (d s k : ℕ) (hd : 2 ≤ d) (h : cut d k < s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) : d + (d - 1) * (k + 1) ≤ n := by
  obtain ⟨j, lo, hi⟩ := bracket d (s := s) (by omega)
  have bound := interval m hd lo hi ok
  have le : k ≤ j := by
    by_cases lt : j + 1 ≤ k
    · have := cut_mono (d := d) lt
      omega
    omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (d - 1) (Nat.succ_le_succ le)) d).trans bound

theorem logarithmic (d s k : ℕ) (hd : 2 ≤ d) (h : 2 ^ k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy d s w) : d + (d - 1) * (k + 1) ≤ n :=
  lower d s k hd (Nat.lt_of_lt_of_le (cut_pow d k) h) n m ok

theorem fibonacci (s k : ℕ) (h : 2 ^ k ≤ s) (n : ℕ) (m : Machine n)
    (ok : ∀ w, observe m w = shiftedBy 2 s w) : k + 3 ≤ n := by
  have := logarithmic 2 s k (by decide) h n m ok
  omega

theorem fibonacci_word : (block 2 0 0 = [0]) ∧ (block 2 1 0 = [0, 1]) ∧
    ∀ k, block 2 (k + 2) 0 = block 2 (k + 1) 0 ++ block 2 k 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro k
  simp [block, subst]

theorem fibonacci_weights : weight 2 0 = 1 ∧ weight 2 1 = 2 ∧
    ∀ k, weight 2 (k + 2) = weight 2 (k + 1) + weight 2 k := by
  refine ⟨rfl, rfl, ?_⟩
  intro k
  simp only [weight, fibonacci_word.2.2 k, List.length_append]

end Multinacci
