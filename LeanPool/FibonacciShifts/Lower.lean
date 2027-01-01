/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Separation

/-!
# Cuts forced by equal machine states

A common zero extension handles prefixes in different phases. In each phase the
inverse branches force agreement at every cut in the two orbits.
-/

@[expose] public section

namespace FibShift
noncomputable section

/-- The finite set visited by iterating T until zero, including both endpoints. -/
def orbit : ℕ → Finset ℕ
| 0 => {0}
| i + 1 => insert (i + 1) (orbit (T (i + 1)))
termination_by i => i
decreasing_by exact drop _ (by omega)

/-- Cut indices for shift m + 1. -/
def cuts (m : ℕ) := orbit m ∪ orbit (m + 1)

lemma mem0 (i : ℕ) : 0 ∈ orbit i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [orbit]
    | succ i => rw [orbit]; exact Finset.mem_insert_of_mem (ih _ (drop _ (by omega)))

lemma mem_self (i : ℕ) : i ∈ orbit i := by
  cases i <;> simp [orbit]

lemma posT (i : ℕ) (p : 2 ≤ i) : 0 < T i := by
  have a : (2 : ℝ) ≤ i := by exact_mod_cast p
  have h : (1 : ℝ) ≤ (i : ℝ) * B := by linarith [b2, mul_le_mul_of_nonneg_right a bp.le]
  exact Nat.le_floor (by simpa using h)

lemma mem1 (i : ℕ) (p : 0 < i) : 1 ∈ orbit i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i = 1
    · subst i; exact mem_self _
    obtain _ | i := i
    · omega
    rw [orbit]; exact Finset.mem_insert_of_mem (ih _ (drop _ (by omega)) (posT _ (by omega)))

lemma cut0 (m : ℕ) : 0 ∈ cuts m := Finset.mem_union_left _ (mem0 m)

lemma cut1 (m : ℕ) : 1 ∈ cuts m := Finset.mem_union_right _ (mem1 _ (by omega))

lemma cOne : cut 1 = B + B - 1 := by
  have u : T 2 = 1 := by have := posT 2 le_rfl; have := drop 2 (by decide); omega
  change (↑(1 : ℕ) + 1 : ℝ) * B - T 2 = _
  rw [u]; push_cast; ring

variable {m n : ℕ} {A : Machine n}

lemma extendRun {u v : Word} {b : Bool} (e : run A u = run A v) :
    run A (b :: u) = run A (b :: v) := by rw [run, run, e]

lemma stepSame {u v : Word} {b : Bool} (h : OK (b :: u)) (k : OK (b :: v)) :
    Same (b :: u) (b :: v) 0 := by
  unfold Same; rw [base, ← phase0 h, ← phase0 k]; rfl

lemma sees (a : Computes A (m + 1)) {u v : Word} (h : OK u) (k : OK v)
    (e : run A u = run A v) (d : Near u v) : Same u v m ∧ Same u v (m + 1) := by
  obtain ⟨p, f, s⟩ := a u h
  obtain ⟨q, g, t⟩ := a v k
  rw [f, g] at e
  cases e
  exact ends u v m d (s.symm.trans t)

/-- Equal states on nearby legal prefixes in the same phase force agreement at i. -/
def Forced (A : Machine n) (i : ℕ) : Prop :=
  ∀ u v, OK u → OK v → run A u = run A v → Same u v 0 → Near u v → Same u v i

lemma pull {i : ℕ} (p : 0 < i) (f : Forced A i)
    {u v : Word} (h : OK u) (k : OK v) (e : run A u = run A v) (s : Same u v 0) :
    Same u v (T i) := by
  by_contra z
  obtain ⟨b, l, r, t⟩ := propagate p s h k z
  exact t (f _ _ l r (extendRun e) (stepSame l r) (shrinks l r s))

lemma down (i : ℕ) (f : Forced A i) : ∀ j ∈ orbit i, Forced A j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simpa [orbit] using f
    | succ i =>
      rw [orbit]
      intro j p
      rcases Finset.mem_insert.mp p with rfl | p
      · exact f
      exact ih _ (drop _ (by omega))
        (fun _ _ h k e s _ => pull (i := i + 1) (by omega) f h k e s) _ p

lemma oneForced (a : Computes A (m + 1)) (hm : 1 ≤ m)
    {u v : Word} (h : OK u) (k : OK v) (e : run A u = run A v) (s : Same u v 0) :
    Same u v 1 := by
  have two (i : ℕ) (hi : 2 ≤ i) (f : Forced A i) : ∃ j, 0 < j ∧ T j = 1 ∧ Forced A j := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have u := posT i hi
      by_cases w : T i = 1
      · exact ⟨i, by omega, w, f⟩
      exact ih _ (drop _ (by omega)) (by omega)
        (fun _ _ p q t r _ => pull (i := i) (by omega) f p q t r)
  obtain ⟨j, l, r, t⟩ := two (m + 1) (by omega) (fun _ _ h k e _ d => (sees a h k e d).2)
  rw [← r]; exact pull l t h k e s

lemma allForced (a : Computes A (m + 1)) (hm : 1 ≤ m)
    {u v : Word} (h : OK u) (k : OK v) (e : run A u = run A v) :
    ∀ j ∈ cuts m, Same u v j := by
  have p : OK (false :: u) := ⟨h, by simp⟩
  have q : OK (false :: v) := ⟨k, by simp⟩
  have s := oneForced a hm p q (extendRun e) (stepSame p q)
  have z : Same u v 0 := by
    unfold Same at s ⊢
    rw [base]
    rw [child p, child q, H0, H0, cOne] at s
    have aux (i : ℕ) : B * (1 - x i) < B + B - 1 ↔ ¬ x i < B := by
      rcases lt_or_gt_of_ne (show x i ≠ B by rw [← base]; exact avoid _ _) with t | t
      · have := mul_lt_mul_of_pos_left t bp; constructor <;> intro <;>
          first | contradiction | linarith [bs]
      · have := mul_lt_mul_of_pos_left t bp; constructor <;> intro <;> linarith [bs]
    rw [aux, aux] at s; exact not_iff_not.mp s
  have t := oneForced a hm h k e z
  have d : Near u v := by
    have eu := avoid (value u) 1; have ev := avoid (value v) 1
    have eu' := avoid (value u) 0; have ev' := avoid (value v) 0
    have ru := rangeX (value u); have rv := rangeX (value v)
    have zz := z; unfold Same at zz t
    rw [base] at zz eu' ev'
    rw [cOne] at t eu ev
    have l : B + B - 1 < 1 - B := by nlinarith [bs, bp, bu]
    rcases lt_or_gt_of_ne eu with u1 | u1
    · have := t.mp u1; constructor <;> linarith
    · have v1 := lt_of_le_of_ne (not_lt.mp (mt t.mpr u1.not_gt)) ev.symm
      rcases lt_or_gt_of_ne eu' with u2 | u2
      · have := zz.mp u2; constructor <;> linarith
      · have := lt_of_le_of_ne (not_lt.mp (mt zz.mpr u2.not_gt)) ev'.symm
        constructor <;> linarith
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact down m (fun _ _ h k e _ d => (sees a h k e d).1) j hj u v h k e z d
  · exact down (m + 1) (fun _ _ h k e _ d => (sees a h k e d).2) j hj u v h k e z d

end
end FibShift
