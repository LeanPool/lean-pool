/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Reach

/-!
# The interval machine and its lower bound

Ranks determine legal transitions and outputs. Every rank is reached, and two
distinct ranks cannot lead to the same state in a correct machine.
-/

@[expose] public section

namespace FibShift
open Finset
noncomputable section

lemma stable (m : ℕ) (i : ℕ) (p : i ∈ orbit m) : T i ∈ orbit m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [orbit] at p; simp [orbit, p, tz]
    | succ m =>
      rw [orbit] at p ⊢
      apply mem_insert_of_mem
      rcases mem_insert.mp p with rfl | p
      · exact mem_self _
      · exact ih _ (drop _ (by omega)) p

lemma congrStep {u v : Word} {b : Bool} (m : ℕ) (h : OK (b :: u)) (k : OK (b :: v))
    (s : state (cuts m) u = state (cuts m) v) :
    state (cuts m) (b :: u) = state (cuts m) (b :: v) := by
  apply (state_eq _ _ _).mpr
  intro i hi
  by_cases p : i = 0
  · subst i; exact stepSame h k
  have ht : T i ∈ cuts m := by
    rw [cuts, mem_union] at hi ⊢
    exact hi.imp (stable _ _) (stable _ _)
  have z := (state_eq _ _ _).mp s _ ht
  obtain ⟨a, l, e⟩ := inverse i (by omega)
  unfold Same at z ⊢
  by_cases r : b = a
  · subst a
    have flip (w : Word) : H b (x (value w)) < H b (cut (T i)) ↔ ¬ x (value w) < cut (T i) := by
      unfold H
      rcases lt_or_gt_of_ne (avoid (value w) (T i)) with y | y
      · have := mul_lt_mul_of_pos_left y bp; constructor <;> intro <;>
          first | contradiction | linarith
      · have := mul_lt_mul_of_pos_left y bp; constructor <;> intro <;> linarith
    rw [child h, child k, e, flip, flip]
    exact not_congr z
  obtain ⟨lo, up⟩ := rangeC (T i)
  cases b <;> cases a
  · contradiction
  · have g := mul_lt_mul_of_pos_left (l rfl) bp
    rw [H1] at e
    have w := (phase0 h).mp rfl
    have y := (phase0 k).mp rfl
    constructor <;> intro <;> linarith [bs]
  · rw [H0] at e
    have g := mul_pos bp lo
    have u1 : ¬ x (value (true :: u)) < B := mt (phase0 h).mpr (by simp [last])
    have v1 : ¬ x (value (true :: v)) < B := mt (phase0 k).mpr (by simp [last])
    constructor <;> intro <;> linarith
  · contradiction

lemma congrOut (m : ℕ) (u v : Word) (s : state (cuts m) u = state (cuts m) v) :
    bit (value u + (m + 1)) ↔ bit (value v + (m + 1)) := by
  have a := (state_eq _ _ _).mp s m (mem_union_left _ (mem_self _))
  have b := (state_eq _ _ _).mp s (m + 1) (mem_union_right _ (mem_self _))
  unfold Same at a b
  simp only [output, a, b]

/-- Every illegal input has undefined run. -/
def Rejects {n : ℕ} (A : Machine n) := ∀ w, ¬ OK w → run A w = none

lemma rejects_of {n : ℕ} {A : Machine n}
    (e : ∀ u, OK u → last u = true → run A (true :: u) = none) : Rejects A := by
  intro w
  induction w with
  | nil => intro h; exact (h trivial).elim
  | cons b u ih =>
    intro bad
    by_cases h : OK u
    · cases b
      · exact (bad ⟨h, by simp⟩).elim
      · apply e u h
        cases l : last u
        · exact (bad ⟨h, fun _ => l⟩).elim
        · rfl
    · rw [run, ih h]; rfl

theorem upper_orbit_strict (m : ℕ) :
    ∃ A : Machine ((cuts m).card + 1), Computes A (m + 1) ∧ Rejects A := by
  classical
  let S := cuts m
  choose rep ok lit using state_surj S
  · let A : Machine (S.card + 1) := {
      start := state S []
      step := fun q b => if OK (b :: rep q) then some (state S (b :: rep q)) else none
      output := fun q => decide (bit (value (rep q) + (m + 1))) }
    have trace (u : Word) (h : OK u) : run A u = some (state S u) := by
      induction u with
      | nil => rfl
      | cons b u ih =>
        have s := lit (state S u)
        have he := (state_eq S _ _).mp s 0 (cut0 m)
        unfold Same at he
        rw [base, ← phase0 (ok _), ← phase0 h.1] at he
        have f : OK (b :: rep (state S u)) := ⟨ok _, fun t => he.mpr (h.2 t)⟩
        rw [run, ih h.1]
        change (if OK (b :: rep (state S u)) then _ else _) = _
        rw [ite_eq_left f, congrStep m f h s]
    refine ⟨A, (fun u h => ⟨_, trace u h, ?_⟩), ?_⟩
    · exact (decide_eq_true_iff).trans (congrOut m _ _ (lit _))
    · apply rejects_of
      intro u hu t
      have s := lit (state S u)
      have he := (state_eq S _ _).mp s 0 (cut0 m)
      unfold Same at he
      rw [base, ← phase0 (ok _), ← phase0 hu] at he
      have no : ¬ OK (true :: rep (state S u)) :=
        fun z => Bool.false_ne_true ((he.mp (z.2 rfl)).symm.trans t)
      rw [run, trace u hu]
      change (if OK (true :: rep (state S u)) then _ else _) = _
      rw [ite_eq_right no]

theorem upper_orbit (m : ℕ) : ∃ A : Machine ((cuts m).card + 1), Computes A (m + 1) := by
  obtain ⟨A, h, _⟩ := upper_orbit_strict m
  exact ⟨A, h⟩

theorem minimum_orbit (m : ℕ) (hm : 1 ≤ m) : Exact (m + 1) ((cuts m).card + 1) := by
  classical
  let S := cuts m
  choose rep ok lit using state_surj S
  constructor
  · exact upper_orbit m
  · intro n A ha
    choose f hf _ using fun i => ha (rep i) (ok i)
    have hi : Function.Injective f := by
      intro i j h
      have eq : run A (rep i) = run A (rep j) := by rw [hf, hf, h]
      have t := (state_eq _ _ _).mpr (allForced ha hm (ok i) (ok j) eq)
      exact (lit i).symm.trans (t.trans (lit j))
    simpa [S] using Fintype.card_le_of_injective f hi

end
end FibShift
