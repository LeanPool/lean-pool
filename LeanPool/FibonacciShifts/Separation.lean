/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.Rotation

/-!
# Common legal continuations

Pulling a cut back through an inverse digit preserves a distinction. The digit
must be legal for both prefixes, even when the machine ignores illegal inputs.
-/

@[expose] public section

namespace FibShift
open Nat
noncomputable section

lemma carry (i m : ℕ) :
    T (i + 1 + (m + 1)) = T (i + 1) + T (m + 1) + if x i < cut m then 1 else 0 := by
  have a := rangeX i
  have b := rangeC m
  split
  · rename_i e
    apply floor_of <;> unfold x cut at * <;> push_cast <;> linarith
  · rename_i e
    have u := lt_of_le_of_ne (not_lt.mp e) (avoid i m).symm
    apply floor_of <;> unfold x cut at * <;> push_cast <;> linarith

lemma output (i m : ℕ) : bit (i + (m + 1)) ↔
    T (m + 1 + 1) + (if x i < cut (m + 1) then 1 else 0) =
    T (m + 1) + (if x i < cut m then 1 else 0) := by
  have step (j : ℕ) : bit j ↔ T (j + 1 + 1) = T (j + 1) := by
    rw [bit_iff]; constructor
    · intro h; apply floor_of
      · push_cast; have l := tl (j + 1); push_cast at l; linarith [bp]
      · unfold x cut at h; push_cast; linarith
    · intro e
      have h := tu (j + 1 + 1)
      rw [e] at h; push_cast at h; unfold x cut; linarith
  rw [step, show i + (m + 1) + 1 = i + 1 + (m + 1) by omega,
      show i + 1 + (m + 1) + 1 = i + 1 + (m + 1 + 1) by omega, carry i (m + 1), carry i m]
  omega

/-- The two coordinates lie on the same side of the indicated cut. -/
def Same (u v : Word) (m : ℕ) := x (value u) < cut m ↔ x (value v) < cut m

/-- The coordinates differ by less than one minus the rotation parameter. -/
def Near (u v : Word) :=
  x (value u) - x (value v) < 1 - B ∧ x (value v) - x (value u) < 1 - B

lemma ends (u v : Word) (m : ℕ) (d : Near u v)
    (e : bit (value u + (m + 1)) ↔ bit (value v + (m + 1))) : Same u v m ∧ Same u v (m + 1) := by
  rw [output, output] at e
  have i := gap m
  have j : T (m + 1 + 1) = T (m + 1) ∨ T (m + 1 + 1) = T (m + 1) + 1 := by
    unfold cut at i; push_cast at i
    rcases i with i | i
    · left; exact_mod_cast (show (T (m + 1 + 1) : ℝ) = T (m + 1) by linarith)
    · right; exact_mod_cast (show (T (m + 1 + 1) : ℝ) = T (m + 1) + 1 by linarith)
  unfold Near at d
  have combos : (cut (m + 1) = cut m + B ∧ T (m + 1 + 1) = T (m + 1)) ∨
      (cut (m + 1) = cut m + B - 1 ∧ T (m + 1 + 1) = T (m + 1) + 1) := by
    unfold cut; push_cast; rcases j with z | z
    · left; rw [z]; exact ⟨by ring, rfl⟩
    · right; rw [z]; push_cast; exact ⟨by ring, rfl⟩
  unfold Same
  split_ifs at e <;> first
    | (constructor <;> (constructor <;> intro <;> first | assumption | contradiction))
    | (rcases combos with ⟨a, b⟩ | ⟨a, b⟩ <;> exfalso <;> first | omega | linarith [b2])

lemma phase0 {w : Word} (h : OK w) : last w = false ↔ x (value w) < B := by
  rw [coord h]
  refine ⟨(rangeR w h).2.2.1, fun a => ?_⟩
  cases e : last w
  · rfl
  · exact (not_lt_of_ge a.le ((rangeR w h).2.2.2 e)).elim

lemma shrinks {u v : Word} {b : Bool} (h : OK (b :: u)) (k : OK (b :: v))
    (s : Same u v 0) : Near (b :: u) (b :: v) := by
  unfold Same at s; rw [base] at s
  have l := rangeX (value u); have r := rangeX (value v)
  have eq : x (value (b :: u)) - x (value (b :: v)) = B * (x (value v) - x (value u)) := by
    rw [child h, child k]; unfold H; ring
  have p : x (value v) - x (value u) < B ∧ x (value u) - x (value v) < B := by
    by_cases e : x (value u) < B
    · have := s.mp e; constructor <;> linarith
    · have := mt s.mpr e; constructor <;> linarith [b2]
  constructor <;> linarith [bs, mul_lt_mul_of_pos_left p.1 bp, mul_lt_mul_of_pos_left p.2 bp]

lemma propagate {u v : Word} {i : ℕ} (p : 0 < i) (s : Same u v 0)
    (h : OK u) (k : OK v) (z : ¬ Same u v (T i)) :
    ∃ b, OK (b :: u) ∧ OK (b :: v) ∧ ¬ Same (b :: u) (b :: v) i := by
  obtain ⟨b, l, e⟩ := inverse i p
  unfold Same at s z; rw [base] at s
  have legal : b = true → x (value u) < B := by
    intro t; by_contra! m
    have n := mt s.mpr (not_lt.mpr m)
    have r := l t
    exact z ⟨fun a => by linarith, fun a => by linarith⟩
  have hu : OK (b :: u) := ⟨h, fun t => (phase0 h).mpr (legal t)⟩
  have hv : OK (b :: v) := ⟨k, fun t => (phase0 k).mpr (s.mp (legal t))⟩
  refine ⟨b, hu, hv, fun bad => z ?_⟩
  unfold Same at bad; rw [child hu, child hv, e] at bad
  have flip (i j : ℕ) : H b (x i) < H b (cut j) ↔ ¬ x i < cut j := by
    unfold H
    have f := avoid i j
    rcases lt_or_gt_of_ne f with m | m
    · have := mul_lt_mul_of_pos_left m bp; constructor <;> intro t <;>
        first | contradiction | linarith
    · have := mul_lt_mul_of_pos_left m bp; constructor <;> intro t <;> linarith
  rw [flip, flip] at bad; exact not_iff_not.mp bad

end
end FibShift
