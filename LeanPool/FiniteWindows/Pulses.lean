/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FiniteWindows.Dictionary

/-!
# Isolating every signed offset with single pulses

A two-color table with a full interval of singleton offsets.
-/

@[expose] public section

namespace DiscreteTheory.Rows

universe u

variable {M : Type u}

/-- A binary signal with a single marked position. -/
def pulse (p j : Int) : Bool := decide (j = p)

/-- Adjoin one blank row to a family of pulses. -/
def signals (P : M → Int) : Option M → Int → Bool
  | none => fun _ => false
  | some a => pulse (P a)

theorem place {P : M → Int} {Q d y : Int} {a b : M}
    (dl : -Q < d) (du : d < Q) (e : Q + d + P a = y)
    (spot : y = P b ∨ y = Q + P b ∨ y = Q + Q + P b)
    (al : 0 ≤ P a) (au : P a < Q) (bl : 0 ≤ P b) (bu : P b < Q) :
    isolated (signals P) Q d := by
  have z : start Q 0 = 0 := by simp [start]
  have o : start Q 1 = Q := by simp [start]
  have t : start Q 2 = Q + Q := by rw [next_start, o]
  refine ⟨1, pulse (P a), pulse y, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have e : i = 0 := by omega
    subst i
    exact ⟨some a, fun j _ _ => by simp [row, signals, z]⟩
  · intro i hi
    have place : y = start Q i + P b ∨ (∀ j : Int, 0 ≤ j → j < Q → start Q i + j ≠ y) := by
      by_cases ok : y = start Q i + P b
      · exact .inl ok
      right
      intro j jl ju
      have e' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases e' with rfl | rfl | rfl <;> rcases spot with a' | a' | a' <;> omega
    rcases place with f | f
    · refine ⟨some b, ?_⟩
      intro j l r
      simp [row, pulse, signals, f]
    · refine ⟨none, ?_⟩
      intro j l r
      simp [row, pulse, signals, f j l r]
  · intro r
    constructor
    · rintro ⟨_, _, v⟩
      specialize v (P a) al (by omega)
      simp [pulse] at v
      omega
    · intro eq
      refine ⟨by omega, by omega, ?_⟩
      intro j _ _
      have h : j = P a ↔ Q + r + j = y := by omega
      simp only [pulse, h]

/-- Every residue modulo Q occurs as the difference of two valid pulse positions. -/
def covers (Q : Int) (P : M → Int) : Prop :=
  (∀ a, 0 ≤ P a ∧ P a < Q) ∧
    ∀ r : Int, 0 ≤ r → r < Q → ∃ a b : M, P b - P a = r ∨ P b - P a = r - Q

/-- Pulses at a cyclic difference cover, with a blank row, realize all offsets. -/
theorem cyclic_pulses (Q : Int) (P : M → Int) (ok : covers Q P)
    (d : Int) (dl : -Q < d) (du : d < Q) : isolated (signals P) Q d := by
  obtain ⟨a, b, h⟩ := ok.2 (if 0 ≤ d then d else d + Q) (by split <;> omega) (by split <;> omega)
  refine place (a := a) (b := b) dl du rfl ?_ (ok.1 a).1 (ok.1 a).2 (ok.1 b).1 (ok.1 b).2
  split at h <;> omega

/-- Pulse positions from zero through b − 1 and multiples of b from b through b². -/
def grid (b : Nat) : Fin b × Bool → Int :=
  fun z => if z.2 then (b : Int) * ((z.1.val : Int) + 1) else (z.1.val : Int)

theorem positive_gap {b : Nat} (pos : 0 < b) {d : Int}
    (l : 0 < d) (u : d ≤ (b : Int) * b) :
    ∃ a c : Fin b × Bool, grid b c - grid b a = d := by
  have p : 0 < (b : Int) := by omega
  let x := d - 1
  let s : Int := b
  have lo : 0 ≤ x := by unfold x; omega
  have dr := Int.emod_nonneg x (show s ≠ 0 from Int.ne_of_gt p)
  have db := Int.emod_lt_of_pos x p
  have low := Int.ediv_nonneg lo (Int.le_of_lt p)
  have up : x / s < s := (Int.ediv_lt_iff_lt_mul p).mpr (by unfold x s; omega)
  let j : Fin b := ⟨(x / s).toNat, by unfold s at *; omega⟩
  let i : Fin b := ⟨(s - 1 - x % s).toNat, by unfold s at *; omega⟩
  refine ⟨(i, false), (j, true), ?_⟩
  change s * ((j.val : Int) + 1) - (i.val : Int) = d
  have je : (j.val : Int) = x / s := by unfold j s at *; simp; omega
  have ie : (i.val : Int) = s - 1 - x % s := by unfold i s at *; simp; omega
  rw [ie, je, Int.mul_add, Int.mul_one]
  have dx := Int.emod_add_mul_ediv x s
  unfold x at *
  omega

/-- Row width 2b² + 1 of the pulse table. -/
def size (b : Nat) := (b : Int) * b + (b : Int) * b + 1

theorem grid_cover (b : Nat) (h : 0 < b) : covers (size b) (grid b) := by
  have p : 0 < (b : Int) := by omega
  have low := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ b by omega) (Int.le_of_lt p)
  rw [Int.mul_one] at low
  constructor
  · rintro ⟨i, t⟩
    have bound : (i.val : Int) + 1 ≤ b := by omega
    have high := Int.mul_le_mul_of_nonneg_left bound (Int.le_of_lt p)
    have lower := Int.mul_nonneg (Int.le_of_lt p) (show 0 ≤ (i.val : Int) + 1 by omega)
    unfold size grid
    cases t <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  intro r l u
  unfold size at *
  by_cases z : r = 0
  · exact ⟨(⟨0, h⟩, false), (⟨0, h⟩, false), Or.inl (by omega)⟩
  by_cases lo : r ≤ (b : Int) * b
  · obtain ⟨a, c, e⟩ := positive_gap h (by omega) lo
    exact ⟨a, c, Or.inl e⟩
  obtain ⟨a, c, e⟩ := positive_gap h (d := size b - r)
    (by unfold size; omega) (by unfold size; omega)
  unfold size at e
  exact ⟨c, a, Or.inr (by omega)⟩

/-- At width 2b² + 1, a binary table of 2b + 1 labels realizes every interior start. -/
theorem all_shifts (b : Nat) (h : 0 < b) :
    ∃ W : Option (Fin b × Bool) → Int → Bool,
      ∀ d : Int, -(2 * (b : Int) * b + 1) < d → d < 2 * (b : Int) * b + 1 →
        isolated W (2 * (b : Int) * b + 1) d := by
  have e : 2 * (b : Int) * b + 1 = size b := by
    unfold size
    rw [Int.two_mul, Int.add_mul]
  rw [e]
  exact ⟨signals (grid b), cyclic_pulses _ _ (grid_cover b h)⟩

end DiscreteTheory.Rows
