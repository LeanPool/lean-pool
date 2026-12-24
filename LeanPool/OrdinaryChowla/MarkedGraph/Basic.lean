/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Marks
public import LeanPool.OrdinaryChowla.Law.Quadratic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite scales and separated intervals for the marked graph -/

@[expose] public section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace Chowla.MarkedGraph
open Chowla.Levels.Band

/-- Coordinates for the labelled graph. -/
def position (h x : ℕ) : ℝ := (x : ℝ) / (100 * h)
/-- Normalized position of the left endpoint of the dyadic range. -/
def height (X h : ℕ) : ℝ := position h X
/-- Block length on the cofactor scale. -/
def width (h : ℕ) (Q : ℝ) : ℝ := h / Q
/-- Upper endpoint for the cofactor sum. -/
def length (X : ℕ) (Q : ℝ) : ℕ := ⌈3 * X / Q⌉₊
/-- Integral step of one eighth the rescaled block length. -/
def step (h : ℕ) (Q : ℝ) : ℕ := ⌊(h : ℝ) / (8 * Q)⌋₊

/-- Conditions relating the outer prime scale, the block length and the dyadic range. -/
structure Scale (X h : ℕ) (Q : ℝ) : Prop where
  pos : 0 < h
  one : 1 ≤ Q
  long : 8 * Q ≤ h
  small : Q ≤ height X h

/-- Disjoint inner and outer prime sets with the outer primes in the specified band. -/
structure Primes (P U : Finset ℕ) (Q : ℝ) : Prop where
  inner : ∀ p ∈ P, p.Prime
  outer : ∀ q ∈ U, q.Prime
  disjoint : Disjoint P U
  band : ∀ q ∈ U, Q ≤ q ∧ (q : ℝ) ≤ 2 * Q
  nonempty : U.Nonempty

/-- The word vanishes outside the block beginning at `x` of length `h`. -/
def Supported (x h : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a n ≠ 0 → x ≤ n ∧ n < x + h

/-- Every value of the test has norm at most one. -/
def UnitTest (a : ℕ → ℂ) : Prop := ∀ n, ‖a n‖ ≤ 1

/-- Block starts lie in the dyadic range and are separated by at least one hundred block
lengths. -/
structure Blocks {ι : Type*} (X h : ℕ) (z : ι → ℕ) : Prop where
  extent : ∀ i, X ≤ z i ∧ z i < 2 * X
  sep : ∀ i j, i ≠ j → z i + 100 * h ≤ z j ∨ z j + 100 * h ≤ z i

/-- Marked correlation sum on the block with initial point `x`. -/
def score (P U : Finset ℕ) (j h x : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Ico x (x + h), (F P (mark U) j n : ℂ) * f n

/-- Product of the normalized inner count and the outer prime mark. -/
def weight (P U : Finset ℕ) (j n : ℕ) : ℝ := ν P j n * mark U n

/-- Total marked weight of a block. -/
def blockMass (P U : Finset ℕ) (j h x : ℕ) : ℝ :=
  ∑ n ∈ Ico x (x + h), weight P U j n

variable {ι : Type*} {X h : ℕ} {Q : ℝ} {P U : Finset ℕ}

namespace Scale
variable (a : Scale X h Q)
include a

theorem hpos : 0 < (h : ℝ) := by exact_mod_cast a.pos
theorem qpos : 0 < Q := zero_lt_one.trans_le a.one
theorem wide : 1 ≤ width h Q := (one_le_div a.qpos).mpr (by linarith only [a.long, a.one])
theorem ypos : 0 < height X h := a.qpos.trans_le a.small

theorem qh : Q * (100 * h) ≤ X := (le_div_iff₀ (by have := a.hpos; positivity)).mp a.small
theorem hx : 100 * h ≤ X := by
  have h₁ : (100 : ℝ) * h ≤ X := (le_mul_of_one_le_left (by positivity) a.one).trans a.qh
  exact_mod_cast h₁
theorem xpos : 0 < X := (Nat.mul_pos (by decide) a.pos).trans_le a.hx
theorem qx : Q ≤ X := (le_mul_of_one_le_right a.qpos.le (by
  have h₁ : 1 ≤ (h : ℝ) := by exact_mod_cast a.pos
  linarith only [h₁])).trans a.qh

theorem step_pos : 0 < step h Q := Nat.floor_pos.mpr
  ((one_le_div (by have := a.qpos; positivity)).mpr a.long)
theorem step_le : (step h Q : ℝ) * (8 * Q) ≤ h := by
  have := a.qpos
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem length_lo : 3 * X ≤ Q * length X Q := by
  rw [mul_comm Q]
  exact (div_le_iff₀ a.qpos).mp (Nat.le_ceil _)
theorem length_hi : Q * length X Q ≤ 4 * X := by
  have hp := a.qpos
  have h₁ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 * X / Q by positivity)
  have h₂ := mul_lt_mul_of_pos_right h₁ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne'] at h₂
  unfold length
  linarith only [h₂, a.qx]
theorem length_pos : 0 < length X Q := by
  have h₁ := a.qpos
  have h₂ := a.xpos
  exact Nat.ceil_pos.mpr (by positivity)

theorem y_width : 100 * height X h * width h Q = X / Q := by
  have := a.hpos
  unfold height position width
  field_simp

end Scale

theorem Primes.mass_pos (a : Primes P U Q) : 0 < mass U := Levels.Band.mass_pos a.outer a.nonempty
theorem Primes.mass_lo (a : Primes P U Q) (hQ : 0 < Q) :
    (U.card : ℝ) ≤ 2 * Q * mass U := by
  rw [mass, mul_sum]
  apply le_trans (b := ∑ _ ∈ U, (1 : ℝ)) (by simp)
  apply sum_le_sum
  intro q hq
  have h₁ := a.band _ hq
  have h₂ := hQ.trans_le h₁.1
  rw [← mul_div_assoc, mul_one]
  exact (one_le_div h₂).mpr h₁.2

end Chowla.MarkedGraph
