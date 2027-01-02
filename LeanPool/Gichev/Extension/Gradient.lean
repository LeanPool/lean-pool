/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Gaps
public import LeanPool.Gichev.Extension.Optimum

/-!
# Stationarity equations for the Niven system
-/

@[expose] public section

noncomputable section
namespace Niven
open Finset
variable {m : ℕ}

/-- Derivative of the lower gap in its root coordinate. -/
def dL (k : ℕ) (t : ℝ) (i : Fin m) : ℝ := if i.val < k then 1 else 1 - t
/-- Derivative of the middle gap in its root coordinate. -/
def dM (k : ℕ) (i : Fin m) : ℝ := if i.val < k then -1 else 1
/-- Derivative of the upper gap in its root coordinate. -/
def dR (k : ℕ) (t : ℝ) (i : Fin m) : ℝ := if i.val < k then -t else -1
/-- Slope of the pairwise separation in its first coordinate. -/
def dA (k : ℕ) (t : ℝ) (i j : Fin m) : ℝ :=
  if i < j then if i.val < k ∧ k ≤ j.val then -t else -1 else 0
/-- Slope of the pairwise separation in its second coordinate. -/
def dB (k : ℕ) (t : ℝ) (i j : Fin m) : ℝ :=
  if i < j then if i.val < k ∧ k ≤ j.val then 1 - t else 1 else 0

/-- Increase only the root coordinate indexed by `p` by `r`. -/
def step (x : Roots m) (p : Fin m) (r : ℝ) : Roots m :=
  fun i => x i + if i = p then r else 0

/-- Slopes of all gap constraints as the `p`-th root coordinate varies. -/
def slope (k : ℕ) (t : ℝ) (p : Fin m) : Rows m → ℝ
  | .inl i => if i = p then dL k t i else 0
  | .inr (.inl i) => if i = p then dM k i else 0
  | .inr (.inr (.inl i)) => if i = p then dR k t i else 0
  | .inr (.inr (.inr (i, j))) =>
     (if i = p then dA k t i j else 0) + (if j = p then dB k t i j else 0)

/-- Contribution of root `j` to the logarithmic separation derivative at root `i`. -/
def force (k : ℕ) (t : ℝ) (x : Roots m) (i j : Fin m) :=
  dA k t i j / sep k t x i j + dB k t j i / sep k t x j i

theorem affine_step (k : ℕ) (t : ℝ) (x : Roots m) (p : Fin m) (r : ℝ) (j : Rows m) :
    gaps k t (step x p r) j = gaps k t x j + r * slope k t p j := by
  rcases j with i|i|i|⟨i, j⟩ <;>
    simp only [gaps, gapLow, gapMid, gapHigh, sep, step, slope, dL, dM, dR, dA, dB] <;>
      split_ifs <;> ring

theorem stat {k a b : ℕ} {ha : 0 < a} {hb : 0 < b} {t : ℝ} {x : Roots m}
    (h : (system m k a b ha hb).Best t x) (p : Fin m) :
    a * (dL k t p / gapLow k t x p) + dM k p / gapMid k x p +
      b * (dR k t p / gapHigh k t x p) + 4 * (∑ j, force k t x p j) = 0 := by
  have hh : ∑ j : Rows m, (weight a b j : ℝ) * (slope k t p j / gaps k t x j) = 0 :=
    h.stationary (step x p) (slope k t p) (affine_step k t x p)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at hh
  simp only [slope, weight, gaps, Nat.cast_one, one_mul, Nat.cast_ofNat, add_div,
    ite_div, zero_div, mul_ite, mul_zero, mul_add, sum_add_distrib] at hh
  have reindex : (∑ i, ∑ j, if i = p then 4 * (dA k t i j / sep k t x i j) else 0) =
      ∑ j, 4 * (dA k t p j / sep k t x p j) := by
    rw [sum_comm]
    simp
  rw [reindex] at hh
  simp only [sum_ite_eq', mem_univ, ite_true] at hh
  unfold force
  rw [sum_add_distrib, mul_add, mul_sum, mul_sum]
  linarith only [hh]
end Niven
end
