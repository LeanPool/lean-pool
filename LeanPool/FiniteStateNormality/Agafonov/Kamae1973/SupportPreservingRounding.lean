/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Support-preserving finite rounding

A finite probability vector multiplied by an integer is rounded by flooring every
coordinate except one designated correction coordinate.  The correction receives
the remaining mass, so support inside a prescribed good set is preserved.  This is
the repaired integer-rounding step in the finite stage-painting proof of Kamae
(1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Integer counts obtained by flooring away from a designated correction coordinate
and assigning the remaining total to that coordinate. -/
noncomputable def roundedCount {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ) (u : U) : ℕ :=
  if u = uZero then
    n - ∑ v ∈ (Finset.univ.erase uZero), ⌊(n : ℝ) * κ v⌋₊
  else
    ⌊(n : ℝ) * κ u⌋₊

/-- The sum of the floored non-correction coordinates does not exceed the target
integer total. -/
private theorem roundedFloorSum_le {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ)
    (hκ0 : ∀ u, 0 ≤ κ u) (hκ1 : ∑ u, κ u = 1) :
    ∑ v ∈ (Finset.univ.erase uZero), ⌊(n : ℝ) * κ v⌋₊ ≤ n := by
  classical
  have hreal :
      (((∑ v ∈ (Finset.univ.erase uZero),
          ⌊(n : ℝ) * κ v⌋₊) : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    calc
      (∑ v ∈ (Finset.univ.erase uZero),
          (⌊(n : ℝ) * κ v⌋₊ : ℝ)) ≤
          ∑ v ∈ (Finset.univ.erase uZero), (n : ℝ) * κ v := by
        exact Finset.sum_le_sum fun v _ =>
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hκ0 v))
      _ ≤ ∑ v : U, (n : ℝ) * κ v := by
        rw [← Finset.sum_erase_add (Finset.univ)
          (fun v : U => (n : ℝ) * κ v) (Finset.mem_univ uZero)]
        exact le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg n) (hκ0 uZero))
      _ = (n : ℝ) := by
        rw [← Finset.mul_sum, hκ1, mul_one]
  exact Nat.cast_le.1 hreal

/-- The fractional error of flooring one coordinate. -/
private noncomputable def roundingError {U : Type*}
    (n : ℕ) (κ : U → ℝ) (u : U) : ℝ :=
  (n : ℝ) * κ u - (⌊(n : ℝ) * κ u⌋₊ : ℝ)

/-- Flooring a nonnegative coordinate leaves a nonnegative error. -/
private theorem roundingError_nonneg {U : Type*}
    (n : ℕ) (κ : U → ℝ) (u : U) (hκu : 0 ≤ κ u) :
    0 ≤ roundingError n κ u := by
  simpa [roundingError] using
    (Nat.zero_le_self_sub_floor
      (mul_nonneg (Nat.cast_nonneg n) hκu))

/-- Every flooring error is strictly less than one. -/
private theorem roundingError_lt_one {U : Type*}
    (n : ℕ) (κ : U → ℝ) (u : U) :
    roundingError n κ u < 1 := by
  simpa [roundingError] using
    (Nat.self_sub_floor_lt_one ((n : ℝ) * κ u))

/-- Away from the correction coordinate, the absolute count error is exactly the
fractional flooring error. -/
private theorem roundedCount_abs_error_of_ne {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ) {u : U}
    (hu : u ≠ uZero) (hκu : 0 ≤ κ u) :
    |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u| =
      roundingError n κ u := by
  have hfloor :
      (⌊(n : ℝ) * κ u⌋₊ : ℝ) ≤ (n : ℝ) * κ u :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hκu)
  simp only [roundedCount, ite_eq_right hu, roundingError]
  rw [abs_of_nonpos (sub_nonpos.mpr hfloor), neg_sub]

/-- The correction-coordinate error equals the sum of all other flooring errors. -/
private theorem roundedCount_zero_error_eq_sum {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ)
    (hκ0 : ∀ u, 0 ≤ κ u) (hκ1 : ∑ u, κ u = 1) :
    (roundedCount uZero n κ uZero : ℝ) - (n : ℝ) * κ uZero =
      ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u := by
  classical
  let s : ℕ :=
    ∑ u ∈ (Finset.univ.erase uZero), ⌊(n : ℝ) * κ u⌋₊
  have hs : s ≤ n := by
    dsimp only [s]
    exact roundedFloorSum_le uZero n κ hκ0 hκ1
  have hcastSum :
      (s : ℝ) =
        ∑ u ∈ (Finset.univ.erase uZero),
          (⌊(n : ℝ) * κ u⌋₊ : ℝ) := by
    simp only [s, Nat.cast_sum]
  have hmass :
      (∑ u ∈ (Finset.univ.erase uZero), (n : ℝ) * κ u) +
          (n : ℝ) * κ uZero = (n : ℝ) := by
    rw [Finset.sum_erase_add (Finset.univ)
      (fun u : U => (n : ℝ) * κ u) (Finset.mem_univ uZero)]
    rw [← Finset.mul_sum, hκ1, mul_one]
  have hround :
      (roundedCount uZero n κ uZero : ℝ) =
        (n : ℝ) - (s : ℝ) := by
    rw [roundedCount, ite_eq_left rfl]
    change ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ)
    exact Nat.cast_sub hs
  rw [hround]
  simp only [roundingError, Finset.sum_sub_distrib]
  rw [← hcastSum]
  linarith

/-- The rounded counts sum exactly to the prescribed integer total.  This is the
integer-conservation part of the repaired rounding step in Kamae (1973),
Theorem 3, p. 139. -/
theorem roundedCount_sum {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ)
    (hκ0 : ∀ u, 0 ≤ κ u) (hκ1 : ∑ u, κ u = 1) :
    ∑ u, roundedCount uZero n κ u = n := by
  classical
  let s : ℕ :=
    ∑ v ∈ (Finset.univ.erase uZero), ⌊(n : ℝ) * κ v⌋₊
  have hs : s ≤ n := by
    dsimp only [s]
    exact roundedFloorSum_le uZero n κ hκ0 hκ1
  have hother :
      (∑ u ∈ (Finset.univ.erase uZero),
        roundedCount uZero n κ u) = s := by
    dsimp only [s]
    apply Finset.sum_congr rfl
    intro u hu
    have hne : u ≠ uZero := Finset.ne_of_mem_erase hu
    simp [roundedCount, hne]
  have hzero : roundedCount uZero n κ uZero = n - s := by
    rw [roundedCount, ite_eq_left rfl]
  calc
    (∑ u, roundedCount uZero n κ u) =
        (∑ u ∈ (Finset.univ.erase uZero),
          roundedCount uZero n κ u) +
            roundedCount uZero n κ uZero := by
      exact (Finset.sum_erase_add (Finset.univ)
        (roundedCount uZero n κ) (Finset.mem_univ uZero)).symm
    _ = s + (n - s) := by rw [hother, hzero]
    _ = n := Nat.add_sub_of_le hs

/-- If the probability vector vanishes outside a good set containing the correction
coordinate, the rounded count also vanishes outside that set.  This is the
support-preserving repair required in the stage-painting proof of Kamae (1973),
Theorem 3, p. 139. -/
theorem roundedCount_support {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ)
    (good : U → Prop)
    (huZero : good uZero)
    (hsupport : ∀ u, ¬ good u → κ u = 0) :
    ∀ u, ¬ good u → roundedCount uZero n κ u = 0 := by
  classical
  intro u hu
  have hne : u ≠ uZero := by
    intro h
    subst u
    exact hu huZero
  simp [roundedCount, hne, hsupport u hu]

/-- The total absolute rounding error is less than twice the carrier size.  This
is the quantitative bound in the repaired integer-rounding step of Kamae
(1973), Theorem 3, p. 139. -/
theorem roundedCount_lOne_error {U : Type*}
    [Fintype U] [DecidableEq U]
    (uZero : U) (n : ℕ) (κ : U → ℝ)
    (hκ0 : ∀ u, 0 ≤ κ u) (hκ1 : ∑ u, κ u = 1) :
    (∑ u, |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u|) <
      2 * (Fintype.card U : ℝ) := by
  classical
  have hother :
      (∑ u ∈ (Finset.univ.erase uZero),
        |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u|) =
        ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u := by
    apply Finset.sum_congr rfl
    intro u hu
    exact roundedCount_abs_error_of_ne uZero n κ
      (Finset.ne_of_mem_erase hu) (hκ0 u)
  have hzeroError :=
    roundedCount_zero_error_eq_sum uZero n κ hκ0 hκ1
  have herrNonneg :
      0 ≤ ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u :=
    Finset.sum_nonneg fun u _ => roundingError_nonneg n κ u (hκ0 u)
  have hzeroAbs :
      |(roundedCount uZero n κ uZero : ℝ) - (n : ℝ) * κ uZero| =
        ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u := by
    rw [hzeroError, abs_of_nonneg herrNonneg]
  have herrLe :
      (∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u) ≤
        ((Finset.univ.erase uZero).card : ℝ) := by
    calc
      (∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u) ≤
          ∑ u ∈ (Finset.univ.erase uZero), (1 : ℝ) := by
        exact Finset.sum_le_sum fun u _ => (roundingError_lt_one n κ u).le
      _ = ((Finset.univ.erase uZero).card : ℝ) := by simp
  have hcardNat :
      (Finset.univ.erase uZero).card < Fintype.card U := by
    simpa using
      (Finset.card_erase_lt_of_mem
        (s := (Finset.univ : Finset U))
        (a := uZero) (Finset.mem_univ uZero))
  have hcardReal :
      ((Finset.univ.erase uZero).card : ℝ) <
        (Fintype.card U : ℝ) := by
    exact Nat.cast_lt.2 hcardNat
  have herrLt :
      (∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u) <
        (Fintype.card U : ℝ) :=
    lt_of_le_of_lt herrLe hcardReal
  calc
    (∑ u, |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u|) =
        (∑ u ∈ (Finset.univ.erase uZero),
          |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u|) +
            |(roundedCount uZero n κ uZero : ℝ) -
              (n : ℝ) * κ uZero| := by
      exact (Finset.sum_erase_add (Finset.univ)
        (fun u : U =>
          |(roundedCount uZero n κ u : ℝ) - (n : ℝ) * κ u|)
        (Finset.mem_univ uZero)).symm
    _ = (∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u) +
        ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u := by
      rw [hother, hzeroAbs]
    _ = 2 * ∑ u ∈ (Finset.univ.erase uZero), roundingError n κ u := by
      rw [two_mul]
    _ < 2 * (Fintype.card U : ℝ) := by
      exact mul_lt_mul_of_pos_left herrLt (by linarith)

end

end Agafonov.Kamae1973
