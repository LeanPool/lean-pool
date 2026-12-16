/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.Packing

/-! # Counting in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Spectral

/-- Exponent in the unrounded demand bound for the packing cells. -/
def demandExponent : ℕ := 723

/-- Exponent in the rounded resolution bound for the packing cells. -/
def resolutionExponent : ℕ := 725

/-- Degree in the covering parameter of the cell base bound. -/
def cellBaseDegree : ℕ := 469

theorem densityScale_le (K : Budget) :
    densityScale K (1 / 1000) ≤ 2 ^ 44 * testLength K ^ 2 * (131072 * unitCost K) := by
  let p := (testLength K : ℝ)
  let u := 131072 * (unitCost K : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast testLength_pos K
  have hu : 1 ≤ u := by
    have a : 1 ≤ (unitCost K : ℝ) := by exact_mod_cast unit_pos K
    unfold u; linarith
  have up : 0 < u := by linarith
  have ps : 1 ≤ p ^ 2 := one_le_pow₀ hp
  have bu : 1 ≤ p ^ 2 * u := one_le_mul_of_one_le_of_one_le ps hu
  have s : stretch K * scale K = 1000000 * (u⁻¹ + 32 * p * u + 1024 * p ^ 2 * u) := by
    change 1000000 * (1 + 32 * p / (u⁻¹) ^ 2 + (32 * p / (u⁻¹) ^ 2 * u⁻¹) ^ 2) * u⁻¹ = _
    field_simp
    ring
  have z := (stretch_spec K).1
  have w := scale_pos K
  have a := Nat.ceil_lt_add_one (by positivity :
    0 ≤ 10 * stretch K * scale K / (1 / 1000))
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [densityScale, Nat.cast_add, Nat.cast_one]
  push_cast
  change _ ≤ (17592186044416 : ℝ) * p ^ 2 * u
  rw [mul_assoc 10, s] at a ⊢
  linarith only [a, bu, inv_le_one_of_one_le₀ hu,
    mul_le_mul_of_nonneg_right (show p ≤ p ^ 2 by nlinarith) up.le]

theorem demand_le (K : Budget) :
    demand K (densityScale K (1 / 1000)) ≤ 2 ^ demandExponent * param K ^ 211 * branch K ^ 136 := by
  unfold demand
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 5 ≤ 2 ^ 3)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (densityScale_le K))))).trans_eq
  unfold extra testLength cutoffD H spread unitCost
  rw [show demandExponent = 200 * 3 + 123 from rfl, pow_add, pow_mul]
  ring

/-- Absorb integer rounding before taking an eighth root. -/
theorem resolution_le (K : Budget) :
    precision (branch K) (resolution K (densityScale K (1 / 1000))) ≤
      2 ^ resolutionExponent * param K ^ 211 * branch K ^ 136 := by
  let b := branch K
  let k := param K
  let n := densityScale K (1 / 1000)
  let d := resolution K n
  have hk : 0 < k := param_pos K
  have hb : 0 < b := branch_pos K
  have bk : b ≤ k := branch_le K
  change b ^ 240 * d ^ 32 ≤ 2 ^ resolutionExponent * k ^ 211 * b ^ 136
  by_cases sm : d ≤ 33
  · rw [show 240 = 136 + 104 from rfl, pow_add, mul_assoc, mul_comm (b ^ 136)]
    apply Nat.mul_le_mul_right
    rw [mul_comm]
    have small_power : 33 ^ 32 ≤ 2 ^ 192 := by decide
    have exponent_le : 192 ≤ resolutionExponent := by decide
    have compare_powers := @Nat.pow_le_pow_right 2 (by decide) 192 resolutionExponent exponent_le
    have budget := small_power.trans compare_powers
    have degree_bound : b ^ 104 ≤ k ^ 211 :=
      (Nat.pow_le_pow_left bk 104).trans
        (Nat.pow_le_pow_right hk (by decide : 104 ≤ 211))
    have leaf_bound := (Nat.pow_le_pow_left sm 32).trans budget
    generalize (2 : ℕ) ^ 725 = capacity at leaf_bound ⊢
    exact Nat.mul_le_mul leaf_bound degree_bound
  have m : b ^ 240 * (d - 1) ^ 32 ≤ 2 ^ demandExponent * k ^ 211 * b ^ 136 := by
    by_contra! h
    have e : d ≤ d - 1 := Nat.find_min' (resolution_exists K n)
      ⟨by omega, (demand_le K).trans h.le⟩
    omega
  have a := Nat.pow_le_pow_left (show 32 * d ≤ 33 * (d - 1) by omega) 32
  rw [mul_pow, mul_pow] at a
  have u := a.trans (Nat.mul_le_mul_right _ (by decide : 33 ^ 32 ≤ 32 ^ 32 * 4))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (32 : ℕ) ^ 32 by decide)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ u).trans
  calc
    _ = 32 ^ 32 * 4 * (b ^ 240 * (d - 1) ^ 32) := by ring
    _ ≤ 32 ^ 32 * 4 * (2 ^ demandExponent * k ^ 211 * b ^ 136) := Nat.mul_le_mul_left _ m
    _ = _ := by
      rw [show resolutionExponent = demandExponent + 2 from rfl, pow_add]
      generalize (2 : ℕ) ^ 723 = capacity
      ring

/-- The exponent in the packing-count bound obtained from the number of quantized cells. -/
def bits (k b : ℕ) := 768 * 2 ^ 99 * k ^ 40 * b ^ 89

theorem log_cells {k b d : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (bk : b ≤ k)
    (le : precision b d ≤ 2 ^ resolutionExponent * k ^ 211 * b ^ 136) :
    k ^ 5 * b ^ 18 * cellCount (k ^ 6 * b ^ 51) b d ≤ 2 ^ bits k b := by
  let l := 16 * (k ^ 6 * b ^ 51) * d ^ 2
  have kp : 0 < k := by omega
  have c : b ^ 13 * d ^ 4 ≤ 2 ^ 91 * k ^ 27 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb 136)
    calc
      _ = precision b d := by unfold precision; ring
      _ ≤ _ := le
      _ ≤ 2 ^ 728 * k ^ 216 * b ^ 136 := by
        gcongr <;> (try unfold resolutionExponent) <;> omega
      _ = _ := by
        rw [mul_pow (2 ^ 91) (k ^ 27), ← pow_mul 2 91 8, ← pow_mul k 27 8]
        rw [show 91 * 8 = 728 from rfl, show 27 * 8 = 216 from rfl]
        exact Nat.mul_comm _ _
  have size : l * l ≤ 2 ^ 99 * k ^ 39 * b ^ 89 := by
    calc
      _ = 256 * k ^ 12 * b ^ 89 * (b ^ 13 * d ^ 4) := by unfold l; ring
      _ ≤ 256 * k ^ 12 * b ^ 89 * (2 ^ 91 * k ^ 27) := Nat.mul_le_mul_left _ c
      _ = _ := by ring
  have ll : l ≤ 2 ^ 50 * k ^ 20 * b ^ 45 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [sq]
    exact size.trans (by
      rw [show (2 ^ 50 * k ^ 20 * b ^ 45) ^ 2 = 2 ^ 100 * k ^ 40 * b ^ 90 by ring]
      gcongr <;> omega)
  have base : 2 * (k ^ 6 * b ^ 51) * (precision b d * l) + 1 ≤ 2 ^ 777 * k ^ cellBaseDegree := by
    have v : 2 * (k ^ 6 * b ^ 51) * (precision b d * l) ≤ 2 ^ 776 * k ^ cellBaseDegree := by
      apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk
          51)))
        (Nat.mul_le_mul (le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 136)))
          (ll.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bk 45))))).trans_eq
      rw [show 776 = resolutionExponent + 51 from rfl, pow_add]
      generalize (2 : ℕ) ^ resolutionExponent = capacity
      unfold cellBaseDegree
      ring
    have double_coefficient (a n x : ℕ) :
        a ^ n * x + a ^ n * x = a ^ n * 2 * x := by ring
    have next_coefficient (n x : ℕ) :
        (2 : ℕ) ^ n * 2 * x = 2 ^ (n + 1) * x := by rw [pow_succ]
    have step := (double_coefficient 2 776 (k ^ cellBaseDegree)).trans
      (next_coefficient 776 (k ^ cellBaseDegree))
    rw [show 776 + 1 = 777 from rfl] at step
    exact (Nat.add_le_add v (show 0 < 2 ^ 776 * k ^ cellBaseDegree by positivity)).trans_eq step
  have ub : k ≤ 2 ^ (k - 1) := by have := Nat.lt_two_pow_self (n := k - 1); omega
  have u : 2 ^ 777 * k ^ cellBaseDegree ≤ 2 ^ (730 * k) := by
    have raised := Nat.pow_le_pow_left ub cellBaseDegree
    refine (Nat.mul_le_mul_left (2 ^ 777) raised).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold cellBaseDegree; omega)
  have w : k ^ 5 * b ^ 18 ≤ 2 ^ (23 * k) := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left ub _) (Nat.pow_le_pow_left (bk.trans ub) _)).trans
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul w (Nat.pow_le_pow_left (base.trans u) (l * l))).trans
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have z : 0 < 2 ^ 99 * k ^ 39 * b ^ 89 := by positivity
  apply (Nat.add_le_add (show 23 * k ≤ 23 * k * (2 ^ 99 * k ^ 39 * b ^ 89) from
      Nat.le_mul_of_pos_right _ z)
    (Nat.mul_le_mul_left _ size)).trans
  rw [← add_mul, ← add_mul]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k (by decide : 23 + 730 ≤ 768))).trans_eq
    (by unfold bits; ring)

theorem packing_exponent (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ bits (param K) (branch K) :=
  Nat.clog_le_of_le_pow (log_cells (param_two K) (branch_pos K) (branch_le K) (resolution_le K))

/-- The uniform estimate used when the cover has no reduced growth rate. -/
theorem packing_exponent_uniform (K : Budget) :
    Nat.clog 2 (packingCount K) ≤ param K ^ explicitPackingExponent := by
  have c : 768 * 2 ^ 99 ≤ param K ^ 131 :=
    (by decide : 768 * 2 ^ 99 ≤ 2 ^ 131).trans (Nat.pow_le_pow_left (param_two K) _)
  apply (packing_exponent K).trans
  unfold bits
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ c)
    (Nat.pow_le_pow_left (branch_le K) 89)).trans_eq (by unfold explicitPackingExponent; ring)

theorem packingCount_le (K : Budget) : packingCount K ≤ 2 ^ (param K ^ explicitPackingExponent) :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (packing_exponent_uniform K))

end BGT.Local.Paths
