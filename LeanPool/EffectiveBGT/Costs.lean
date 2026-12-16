/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Stages

/-! # Costs in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral

open Classical in
/-- The reciprocal normalization factor used to turn the spectral displacement into a path cost. -/
def scale (K : Budget) := (131072 * (unitCost K : ℝ))⁻¹

open Classical in
/-- The budget for the length of a test word in the spectral path argument. -/
def testLength (K : Budget) := 32 * H K * (cutoffD K) ^ 3 * spread K * (131072 * unitCost K)

open Classical in
theorem testLength_pos (K : Budget) : 0 < testLength K := by
  have := H_pos K
  have := cutoffD_pos K
  have := spread_pos K
  have := unit_pos K
  unfold testLength
  positivity

open Classical in
theorem scale_pos (K : Budget) : 0 < scale K := by
  have := unit_pos K
  unfold scale
  positivity

open Classical in
theorem test_cost (K : Budget) {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 2 * (cutoffD K : ℝ)⁻¹) :
    2 * (200 * scale K) ^ 2 * 1 + 8 * t ^ 2 ≤ ((272 * (unitCost K : ℝ))⁻¹) ^ 2 := by
  have hp := unit_pos K
  calc
    _ ≤ 2 * (200 * scale K) ^ 2 * 1 + 8 * (2 * (cutoffD K : ℝ)⁻¹) ^ 2 := by gcongr
    _ ≤ _ := by
      unfold scale cutoffD
      push_cast
      field_simp
      norm_num

open Classical in
theorem run_small (K : Budget) : (100 * scale K) ^ 2 ≤ 1 / 8 := by
  have hp : 1 ≤ (unitCost K : ℝ) := by exact_mod_cast unit_pos K
  unfold scale
  field_simp
  nlinarith

open Classical in
theorem sharp_cost (K : Budget) {j : ℝ} (hj : 0 < j) :
    4 * (1 / 8) + 32 * j ^ 2 * ((4 * (H K : ℝ) * (cutoffD K : ℝ) ^ 3) ^ 2 * ((spread K : ℝ) ^ 2 *
        (j⁻¹) ^ 2)) ≤
      j ^ 2 * (((testLength K : ℝ) / j) * scale K) ^ 2 := by
  have hp := unit_pos K
  have high : 1 ≤ (H K : ℝ) ^ 2 * (cutoffD K : ℝ) ^ 6 * (spread K : ℝ) ^ 2 := by
    have a : 1 ≤ (H K : ℝ) := by exact_mod_cast H_pos K
    have b : 1 ≤ (cutoffD K : ℝ) := by exact_mod_cast cutoffD_pos K
    have c : 1 ≤ (spread K : ℝ) := by exact_mod_cast spread_pos K
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ a) (one_le_pow₀ b)) (one_le_pow₀ c)
  unfold testLength scale
  push_cast
  field_simp
  linarith only [high]

open Classical in
theorem dense_cost (K : Budget) :
    (2 * ((8 * (cutoffD K : ℝ))⁻¹) ^ 2 + 2 * ((spread K : ℝ) ^ 2 * ((extra K : ℝ)⁻¹) ^ 2))*
      (((cutoffD K : ℝ)⁻¹)⁻¹) ^ 2 ≤ 1 / 8 := by
  have hp := cutoffD_pos K
  have sp := spread_pos K
  rw [inv_inv, extra]
  push_cast
  field_simp
  norm_num

open Classical in
/-- The precision demand for a test at stage `n` of the path argument. -/
def demand (K : Budget) (n : ℕ) :=
  5 * (extra K * (testLength K * n)) * (16 * cutoffD K) ^ 32

open Classical in
theorem resolution_exists (K : Budget) (n : ℕ) : ∃ d : ℕ, 0 < d ∧ demand K n ≤ precision (branch
    K) d :=
  ⟨demand K n + 1, Nat.succ_pos _, (Nat.le_succ _).trans
    ((le_self_pow₀ (Nat.succ_pos _) (by decide : 32 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (branch_pos K) 240)))⟩

open Classical in
/-- Only the 32nd root of the demand enters the rank estimate. -/
def resolution (K : Budget) (n : ℕ) := Nat.find (resolution_exists K n)

open Classical in
theorem resolution_spec (K : Budget) (n : ℕ) :
    0 < resolution K n ∧ demand K n ≤ precision (branch K) (resolution K n) :=
  Nat.find_spec (resolution_exists K n)

open Classical in
theorem resolution_cost (K : Budget) (n : ℕ) :
    ((extra K * (testLength K * n) : ℕ) : ℝ) * (5 * (precision (branch K) (resolution K n) : ℝ)⁻¹)
      ≤ ((16 * (cutoffD K : ℝ))⁻¹) ^ 32 := by
  have hp := branch_pos K
  have cp := cutoffD_pos K
  have hd : 0 < (resolution K n : ℝ) := Nat.cast_pos.mpr (resolution_spec K n).1
  have pd : 0 < (precision (branch K) (resolution K n) : ℝ) := by
    unfold precision
    push_cast
    positivity
  rw [inv_pow, ← mul_assoc, mul_comm _ (5 : ℝ), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (resolution_spec K n).2

open Classical in
/-- The maximum number of cells in the path cover at stage `n`. -/
def coverCount (K : Budget) (n : ℕ) := cellCount (stageMass K) (branch K) (resolution K n)

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- The output of the second spectral cut. The same length function is
used for the power tests and for cells at every finer scale. -/
structure Tests (L : Local G) (A : Finset G) (K : Budget) where
  /-- The nonnegative cost assigned to a displacement for the spectral tests. -/
  q : G → ℝ
  nonneg : ∀ g, 0 ≤ q g
  zero : q L.e = 0
  inv : ∀ {g}, g ∈ L.power A 12 → q (L.inv g) = q g
  add : ∀ {x y z}, x ∈ L.power A 12 → y ∈ L.power A 12 → L.mul x y z → q z ≤ q x + q y
  detect : ∀ {g}, g ∈ L.power A 12 → q g ≤ 200 → g ∈ L.power A 4
  sharp : ∀ {g j}, 0 < j → Run L {x | x ∈ L.power A 4 ∧ q x ≤ 100} g j →
    q g ≤ (testLength K : ℝ) / j
  dense : ∀ n : ℕ, 0 < n → ∃ F ⊆ A, A.card ≤ coverCount K n * F.card ∧
    ∀ s ∈ F, ∀ t ∈ F, ∀ g, L.mul s (L.inv t) g → q g ≤ (n : ℝ)⁻¹

end BGT.Local.Paths
