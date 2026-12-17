/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.OptimalInput

/-! # U3 Threshold Converse -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ} {M : Type*} [Fintype M] [Nonempty M]

/-- Sum the positive excess of each joint noise atom over `τ` times its side-difference mass. -/
def excessNoise (p : G d → ℝ) (k : ℕ) (τ : ℝ) :=
  ∑ s : Side d k, ∑ a, max (jointNoise p s a - τ * sideNoise p s) 0

/-- The small conditional atoms compete for a single scalar output once the differences are fixed.
All finite messages, arbitrary fixed encoder, possibly randomized decoder with abstention. -/
theorem finite_report_converse (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ)
    (h0 : ∀ y m, 0 ≤ D y m) (h1 : ∀ y, ∑ m, D y m ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) :
    codeScore p code D ≤ excessNoise p k τ + τ * 2 ^ d / (Fintype.card M : ℝ) := by
  have hi (y) (m : M) : D y m ≤ 1 :=
    (single_le_sum (fun i _ => h0 y i) (mem_univ m)).trans (h1 y)
  have cpos : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos (α := M)
  let exc (s : Side d k) (a : G d) := max (jointNoise p s a - τ * sideNoise p s) 0
  have pt (m : M) (s : Side d k) (a : G d) :
      jointNoise p s (a - code m) * D (packReports s a) m ≤
      exc s (a - code m) + τ * sideNoise p s * D (packReports s a) m := by
    have h := mul_le_mul_of_nonneg_right (le_max_left (jointNoise p s (a - code m) - τ * sideNoise
      p s) 0)
      (h0 (packReports s a) m)
    have hj := mul_le_of_le_one_right (le_max_right (jointNoise p s (a - code m) - τ * sideNoise p
      s) 0)
      (hi (packReports s a) m)
    dsimp [exc]; linarith
  have hb : (∑ m : M, ∑ s : Side d k, ∑ a, τ * sideNoise p s * D (packReports s a) m) ≤ τ * 2 ^ d
    := by
    calc
      _ = ∑ s : Side d k, ∑ a, τ * sideNoise p s * (∑ m, D (packReports s a) m) := by
        rw [sum_comm]; apply sum_congr rfl; intro s _
        rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ s : Side d k, ∑ _ : G d, τ * sideNoise p s := by
        apply sum_le_sum; intro s _; apply sum_le_sum; intro a _
        exact mul_le_of_le_one_right (mul_nonneg ht (sum_nonneg (fun a _ => jointNoise_nonneg p hp
          s a)))
          (h1 (packReports s a))
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sideNoise_normalized p hn,
          mul_one]
        simp [G, ZMod.card]; ring
  unfold codeScore
  apply (div_le_iff₀ cpos).mpr
  calc
    _ = ∑ m : M, ∑ s : Side d k, ∑ a, jointNoise p s (a - code m) * D (packReports s a) m := by
      apply sum_congr rfl; intro m _; rw [report_test_coords]; simp only
        [translated_conditional_kernel]
    _ ≤ ∑ m : M, ∑ s : Side d k, ∑ a, (exc s (a - code m) + τ * sideNoise p s * D (packReports s
      a) m) :=
      sum_le_sum fun m _ => sum_le_sum fun s _ => sum_le_sum fun a _ => pt m s a
    _ ≤ (Fintype.card M : ℝ) * excessNoise p k τ + τ * 2 ^ d := by
      simp only [sum_add_distrib, sum_sub_right, sum_const, card_univ, nsmul_eq_mul]
      exact add_le_add_right hb _
    _ = _ := by field_simp

/-- Total joint noise mass of atoms whose joint mass strictly exceeds `τ` times their
side-difference mass. -/
def highAtomMass (p : G d → ℝ) (k : ℕ) (τ : ℝ) :=
  ∑ s : Side d k, ∑ a, if τ * sideNoise p s < jointNoise p s a then jointNoise p s a else 0

theorem excess_le_high_atoms (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (k : ℕ) {τ : ℝ} (ht : 0 ≤ τ) :
    excessNoise p k τ ≤ highAtomMass p k τ := by
  apply sum_le_sum; intro s _; apply sum_le_sum; intro a _
  have hs : 0 ≤ τ * sideNoise p s := mul_nonneg ht (sum_nonneg (fun a _ => jointNoise_nonneg p hp
    s a))
  change 0 ≤ τ * sideNoise p s at hs
  split
  · exact max_le (by linarith) (jointNoise_nonneg p hp s a)
  · exact max_le (by linarith) (le_refl _)

theorem conditional_threshold_converse (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (code : M → G d) (D : (Fin (k + 1) → G d) → M → ℝ)
    (h0 : ∀ y m, 0 ≤ D y m) (h1 : ∀ y, ∑ m, D y m ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) :
    codeScore p code D ≤ highAtomMass p k τ + τ * 2 ^ d / (Fintype.card M : ℝ) :=
  (finite_report_converse p hp hn code D h0 h1 ht).trans (add_le_add_left (excess_le_high_atoms p
    hp k ht) _)
end
end U3
