/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ResidueTransport

/-! # Uniform native entropy loss after gluing infinitely supported digit laws -/

@[expose] public section

namespace C200.Entropy.Pulse
open Finset Code
noncomputable section

/-- The absolute size of the least signed residue is never increased by folding. -/
theorem least_signed_le {d : ℕ} (k : ℤ) :
    ((k : U3.G d).valMinAbs.natAbs) ≤ k.natAbs := by
  have P (j : ℕ) : ((j : U3.G d).valMinAbs.natAbs) ≤ j := by
    by_cases hj : j ≤ 2 ^ d / 2
    · rw [ZMod.valMinAbs_natCast_of_le_half hj]; simp
    · exact (ZMod.natAbs_valMinAbs_le _).trans (by omega)
  cases k with
  | ofNat j => simpa using P j
  | negSucc j =>
    simpa only [Int.cast_negSucc, ZMod.natAbs_valMinAbs_neg, Int.natAbs_negSucc] using P (j + 1)

private theorem abs_coe_natAbs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  simpa only [Int.cast_abs] using (Nat.cast_natAbs (α := ℝ) k)

/-- The full signed residue law obeys the original one-site linear moment bound uniformly in
depth. -/
theorem signed_moment_le (d : ℕ) {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1)
    {M : ℝ} (m : HasSum (fun z : ℤ => q z * (|(z : ℝ)| + 1)) M) :
    (∑ a : U3.G d, periodMass d q a * (|(a.valMinAbs : ℝ)| + 1)) ≤ M := by
  have h := period_test d hq qn (fun a => |(a.valMinAbs : ℝ)| + 1)
  apply le_of_tendsto_of_tendsto' h m
  intro s
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (hq k)
  apply add_le_add_left
  rw [←abs_coe_natAbs, ←abs_coe_natAbs]
  exact_mod_cast least_signed_le (d := d) k

/-- Carry gluing for the full *unbounded* original digit experiment at every positive block
count. -/
theorem unbounded_block_upper {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1)
    {M : ℝ} (m : HasSum (fun z : ℤ => q z * (|(z : ℝ)| + 1)) M)
    {k n : ℕ} (pk : 0 < k) (pn : 0 < n) :
    H (registerLaw (k * n) q) ≤ (k : ℝ) * (H (registerLaw n q) + 2 * Real.log 2 + 4 * Real.log n +
      8 * M + 8) := by
  have z := finite_block_upper k n pn (fun a : U3.G (k * n) => a.valMinAbs) (periodMass (k * n) q)
    (period_nonneg hq) (period_one _ hq qn)
  rw [signed_charge_eq (le_refl _) hq qn, signed_charge_eq (Nat.le_mul_of_pos_left _ pk) hq qn] at z
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  linarith [signed_moment_le (k * n) hq qn m]

/-- A superlog single-block loss pays the true terminal coding cost, producing one fixed
strict linear loss at *every* multiple of that block length in the full native register. -/
theorem strict_multiples {q : ℤ → ℝ} (hq : ∀ z, 0 ≤ q z) (qn : HasSum q 1)
    {M : ℝ} (m : HasSum (fun z : ℤ => q z * (|(z : ℝ)| + 1)) M)
    {c : ℝ} (hc : 0 ≤ c) (floor : ∀ t, Real.exp (-c * torDist t ^ 2) ≤ ‖infiniteMean q t‖) :
    ∃ N : ℕ, 0 < N ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 0 < k →
      H (registerLaw (k * N) q) ≤ ((k * N : ℕ) : ℝ) * (Real.log 2 - ε) := by
  have m0 : 0 ≤ M := m.nonneg (fun k => mul_nonneg (hq _) (by positivity))
  let B := 2 * Real.log 2 + 8 * M + 8
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨n, _, pn, win⟩ := pays_logarithmic_cost hq qn hc floor 4 B (by norm_num) hB 1
  let ε := (deficit n q - (4 * Real.log n + B)) / n
  have rn : (0 : ℝ) < n := by exact_mod_cast pn
  refine ⟨n, pn, ε, div_pos (sub_pos.mpr win) rn, ?_⟩
  intro k pk
  have bu := unbounded_block_upper hq qn m pk pn
  have id : deficit n q = (n : ℝ) * Real.log 2 - H (registerLaw n q) := by
    simp [deficit, H, Finset.sum_neg_distrib]
  have fact : H (registerLaw n q) + 2 * Real.log 2 + 4 * Real.log n + 8 * M + 8 = (n : ℝ) *
    (Real.log 2 - ε) := by
    dsimp [ε, B]; rw [id]; field_simp; ring
  rw [fact] at bu
  simpa [Nat.cast_mul, mul_assoc] using bu
end
end C200.Entropy.Pulse
