/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CommonClockObservations
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Coordinate and cycle transport under a strictly positive common clock.
These identities concern the actual extracted physical generator. -/

@[expose] public section

namespace CXS6106n.PhysicalClockCoordinates
open Matrix CXS61 PhysicalResponse PositiveResponse CommonClockObservations
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E ι : Type*} [Fintype E] [Fintype ι]

theorem injections_smul (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ) :
    injections (c • L) = c • injections L := by
  funext i
  simp [injections, Matrix.smul_apply]

theorem returns_smul (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ) :
    returns (c • L) = c • returns L := by
  funext i
  simp [returns, Matrix.smul_apply]

theorem hiddenRates_smul (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : ℝ) :
    hiddenRates (c • L) = c • hiddenRates L := by
  ext i j
  by_cases hij : i = j <;> simp [hiddenRates, hij, Matrix.smul_apply]

theorem actual_hidden_rates_scaled (src dst : E → Fin (n + 1))
    (f r : E → ℝ) (c : ℝ) :
    hiddenRates (rateGenerator src dst (fun e => c*f e) (fun e => c*r e)) =
      c • hiddenRates (rateGenerator src dst f r) := by
  rw [rateGenerator_scaled, hiddenRates_smul]

/-- Every oriented cycle ratio, including the reference driven-cycle witness,
is unchanged; no positivity of the cycle rates is needed for this identity. -/
theorem cycle_ratio_smul (k : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (hc : c ≠ 0) (v : ι → Fin n) (σ : Equiv.Perm ι) :
    (∏ i, (c • k) (v i) (v (σ i)) / (c • k) (v (σ i)) (v i)) =
      ∏ i, k (v i) (v (σ i)) / k (v (σ i)) (v i) := by
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ hc

/-- Equality of clock-normalized actual generators gives a strictly positive
common clock between the original actual generators. -/
theorem equality_after_scaling (L L' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (h : c' • L' = c • L) :
    ∃ t : ℝ, 0 < t ∧ L' = t • L := by
  refine ⟨c / c', div_pos hc hc', ?_⟩
  ext i j
  have he := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M i j) h
  simp only [Matrix.smul_apply, smul_eq_mul] at he ⊢
  apply (mul_left_cancel₀ (ne_of_gt hc'))
  calc
    c' * L' i j = c * L i j := he
    _ = c' * (c / c' * L i j) := by field_simp

end
end CXS6106n.PhysicalClockCoordinates
