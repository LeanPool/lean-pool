/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200MarkedCounts

/-! # Exact expected count of extra dry proposals over all read intervals -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open Finset Jump MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Sample the very same unsigned label of the physical scheduler. Sign is
irrelevant to the number of proposals and no accepted-event conditioning is used. -/
theorem dry_one_draw {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hp : 0 < η) (h₁ : η ≤ 1) :
    (∑ i : PhysicalLabels d m, if dryFlag i then attemptLaw hm hd η hp h₁ i else 0) =
      ENNReal.ofReal (((3 * (design d m).length - 2 : ℕ) : ℝ) * η / clockBase d m η) :=
  by
  classical
  have b := base_pos hp d m
  let f (i : PhysicalLabels d m) : ℝ := if dryFlag i then intensity η i else 0
  have fv (i : PhysicalLabels d m) : 0 ≤ f i := by
    unfold f
    split_ifs
    · exact (intensity_range hp h₁ i).1.le
    · exact le_rfl
  calc
    _ = ∑ i : PhysicalLabels d m, ENNReal.ofReal (f i / clockBase d m η) :=
      by
      apply sum_congr rfl; intro i _
      cases e : dryFlag i <;> simp [f, e, attemptLaw]
    _ = ENNReal.ofReal ((∑ i, f i) / clockBase d m η) := by
      rw [sum_div, ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (fv i) b.le)]
    _ = _ := by rw [show (∑ i, f i) = _ from extra_intensity hm hd η]

/-- Unconditional expected number of extra physical draws during a time
t at the actual uniformization rate, summing over all Poisson counts. -/
def extraAttempts {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hp : 0 < η) (h₁ : η ≤ 1)
    (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' n : ℕ,
    (poissonMeasure (paperClock d m η hp * t)).toPMF n *
      expectedFlags (attemptLaw hm hd η hp h₁) dryFlag n

/-- Exact mean, as a property of the actual Poisson scheduler rather than
a formal assignment of a resource symbol. Background triples/anchors still
fire at rate one per sign, but are not counted as extra proposals. -/
theorem extraAttempts_eq {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hp : 0 < η) (h₁ : η ≤ 1)
    (t : ℝ≥0) :
    extraAttempts hm hd hp h₁ t =
      ENNReal.ofReal (2 * ((3 * (design d m).length - 2 : ℕ) : ℝ) * η * (t : ℝ)) :=
  by
  let B := clockBase d m η
  let sites : ℝ := (3 * (design d m).length - 2 : ℕ)
  have Bp : 0 < B := base_pos hp d m
  unfold extraAttempts
  simp_rw [expectedFlags_eq, dry_one_draw hm hd hp h₁, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, poisson_expected_ticks]
  change
    ((paperClock d m η hp * t : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (sites * η / B) =
      ENNReal.ofReal (2 * sites * η * t)
  rw [show ((paperClock d m η hp * t : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * B * (t : ℝ)) by
      change _ = ENNReal.ofReal (((paperClock d m η hp * t : ℝ≥0) : ℝ)); simp]
  rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * B * (t : ℝ) by positivity)]
  congr 1; field_simp [Bp.ne']

/-- All K intervals of a single read use the same proposal clock; the mean
adds even though acceptance and the reported state at the endpoints depend
on the preceding trajectory. -/
theorem K_extraAttempts {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) {η : ℝ} (hp : 0 < η) (h₁ : η ≤ 1)
    (K : ℕ) (τ : ℝ≥0) :
    extraAttempts hm hd hp h₁ (K * τ) =
      ENNReal.ofReal (2 * ((3 * (design d m).length - 2 : ℕ) : ℝ) * η * K * (τ : ℝ)) :=
  by rw [extraAttempts_eq]; congr 1; push_cast; ring
end C200.Physical.Patch.Array
