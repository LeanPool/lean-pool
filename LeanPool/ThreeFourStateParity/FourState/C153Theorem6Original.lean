/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153PhysicalWinding
/-! # One literal stationary range-one four-state model for Theorem 6 -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal Topology Matrix.Norms.Operator Kronecker
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- The mark-zero rate is exactly the slow switch from bit true to
bit false, leaving the fast bit alone. -/
def rateMarkZero (i j : Bool × Bool) : ℝ :=
  if i.1 = false ∧ j.1 = true ∧ i.2 = j.2 then Real.pi else 0

/-- The mark-one rates are the other slow transition and each fast
transition, not a reset of the four-state law between samples. -/
def rateMarkOne (s : ℝ≥0) (i j : Bool × Bool) : ℝ :=
  (if i.1 = true ∧ j.1 = false ∧ i.2 = j.2 then Real.pi else 0) +
  (if i.1 = j.1 ∧ i.2 ≠ j.2 then
    if j.2 then ((s ^ 3 : ℝ≥0) : ℝ) else (s : ℝ) else 0)

/-- The literal escape rate at one of the four physical phases. -/
def escapeRate (s : ℝ≥0) (j : Bool × Bool) : ℝ :=
  Real.pi + if j.2 then ((s ^ 3 : ℝ≥0) : ℝ) else (s : ℝ)

theorem marked_rates_nonnegative (s : ℝ≥0) (i j : Bool × Bool) :
    0 ≤ rateMarkZero i j ∧ 0 ≤ rateMarkOne s i j := by
  unfold rateMarkZero rateMarkOne
  exact ⟨by split_ifs <;> positivity, by split_ifs <;> positivity⟩

theorem marked_rates_self_zero (s : ℝ≥0) (j : Bool × Bool) :
    rateMarkZero j j = 0 ∧ rateMarkOne s j j = 0 := by
  cases j.1 <;> simp [rateMarkZero, rateMarkOne, *]

theorem marked_rates_sum (s : ℝ≥0) (j : Bool × Bool) :
    (∑ i : Bool × Bool, (rateMarkZero i j + rateMarkOne s i j)) = escapeRate s j := by
  rcases j with ⟨j₁, j₂⟩
  cases j₁ <;> cases j₂ <;>
    simp [Fintype.sum_prod_type, rateMarkZero, rateMarkOne, escapeRate] <;> ring

/-- Exact rate decomposition of (22), with only powers 0 and +1 on
off-diagonal marked transitions and the original negative escape diagonal. -/
theorem fourStateGenerator_eq_rate_marks (s : ℝ≥0) (z : ℂ) (i j : Bool × Bool) :
    fourStateGenerator s z i j =
      if i = j then -(escapeRate s j : ℂ) else
        (rateMarkZero i j : ℂ) + (rateMarkOne s i j : ℂ) * z := by
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    simp [fourStateGenerator, slowGenerator, fastGenerator,
      escapeRate, rateMarkZero, rateMarkOne] <;> ring

theorem fourState_phase_count : Fintype.card (Bool × Bool) = 4 := by decide

theorem physicalOne_at_one {s : ℝ≥0} (hs : 0 < s) : physicalOne s 1 = 1 := by
  rw [physicalOne_eq_fourier hs (norm_one : ‖(1 : ℂ)‖ = 1), fourier_one_eq_total,
    (jointLaw_isProbabilityMass hs 1).2, Complex.ofReal_one]

/-- The same four-state prepare-once law is stationary, strictly charges
all phases, and has probability mass one for every actual observation. -/
theorem theorem6_original_preparation {s : ℝ≥0} (hs : 0 < s) :
    Fintype.card (Bool × Bool) = 4 ∧
    (∑ i : Bool × Bool, jointPreparation s i) = 1 ∧
    (∀ i, 0 < jointPreparation s i) ∧
    (fourStateGenerator s 1).mulVec (fun i ↦ (jointPreparation s i : ℂ)) = 0 ∧
    (∀ t : ℝ≥0, IsProbabilityMass (jointLaw s t)) := by
  exact ⟨fourState_phase_count, jointPreparation_total s, jointPreparation_pos hs,
    fourStateGenerator_stationary hs, jointLaw_isProbabilityMass hs⟩

/-- Theorem 6's original pointwise winding, gap, and TV upper statements
on exactly this one stationary four-state model. The audited physical
realization, range and preparation are linked separately by name above. -/
theorem theorem6_original_pointwise {s : ℝ≥0} (hs : 6 ≤ s) :
    physicalOne s 1 = 1 ∧ physicalWinding s hs = 1 ∧
    (0 < pointGap s ∧ pointGap s ≤ 2 * Real.exp (-(s : ℝ) / 2)) ∧
    E s ≤ (5 * Real.pi / 16 + 15 / 32) / (s : ℝ) +
      24 * Real.exp Real.pi / ((1 + Real.pi / 2) * (s : ℝ) ^ 2) := by
  exact ⟨physicalOne_at_one (s_pos_of_six hs), theorem6_winding hs, theorem6_point_gap hs,
    theorem6_upper_eq20 hs⟩

/-- Theorem 6's original limiting parity, gap, and positive sharp-order
lower coefficient. The later optional Poisson parity adjustment is
a separate construction, not asserted here. -/
theorem theorem6_original_asymptotic :
    Tendsto (fun s : ℝ≥0 ↦ physicalOne s (-1)) atTop (𝓝 (-(Real.exp (-Real.pi) : ℂ))) ∧
    Tendsto pointGap atTop (𝓝 0) ∧
    0 < (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) ∧
    (1 - Real.exp (-2 * Real.pi)) / (64 * Real.exp 1) ≤
      liminf (fun s : ℝ≥0 ↦ (s : ℝ) * E s) atTop := by
  exact ⟨theorem6_negative_parity_limit_eq22, theorem6_point_gap_closes,
    theorem6_lower_constant_pos, theorem6_lower_eq21⟩

end C153.SharpWitness
