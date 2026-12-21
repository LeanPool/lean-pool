/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzsExhaustedJets

/-! Supports the binary-movie formalization, beginning with `massCap`. -/

@[expose] public section

noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology
variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)
/-- Total perturbed route mass through a finite jump-count cap and time horizon. -/
def massCap (θ t : ℝ) (n : ℕ) := routeInt n t (fun ls r => ∑ i,C.π i*horizonD C θ r i ls)
/-- Integrated squared likelihood derivative over baseline density, truncated by the jump-count
cap. -/
def fisherCap (t : ℝ) (n : ℕ) := routeInt n t (fun ls r => ∑ i,C.π i*
    ((deriv (fun θ => horizonD C θ r i ls) 0)^2/horizonD C 0 r i ls))
theorem cap_mass_zero (t : ℝ) (n : ℕ) :
    massCap C 0 t n=launchTest C (terminalJet 0) (partialP (stillGen C) (∑ j,jumpJet C j) n t) := by
  simpa [massCap] using cap_jet C t n 0
theorem cap_actual_fisher (t : ℝ) (n : ℕ) :
    fisherCap C t n=launchTest C (terminalJet 2) (partialP (stillGen C) (∑ j,jumpJet C j) n t) := by
  rw [←cap_jet];unfold fisherCap
  apply route_congr;intro ls r;apply Finset.sum_congr rfl;intro i _;congr 1
  rw [(horizon_deriv C r i ls).deriv]
  by_cases h : horizonD C 0 r i ls=0
  · simp [h]
  · change _=horizonD C 0 r i ls*horizonS C r i ls^2
    field_simp
/-- Package the perturbed rates as a rival for perturbations of magnitude less than one. -/
def asTilt (θ : ℝ) (h : |θ| < 1) : Rival X where
  π := C.π
  rate := perturbed C θ
  positive := C.positive
  norm := C.norm
  nonneg i j := (perturbed_support C θ h i j).1
  loop i := by simp [perturbed,C.loop]
  live i := by rw [perturbed_exit];have hp := tiltClock_positive C θ h i
               have hh := C.live i;change 0<exits C i at hh
               unfold meanScore at hp
               have eq : exits C i+θ*exitSlope C i=(1+θ*(exitSlope C i/exits C
                 i))*exits C i := by field_simp
               rw [eq];exact mul_pos hp hh
  reciprocal i j p := (perturbed_support C θ h j i).2.mpr (C.reciprocal i j
    ((perturbed_support C θ h i j).2.mp p))
  stationary := unchanged_occupation C θ
omit [DecidableEq X] in
theorem tilt_density (θ : ℝ) (h : |θ| < 1) (r : ℝ) (ls : List (ℝ × X)) (i : X) :
    horizonD (asTilt C θ h) 0 r i ls=horizonD C θ r i ls := by
  have ex (i : X) : exits (asTilt C θ h) i=exits C i+θ*exitSlope C i := perturbed_exit C θ i
  have ra (i j : X) : perturbed (asTilt C θ h) 0 i j=perturbed C θ i j := by simp [perturbed,asTilt]
  induction ls generalizing i with
  | nil => simp [horizonD,ex]
  | cons a l ih => rcases a with ⟨d,j⟩;simp [horizonD,ih,ra,ex]
omit [DecidableEq X] in
theorem horizon_density_nonnegative (θ : ℝ) (h : |θ| < 1) (r : ℝ) (ls : List (ℝ × X)) (i : X) :
    0≤horizonD C θ r i ls := by
  induction ls generalizing i with
  | nil => exact (Real.exp_pos _).le
  | cons a l ih =>
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (perturbed_support C θ h i a.2).1) (ih a.2)
omit [DecidableEq X] in
/-- Actual path perturbation is a normalized family on all physical
inter-jump gaps/subsequent states at a fixed ordinary-time horizon. -/
theorem horizon_normalized (θ t : ℝ) (h : |θ| < 1) (ht : 0 ≤ t) :
    Tendsto (massCap C θ t) atTop (𝓝 1) := by
  classical
  let D := asTilt C θ h
  have e (n : ℕ) : massCap C θ t n=massCap D 0 t n := by
    simp only [massCap,D,tilt_density];rfl
  simp only [funext e,funext (cap_mass_zero D t)]
  rw [←stationary_horizon_mass D t]
  exact (launchTest D (terminalJet 0)).continuous.continuousAt.tendsto.comp (all_orders _ _ t ht)
omit [DecidableEq X] in
/-- The integral of the likelihood Fisher density over *all* completed
physical transcripts, including the final survival factor, has this limit. -/
theorem deterministic_horizon_fisher (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fisherCap C t) atTop (𝓝 (t*∑ i,C.π i*localEnergy C i)) := by
  classical
  rw [funext (cap_actual_fisher C t),←stationary_horizon_square]
  exact (launchTest C (terminalJet 2)).continuous.continuousAt.tendsto.comp (all_orders _ _ t ht)
omit [DecidableEq X] in
/-- No exit-rate bound, sample-size, nonzero sensitivity, or
target-dependent selection inequality is a premise. -/
theorem deterministic_horizon_entropy (t : ℝ) (ht : 0 ≤ t) :
    ∃ I : ℝ,Tendsto (fisherCap C t) atTop (𝓝 I) ∧ 2*I≤t*dissipation C := by
  classical
  refine ⟨_,deterministic_horizon_fisher C t ht,?_⟩
  have eq : (∑ i,C.π i*localEnergy C i)=∑ i,∑ j,flux C i j*(currentScore C i j)^2 := by
    simp [flux,localEnergy,Finset.mul_sum,mul_assoc]
  rw [eq];linarith only [mul_le_mul_of_nonneg_left (current_information_cost C) ht]
end A62U12.Ideal
