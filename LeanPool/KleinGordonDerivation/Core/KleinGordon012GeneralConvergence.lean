/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon011GeneralStability
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finite-time residual-driven evolution bound -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Filter
open scoped Topology

/-- One-step amplification factor in the uniform stability estimate. -/
def growthFactor (dt : ℝ) : ℝ :=
  1 + (forceLipschitz + 1) * dt

/-- Closed-form upper bound after `n` forced evolution steps. -/
def iterationError (dt E0 R : ℝ) (n : ℕ) : ℝ :=
  growthFactor dt ^ n * (E0 + (n : ℝ) * dt * R)

theorem phaseErrorBound_mono {a b : ScalarPhase} {M N : ℝ}
    (h : PhaseErrorBound a b M) (hMN : M ≤ N) :
    PhaseErrorBound a b N := by
  exact ⟨fun x => (h.1 x).trans hMN, fun x => (h.2 x).trans hMN⟩

theorem iterationError_nonnegative (dt E0 R : ℝ) (n : ℕ)
    (hdt : 0 ≤ dt) (hE0 : 0 ≤ E0) (hR : 0 ≤ R) :
    0 ≤ iterationError dt E0 R n := by
  have hL := force_lipschitz_nonnegative
  unfold iterationError growthFactor
  exact mul_nonneg (pow_nonneg (by positivity) _)
    (add_nonneg hE0 (mul_nonneg (mul_nonneg (by positivity) hdt) hR))

theorem iterationError_step (dt E0 R : ℝ) (n : ℕ)
    (hdt : 0 ≤ dt) (hR : 0 ≤ R) :
    growthFactor dt * iterationError dt E0 R n + dt * R ≤
      iterationError dt E0 R (n + 1) := by
  have hL := force_lipschitz_nonnegative
  have hA : 1 ≤ growthFactor dt := by
    unfold growthFactor
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg hL zero_le_one) hdt)
  have hpow : 1 ≤ growthFactor dt ^ (n + 1) := one_le_pow₀ hA
  have hdtR : 0 ≤ dt * R := mul_nonneg hdt hR
  calc
    growthFactor dt * iterationError dt E0 R n + dt * R =
        growthFactor dt ^ (n + 1) * (E0 + (n : ℝ) * dt * R) + dt * R := by
          unfold iterationError
          rw [pow_succ]
          ring
    _ ≤ growthFactor dt ^ (n + 1) * (E0 + (n : ℝ) * dt * R) +
          growthFactor dt ^ (n + 1) * (dt * R) := by
            have hscaled :
                dt * R ≤ growthFactor dt ^ (n + 1) * (dt * R) := by
              calc
                dt * R = 1 * (dt * R) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hpow hdtR
            linarith
    _ = iterationError dt E0 R (n + 1) := by
      unfold iterationError
      push_cast
      ring

theorem general_phase_iteration_bound
    (dt E0 R : ℝ)
    (reference lattice : ℕ → ScalarPhase)
    (residual : ℕ → Site → ℝ)
    (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (hreference : ∀ n, reference (n + 1) =
      phaseStepForced dt (residual n) (reference n))
    (hlattice : ∀ n, lattice (n + 1) = phaseStep dt (lattice n))
    (hinitial : PhaseErrorBound (reference 0) (lattice 0) E0)
    (hresidual : ∀ n, UniformBound (residual n) R) :
    ∀ n, PhaseErrorBound (reference n) (lattice n)
      (iterationError dt E0 R n) := by
  intro n
  induction n with
  | zero => simpa [iterationError] using hinitial
  | succ n ih =>
      rw [hreference n, hlattice n]
      have hstep := phaseStep_error_bound dt (iterationError dt E0 R n) R
        (residual n) (reference n) (lattice n) hdt0 hdt1
        (iterationError_nonnegative dt E0 R n hdt0 hE0 hR) hR ih
        (hresidual n)
      exact phaseErrorBound_mono hstep
        (iterationError_step dt E0 R n hdt0 hR)

theorem growth_power_exp_bound (dt T : ℝ) (n : ℕ)
    (hdt : 0 ≤ dt) (horizon : (n : ℝ) * dt ≤ T) :
    growthFactor dt ^ n ≤ Real.exp ((forceLipschitz + 1) * T) := by
  have hL := force_lipschitz_nonnegative
  let C := forceLipschitz + 1
  have hC : 0 ≤ C := add_nonneg hL zero_le_one
  have hbase : growthFactor dt ≤ Real.exp (C * dt) := by
    unfold growthFactor C
    simpa [add_comm] using Real.add_one_le_exp ((forceLipschitz + 1) * dt)
  have hbase0 : 0 ≤ growthFactor dt := by
    unfold growthFactor
    positivity
  have hp := pow_le_pow_left₀ hbase0 hbase n
  rw [← Real.exp_nat_mul] at hp
  calc
    growthFactor dt ^ n ≤ Real.exp ((n : ℝ) * (C * dt)) := hp
    _ ≤ Real.exp (C * T) := by
      apply Real.exp_monotone
      nlinarith
    _ = Real.exp ((forceLipschitz + 1) * T) := rfl

theorem iterationError_finite_time_bound (dt E0 R T : ℝ) (n : ℕ)
    (hdt : 0 ≤ dt) (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (horizon : (n : ℝ) * dt ≤ T) :
    iterationError dt E0 R n ≤
      Real.exp ((forceLipschitz + 1) * T) * (E0 + T * R) := by
  have hT : 0 ≤ T := le_trans (mul_nonneg (by positivity) hdt) horizon
  have hpow := growth_power_exp_bound dt T n hdt horizon
  have hinside : E0 + (n : ℝ) * dt * R ≤ E0 + T * R := by
    have hscaled := mul_le_mul_of_nonneg_right horizon hR
    linarith
  unfold iterationError
  exact mul_le_mul hpow hinside
    (add_nonneg hE0 (mul_nonneg (mul_nonneg (by positivity) hdt) hR))
    (Real.exp_nonneg _)

/-- Phase state reconstructed from two consecutive scalar lattice layers. -/
def phaseFromLayers (dt : ℝ) (u : ℕ → Site → ℝ) (n : ℕ) : ScalarPhase :=
  ⟨u (n + 1), fun x => (u (n + 1) x - u n x) / dt⟩

/-- Defect of a lattice history from the exact centered scalar recurrence. -/
def centeredResidual (dt : ℝ) (u : ℕ → Site → ℝ)
    (n : ℕ) (x : Site) : ℝ :=
  (u (n + 2) x - 2 * u (n + 1) x + u n x) / dt ^ 2 -
    scalarForce chi0 (u (n + 1)) x

theorem phaseFromLayers_forced_step (dt : ℝ) (u : ℕ → Site → ℝ)
    (n : ℕ) (hdt : dt ≠ 0) :
    phaseFromLayers dt u (n + 1) =
      phaseStepForced dt (centeredResidual dt u n) (phaseFromLayers dt u n) := by
  ext x <;>
    simp [phaseFromLayers, phaseStepForced, centeredResidual] <;>
    field_simp [hdt] <;> ring

theorem centeredResidual_eq_zero_iff (dt : ℝ)
    (u : ℕ → Site → ℝ) (n : ℕ) (x : Site) (hdt : dt ≠ 0) :
    centeredResidual dt u n x = 0 ↔
      u (n + 2) x = scalarNext chi0 dt (u n) (u (n + 1)) x := by
  unfold centeredResidual scalarNext
  field_simp [hdt]
  constructor <;> intro h <;> nlinarith

theorem general_layer_iteration_bound
    (dt E0 R : ℝ)
    (reference lattice : ℕ → Site → ℝ)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (hlattice : ∀ n x,
      lattice (n + 2) x = scalarNext chi0 dt (lattice n) (lattice (n + 1)) x)
    (hinitial : PhaseErrorBound (phaseFromLayers dt reference 0)
      (phaseFromLayers dt lattice 0) E0)
    (hresidual : ∀ n, UniformBound (centeredResidual dt reference n) R) :
    ∀ n, PhaseErrorBound (phaseFromLayers dt reference n)
      (phaseFromLayers dt lattice n) (iterationError dt E0 R n) := by
  apply general_phase_iteration_bound dt E0 R
    (phaseFromLayers dt reference) (phaseFromLayers dt lattice)
    (centeredResidual dt reference) hdt0.le hdt1 hE0 hR
  · exact fun n => phaseFromLayers_forced_step dt reference n hdt0.ne'
  · intro n
    rw [phaseFromLayers_forced_step dt lattice n hdt0.ne']
    have hz : centeredResidual dt lattice n = fun _ => 0 := by
      funext x
      exact (centeredResidual_eq_zero_iff dt lattice n x hdt0.ne').2
        (hlattice n x)
    simp [hz, phaseStep, phaseStepForced]
  · exact hinitial
  · exact hresidual

theorem general_layer_finite_time_bound
    (dt E0 R T : ℝ) (n : ℕ)
    (reference lattice : ℕ → Site → ℝ)
    (hdt0 : 0 < dt) (hdt1 : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (horizon : (n : ℝ) * dt ≤ T)
    (hlattice : ∀ j x,
      lattice (j + 2) x = scalarNext chi0 dt (lattice j) (lattice (j + 1)) x)
    (hinitial : PhaseErrorBound (phaseFromLayers dt reference 0)
      (phaseFromLayers dt lattice 0) E0)
    (hresidual : ∀ j, UniformBound (centeredResidual dt reference j) R) :
    PhaseErrorBound (phaseFromLayers dt reference n)
      (phaseFromLayers dt lattice n)
      (Real.exp ((forceLipschitz + 1) * T) * (E0 + T * R)) := by
  exact phaseErrorBound_mono
    (general_layer_iteration_bound dt E0 R reference lattice hdt0 hdt1 hE0 hR
      hlattice hinitial hresidual n)
    (iterationError_finite_time_bound dt E0 R T n hdt0.le hE0 hR horizon)

end
end KleinGordonFormal
