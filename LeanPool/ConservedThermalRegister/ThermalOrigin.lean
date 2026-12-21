/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ExactOrigin

/-! # Thermal Origin -/

@[expose] public section
namespace C200.Physical
open Finset U3 Filter
open scoped ENNReal Topology
noncomputable section

/-- The actual unnormalized Boltzmann site weight with arbitrary real offset and temperature.
-/
def boltzmann (u T : ℝ) (n : ℤ) :=
  Real.exp (-((n : ℝ) - u) ^ 2 / (2 * T))

/-- Completing the square bounds each unbounded integer tail by a geometric
series; no hard cutoff is introduced into the discrete Gaussian. -/
theorem boltzmann_summable (u : ℝ) {T : ℝ} (hT : 0 < T) : Summable (boltzmann u T) :=
  by
  have geo : Summable (fun n : ℕ => Real.exp (-1) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply
      Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _
        (geo.mul_left (Real.exp (u + T / 2)))
    intro n; rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < 2 * T)).2
    nlinarith [sq_nonneg ((n : ℝ) - u - T)]
  · apply
      Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) _
        (geo.mul_left (Real.exp (-u + T / 2)))
    intro n; rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < 2 * T)).2
    nlinarith [sq_nonneg ((n : ℝ) + u - T)]

/-- Thermal single-site PMF on all of ℤ, not the earlier finite biased-bit example. -/
def thermalSite (u T : ℝ) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (boltzmann u T n / ∑' m, boltzmann u T m)

/-- The thermal partition function is finite and strictly positive at every T>0. -/
theorem partition_pos (u : ℝ) {T : ℝ} (hT : 0 < T) : 0 < ∑' n, boltzmann u T n :=
  (boltzmann_summable u hT).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- Full normalization of the offset discrete Gaussian, exactly on the manuscript's lattice.
-/
theorem thermalSite_norm (u : ℝ) {T : ℝ} (hT : 0 < T) : ∑' n, thermalSite u T n = 1 :=
  by
  unfold thermalSite
  have z := partition_pos u hT
  rw [←
    ENNReal.ofReal_tsum_of_nonneg (f := fun n => boltzmann u T n / ∑' m, boltzmann u T m)
      (fun n => div_nonneg (Real.exp_pos _).le z.le) ((boltzmann_summable u hT).div_const _),
    tsum_div_const, div_self z.ne', ENNReal.ofReal_one]

/-- Neither tail is truncated: every integer has positive thermal mass. -/
theorem thermalSite_pos (u : ℝ) {T : ℝ} (hT : 0 < T) (n : ℤ) : 0 < thermalSite u T n :=
  ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (partition_pos u hT))

/-- The printed ideal exact-origin equation for the normalized, full-support Gibbs register
and its signed shared-origin reports. Explicitly **not** a dynamical hold/coding theorem. -/
theorem thermal_exact_origin (u : ℝ) {T : ℝ} (hT : 0 < T) (d K : ℕ)
    (D : (Fin K → G d) → G d → ℝ≥0∞) (hn : ∀ y, ∑ g, D y g ≤ 1) :
    experiment K (chargeMass (thermalSite u T) d) (fun g y => (D y g).toReal) ≤
        (1 - rho (thermalSite u T) K / 2) ^ d ∧
      experiment K (chargeMass (thermalSite u T) d)
          (fun g y => chargeLoss g (originDecoder K d (chargeMass (thermalSite u T) d) y)) ≤
        d * (Real.sqrt (1 - (integerCapacity (thermalSite u T)) ^ 2) ^ K / 2) :=
  integer_exact_origin _ (thermalSite_norm u hT) d K D hn

end
end C200.Physical
