/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.MaximalStep.Constants

/-!
# Quantitative weak KAM: data, validity, explicit constants and thresholds

The numerical projection `QuantitativeData` of `bpP:p11a:sec-q-thm#data`, its validity predicates,
the explicit cutoff constant, the Fourier-cutoff constant `cN`, `gamma`, `tbar`, `tflat`, `xibar`,
`lambdaFlat` and the data-only `thresholds`, together with `p11cOldThreshold` (comparison only).
`QuantitativeData.cN_eq_p11C` identifies `cN` with the upstream constant `p11C` of
`fourier_cutoff`.
-/

@[expose] public noncomputable section
open Set Metric Real MeasureTheory Function
open scoped ContDiff Topology
namespace KAM.Planetary

/- Quantitative/Thresholds: local numerical projection of sec-q-thm#data.
The cutoff constant below is its explicit source formula, not an arbitrary positive input. -/
/-- Analytic widths, frequency bounds, and measure data for the quantitative thresholds. -/
structure QuantitativeData (N : ℕ) where
  /-- Finite-type order in the measure estimate. -/
  mu : ℕ
  /-- Power used in the scalar frequency projection. -/
  rho : ℕ
  /-- Diophantine exponent in the selection condition. -/
  tau : ℝ
  /-- Radius of the complex action neighbourhood. -/
  vartheta : ℝ
  /-- Width of the analytic angle strip. -/
  s : ℝ
  /-- Positive lower bound in the finite-type condition. -/
  beta : ℝ
  /-- Upper bound in the derivative estimates for the measure theorem. -/
  M : ℝ
  /-- Upper analytic bound entering the size estimates. -/
  M0 : ℝ
  /-- Upper bound for the Hessian of the integrable Hamiltonian. -/
  C1 : ℝ
  /-- Allowed measure loss on the selected action set. -/
  epsLoss : ℝ
  /-- Compact starting set for the quantitative selection. -/
  K : Set (Fin N → ℝ)

/-- Numerical inequalities required for the threshold estimates. -/
def QuantitativeData.NumericalValid {N : ℕ} (d : QuantitativeData N) : Prop :=
  1 ≤ N ∧ 1 ≤ d.mu ∧ (d.rho = 1 ∨ d.rho = 2) ∧
  (N : ℝ) * d.mu / d.rho - 1 < d.tau ∧ 0 ≤ d.tau ∧
  0 < d.vartheta ∧ d.vartheta ≤ 1 ∧ 0 < d.s ∧ d.s ≤ 1 ∧
  1 ≤ d.C1 ∧ 0 < d.M0 ∧ 0 < d.beta ∧ d.beta ≤ d.M ∧
  IsCompact d.K ∧ 0 < d.epsLoss ∧ ENNReal.ofReal d.epsLoss < volume d.K

/-- Numerical hypotheses together with the required geometry of the action set. -/
def QuantitativeData.Valid {N : ℕ} (d : QuantitativeData N) : Prop :=
  d.NumericalValid ∧ (N : ℝ) - 1 < d.tau ∧ d.beta ≤ 1

/-- Compactly supported polynomial bump on the real line. -/
def p11cBump (mu : ℕ) (x : ℝ) : ℝ := (max 0 (1 - x ^ 2)) ^ (mu + 1)
/-- The bump normalized to have integral one. -/
def p11cMollifier (mu : ℕ) (x : ℝ) : ℝ :=
  p11cBump mu x / ∫ y : ℝ, p11cBump mu y

/-- Integral of the absolute value of the indicated mollifier derivative. -/
def p11cMollifierMass (mu j : ℕ) : ℝ := ∫ x : ℝ, |iteratedDeriv j (p11cMollifier mu) x|
/-- Uniform derivative factor for the cutoff obtained from the coordinate mollifiers. -/
def p11cCutoffDerivative (N mu k : ℕ) : ℝ :=
  (N : ℝ) ^ k * sSup {v : ℝ | ∃ a : Fin N → ℕ,
    (∑ i, a i) = k ∧ v = ∏ i, p11cMollifierMass mu (a i)}
/-- Common derivative bound entering the quantitative construction of the cutoff. -/
def p11cCutoffConstant (N mu : ℕ) : ℝ :=
  sqrt N * sSup {v : ℝ | ∃ k ≤ mu, v = (4 : ℝ) ^ k *
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p11cCutoffDerivative N mu j *
      ((k - j : ℕ) : ℝ) ^ (k - j)}

/-- Diameter of the compact action set. -/
def QuantitativeData.diameter {N : ℕ} (d : QuantitativeData N) : ℝ := Metric.diam d.K
/-- Geometric contraction factor in the quantitative KAM iteration. -/
def QuantitativeData.varpi {N : ℕ} (d : QuantitativeData N) : ℝ :=
  (2 : ℝ) ^ (-(2 * (2 * (d.tau + 1) * (d.mu + 1) + N + 4)))
/-- Dimension-dependent prefactor in the Fourier tail estimate. -/
def QuantitativeData.cN (N : ℕ) : ℝ :=
  2 * (1 + 1 / π) * (3 * N / (exp 1 * π)) ^ (N - 1)
/-- Initial coefficient in the control of the analytic iteration. -/
def QuantitativeData.A0 {N : ℕ} (d : QuantitativeData N) : ℝ := log (16 * cN N / d.varpi)
/-- Constant in the measure bound for excluded small divisors. -/
def QuantitativeData.cDio {N : ℕ} (d : QuantitativeData N) : ℝ :=
  2 ^ (N + 2) * d.mu * (sqrt N * d.diameter) ^ (N - 1) * (d.M / d.beta) *
    (1 + (4 + 1 / d.vartheta) * sqrt N * d.diameter) * d.beta ^ (-(1 / (d.mu : ℝ))) *
    (N : ℝ) ^ ((d.rho : ℝ) / (2 * d.mu)) * 2 * 3 ^ (N - 1) *
      (1 + 1 / ((d.rho : ℝ) * (d.tau + 1) / d.mu - N))
/-- The chosen small-divisor constant in the quantitative theorem. -/
def QuantitativeData.gamma {N : ℕ} (d : QuantitativeData N) : ℝ :=
  min ((1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (d.beta / 4) ^ (1 / (d.rho : ℝ)))
    ((d.epsLoss / d.cDio) ^ ((d.mu : ℝ) / d.rho)) / 2

/-- A bound on the admissible width of the parameter neighbourhood. -/
def QuantitativeData.tbar {N : ℕ} (d : QuantitativeData N) : ℝ :=
  1 + 16 / (π * d.s) * (|d.A0| + N * log (32 * N / d.s))
/-- The smaller parameter width selected for the iteration. -/
def QuantitativeData.tflat {N : ℕ} (d : QuantitativeData N) : ℝ :=
  min (d.vartheta / sqrt N) (d.gamma * d.tbar ^ (-d.tau - 1) / (4 * d.C1))
/-- Upper bound entering the size of the perturbative correction. -/
def QuantitativeData.xibar {N : ℕ} (d : QuantitativeData N) : ℝ :=
  (2 : ℝ) ^ (d.tau + 1) * (1 + 1 / (d.s / 24) + 1 / d.tflat + d.tbar * (d.s / 24))
/-- Maximum allowed value of the quantitative smallness parameter. -/
def QuantitativeData.thetaMax {N : ℕ} (d : QuantitativeData N) : ℝ :=
  if d.rho = 1 then d.beta / 2 else min d.beta (d.beta / (2 ^ (d.mu + 1) * (2 * d.M0 + d.beta)))
/-- The chosen sufficiently small upper bound on the perturbation. -/
def QuantitativeData.lambdaFlat {N : ℕ} (d : QuantitativeData N) : ℝ :=
  min (min (d.tflat / 8)
    (min (d.varpi / 2) ((2 : ℝ) ^ (-10 : ℤ) / d.xibar) *
      (π * d.gamma * (d.s / 24) ^ (N + 1) / (18 * N * (4 * N + 5) * 2 ^ N * d.tbar ^ d.tau))))
    (d.thetaMax * d.tflat ^ d.mu / (4 * p11cCutoffConstant N d.mu))
/-- The bundled constants and smallness thresholds for the quantitative construction. -/
def thresholds {N : ℕ} (d : QuantitativeData N) : ℝ := d.lambdaFlat ^ 2 / (2 * N * d.C1)

/-- Old threshold's numerical projection, for comparison only (admParams reconciliation). -/
def p11cOldThreshold {N : ℕ} (d : QuantitativeData N) : ℝ :=
  let T := max 1 (16 / (π * d.s) * (d.A0 + N * log (32 * N / d.s)))
  let t := min (d.vartheta / sqrt N) (d.gamma * T ^ (-d.tau - 1) / (4 * d.C1))
  let X := (2 : ℝ) ^ (d.tau + 1) * (1 + t / (d.s / 24) + (d.s / 24) / t + T * (d.s / 24))
  let l := min (min (d.C1 * t / 8) (min (d.varpi / 2) ((2 : ℝ) ^ (-10 : ℤ) / X) *
    (π * d.gamma * (d.s / 24) ^ (N + 1) / (18 * N * (4 * N + 5) * 2 ^ N * T ^ d.tau))))
    (d.thetaMax * t ^ d.mu / (4 * p11cCutoffConstant N d.mu))
  l ^ 2 / (2 * N * d.C1)

/-- `cN` is the upstream Fourier-cutoff constant `p11C` (`fourier_cutoff`), by definition. -/
theorem QuantitativeData.cN_eq_p11C (N : ℕ) : QuantitativeData.cN N = p11C N := rfl

end KAM.Planetary
