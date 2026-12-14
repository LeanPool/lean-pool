/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Aperture tail parameters and records

Definitions for the trial bound and the regular record sequence in aperture.tex, §3.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Filter Set
open scoped ENNReal

/-- aperture.tex eq. `Q` (l.317): `q(s, t, z) = s^{1/3} z + s^{8/15} |t − t₀|^{3/5} z^{7/10}`. -/
noncomputable def apertureQ (t₀ s t z : ℝ) : ℝ :=
  s ^ ((1 : ℝ) / 3) * z + s ^ ((8 : ℝ) / 15) * |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)

/-- The set of admissible tail parameters at length `s` (aperture.tex eq. `trial` l.319–321):
`a ≥ 1` such that for every `y` with `|y| ≤ 2s` and every `x ≥ 1`,
`P(|T(0,(s,y)) − s g(y/s)| > q(s, y/s, a x)) ≤ e^{−x}`. -/
def IsApertureAdmissible (P : Measure (Config 1)) (μ : PtNorm 1) (t₀ : ℝ) (s : ℕ) (a : ℝ) : Prop :=
  1 ≤ a ∧ ∀ y : ℤ, |(y : ℝ)| ≤ 2 * s → ∀ x : ℝ, 1 ≤ x →
    P {ω | apertureQ t₀ s ((y : ℝ) / s) (a * x) <
        |(passageTime ω 0 (vtx s y) : ℝ) - s * slopeCost μ ((y : ℝ) / s)|} ≤
      ENNReal.ofReal (Real.exp (-x))

/-- The tail parameter `a(s)` (aperture.tex l.319): the infimum of the admissible `a`. -/
noncomputable def apertureA (P : Measure (Config 1)) (μ : PtNorm 1) (t₀ : ℝ) (s : ℕ) : ℝ :=
  sInf {a : ℝ | IsApertureAdmissible P μ t₀ s a}

/-- The record sequence of aperture.tex l.323–335 (P-RECORD, `ApRecord/Defs.lean`): records
`n j` of the tail parameter with `a(n j) → ∞`, the regularity (reg), and witnesses `y j, x j` of the
failure of admissibility at `a(n j)/2` (eq. `fail` with `c₀ = 1/3` follows, `Q = q(n, y/n,
  a x)`). -/
structure ApertureRecordSeq (P : Measure (Config 1)) (μ : PtNorm 1) (t₀ : ℝ) where
  /-- Length scale at each stage of the aperture sequence. -/
  n : ℕ → ℕ
  strictMono : StrictMono n
  one_le : ∀ j, 1 ≤ n j
  tendsto : Tendsto (fun j => apertureA P μ t₀ (n j)) atTop atTop
  reg : ∀ j s, 1 ≤ s →
    apertureA P μ t₀ s ≤ apertureA P μ t₀ (n j) * max 1 (((s : ℝ) / n j) ^ ((1 : ℝ) / 4))
  /-- Integer terminal height at each stage. -/
  y : ℕ → ℤ
  abs_y_le : ∀ j, |(y j : ℝ)| ≤ 2 * n j
  /-- Normalized transverse endpoint associated with each stage. -/
  x : ℕ → ℝ
  one_le_x : ∀ j, 1 ≤ x j
  fail : ∀ j, ENNReal.ofReal (Real.exp (-x j)) <
    P {ω | apertureQ t₀ (n j) ((y j : ℝ) / n j) (apertureA P μ t₀ (n j) / 2 * x j) <
      |(passageTime ω 0 (vtx (n j) (y j)) : ℝ) - n j * slopeCost μ ((y j : ℝ) / n j)|}

end FPPLattice
