/-
Copyright (c) 2026 Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ahmed Bou-Rabee
-/

/-
Modified for Critical2DKPZ, 2026.
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout.

This file includes code from Lattice-Probability, copyright 2026 Ahmed Bou-Rabee.
The earlier file is licensed under Apache-2.0.
https://github.com/nitromannitol/Lattice-Probability/blob/9d44b4d4670df393bb86ac5a4e042f215001cddf/LatticeProb/Walk/Fourier.lean
-/

module

import LeanPool.CriticalPolymerMoments.RandomWalk.Port.Walk.Character
public import LeanPool.CriticalPolymerMoments.RandomWalk.Port.Walk.SRW
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The walk characteristic function and Fourier torus

The characteristic function of one simple random walk step is the average of the
coordinate cosines, and the Fourier torus carries restricted Lebesgue measure. -/

@[expose] public section

noncomputable section

namespace LatticeProb

open MeasureTheory

/-! ### The torus, the character and the Fourier representation -/


/-- The characteristic function `φ(θ) = d^{-1} ∑_j cos θ_j` of one step of the
simple random walk on `ℤ^d`. -/
def charFn (d : ℕ) (θ : Fin d → ℝ) : ℝ := (∑ i, Real.cos (θ i)) / d

/-- Lebesgue measure on the torus `[-π, π]^d`, as a measure on `Fin d → ℝ`. -/
def torusMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => volume.restrict (Set.Icc (-Real.pi) Real.pi)




end LatticeProb

end
