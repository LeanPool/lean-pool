/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTest.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Movement cutoffs and direction predicates for near-optimal strip routes (power.tex). -/

public section

namespace FPPLattice

open CurvatureVariance

/-- All sufficiently long displacements incident to the indexed vertex point forward in walk order.
-/
@[expose] def PowForwardAt {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v)
    (j : ℕ) (m : ℝ) : Prop :=
  ∀ i : ℕ, i ≤ γ.length →
    let d := point (γ.getVert (max i j)) - point (γ.getVert (min i j))
    m / 4 ≤ ‖d‖ → ‖d‖ / 3 ≤ d.fst

/-- The movement distance in the first regime of power.tex. -/
@[expose] noncomputable def powFirstMove (a : ℝ) (n : ℕ) : ℕ :=
  ⌈Real.log n * Real.exp (-((Real.log (Real.log n)) ^ (a / 200)))⌉₊

/-- The slope derivative varies by at most the prescribed logarithmic tolerance on the window. -/
@[expose] def PowSlowWindow (n : ℕ) (t w : ℝ) (μ : PtNorm 1) : Prop :=
  2 ≤ n ∧ ∀ u : ℝ, |u| ≤ w / (2 * n) →
    |deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t| ≤ (Real.log n) ^ (-50 : ℝ)

end FPPLattice
