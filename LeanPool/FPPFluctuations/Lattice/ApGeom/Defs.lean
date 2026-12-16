/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs

/-! The half-width in the lattice slope chart. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance

/-- The symmetric half-width `u` of aperture.tex eq. `sym` (l.360–364): the largest `u ≥ 0`
with `d_t(u) ≤ q`; for `q > 0` it is the unique positive solution of `d_t(u) = q`
(`symWidth_spec`, `symWidth_unique`). In aperture's notation `u = symWidth μ t (Q/n)`, `w = n u`. -/
noncomputable def symWidth (μ : PtNorm 1) (t q : ℝ) : ℝ :=
  sSup {u : ℝ | 0 ≤ u ∧ secondDiff μ t u ≤ q}

end FPPLattice
