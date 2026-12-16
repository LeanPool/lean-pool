/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Convex.Defs
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
public import LeanPool.FPPFluctuations.Lattice.ScWidth.Defs

/-! The linear form, width, and adapted chart for the upper estimate (pl:869–887, 993–1008). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The linear form `ζ = (g(t) − t p, p)` of (u:linear) on a physical point. -/
noncomputable def upperForm (μ : PtNorm 1) (t p : ℝ) (z : Pt 1) : ℝ :=
  (slopeCost μ t - t * p) * z.fst + p * z.snd 0

/-- (u:orient)/(u:adapted) (pl:993–1008): the physical point of adapted coordinates `(r, Y)`,
`(x₁, x₂) = n r (1, t) + w' Y (−σ, 1)`, `w' = w/Λ`, `Λ = 1 + σ t`. -/
noncomputable def upperAdaptedPoint (σ n t w r Y : ℝ) : Pt 1 :=
  pt2 (n * r - σ * (w / (1 + σ * t)) * Y) (t * n * r + (w / (1 + σ * t)) * Y)

/-- Adapted coordinates `(r, Y)` of a vertex `q` (relative position), inverse of (u:adapted):
`r = (x₁ + σ x₂)/(Λ n)`, `Y = (x₂ − t n r)/w'`. -/
noncomputable def upperAdaptedR (σ : ℤ) (n t : ℝ) (q : Vertex 1) : ℝ :=
  ((q.1 : ℝ) + σ * (q.2 0 : ℝ)) / ((1 + σ * t) * n)

/-- Rescaled transverse coordinate in the adapted chart. -/
noncomputable def upperAdaptedY (σ : ℤ) (n t w : ℝ) (q : Vertex 1) : ℝ :=
  ((q.2 0 : ℝ) - t * n * upperAdaptedR σ n t q) / (w / (1 + σ * t))

/-- `w` of (u:width) at `Q = B_Z(n,t)` (pl:869–871). -/
noncomputable def upperWidth (μ : PtNorm 1) (ρ Z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  scWidth μ n t (envelopeB μ ρ Z n t)

/-- `p` of (u:width): the symmetric secant at `u = w/n`. -/
noncomputable def upperSecant (μ : PtNorm 1) (ρ Z : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  symmSecant μ t (upperWidth μ ρ Z n t / n)

end FPPCurvature
