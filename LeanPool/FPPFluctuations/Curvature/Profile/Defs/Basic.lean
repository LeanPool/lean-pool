/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegFlat.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Scales, offsets, and cost profiles for planar strip crossings. -/

@[expose] public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- `W_s = Q_s²` (d:units, pl:2240–2243). -/
noncomputable def scaleW (μ : PtNorm 1) (s t : ℝ) : ℝ := scaleR μ s t ^ 2

/-- `u_s = W_s / s` (d:units, pl:2240–2243). -/
noncomputable def scaleU (μ : PtNorm 1) (s t : ℝ) : ℝ := scaleR μ s t ^ 2 / s

/-- The vertical offset `Y(x) = x₂ − h − t x₁` of a site from the reference line of slope `t`
through `(0, h)` (pl:2460–2462); `Y(y) − Y(x) = P(y − x)` and `P(z) = lineOffset t 0 z`. -/
def lineOffset (t h : ℝ) (x : Vertex 1) : ℝ := (x.2 0 : ℝ) - h - t * x.1

/-- `K(l, y) = l e_t(y / l)` (g:shape, pl:2432–2434), `e_t(u) = g(t+u) − g(t) − g'(t) u`. -/
noncomputable def profileK (μ : PtNorm 1) (t l y : ℝ) : ℝ :=
  l * regTangent μ t (deriv (slopeCost μ) t) (y / l)

/-- `E_s(B) = s d_t(B u_s)` (g:shape, pl:2432–2434). -/
noncomputable def profileE (μ : PtNorm 1) (t s B : ℝ) : ℝ :=
  s * secondDiff μ t (B * scaleU μ s t)

/-- `H_s(x, y) = 2 + (|Y(x)| + |Y(y)|) / W_s` (g:H, pl:2463–2465). -/
noncomputable def profileH (μ : PtNorm 1) (t h s : ℝ) (x y : Vertex 1) : ℝ :=
  2 + (|lineOffset t h x| + |lineOffset t h y|) / scaleW μ s t

/-- `h(p) = min_t (g(t) − p t)` (g:dual, pl:2505–2507). -/
noncomputable def dualSlopeCost (μ : PtNorm 1) (p : ℝ) : ℝ :=
  ⨅ t : ℝ, (slopeCost μ t - p * t)

/-- Linear interpolation of a function on `ℤ` (pl:2563). -/
noncomputable def linInterp (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋ + (x - ⌊x⌋) * (f (⌊x⌋ + 1) - f ⌊x⌋)

end FPPCurvature
