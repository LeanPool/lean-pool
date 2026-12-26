/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.ToPlane
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.WalkPoint
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.ParametrizedWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallCrossingAux

/-!
# Planar separation of a lattice walk and a tracked road

Source: Part V, Section 7.3 ("Trim it between its last hit of a longitudinal strip face before its
first hit of the
other … Two transverse faces beyond the whole mark square complete a rectangle. The wall crosses
between the
transverse faces by properness and tracking. Planar separation gives a meeting. The first meeting is
a vertex, since
the arc starts outside the strip and must enter a shared lattice edge through an endpoint.").
Deterministic planar topology in linear coordinates `T` of the plane (for the application `T x =
abCoord g (n⁻¹ x)`,
the `(A,B)` coordinates of scaled space). A road `p` (a parametrized lattice walk) whose points stay
in the strip
`|T_t - w| ≤ ρ` (tracking) and whose points reach longitudinal levels `≤ sLo` and `≥ sHi`, and a
finite lattice walk `γ`
inside the open slab `sLo < T_{t'} < sHi` that starts to the left of the strip (`T_t < w - ρ`) and
ends to its right
(`T_t > w + ρ`) have a common vertex: some vertex of `γ` is a vertex occurrence of the road. (Used
by
`selectedCuts` for each mark, with `T_t` the transverse signed coordinate, the tested wall as `p`,
`ρ = 2r` coming
from tracking and the coordinate comparison, and the slab and the arc from the mark square and the
terminal arc.)
Proof: clip the polylines of `γ` and of the road to the rectangle `[w - ρ, w + ρ] × [sLo, sHi]` (in
the `T`
coordinates, polylines are continuous), apply `planarCrossing`; the intersection point lies on a
unit
lattice edge of each walk, and two unit lattice edges meet only at common endpoints, so it is a
shared vertex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A lattice walk crossing a tracked road within a slab shares a vertex with it (Part V, Section
7.3).
-/
theorem wall_crossing (T : Plane ≃L[ℝ] (Fin 2 → ℝ)) (t t' : Fin 2) (htt : t ≠ t')
    (w ρ sLo sHi : ℝ) (p : ParametrizedWalk)
    (hstrip : ∀ u : ℝ, |T (walkPoint p u) t - w| ≤ ρ)
    (hspan : ∃ uLo uHi : ℝ, T (walkPoint p uLo) t' ≤ sLo ∧ sHi ≤ T (walkPoint p uHi) t')
    {a b : ℤ × ℤ} (γ : grid.Walk a b)
    (hbox : ∀ y ∈ γ.support, sLo < T (toPlane y) t' ∧ T (toPlane y) t' < sHi)
    (hleft : T (toPlane a) t < w - ρ) (hright : w + ρ < T (toPlane b) t) :
    ∃ y ∈ γ.support, ∃ j : ℤ, p.val.1 j = y := by
  exact WallCrossingAux.wall_crossing_aux T t t' htt w ρ sLo sHi p hstrip hspan γ hbox hleft hright

end AhlbergHoffman.Strict.Improvement
