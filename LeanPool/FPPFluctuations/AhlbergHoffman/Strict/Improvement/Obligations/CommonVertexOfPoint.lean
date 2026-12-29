/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Excess
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonVertexOfPointAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.FlatFace
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Statements.Roads.RoadGeometry

/-!
# From a common point to a common vertex (Part V, Lemma 4.1)

Source: Part V, Section 4.1 (proof of Lemma 4.1: "If it is interior to a common edge, either
endpoint is within `2δ`,
since a lattice step is at most `2K_lat/n ≤ δ`. Its nominal parameter is within `3δ` of the crossing
value on each road.
These occurrences are in the inspected portions."). Deterministic. Same tracking hypotheses as
`commonPoint_exists`, a common point `z/n` of the two polygonal curves with both `(A,B)` coordinates
within `2r` of `o`, and the paper's
size condition `n ≥ K_lat / r` (`K_lat = latticeConstant g`). Then there are vertex occurrences `kA`
of `p` and `kB` of
`p'` at the same lattice vertex, with nominal parameters within `6r = 3δ` of the crossing
parameters. Proof: two distinct
edges of `ℤ²` that meet as segments share an endpoint, which is then the meeting point; if the edges
coincide take an
endpoint of it. The vertex is within one edge, of oblique length at most `K_lat/n ≤ r`, of the
point, so its `(A,B)` coordinates
are within `2r + (4/3) r` of `o`; tracking at the vertex occurrence then gives the clock bound
`2r + (4/3) r + (4/3) r ≤ 6r`. Used by `crossingVertex_spec`; needs no probability.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- A common point of two tracked polygonal roads yields a common vertex with nominal parameters
within `6r` (Part V, Section 4.1).
-/
theorem commonVertex_of_commonPoint {μ : PlaneNorm} (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+)
    (hn : latticeConstant g / ((g.s : ℝ) / 1000) ≤ (n : ℝ))
    (p p' : ParametrizedWalk) (zA zB : ℤ × ℤ) (tA tB : ℝ) (o : Plane)
    (hoA : o = (1 / (n : ℝ)) • toPlane zA + tA • directionA g)
    (hoB : o = (1 / (n : ℝ)) • toPlane zB + tB • directionB g)
    (hp : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane zA -
      p.val.2 u • directionA g)‖ ≤ (g.s : ℝ) / 1000)
    (hp' : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p' u - (1 / (n : ℝ)) • toPlane zB -
      p'.val.2 u • directionB g)‖ ≤ (g.s : ℝ) / 1000)
    (u u' : ℝ) (hu : walkPoint p u = walkPoint p' u')
    (hclose : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • walkPoint p u - o) i| ≤ 2 * ((g.s : ℝ) /
      1000)) :
    ∃ kA kB : ℤ, p'.val.1 kB = p.val.1 kA ∧ |p.val.2 kA - tA| ≤ 6 * ((g.s : ℝ) / 1000) ∧
      |p'.val.2 kB - tB| ≤ 6 * ((g.s : ℝ) / 1000) := by
  exact commonVertex_aux g n hn p p' zA zB tA tB o hoA hoB hp hp' u u' hu hclose

end AhlbergHoffman.Strict.Improvement
