/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import Mathlib.Data.EReal.Basic

/-! Arrival offers, strict competition labels, and destinations in a strip shift. -/

@[expose] public section

open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

/-- The arrival time at `x` from the finite source set `S` with real starting offers `o`, through
the strip `[a, b] × ℤ`: `min_{s ∈ S} (o s + d(s, x))` (lattice.tex eq. `two` l.226–229; aperture.tex
l.212–215); `⊤` if `S` is empty or `x` is not reachable. -/
noncomputable def offerTime (a b : ℤ) (ω : Config 1) (S : Finset (Vertex 1)) (o : Vertex 1 → ℝ)
    (x : Vertex 1) : EReal :=
  ⨅ s ∈ S, ((o s : EReal) + ((stripTime a b ω s x : ℝ≥0∞) : EReal))

/-- The exploration label of an edge (lattice.tex l.274, aperture.tex l.269): `true` (type `A`)
when an endpoint of the edge with the least arrival time `min(A, B)` among the two endpoints is
strictly earlier for the family `A = (SA, oA)` than for `B = (SB, oB)`, `false` otherwise.
On the no-tie event `OfferNoTies` this is the strict type of the first reached endpoint. -/
noncomputable def edgeLabel (a b : ℤ) (ω : Config 1) (SA : Finset (Vertex 1)) (oA : Vertex 1 → ℝ)
    (SB : Finset (Vertex 1)) (oB : Vertex 1 → ℝ) (e : Edge 1) : Bool := by
  classical
  exact decide (∃ x ∈ (e : Sym2 (Vertex 1)),
    offerTime a b ω SA oA x < offerTime a b ω SB oB x ∧
      ∀ y ∈ (e : Sym2 (Vertex 1)),
        min (offerTime a b ω SA oA x) (offerTime a b ω SB oB x) ≤
          min (offerTime a b ω SA oA y) (offerTime a b ω SB oB y))

/-- No ties between the two families at strip vertices: `A(x) ≠ B(y)` for all strip vertices
`x, y` (for almost every lag `c` this holds almost surely; lattice.tex l.232). -/
def OfferNoTies (a b : ℤ) (ω : Config 1) (SA : Finset (Vertex 1)) (oA : Vertex 1 → ℝ)
    (SB : Finset (Vertex 1)) (oB : Vertex 1 → ℝ) : Prop :=
  ∀ x y : Vertex 1, InStrip a b x → InStrip a b y →
    offerTime a b ω SA oA x ≠ offerTime a b ω SB oB y

/-- The destination of an edge in the shift coupling (lattice.tex l.276, aperture.tex l.288):
type `A` edges move by `σ e₂`, type `B` edges stay. -/
noncomputable def shiftDest (σ : ℤ) (l : Bool) (e : Edge 1) : Edge 1 :=
  if l then (CurvatureVariance.Infra.Percolation.latticeShift ((0 : ℤ), fun _ => σ)).mapEdgeSet e
  else e

end FPPLattice
