/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

/- Modified for Lean Pool.
The port extracts these declarations into a separate importable module. -/

module

public import LeanPool.SteinEquidissection.AreaForm
public import Mathlib.Data.Fintype.Prod

/-! # Darts and flows on finite multigraphs -/

@[expose] public section

namespace SteinEquidissection

/-- A finite multigraph is given by two maps `src dst : E → V` sending an edge to its two
endpoints. An oriented edge (a *dart*) is a pair `(e, b) : E × Bool`; the dart `(e, false)` runs
from `src e` to `dst e` and the opposite dart `(e, true)` runs from `dst e` to `src e`.
`dartSrc src dst d` is the source vertex of the dart `d`. -/
def dartSrc {V E : Type*} (src dst : E → V) (d : E × Bool) : V :=
  if d.2 then dst d.1 else src d.1

/-- The finite set of darts (oriented edges) whose source is the vertex `v`. -/
def dartsAt {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V) (v : V) :
    Finset (E × Bool) :=
  Finset.univ.filter fun d => dartSrc src dst d = v

/-- The multigraph `(V, E, src, dst)` is loopless and trivalent: no edge joins a vertex to
itself, and every vertex is the source of exactly three darts. Multiple edges are allowed. -/
def IsTrivalent {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V) : Prop :=
  (∀ e, src e ≠ dst e) ∧ ∀ v, (dartsAt src dst v).card = 3

/-- `f` is a flow on the multigraph `(V, E, src, dst)` with values in the abelian group `A`:
opposite darts carry opposite values, and at every vertex the values of the outgoing darts sum
to zero. -/
def IsFlow {V E A : Type*} [Fintype E] [DecidableEq V] [AddCommGroup A] (src dst : E → V)
    (f : E × Bool → A) : Prop :=
  (∀ e b, f (e, !b) = -f (e, b)) ∧ ∀ v, ∑ d ∈ dartsAt src dst v, f d = 0

/-- `A` is a choice of vertex areas for the `K²`-valued labelling `f`: for every vertex `v`,
`A v = ω(f d₁, f d₂)` for two distinct darts `d₁`, `d₂` with source `v`. For a flow on a trivalent
graph this determines `A v` up to sign, and every choice of signs is allowed. -/
def IsVertexArea {V E K : Type*} [Fintype E] [DecidableEq V] [CommRing K] (src dst : E → V)
    (f : E × Bool → K × K) (A : V → K) : Prop :=
  ∀ v, ∃ d₁ ∈ dartsAt src dst v, ∃ d₂ ∈ dartsAt src dst v, d₁ ≠ d₂ ∧ A v = areaForm (f d₁) (f d₂)

end SteinEquidissection
