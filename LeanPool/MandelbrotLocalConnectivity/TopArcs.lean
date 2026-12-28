/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TopPunct
public import LeanPool.MandelbrotLocalConnectivity.TopCount
public import LeanPool.MandelbrotLocalConnectivity.CaraTop
public import LeanPool.MandelbrotLocalConnectivity.ArcFromA
public import LeanPool.MandelbrotLocalConnectivity.UnifB

/-!
# The top theorem from counts of disjoint arcs

Derives `CanonProof.ArcCount` from `ArcCnt.ArcBound` and `ArcCnt.PunctRank`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/--
`SurfaceE` without `CanonProof.ArcCount` (`ArcFrom.arcCount`). ALL FIELDS ARE PROVED
(`SurfaceG.full`).
-/
structure SurfaceF : Prop where
  /-- Gauss-Bonnet: the area of the convex core -/
  core : CanonProof.CoreArea
  /--
  [Kahn-Lyubich 2009, Annals, Lemma 2.6] for a surface of finite type: at most `-3 χ` disjoint
  non-parallel arcs
  -/
  bound : ArcCnt.ArcBound
  /--
  removing `q` points from a surface raises the number of generators of its first homology group
  by at most `q` (PROVED: `ArcCnt.punctRank`)
  -/
  rank : ArcCnt.PunctRank
  /-- the uniformization theorem for simply connected Riemann surfaces -/
  unif : RectF.PlaneUniformization

lemma SurfaceF.full (G : SurfaceF) (hS : Schoenflies) : SurfaceE :=
  ⟨G.core,
    ArcFrom.arcCount G.bound G.rank
      (PlaneRest.collapseFact (Unif.riemannMapping (Unif.planeUnif SCov.covFact G.unif) hS)
        (Cara.caratheodory hS)),
    G.bound, G.rank, G.unif⟩

end MLC
