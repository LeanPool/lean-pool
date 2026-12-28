/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TopArcs
public import LeanPool.MandelbrotLocalConnectivity.CoreAD

/-!
# The top theorem with the convex core area formula

Uses `CoreA.coreArea`, the Gauss–Bonnet formula for the convex core of a disk with holes.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/--
`SurfaceF` without `CanonProof.CoreArea` (`CoreA.coreArea`). ALL FIELDS ARE PROVED
(`SurfaceH.full`).
-/
structure SurfaceG : Prop where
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

lemma SurfaceG.full (G : SurfaceG) (hS : Schoenflies) : SurfaceF :=
  ⟨CoreA.coreArea
      (extRiemann (Unif.riemannMapping (Unif.planeUnif SCov.covFact G.unif) hS)),
    G.bound, G.rank, G.unif⟩

end MLC
