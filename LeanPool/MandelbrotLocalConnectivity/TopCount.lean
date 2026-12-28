/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArcCnt
public import LeanPool.MandelbrotLocalConnectivity.AlignActualFinal
public import LeanPool.MandelbrotLocalConnectivity.ArcSys
public import LeanPool.MandelbrotLocalConnectivity.ModelFactsD
public import LeanPool.MandelbrotLocalConnectivity.PlaneArcsA
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC
public import LeanPool.MandelbrotLocalConnectivity.RectFact
public import LeanPool.MandelbrotLocalConnectivity.TopBase

/-!
# The top theorem with the count of arcs between marked circles [Jas26a, proof of Lemma 3.7] proved
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/--
Textbook facts on surfaces and Carathéodory's theorem, used for linear amplification. ALL FIELDS
ARE PROVED (`SurfaceC.full`); citations at the definitions.
-/
structure SurfaceMin : Prop where
  /--
  Carathéodory: the Riemann map of the complement of a full locally connected continuum extends to
  the circle
  -/
  cara : KahnTreeB.CaraExt
  /-- Gauss-Bonnet: the area of the convex core -/
  core : CanonProof.CoreArea
  /-- [Kahn-Lyubich 2009, Annals, Lemma 2.6], the number of disjoint arcs -/
  count : CanonProof.ArcCount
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
  /-- existence of coverings [Hatcher, Proposition 1.36] -/
  cov : SCov.CovFact
  /-- the uniformization theorem for simply connected Riemann surfaces -/
  unif : RectF.PlaneUniformization
  /-- Schreier's index formula for coverings of a punctured plane -/
  punct : SCov.PunctFact

/-- **[Jas26a, Theorem 3.1], linear amplification** -/
theorem theorem31_min (E : BaseFacts) (G : SurfaceMin) {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ}
    (B'' : RayRest Y Φ) (hC : JuliaRays) : Height.Theorem31 :=
  have hBJ := KahnTree.basinJordan E.schoenflies E.riemann E.hyp
  have P := E.plane
  AlignActual.theorem31_of (hS := E.schoenflies) (hBJ := hBJ) (hCF := P.collapse) (hDC :=
    P.disk) (hE := extRiemann E.riemann) (hO := PlaneArcs.outerArc) (hK :=
    ArcSys.kahnFact E.schoenflies hBJ P.jordan P.arc (extRiemann E.riemann) G.cara
      RayL.janiszewski E.unif)
    (hPM := MFacts.modelFacts' P B'' (hC.vertex E)) (hRM := E.riemann) (hQM :=
    QuadMap.quadMap) (hPU := E.unif) (hCA := G.core) (hAC := G.count) (hMal :=
    PlaneArcs.malnormal E.unif) (hSM := E.mrmt) (hR :=
    RectF.rectFact E.schoenflies G.cov G.unif) (hN :=
    ArcCnt.exists_countFor G.bound G.rank G.cov) (hP := G.punct)

end MLC
