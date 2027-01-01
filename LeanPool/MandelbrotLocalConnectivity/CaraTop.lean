/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TopPunct
public import LeanPool.MandelbrotLocalConnectivity.CaraC
public import LeanPool.MandelbrotLocalConnectivity.TopUnif

/-! # The top theorem with Carathéodory's two extension theorems proved -/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim

/--
`BaseT` without Carathéodory's theorem for Jordan domains, which is proved from the theorem of
Schoenflies (`Cara.caratheodory`). ALL FIELDS ARE ACCEPTED.
-/
structure BaseC : Prop where
  /-- measurable Riemann mapping theorem -/
  mrmt : CoverFacts.SmoothMRMT
  /-- the attracting basins of quadratic polynomials are Jordan domains (Douady-Hubbard) -/
  hyp : CoverFacts.HypJordan
  schoenflies : Schoenflies
  /--
  Gauss-Bonnet: the plane without `n ≥ 2` points has hyperbolic area `2π(n-1)`; the field `area`
  of `Cusp.Uniformization`
  -/
  area :
    ∀ E : Finset ℂ,
      (E : Set ℂ).Nontrivial →
        ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Cusp.lam (E : Set ℂ)ᶜ z ^ 2) =
          ENNReal.ofReal (2 * π * (E.card - 1))
  gaussBonnet : FinOrb.GaussBonnet
  /-- the Leau-Fatou flower theorem -/
  flower : RootMap.Flower
  /-- Douady-Hubbard's charts of hyperbolic components -/
  charts : Quad.Charts

lemma BaseC.full (E : BaseC) : BaseT :=
  ⟨E.mrmt, Cara.caratheodory E.schoenflies, E.hyp, E.schoenflies, E.area, E.gaussBonnet,
    E.flower, E.charts⟩

/--
`SurfaceD` without Carathéodory's theorem for locally connected continua, which is proved
(`Cara.caraExt`). ALL FIELDS ARE PROVED (`SurfaceF.full`).
-/
structure SurfaceE : Prop where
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
  /-- the uniformization theorem for simply connected Riemann surfaces -/
  unif : RectF.PlaneUniformization

lemma SurfaceE.full (G : SurfaceE) : SurfaceD :=
  ⟨Cara.caraExt, G.core, G.count, G.bound, G.rank, G.unif⟩

end MLC
