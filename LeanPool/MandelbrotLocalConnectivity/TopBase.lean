/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TopPlane
public import LeanPool.MandelbrotLocalConnectivity.PlaneRest
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestB
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestE
public import LeanPool.MandelbrotLocalConnectivity.RootMap

/-!
# The top theorem

The proof reduces plane topology, parabolic points, and coverings to textbook theorems.
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/--
Textbook theorems of complex analysis and plane topology. ALL FIELDS ARE PROVED (`Fbr.base`);
citations at the definitions.
-/
structure BaseFacts : Prop where
  /-- uniformization of plane domains -/
  unif : CoverFacts.PlaneUnif
  riemann : Ident.RiemannMapping
  /-- measurable Riemann mapping theorem -/
  mrmt : CoverFacts.SmoothMRMT
  /-- Carathéodory's theorem for Jordan domains -/
  cara : CoverFacts.Caratheodory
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
  schottky : Near.Schottky
  /-- the Leau-Fatou flower theorem -/
  flower : RootMap.Flower
  /-- Douady-Hubbard's charts of hyperbolic components -/
  charts : Quad.Charts

lemma BaseFacts.plane (E : BaseFacts) : PlaneFacts :=
  ⟨E.unif, E.riemann, E.mrmt, E.cara, E.hyp, PlaneRest.diskChart E.riemann,
    PlaneRest.collapseFact E.riemann E.cara, PlaneRest.jordanFact E.schoenflies,
    PlaneRest.arcFact⟩

lemma BaseFacts.sat (E : BaseFacts) : SatTextbook :=
  ⟨PlaneRest.cuspUnif E.unif E.area, PlaneRest.cuspUniformization E.unif, E.gaussBonnet,
    E.schottky, E.flower.leauFatou, E.charts⟩

/-- `VertexRest` without the fields that are proved. ALL FIELDS ARE PROVED (`juliaRays`). -/
structure JuliaRays : Prop where
  julia : ArmWire.JuliaExt
  rays : ArmWire.AllRays

lemma JuliaRays.vertex (h : JuliaRays) (E : BaseFacts) : VertexRest :=
  ⟨h.julia, h.rays, PlaneRest.jordanIndex E.riemann E.cara E.schoenflies,
    PlaneRest.jordanRiemann E.riemann E.cara E.schoenflies⟩

end MLC
