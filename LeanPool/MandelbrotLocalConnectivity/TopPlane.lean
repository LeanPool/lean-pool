/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TopCharts
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.CoverH
public import LeanPool.MandelbrotLocalConnectivity.TopRecord

/-!
# The top theorem from annular covers, cylinder maps and attracting basins

The construction uses the textbook results cited in the corresponding modules.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/--
Textbook theorems on plane domains, conformal and quasiconformal maps, plane topology. ALL FIELDS
ARE PROVED (`BaseFacts.plane`); citations at the definitions.
-/
structure PlaneFacts : Prop where
  /-- uniformization of plane domains -/
  unif : CoverFacts.PlaneUnif
  riemann : Ident.RiemannMapping
  /-- measurable Riemann mapping theorem -/
  mrmt : CoverFacts.SmoothMRMT
  /-- Carathéodory's theorem for Jordan domains -/
  cara : CoverFacts.Caratheodory
  /-- the attracting basins of quadratic polynomials are Jordan domains (Douady-Hubbard) -/
  hyp : CoverFacts.HypJordan
  disk : Pseudo.DiskChart
  collapse : Pseudo.CollapseFact
  jordan : Prim.JordanFact
  arc : Prim.ArcFact

lemma PlaneFacts.textbook (P : PlaneFacts) : Textbook CoverFacts.Qs :=
  ⟨CoverFacts.qcFacts P.unif, CoverFacts.coverFact P.unif P.riemann P.mrmt,
    CoverFacts.coverConf P.unif P.riemann, P.riemann, P.disk, P.collapse, P.jordan, P.arc⟩

/-- `RayTextbook` without the field `jordan`, which is proved. ALL FIELDS ARE ACCEPTED. -/
structure RayRest (Y : ℂ → ℂ → ℂ) (Φ : ℂ → ℂ) : Prop where
  slodkowski : Moving.Slodkowski
  boe : RecordWire.Boe Y
  dh : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z
  portrait : RecordWire.PortraitAngles Y

lemma RayRest.full {Y : ℂ → ℂ → ℂ} {Φ : ℂ → ℂ} (h : RayRest Y Φ) (P : PlaneFacts) :
    RayTextbook Y Φ :=
  ⟨h.slodkowski, CoverFacts.jordanFact P.riemann P.cara P.hyp, h.boe, h.dh, h.portrait⟩

/-- `CenterRest` without the fields that are proved. ALL FIELDS ARE PROVED (`JuliaRays.vertex`). -/
structure VertexRest : Prop where
  julia : ArmWire.JuliaExt
  rays : ArmWire.AllRays
  index : ArmLoop.JordanIndex
  riemann : OuterB.JordanRiemann

lemma VertexRest.full (h : VertexRest) (P : PlaneFacts) : CenterRest :=
  ⟨CoverFacts.blaschkeModel P.riemann, CoverFacts.omegaRiemann P.riemann, h.julia, h.rays,
    h.index, h.riemann⟩

end MLC
