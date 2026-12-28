/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ArmWire

/-!
# The top theorem with fewer accepted hypotheses

Derive hypotheses proved in the source papers and remove repeated assumptions.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC
open MLC.Annul MLC.Primitive MLC.SatFam

/--
The fields of `ArmWire.CenterFacts` that are not consequences of the other hypotheses. ALL FIELDS
ARE PROVED (`VertexRest.full`); see the label of each.
-/
structure CenterRest : Prop where
  blaschke : Delay.BlaschkeModel
  omega : Delay.OmegaRiemann
  julia : ArmWire.JuliaExt
  rays : ArmWire.AllRays
  index : ArmLoop.JordanIndex
  riemann : OuterB.JordanRiemann

/-- all fields of `ArmWire.CenterFacts` -/
lemma CenterRest.full (h : CenterRest) (B' : SatTextbook) (hB : Vertex.BasinFact)
    (hP : AMap.ParabolicFact) (hJ : AMap.JordanFact) (hc : Delay.CenterBasins)
    (hm : Delay.BoettcherMotion) : ArmWire.CenterFacts :=
  ⟨B'.schottky, hB, hP, hJ, B'.unif', B'.unif, B'.gaussBonnet, h.blaschke, hc, h.omega, hm,
    h.julia, h.rays, h.index, h.riemann⟩

end MLC
