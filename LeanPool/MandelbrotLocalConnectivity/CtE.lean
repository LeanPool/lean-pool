/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RectFact
public import LeanPool.MandelbrotLocalConnectivity.ArcCnt
public import LeanPool.MandelbrotLocalConnectivity.ArcCntB
public import LeanPool.MandelbrotLocalConnectivity.SfM
public import LeanPool.MandelbrotLocalConnectivity.PunctD
public import LeanPool.MandelbrotLocalConnectivity.CovFactA
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestA
public import LeanPool.MandelbrotLocalConnectivity.PlaneRestB
public import LeanPool.MandelbrotLocalConnectivity.SdH
public import LeanPool.MandelbrotLocalConnectivity.CaraC
public import LeanPool.MandelbrotLocalConnectivity.Canonical
public import LeanPool.MandelbrotLocalConnectivity.CoreAD
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC
public import LeanPool.MandelbrotLocalConnectivity.UzD

/-!
# The topological facts used by the count, without hypotheses

`MLC/SurfaceTrim*.lean` and `MLC/SurfaceCover*.lean` take facts of the topology of surfaces as
hypotheses. All of them are proved elsewhere; here they are together, with nothing left to assume.
`SCov.ArcFact` is not needed: it was only used for `CountFor`.
-/

public section

namespace MLC.Ct

theorem rectFact : SCov.RectFact := RectF.rectFact schoenflies SCov.covFact RectF.uniformization
theorem countFor : ∃ T₀ : ℕ → ℕ → ℕ → ℕ, SCov.CountFor T₀ :=
  ArcCnt.exists_countFor Sf.arcBound_all ArcCnt.punctRank SCov.covFact
theorem punctFact : SCov.PunctFact := Punct.punctFact
theorem diskChart : Pseudo.DiskChart := PlaneRest.diskChart Sd.riemannMapping
theorem collapseFact : Pseudo.CollapseFact :=
  PlaneRest.collapseFact Sd.riemannMapping (Cara.caratheodory schoenflies)

end MLC.Ct
