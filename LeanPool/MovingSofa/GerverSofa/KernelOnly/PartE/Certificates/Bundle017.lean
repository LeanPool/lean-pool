/-
Copyright (c) 2026 Dawid Trela. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela
-/
module

import LeanPool.MovingSofa.KernelCertificate -- shake: keep
import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.FixedPointResiduals
import LeanPool.MovingSofa.GerverSofa.KernelOnly.PartE.ReplayData

public import LeanPool.MovingSofa.GerverSofa.KernelOnly.Core.Bundle005
/-!
# Gerver sofa: related certificate and semantic modules

* `GerverSofa.KernelOnly.PartE.Certificates.Batch030`.
-/

-- Check for a containing rectangle before replaying the cell's own residuals.
open GerverSofa.PartE.FixedPointResiduals.BinaryGrid.ShortTaylor.DyadicReplay
open GerverSofa.PartE.ReplayData.Bundle017

noncomputable section

@[instance_reducible] private def chooseRectangle (cell : GerverSofa.PartE.AngleCell)
    [DyadicCell cell] : Decidable (cell.rejected = true) :=
  decideWithRectangleCover cover coverChecked cell

-- Reuse the integer endpoints in both the lookup and its containment check.
@[instance_reducible] private def chooseSharedRectangle (cell : GerverSofa.PartE.AngleCell)
    [DyadicCell cell] : Decidable (cell.rejected = true) :=
  decideWithSharedCover cover coverChecked cell

end

attribute [local instance 1100] chooseRectangle
attribute [local instance 1200] chooseSharedRectangle

noncomputable section

@[instance_reducible] private def chooseRectangleByBounds (cell : GerverSofa.PartE.AngleCell)
    [DyadicCell cell] : Decidable (cell.rejected = true) :=
  decideWithCoverLookup cover coverChecked cell

end

attribute [local instance 1300] chooseRectangleByBounds

@[expose] public section

noncomputable section

namespace GerverSofa.PartE.CertificateCellsbc9ee1179f

/-- Subcell `0000` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000 : AngleCell :=
  childLL (childLL (childLL (childLL e24ThetaAboveRoot)))

/-- Subcell `00002201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell00002201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell0000)))

/-- Subcell `000022012100` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012100 : AngleCell :=
  childLL (childLL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012101` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012101 : AngleCell :=
  childLH (childLL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012102` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012102 : AngleCell :=
  childHL (childLL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012103` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012103 : AngleCell :=
  childHH (childLL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012110` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012110 : AngleCell :=
  childLL (childLH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012111` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012111 : AngleCell :=
  childLH (childLH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012112` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012112 : AngleCell :=
  childHL (childLH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012113` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012113 : AngleCell :=
  childHH (childLH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022012133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022012133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell00002201)))

/-- Subcell `000022013000` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013000 : AngleCell :=
  childLL (childLL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013001` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013001 : AngleCell :=
  childLH (childLL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013002` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013002 : AngleCell :=
  childHL (childLL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013003` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013003 : AngleCell :=
  childHH (childLL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013010` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013010 : AngleCell :=
  childLL (childLH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013011` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013011 : AngleCell :=
  childLH (childLH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013012` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013012 : AngleCell :=
  childHL (childLH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013013` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013013 : AngleCell :=
  childHH (childLH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `000022013033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell000022013033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell00002201)))

/-- Subcell `0000220121002020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121002333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121002333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022012100)))

/-- Subcell `0000220121003020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121003333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121003333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022012100)))

/-- Subcell `0000220121012020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121012333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121012333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022012101)))

/-- Subcell `0000220121013020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121013333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121013333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022012101)))

/-- Subcell `0000220121102020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121102333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121102333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022012110)))

/-- Subcell `0000220121103020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121103333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121103333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022012110)))

/-- Subcell `0000220121112020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121112333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121112333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022012111)))

/-- Subcell `0000220121113020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220121113333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220121113333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022012111)))

/-- Subcell `0000220130002020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130002333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130002333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022013000)))

/-- Subcell `0000220130003020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130003333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130003333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022013000)))

/-- Subcell `0000220130012020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130012333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130012333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022013001)))

/-- Subcell `0000220130013020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130013333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130013333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022013001)))

/-- Subcell `0000220130102020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130102333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130102333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022013010)))

/-- Subcell `0000220130103020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103330 : AngleCell :=
  childLL (childHH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103331 : AngleCell :=
  childLH (childHH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103332 : AngleCell :=
  childHL (childHH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130103333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130103333 : AngleCell :=
  childHH (childHH (childHH (childHH thetaAboveCell000022013010)))

/-- Subcell `0000220130112020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112020 : AngleCell :=
  childLL (childHL (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112021 : AngleCell :=
  childLH (childHL (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112022 : AngleCell :=
  childHL (childHL (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112023 : AngleCell :=
  childHH (childHL (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112030 : AngleCell :=
  childLL (childHH (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112031 : AngleCell :=
  childLH (childHH (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112032 : AngleCell :=
  childHL (childHH (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112033 : AngleCell :=
  childHH (childHH (childLL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112120 : AngleCell :=
  childLL (childHL (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112121 : AngleCell :=
  childLH (childHL (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112122 : AngleCell :=
  childHL (childHL (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112123 : AngleCell :=
  childHH (childHL (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112130 : AngleCell :=
  childLL (childHH (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112131 : AngleCell :=
  childLH (childHH (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112132 : AngleCell :=
  childHL (childHH (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112133 : AngleCell :=
  childHH (childHH (childLH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112200 : AngleCell :=
  childLL (childLL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112201 : AngleCell :=
  childLH (childLL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112202 : AngleCell :=
  childHL (childLL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112203 : AngleCell :=
  childHH (childLL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112210 : AngleCell :=
  childLL (childLH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112211 : AngleCell :=
  childLH (childLH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112212 : AngleCell :=
  childHL (childLH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112213 : AngleCell :=
  childHH (childLH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112220 : AngleCell :=
  childLL (childHL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112221 : AngleCell :=
  childLH (childHL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112222 : AngleCell :=
  childHL (childHL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112223 : AngleCell :=
  childHH (childHL (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112230 : AngleCell :=
  childLL (childHH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112231 : AngleCell :=
  childLH (childHH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112232 : AngleCell :=
  childHL (childHH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112233 : AngleCell :=
  childHH (childHH (childHL (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112300 : AngleCell :=
  childLL (childLL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112301 : AngleCell :=
  childLH (childLL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112302 : AngleCell :=
  childHL (childLL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112303 : AngleCell :=
  childHH (childLL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112310 : AngleCell :=
  childLL (childLH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112311 : AngleCell :=
  childLH (childLH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112312 : AngleCell :=
  childHL (childLH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112313 : AngleCell :=
  childHH (childLH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112320 : AngleCell :=
  childLL (childHL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112321 : AngleCell :=
  childLH (childHL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112322 : AngleCell :=
  childHL (childHL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112323 : AngleCell :=
  childHH (childHL (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112330` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112330 : AngleCell :=
  childLL (childHH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112331` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112331 : AngleCell :=
  childLH (childHH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112332` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112332 : AngleCell :=
  childHL (childHH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130112333` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130112333 : AngleCell :=
  childHH (childHH (childHH (childHL thetaAboveCell000022013011)))

/-- Subcell `0000220130113020` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113020 : AngleCell :=
  childLL (childHL (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113021` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113021 : AngleCell :=
  childLH (childHL (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113022` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113022 : AngleCell :=
  childHL (childHL (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113023` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113023 : AngleCell :=
  childHH (childHL (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113030` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113030 : AngleCell :=
  childLL (childHH (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113031` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113031 : AngleCell :=
  childLH (childHH (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113032` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113032 : AngleCell :=
  childHL (childHH (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113033` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113033 : AngleCell :=
  childHH (childHH (childLL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113120` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113120 : AngleCell :=
  childLL (childHL (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113121` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113121 : AngleCell :=
  childLH (childHL (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113122` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113122 : AngleCell :=
  childHL (childHL (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113123` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113123 : AngleCell :=
  childHH (childHL (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113130` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113130 : AngleCell :=
  childLL (childHH (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113131` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113131 : AngleCell :=
  childLH (childHH (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113132` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113132 : AngleCell :=
  childHL (childHH (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113133` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113133 : AngleCell :=
  childHH (childHH (childLH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113200` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113200 : AngleCell :=
  childLL (childLL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113201` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113201 : AngleCell :=
  childLH (childLL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113202` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113202 : AngleCell :=
  childHL (childLL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113203` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113203 : AngleCell :=
  childHH (childLL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113210` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113210 : AngleCell :=
  childLL (childLH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113211` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113211 : AngleCell :=
  childLH (childLH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113212` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113212 : AngleCell :=
  childHL (childLH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113213` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113213 : AngleCell :=
  childHH (childLH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113220` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113220 : AngleCell :=
  childLL (childHL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113221` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113221 : AngleCell :=
  childLH (childHL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113222` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113222 : AngleCell :=
  childHL (childHL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113223` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113223 : AngleCell :=
  childHH (childHL (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113230` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113230 : AngleCell :=
  childLL (childHH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113231` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113231 : AngleCell :=
  childLH (childHH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113232` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113232 : AngleCell :=
  childHL (childHH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113233` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113233 : AngleCell :=
  childHH (childHH (childHL (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113300` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113300 : AngleCell :=
  childLL (childLL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113301` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113301 : AngleCell :=
  childLH (childLL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113302` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113302 : AngleCell :=
  childHL (childLL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113303` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113303 : AngleCell :=
  childHH (childLL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113310` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113310 : AngleCell :=
  childLL (childLH (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113311` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113311 : AngleCell :=
  childLH (childLH (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113312` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113312 : AngleCell :=
  childHL (childLH (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113313` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113313 : AngleCell :=
  childHH (childLH (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113320` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113320 : AngleCell :=
  childLL (childHL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113321` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113321 : AngleCell :=
  childLH (childHL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113322` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113322 : AngleCell :=
  childHL (childHL (childHH (childHH thetaAboveCell000022013011)))

/-- Subcell `0000220130113323` of the theta-above root; digits 0–3 mean LL, LH, HL, HH. -/
abbrev thetaAboveCell0000220130113323 : AngleCell :=
  childHH (childHL (childHH (childHH thetaAboveCell000022013011)))

end GerverSofa.PartE.CertificateCellsbc9ee1179f

section

/-
Copyright (c) 2026 Dawid Trela. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dawid Trela
-/
/-!
# Gerver sofa dependency batch

* `KernelOnly.PartE.E24KC6ProofBatchE7cbedc8143c8e9f`.
-/

@[expose] public section

noncomputable section

section

/-! E24KC6 explicit proof-producing certificate batch. -/

@[expose] public section

noncomputable section

namespace GerverSofa
namespace PartE

namespace CertificateCellsbc9ee1179f

-- Base-four digits encode LL, LH, HL, HH subdivisions of the named root.

end CertificateCellsbc9ee1179f

open CertificateCellsbc9ee1179f
theorem cover_subtree_c4eb81eb7e49 :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022012100))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002033
          (by gerver_kernel_decide)))

theorem cover_subtree_20c58a0c1f65 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022012100))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002133
          (by gerver_kernel_decide)))

theorem cover_subtree_a8a40a37bd16 :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022012100))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002233
          (by gerver_kernel_decide)))

theorem cover_subtree_71af7f863f59 :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022012100))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121002333
          (by gerver_kernel_decide)))

theorem cover_subtree_e8b421b5f980 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022012100) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022012100)
    cover_subtree_c4eb81eb7e49
    cover_subtree_20c58a0c1f65
    cover_subtree_a8a40a37bd16
    cover_subtree_71af7f863f59

theorem cover_subtree_807256c88993 :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022012100))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003033
          (by gerver_kernel_decide)))

theorem cover_subtree_8f2cea51bbf4 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022012100))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022012100)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003133
          (by gerver_kernel_decide)))

theorem cover_subtree_c244889fccb8 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022012100))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003233
          (by gerver_kernel_decide)))

theorem cover_subtree_2684f740078d :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022012100)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022012100))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022012100)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121003333
          (by gerver_kernel_decide)))

theorem cover_subtree_38440f81d562 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022012100) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022012100)
    cover_subtree_807256c88993
    cover_subtree_8f2cea51bbf4
    cover_subtree_c244889fccb8
    cover_subtree_2684f740078d

theorem cover_subtree_c0614247fef2 :
    adaptiveCoverCheck 7 thetaAboveCell000022012100 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012100
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012100)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012100))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012100)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012100))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012100))
          (by gerver_kernel_decide)))
    cover_subtree_e8b421b5f980
    cover_subtree_38440f81d562

theorem cover_subtree_31258573aaec :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022012101))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012033
          (by gerver_kernel_decide)))

theorem cover_subtree_72b7b156e7ee :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022012101))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012133
          (by gerver_kernel_decide)))

theorem cover_subtree_49d59b40ac80 :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022012101))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012233
          (by gerver_kernel_decide)))

theorem cover_subtree_de88d1b7e4d0 :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022012101))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121012333
          (by gerver_kernel_decide)))

theorem cover_subtree_8fb6927013d7 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022012101) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022012101)
    cover_subtree_31258573aaec
    cover_subtree_72b7b156e7ee
    cover_subtree_49d59b40ac80
    cover_subtree_de88d1b7e4d0

theorem cover_subtree_02e81ee0d1ef :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022012101))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013033
          (by gerver_kernel_decide)))

theorem cover_subtree_cc00f203ac8d :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022012101))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022012101)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013133
          (by gerver_kernel_decide)))

theorem cover_subtree_d22ca7c15af3 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022012101))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013233
          (by gerver_kernel_decide)))

theorem cover_subtree_f04c91fe2c64 :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022012101)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022012101))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022012101)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121013333
          (by gerver_kernel_decide)))

theorem cover_subtree_893a2b14ea46 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022012101) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022012101)
    cover_subtree_02e81ee0d1ef
    cover_subtree_cc00f203ac8d
    cover_subtree_d22ca7c15af3
    cover_subtree_f04c91fe2c64

theorem cover_subtree_8bce29d5bf8e :
    adaptiveCoverCheck 7 thetaAboveCell000022012101 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012101
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012101)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012101))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012101)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012101))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012101))
          (by gerver_kernel_decide)))
    cover_subtree_8fb6927013d7
    cover_subtree_893a2b14ea46

theorem cover_subtree_042414b8b05d :
    adaptiveCoverCheck 7 thetaAboveCell000022012102 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012102
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012102)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012102))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012102)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012102))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012102))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022012102)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022012102)
      (by gerver_kernel_decide))

theorem cover_subtree_7648aff1a886 :
    adaptiveCoverCheck 7 thetaAboveCell000022012103 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012103
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012103)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012103))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012103))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012103))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012103))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012103)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012103))
          (by gerver_kernel_decide))
        (by
          exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022012103))
            (by
              have h : ((childLL (childLH (childLH thetaAboveCell000022012103)))).rejected = true
                := by
                gerver_kernel_decide
              exact adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
                thetaAboveCell000022012103))) h)
            (by
              have h : ((childLH (childLH (childLH thetaAboveCell000022012103)))).rejected = true
                := by
                gerver_kernel_decide
              exact adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
                thetaAboveCell000022012103))) h)
            (by
              have h : ((childHL (childLH (childLH thetaAboveCell000022012103)))).rejected = true
                := by
                gerver_kernel_decide
              exact adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
                thetaAboveCell000022012103))) h)
            (by
              have h : ((childHH (childLH (childLH thetaAboveCell000022012103)))).rejected = true
                := by
                gerver_kernel_decide
              exact adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
                thetaAboveCell000022012103))) h))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012103))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012103))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022012103)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022012103)
      (by gerver_kernel_decide))

theorem cover_subtree_c6c6b7e63010 :
    adaptiveCoverCheck 8 (childLL (childLH (childHL thetaAboveCell00002201))) = true := by
  exact adaptiveCoverCheck_succ_of_children 7 (childLL (childLH (childHL thetaAboveCell00002201)))
    cover_subtree_c0614247fef2
    cover_subtree_8bce29d5bf8e
    cover_subtree_042414b8b05d
    cover_subtree_7648aff1a886

theorem cover_subtree_7be42b58a89a :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022012110))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102033
          (by gerver_kernel_decide)))

theorem cover_subtree_b2dbe383f962 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022012110))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102133
          (by gerver_kernel_decide)))

theorem cover_subtree_62ab94416880 :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022012110))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102233
          (by gerver_kernel_decide)))

theorem cover_subtree_55ef04fe757d :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022012110))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121102333
          (by gerver_kernel_decide)))

theorem cover_subtree_3e8ada6913b4 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022012110) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022012110)
    cover_subtree_7be42b58a89a
    cover_subtree_b2dbe383f962
    cover_subtree_62ab94416880
    cover_subtree_55ef04fe757d

theorem cover_subtree_9b287e7b4186 :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022012110))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103033
          (by gerver_kernel_decide)))

theorem cover_subtree_6f0c3876c853 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022012110))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022012110)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103133
          (by gerver_kernel_decide)))

theorem cover_subtree_b459e9c4ef11 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022012110))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103233
          (by gerver_kernel_decide)))

theorem cover_subtree_59308c01291f :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022012110)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022012110))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022012110)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121103333
          (by gerver_kernel_decide)))

theorem cover_subtree_cc7dfcac2ef6 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022012110) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022012110)
    cover_subtree_9b287e7b4186
    cover_subtree_6f0c3876c853
    cover_subtree_b459e9c4ef11
    cover_subtree_59308c01291f

theorem cover_subtree_4255f05ab59f :
    adaptiveCoverCheck 7 thetaAboveCell000022012110 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012110
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012110)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012110))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012110)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012110))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012110))
          (by gerver_kernel_decide)))
    cover_subtree_3e8ada6913b4
    cover_subtree_cc7dfcac2ef6

theorem cover_subtree_2c166d84fe59 :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022012111))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112033
          (by gerver_kernel_decide)))

theorem cover_subtree_d41cf2e18f87 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022012111))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112133
          (by gerver_kernel_decide)))

theorem cover_subtree_1fd2ad12dba0 :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022012111))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112233
          (by gerver_kernel_decide)))

theorem cover_subtree_88e81007f06f :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022012111))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121112333
          (by gerver_kernel_decide)))

theorem cover_subtree_c6507edf1fb6 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022012111) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022012111)
    cover_subtree_2c166d84fe59
    cover_subtree_d41cf2e18f87
    cover_subtree_1fd2ad12dba0
    cover_subtree_88e81007f06f

theorem cover_subtree_fa22cb64c6e6 :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022012111))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113033
          (by gerver_kernel_decide)))

theorem cover_subtree_8b0952b6da88 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022012111))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022012111)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113133
          (by gerver_kernel_decide)))

theorem cover_subtree_549042ebc77b :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022012111))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113233
          (by gerver_kernel_decide)))

theorem cover_subtree_de6e3b296ec1 :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022012111)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022012111))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022012111)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220121113333
          (by gerver_kernel_decide)))

theorem cover_subtree_0f2e720f6017 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022012111) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022012111)
    cover_subtree_fa22cb64c6e6
    cover_subtree_8b0952b6da88
    cover_subtree_549042ebc77b
    cover_subtree_de6e3b296ec1

theorem cover_subtree_35e94d0e7310 :
    adaptiveCoverCheck 7 thetaAboveCell000022012111 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012111
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012111)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022012111))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012111)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022012111))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022012111))
          (by gerver_kernel_decide)))
    cover_subtree_c6507edf1fb6
    cover_subtree_0f2e720f6017

theorem cover_subtree_65f4b19fe529 :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022012112) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012112)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022012112))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022012112))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022012112))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022012112))
      (by gerver_kernel_decide))

theorem cover_subtree_334b61157880 :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022012112) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012112)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022012112))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022012112))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022012112)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022012112))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022012112))
      (by gerver_kernel_decide))

theorem cover_subtree_681fbeb68abf :
    adaptiveCoverCheck 7 thetaAboveCell000022012112 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012112
    cover_subtree_65f4b19fe529
    cover_subtree_334b61157880
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022012112)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022012112)
      (by gerver_kernel_decide))

theorem cover_subtree_2f0ab83958c9 :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022012113) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022012113)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022012113))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022012113))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022012113))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022012113))
      (by gerver_kernel_decide))

theorem cover_subtree_4675766b5fc3 :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022012113) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022012113)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022012113))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022012113))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022012113)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022012113))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022012113))
      (by gerver_kernel_decide))

theorem cover_subtree_9e9d455fd0db :
    adaptiveCoverCheck 7 thetaAboveCell000022012113 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022012113
    cover_subtree_2f0ab83958c9
    cover_subtree_4675766b5fc3
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022012113)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022012113)
      (by gerver_kernel_decide))

theorem cover_subtree_ba2ddc618064 :
    adaptiveCoverCheck 8 (childLH (childLH (childHL thetaAboveCell00002201))) = true := by
  exact adaptiveCoverCheck_succ_of_children 7 (childLH (childLH (childHL thetaAboveCell00002201)))
    cover_subtree_4255f05ab59f
    cover_subtree_35e94d0e7310
    cover_subtree_681fbeb68abf
    cover_subtree_9e9d455fd0db

theorem e24KC2ThetaAboveLeaf0000220121 :
    adaptiveCoverCheck 9 (childLH (childHL thetaAboveCell00002201)) = true := by
  exact adaptiveCoverCheck_succ_of_children 8 (childLH (childHL thetaAboveCell00002201))
    cover_subtree_c6c6b7e63010
    cover_subtree_ba2ddc618064
    (by
      exact adaptiveCoverCheck_succ_of_children 7 (childHL (childLH (childHL
        thetaAboveCell00002201)))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012120 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012121 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012122 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 7 (childHH (childLH (childHL
        thetaAboveCell00002201)))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012130 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012131 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012132 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022012133
          (by gerver_kernel_decide)))
theorem e24KC2ThetaAboveLeaf0000220122 :
    adaptiveCoverCheck 9 (childHL (childHL thetaAboveCell00002201)) = true := by
  exact adaptiveCoverCheck_succ_of_children 8 (childHL (childHL thetaAboveCell00002201))
    (adaptiveCoverCheck_true_of_rejected 8 (childLL (childHL (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childLH (childHL (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childHL (childHL (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childHH (childHL (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
theorem e24KC2ThetaAboveLeaf0000220123 :
    adaptiveCoverCheck 9 (childHH (childHL thetaAboveCell00002201)) = true := by
  exact adaptiveCoverCheck_succ_of_children 8 (childHH (childHL thetaAboveCell00002201))
    (adaptiveCoverCheck_true_of_rejected 8 (childLL (childHH (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childLH (childHH (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childHL (childHH (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 8 (childHH (childHH (childHL
      thetaAboveCell00002201)))
      (by gerver_kernel_decide))
theorem cover_subtree_cb54dc4a2aa0 :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022013000))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002033
          (by gerver_kernel_decide)))

theorem cover_subtree_348d77482bf3 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022013000))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002133
          (by gerver_kernel_decide)))

theorem cover_subtree_cc712ad349df :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022013000))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002233
          (by gerver_kernel_decide)))

theorem cover_subtree_791e2ddd0c41 :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022013000))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130002333
          (by gerver_kernel_decide)))

theorem cover_subtree_3a2f1fd548a5 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022013000) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022013000)
    cover_subtree_cb54dc4a2aa0
    cover_subtree_348d77482bf3
    cover_subtree_cc712ad349df
    cover_subtree_791e2ddd0c41

theorem cover_subtree_bd2306545933 :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022013000))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003033
          (by gerver_kernel_decide)))

theorem cover_subtree_65fba8c7a135 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022013000))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022013000)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003133
          (by gerver_kernel_decide)))

theorem cover_subtree_f63aaf9046af :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022013000))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003233
          (by gerver_kernel_decide)))

theorem cover_subtree_dff62e50df3b :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022013000)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022013000))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022013000)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130003333
          (by gerver_kernel_decide)))

theorem cover_subtree_c954080a5fc2 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022013000) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022013000)
    cover_subtree_bd2306545933
    cover_subtree_65fba8c7a135
    cover_subtree_f63aaf9046af
    cover_subtree_dff62e50df3b

theorem cover_subtree_701e722ef144 :
    adaptiveCoverCheck 7 thetaAboveCell000022013000 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013000
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013000)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022013000))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013000)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022013000))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022013000))
          (by gerver_kernel_decide)))
    cover_subtree_3a2f1fd548a5
    cover_subtree_c954080a5fc2

theorem cover_subtree_1812a1843696 :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022013001))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012033
          (by gerver_kernel_decide)))

theorem cover_subtree_422793f2f2c6 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022013001))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012133
          (by gerver_kernel_decide)))

theorem cover_subtree_386e2b83e45a :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022013001))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012233
          (by gerver_kernel_decide)))

theorem cover_subtree_37513ddf0672 :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022013001))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130012333
          (by gerver_kernel_decide)))

theorem cover_subtree_6d7b5fde1ce9 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022013001) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022013001)
    cover_subtree_1812a1843696
    cover_subtree_422793f2f2c6
    cover_subtree_386e2b83e45a
    cover_subtree_37513ddf0672

theorem cover_subtree_dc89c8b48c1d :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022013001))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013033
          (by gerver_kernel_decide)))

theorem cover_subtree_b7e0401eaa5c :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022013001))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022013001)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013133
          (by gerver_kernel_decide)))

theorem cover_subtree_3178ee01a645 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022013001))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013233
          (by gerver_kernel_decide)))

theorem cover_subtree_2842986097c5 :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022013001)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022013001))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022013001)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130013333
          (by gerver_kernel_decide)))

theorem cover_subtree_0385d11aabba :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022013001) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022013001)
    cover_subtree_dc89c8b48c1d
    cover_subtree_b7e0401eaa5c
    cover_subtree_3178ee01a645
    cover_subtree_2842986097c5

theorem cover_subtree_f1411005533f :
    adaptiveCoverCheck 7 thetaAboveCell000022013001 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013001
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013001)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022013001))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013001)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022013001))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022013001))
          (by gerver_kernel_decide)))
    cover_subtree_6d7b5fde1ce9
    cover_subtree_0385d11aabba

theorem cover_subtree_1032efc16567 :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022013002) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013002)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022013002))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022013002))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022013002))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022013002))
      (by gerver_kernel_decide))

theorem cover_subtree_9fa6122a45d4 :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022013002) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013002)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022013002))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022013002))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022013002)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022013002))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022013002))
      (by gerver_kernel_decide))

theorem cover_subtree_144d92380fd4 :
    adaptiveCoverCheck 7 thetaAboveCell000022013002 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013002
    cover_subtree_1032efc16567
    cover_subtree_9fa6122a45d4
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022013002)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022013002)
      (by gerver_kernel_decide))

theorem cover_subtree_fd47657a07ff :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022013003) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013003)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022013003))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022013003))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022013003))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022013003))
      (by gerver_kernel_decide))

theorem cover_subtree_e586a2e528dc :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022013003) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013003)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022013003))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022013003))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022013003)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022013003))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022013003))
      (by gerver_kernel_decide))

theorem cover_subtree_b0c1a95db5a1 :
    adaptiveCoverCheck 7 thetaAboveCell000022013003 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013003
    cover_subtree_fd47657a07ff
    cover_subtree_e586a2e528dc
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022013003)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022013003)
      (by gerver_kernel_decide))

theorem cover_subtree_deb83366e758 :
    adaptiveCoverCheck 8 (childLL (childLL (childHH thetaAboveCell00002201))) = true := by
  exact adaptiveCoverCheck_succ_of_children 7 (childLL (childLL (childHH thetaAboveCell00002201)))
    cover_subtree_701e722ef144
    cover_subtree_f1411005533f
    cover_subtree_144d92380fd4
    cover_subtree_b0c1a95db5a1

theorem cover_subtree_39d8fa6eaebd :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022013010))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102033
          (by gerver_kernel_decide)))

theorem cover_subtree_c9870a8382fd :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022013010))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102133
          (by gerver_kernel_decide)))

theorem cover_subtree_9ebf3cbb8048 :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022013010))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102233
          (by gerver_kernel_decide)))

theorem cover_subtree_5943bf03a25d :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022013010))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130102333
          (by gerver_kernel_decide)))

theorem cover_subtree_6b97e89b4d72 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022013010) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022013010)
    cover_subtree_39d8fa6eaebd
    cover_subtree_c9870a8382fd
    cover_subtree_9ebf3cbb8048
    cover_subtree_5943bf03a25d

theorem cover_subtree_b9a006cc60d2 :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022013010))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103033
          (by gerver_kernel_decide)))

theorem cover_subtree_a77e4838b8e6 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022013010))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022013010)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103133
          (by gerver_kernel_decide)))

theorem cover_subtree_c5585ab205b2 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022013010))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103233
          (by gerver_kernel_decide)))

theorem cover_subtree_0a8fc7348d19 :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022013010)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022013010))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHH
        thetaAboveCell000022013010)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130103333
          (by gerver_kernel_decide)))

theorem cover_subtree_dffa22b1c9a1 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022013010) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022013010)
    cover_subtree_b9a006cc60d2
    cover_subtree_a77e4838b8e6
    cover_subtree_c5585ab205b2
    cover_subtree_0a8fc7348d19

theorem cover_subtree_3a257d8444b0 :
    adaptiveCoverCheck 7 thetaAboveCell000022013010 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013010
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013010)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022013010))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013010)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022013010))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022013010))
          (by gerver_kernel_decide)))
    cover_subtree_6b97e89b4d72
    cover_subtree_dffa22b1c9a1

theorem cover_subtree_0ba56921169a :
    adaptiveCoverCheck 5 (childLL (childHL thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHL thetaAboveCell000022013011))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHL
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHL
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112033
          (by gerver_kernel_decide)))

theorem cover_subtree_7969bce7dc99 :
    adaptiveCoverCheck 5 (childLH (childHL thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHL thetaAboveCell000022013011))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHL
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHL
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112133
          (by gerver_kernel_decide)))

theorem cover_subtree_6a708e0151cf :
    adaptiveCoverCheck 5 (childHL (childHL thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHL thetaAboveCell000022013011))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112233
          (by gerver_kernel_decide)))

theorem cover_subtree_8de093d065af :
    adaptiveCoverCheck 5 (childHH (childHL thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHL thetaAboveCell000022013011))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112323
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHH (childHL
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112330
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112331
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112332
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130112333
          (by gerver_kernel_decide)))

theorem cover_subtree_03f7c5873741 :
    adaptiveCoverCheck 6 (childHL thetaAboveCell000022013011) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHL thetaAboveCell000022013011)
    cover_subtree_0ba56921169a
    cover_subtree_7969bce7dc99
    cover_subtree_6a708e0151cf
    cover_subtree_8de093d065af

theorem cover_subtree_b3bbbe006bfc :
    adaptiveCoverCheck 5 (childLL (childHH thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLL (childHH thetaAboveCell000022013011))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childHH
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childHH
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113020
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113021
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113022
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113030
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113031
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113032
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113033
          (by gerver_kernel_decide)))

theorem cover_subtree_10ce55f7ce75 :
    adaptiveCoverCheck 5 (childLH (childHH thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childLH (childHH thetaAboveCell000022013011))
    (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childHH
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childHH
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childLH (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113120
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113121
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113122
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113123
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childLH (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113130
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113131
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113132
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113133
          (by gerver_kernel_decide)))

theorem cover_subtree_b98ded6b50f2 :
    adaptiveCoverCheck 5 (childHL (childHH thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHL (childHH thetaAboveCell000022013011))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113200
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113201
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113202
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113203
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113210
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113211
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113212
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113213
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113220
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113221
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113222
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113223
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHH (childHL (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113230
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113231
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113232
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113233
          (by gerver_kernel_decide)))

theorem cover_subtree_6021efadc4fa :
    adaptiveCoverCheck 5 (childHH (childHH thetaAboveCell000022013011)) = true := by
  exact adaptiveCoverCheck_succ_of_children 4 (childHH (childHH thetaAboveCell000022013011))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLL (childHH (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113300
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113301
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113302
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113303
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childLH (childHH (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113310
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113311
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113312
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113313
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 3 (childHL (childHH (childHH
        thetaAboveCell000022013011)))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113320
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113321
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113322
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 3 thetaAboveCell0000220130113323
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 4 (childHH (childHH (childHH
      thetaAboveCell000022013011)))
      (by gerver_kernel_decide))

theorem cover_subtree_3daa6e2b09d9 :
    adaptiveCoverCheck 6 (childHH thetaAboveCell000022013011) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childHH thetaAboveCell000022013011)
    cover_subtree_b3bbbe006bfc
    cover_subtree_10ce55f7ce75
    cover_subtree_b98ded6b50f2
    cover_subtree_6021efadc4fa

theorem cover_subtree_adb5bf33bc5c :
    adaptiveCoverCheck 7 thetaAboveCell000022013011 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013011
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013011)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLL
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLL
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL
          thetaAboveCell000022013011))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013011)
        (adaptiveCoverCheck_true_of_rejected 5 (childLL (childLH
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childLH (childLH
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH
          thetaAboveCell000022013011))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH
          thetaAboveCell000022013011))
          (by gerver_kernel_decide)))
    cover_subtree_03f7c5873741
    cover_subtree_3daa6e2b09d9

theorem cover_subtree_b3708d7f6b8c :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022013012) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013012)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022013012))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022013012))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022013012))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022013012))
      (by gerver_kernel_decide))

theorem cover_subtree_74cca09731bd :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022013012) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013012)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022013012))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022013012))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022013012)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022013012))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022013012))
      (by gerver_kernel_decide))

theorem cover_subtree_04cd22005970 :
    adaptiveCoverCheck 7 thetaAboveCell000022013012 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013012
    cover_subtree_b3708d7f6b8c
    cover_subtree_74cca09731bd
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022013012)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022013012)
      (by gerver_kernel_decide))

theorem cover_subtree_f57488cb8c35 :
    adaptiveCoverCheck 6 (childLL thetaAboveCell000022013013) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLL thetaAboveCell000022013013)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLL thetaAboveCell000022013013))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLL thetaAboveCell000022013013))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLL
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLL thetaAboveCell000022013013))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLL thetaAboveCell000022013013))
      (by gerver_kernel_decide))

theorem cover_subtree_5e11cdd5ab21 :
    adaptiveCoverCheck 6 (childLH thetaAboveCell000022013013) = true := by
  exact adaptiveCoverCheck_succ_of_children 5 (childLH thetaAboveCell000022013013)
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLL (childLH thetaAboveCell000022013013))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLL (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLL (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLL (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLL (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 4 (childLH (childLH thetaAboveCell000022013013))
        (adaptiveCoverCheck_true_of_rejected 4 (childLL (childLH (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childLH (childLH (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHL (childLH (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 4 (childHH (childLH (childLH
          thetaAboveCell000022013013)))
          (by gerver_kernel_decide)))
    (adaptiveCoverCheck_true_of_rejected 5 (childHL (childLH thetaAboveCell000022013013))
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 5 (childHH (childLH thetaAboveCell000022013013))
      (by gerver_kernel_decide))

theorem cover_subtree_d6f5101b1ccd :
    adaptiveCoverCheck 7 thetaAboveCell000022013013 = true := by
  exact adaptiveCoverCheck_succ_of_children 6 thetaAboveCell000022013013
    cover_subtree_f57488cb8c35
    cover_subtree_5e11cdd5ab21
    (adaptiveCoverCheck_true_of_rejected 6 (childHL thetaAboveCell000022013013)
      (by gerver_kernel_decide))
    (adaptiveCoverCheck_true_of_rejected 6 (childHH thetaAboveCell000022013013)
      (by gerver_kernel_decide))

theorem cover_subtree_2784ec883b01 :
    adaptiveCoverCheck 8 (childLH (childLL (childHH thetaAboveCell00002201))) = true := by
  exact adaptiveCoverCheck_succ_of_children 7 (childLH (childLL (childHH thetaAboveCell00002201)))
    cover_subtree_3a257d8444b0
    cover_subtree_adb5bf33bc5c
    cover_subtree_04cd22005970
    cover_subtree_d6f5101b1ccd

theorem e24KC2ThetaAboveLeaf0000220130 :
    adaptiveCoverCheck 9 (childLL (childHH thetaAboveCell00002201)) = true := by
  exact adaptiveCoverCheck_succ_of_children 8 (childLL (childHH thetaAboveCell00002201))
    cover_subtree_deb83366e758
    cover_subtree_2784ec883b01
    (by
      exact adaptiveCoverCheck_succ_of_children 7 (childHL (childLL (childHH
        thetaAboveCell00002201)))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013020 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013021 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013022 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013023
          (by gerver_kernel_decide)))
    (by
      exact adaptiveCoverCheck_succ_of_children 7 (childHH (childLL (childHH
        thetaAboveCell00002201)))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013030 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013031 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013032 (by gerver_kernel_decide))
        (adaptiveCoverCheck_true_of_rejected 7 thetaAboveCell000022013033
          (by gerver_kernel_decide)))

end PartE
end GerverSofa

end

end

end

end

end

end
