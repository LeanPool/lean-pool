/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RingDD
public import LeanPool.MandelbrotLocalConnectivity.Schoen
public import LeanPool.MandelbrotLocalConnectivity.UnifC

/-! # The top theorem without `Annul.RingQc` -/

public section

namespace MLC.RingD
open MLC.CoverFacts MLC.Annul

/--
`ringQc` from the uniformization of plane domains alone: the theorem of Schoenflies is proved
(`schoenflies`), and the Riemann mapping theorem follows from both.
-/
theorem ringQc_of_unif (hU : PlaneUnif) : RingQc :=
  ringQc hU (extRiemann (Unif.riemannMapping hU schoenflies)) schoenflies

end MLC.RingD

namespace MLC
open scoped Real
open MLC.Annul MLC.Primitive MLC.Prim

end MLC
