/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzCo
public import LeanPool.MandelbrotLocalConnectivity.BdE

/-! # The open input `Bd.Core` of `Bd.mlc_two` -/

public section

namespace MLC.Yoc

/-- **`Bd.Core`** -/
theorem core : Bd.Core := core_lc

end MLC.Yoc
