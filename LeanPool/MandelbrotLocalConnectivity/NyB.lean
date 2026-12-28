/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NyA
public import LeanPool.MandelbrotLocalConnectivity.NcZB

/-!
# (AL) for all bases

`firstOut` (`MLC/NyA.lean`) is the hypothesis `FirstEx` of `al_of_first` (`MLC/NcZB.lean`).
-/

public section

namespace MLC.Nc

/-- **`Wd.AL`** -/
theorem al : Wd.AL :=
  al_of_first fun _p _q _ _ _c _r _K _a _θ _Z _I _U _C _L _fs _is _Θs _h _P _D _E _A W _b
      _q₁ _t₀ _N _G _l HL S V H =>
    firstOut W S HL V H

end MLC.Nc
