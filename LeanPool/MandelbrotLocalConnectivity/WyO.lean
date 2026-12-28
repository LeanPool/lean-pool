/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyN
public import LeanPool.MandelbrotLocalConnectivity.Wr5C

/-!
# The Wave Lemma, part O: the map of the strips

`etEx`: `EtEx` holds (`Wr5.exists_et`).
-/

public section

namespace MLC.Wy

theorem etEx : EtEx := fun _ _ _ _ _ _ _ _ _ B C h =>
  Wr5.exists_et B.cpt h (by obtain ⟨O, -, o2, o3, -⟩ := B.near; exact o2.trans o3) C.cpt
    B.ac C.ac B.fib C.fib

end MLC.Wy
