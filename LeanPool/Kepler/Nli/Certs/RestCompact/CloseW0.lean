/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW0
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0A1
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0A2
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0B
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0C1
public import LeanPool.Kepler.Nli.Certs.RestCompact.CloseW0C2

/-!
# Close W0

Kepler.Nli.RestCompact.CloseW0 — Single-Entry Aggregator for All 23 W0 `Rest` Debts
+ 3 Exported W0 Shared Lemmas (`sh_D1_M0_MSSSSS`, `sh_DFERM_MSSMSS`, `sh_GAMMA3F_0090`).

Every theorem has the exact `bank_*` statement type expected by `Kepler.Nli.Assembly.Nli`
and achieves True Standard Three (`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0

open Kepler.Text

/-! ## Exported W0 Shared Lemmas (reusable by W1-W3) -/
export Kepler.Nli.RestCompact.SharedW0 (sh_D1_M0_MSSSSS sh_GAMMA3F_0090)

/-! ## All 23 W0 `Rest` Debts (exact `bank_*` types) -/
theorem nliRestFHBVYXZb : bankFHBVYXZb := CloseW0A2.nliRestFHBVYXZb
theorem nliRestQITNPEA2134082733 : bankQITNPEA2134082733 := CloseW0A2.nliRestQITNPEA2134082733
theorem nliRestQITNPEA1At1At1 : bank_QITNPEA1_1_1 := CloseW0B.nliRestQITNPEA1At1At1
theorem nliRestQITNPEA9939613598 : bankQITNPEA9939613598 := CloseW0A1.nliRestQITNPEA9939613598
theorem nliRestBIXPCGW7274157868a : bankBIXPCGW7274157868a := CloseW0A2.nliRestBIXPCGW7274157868a
theorem nliRestZTGIJCF4At1At1At0At0 : bankZTGIJCF4At1At1At0At0 :=
    CloseW0C1.nliRestZTGIJCF4At1At1At0At0
theorem nliRestZTGIJCF4At1At0At0At1 : bank_ZTGIJCF4_1_0_0_1 := CloseW0C2.nliRestZTGIJCF4At1At0At0At1
theorem nliRestZTGIJCF4At1At0At0At0 : bankZTGIJCF4At1At0At0At0 :=
    CloseW0B.nliRestZTGIJCF4At1At0At0At0
theorem nliRestZTGIJCF4_0_1_1_0 : bankZTGIJCF4At0At1At1At0 := CloseW0C1.nliRestZTGIJCF4_0_1_1_0
theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 := CloseW0C1.nliRestZTGIJCF4_0_1_0_1
theorem nliRestZTGIJCF4_0_1_0_0 : bankZTGIJCF4At0At1At0At0 := CloseW0A2.nliRestZTGIJCF4_0_1_0_0
theorem nliRestZTGIJCF4At0At0At1At1 : bank_ZTGIJCF4_0_0_1_1 := CloseW0C2.nliRestZTGIJCF4At0At0At1At1
theorem nliRestZTGIJCF4_0_0_1_0 : bankZTGIJCF4At0At0At1At0 := CloseW0C1.nliRestZTGIJCF4_0_0_1_0
theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 := CloseW0C1.nliRestZTGIJCF4_0_0_0_1

end Kepler.Nli.RestCompact.CloseW0
