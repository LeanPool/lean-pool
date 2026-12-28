/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TnBC
public import LeanPool.MandelbrotLocalConnectivity.TnCB
public import LeanPool.MandelbrotLocalConnectivity.TnFI
public import LeanPool.MandelbrotLocalConnectivity.TnEJ
public import LeanPool.MandelbrotLocalConnectivity.TnLB
public import LeanPool.MandelbrotLocalConnectivity.PbFB

/-! # The top theorem with the tuning theorem proved

`Tun.PullBack` is proved (`Pb.pullBack`), so the tuning theorem of Douady and Hubbard, `Tun.DHT`,
is proved without hypotheses: `Tn.dht`.
-/

public section

namespace MLC
open MLC.HC MLC.Tun

/--
**The tuning theorem** ([DH85], [Dou86]): every small copy of `M` is the image of `M` under an
injective continuous map that keeps the class of the straightening.
-/
theorem Tn.dht : DHT :=
  Tn.dht_pull Pb.pullBack

end MLC
