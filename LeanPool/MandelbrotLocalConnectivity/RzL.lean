/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzK
public import LeanPool.MandelbrotLocalConnectivity.ReS
public import LeanPool.MandelbrotLocalConnectivity.WdH
public import LeanPool.MandelbrotLocalConnectivity.WdK
public import LeanPool.MandelbrotLocalConnectivity.FlQ
public import LeanPool.MandelbrotLocalConnectivity.CtY
public import LeanPool.MandelbrotLocalConnectivity.NyB
public import LeanPool.MandelbrotLocalConnectivity.LyTop2

/-! # `Re.Deliver` and `PartB'`, without hypotheses, and what is left

* `deliver`, `partB'`: from `Rz.ArmsEx`, which is `Bus.arms_ex` (RzK);
* `dlfib_of_wave`: rigidity on the fibres from `Wd.WaveBd` alone;
* `mlc_of_wave`: `Wd.WaveBd → LocallyConnectedSpace M`. -/

public section

namespace MLC.Bus

/-- **`Re.Deliver`** -/
theorem deliver : Re.Deliver := Rz.deliver_of_arms arms_ex

/--
**`PartB'`**: two parameters of the boundary in the same small copies, both with bounded widths,
are equal
-/
theorem partB' : PBw.PartB' :=
  Re.partB'_of_deliver deliver

/-- the middle part with the one hypothesis that is left -/
theorem dlfib_of_wave (hW : Wd.WaveBd) (b : ℕ) : Wr.DLFib b :=
  Wd.dlfib_of_middle Wd.growth Fl.stageEx Ct.countGoal_53 Nc.al hW partB' b

theorem mlc_of_wave (hW : Wd.WaveBd) : LocallyConnectedSpace M := mlc_of_rigid (dlfib_of_wave hW)

end MLC.Bus
