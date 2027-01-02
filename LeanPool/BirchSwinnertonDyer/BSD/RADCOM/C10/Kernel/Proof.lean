/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Service
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Tray
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Plate
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Kernel.Critical
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Sweep.Proof

/-! # Proof of the kernel laws -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

instance Kernel.service : KernelService where
  rankLaw := Kernel.rankLaw
  kernelLaw s := {
    unit_tray := Kernel.unit_tray s
    eventually_len_tray := Kernel.eventually_len_tray s
    eventually_ker_tray := Kernel.eventually_ker_tray s
    eventually_ker_pin := Kernel.eventually_ker_pin s
  }

end OAI.NumberTheory.BSD.RADCOM.C10
