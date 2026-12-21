/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6KernelNativeReadback
public import LeanPool.ConservedThermalRegister.C200PhysicalStorage

/-! # storage and readout Native Register Readback -/

@[expose] public section

noncomputable section
namespace C200.P6Physical.NativePhysical

open scoped ENNReal

theorem gibbs_eq {N : ℕ} (u T : ℝ) (x : Fin N → ℤ) :
    gibbs u T x = C200.Physical.gibbsProduct u T x :=
  rfl

theorem charge_eq {d : ℕ} (x : State d) : charge x = C200.Physical.specimenCharge x :=
  NativeKernel.charge_eq x

/-- The original binary command occupies exactly the dry sites, with zero at both anchors. -/
theorem launch_writePoint_eq {d : ℕ} (cmd : Fin d → Bool) (x : State d) :
    launch cmd x = C200.Physical.writePoint (U3.addr cmd) x :=
  by
  let e := Equiv.ofBijective (@U3.addr d) (U3.addr_bijective d)
  have h : e.symm (U3.addr cmd) = cmd := e.symm_apply_apply cmd
  unfold C200.Physical.writePoint C200.Physical.physicalBits launch
  rw [show (Equiv.ofBijective (@U3.addr d) (U3.addr_bijective d)).symm (U3.addr cmd) = cmd
      from h]
  rfl

end C200.P6Physical.NativePhysical
