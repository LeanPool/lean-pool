/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool contributors for integration and the pinned toolchain. -/

module

public import LeanPool.AMESeven.EightLevelCertificateTable
public import LeanPool.AMESeven.Data

/-! # All cut certificates for the eight-level graph state

The two groups of cuts are checked in separate modules to bound the kernel's peak memory.
-/

@[expose] public section

namespace AME7

private theorem certs8_remainingCuts_ok : (certs8.drop 18).all (certOK 3 2 table8) = true := by
  decide +kernel

/-- The certificate checks succeed on every cut of the eight-level graph state. -/
theorem certs8_ok : certs8.all (certOK 3 2 table8) = true := by
  calc
    certs8.all (certOK 3 2 table8) =
        (certs8.take 18 ++ certs8.drop 18).all (certOK 3 2 table8) := by rw [List.take_append_drop]
    _ = true := by simp only [List.all_append, certs8_firstCuts_ok, certs8_remainingCuts_ok,
      Bool.and_self]

end AME7
