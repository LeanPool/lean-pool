/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 15 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 16 through 20. -/
noncomputable def sieveMaskFrom15 : Nat := sunSieveMask% 15 5

theorem sieveMaskFrom15_checked :
    throughRange 15 5 &&& full = sieveMaskFrom15 := by decide +kernel

end Sun273568
