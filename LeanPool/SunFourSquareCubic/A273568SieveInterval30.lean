/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 30 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 31 through 35. -/
noncomputable def sieveMaskFrom30 : Nat := sunSieveMask% 30 5

theorem sieveMaskFrom30_checked :
    throughRange 30 5 &&& full = sieveMaskFrom30 := by decide +kernel

end Sun273568
