/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 5 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 6 through 10. -/
noncomputable def sieveMaskFrom5 : Nat := sunSieveMask% 5 5

theorem sieveMaskFrom5_checked :
    throughRange 5 5 &&& full = sieveMaskFrom5 := by decide +kernel

end Sun273568
