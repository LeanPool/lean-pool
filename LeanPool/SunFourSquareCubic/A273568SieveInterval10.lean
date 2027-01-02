/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 10 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 11 through 15. -/
noncomputable def sieveMaskFrom10 : Nat := sunSieveMask% 10 5

theorem sieveMaskFrom10_checked :
    throughRange 10 5 &&& full = sieveMaskFrom10 := by decide +kernel

end Sun273568
