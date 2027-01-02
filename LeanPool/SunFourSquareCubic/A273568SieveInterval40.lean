/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 40 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 41 through 45. -/
noncomputable def sieveMaskFrom40 : Nat := sunSieveMask% 40 5

theorem sieveMaskFrom40_checked :
    throughRange 40 5 &&& full = sieveMaskFrom40 := by decide +kernel

end Sun273568
