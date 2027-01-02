/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 25 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 26 through 30. -/
noncomputable def sieveMaskFrom25 : Nat := sunSieveMask% 25 5

theorem sieveMaskFrom25_checked :
    throughRange 25 5 &&& full = sieveMaskFrom25 := by decide +kernel

end Sun273568
