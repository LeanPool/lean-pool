/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568SieveDefs
meta import LeanPool.SunFourSquareCubic.A273568SieveCertificate

/-! # Certified sieve interval starting at 35 -/

@[expose] public section

namespace Sun273568

/-- The sieve mask for cubic parameters 36 through 40. -/
noncomputable def sieveMaskFrom35 : Nat := sunSieveMask% 35 5

theorem sieveMaskFrom35_checked :
    throughRange 35 5 &&& full = sieveMaskFrom35 := by decide +kernel

end Sun273568
