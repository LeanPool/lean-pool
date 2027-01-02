/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Moves

/-! # Faces0 -/

@[expose] public section

namespace Sun273568.Geo


/-- Subdivision tree `t0` for the faces0 case. -/
def t0 : Tree := (.branch (.branch (.leaf [a14])
 (.leaf [a14])
 (.leaf [a14])
 (.leaf [a14]))
 (.branch (.branch (.leaf [a14])
 (.leaf [a29])
 (.leaf [a29])
 (.leaf [a14]))
 (.leaf [a29])
 (.leaf [a29])
 (.leaf [a15,a30,a16,a17,a31,a25,a32,a19,a33,a27,a34,a21,a35]))
 (.branch (.leaf [a14])
 (.leaf [a29])
 (.leaf [a29])
 (.leaf [a0,a24,a1,a2,a18,a49,a26,a50,a8,a42,a43,a11,a22,a45,a46]))
 (.leaf [a14]))
theorem check0 : ok (0,1,3) (1,0,0) (0,1,1) t0 = true := by decide +kernel

/-- Subdivision tree `t1` for the faces0 case. -/
def t1 : Tree := (.branch (.branch (.leaf [a65])
 (.leaf [a65])
 (.leaf [a65])
 (.leaf [a65]))
 (.branch (.branch (.leaf [a65])
 (.leaf [a80])
 (.leaf [a80])
 (.leaf [a65]))
 (.leaf [a80])
 (.leaf [a80])
 (.leaf [a66,a81,a67,a68,a82,a69,a83,a77,a84,a71,a85,a78,a86,a73,a87,a88]))
 (.branch (.leaf [a65])
 (.leaf [a80])
 (.leaf [a80])
 (.leaf [a51,a75,a52,a53,a102,a103,a92,a93,a56,a72,a97,a98,a104,a58,a105,a79,a74]))
 (.leaf [a65]))
theorem check1 : ok (0,1,3) (-1,0,0) (0,1,1) t1 = true := by decide +kernel

/-- Subdivision tree `t2` for the faces0 case. -/
def t2 : Tree := (.branch (.leaf [a14])
 (.leaf [a106,a107,a108,a109,a110,a111,a112])
 (.leaf [a113,a110,a111])
 (.leaf [a65]))
theorem check2 : ok (0,1,3) (0,1,0) (1,0,1) t2 = true := by decide +kernel

/-- Subdivision tree `t3` for the faces0 case. -/
def t3 : Tree := (.branch (.leaf [a31,a114,a115,a116,a117])
 (.leaf [a29])
 (.leaf [a80])
 (.leaf [a118,a119,a120,a121,a122,a123,a124,a125,a126,a88]))
theorem check3 : ok (0,1,3) (0,-1,0) (1,0,1) t3 = true := by decide +kernel

/-- Subdivision tree `t4` for the faces0 case. -/
def t4 : Tree := (.branch (.branch (.leaf [a14])
 (.leaf [a14])
 (.branch (.leaf [a14])
 (.leaf [a14])
 (.branch (.leaf [a14])
 (.leaf [a14])
 (.leaf [a0,a24,a75,a52,a54,a128,a137])
 (.branch (.leaf [a14])
 (.leaf [a14])
 (.leaf [a0,a24,a75,a52,a134,a103,a140,a128,a137,a13])
 (.leaf [a0,a24,a75,a52,a142,a134,a128,a137])))
 (.leaf [a0,a24,a75,a52,a142,a134,a128,a137]))
 (.branch (.leaf [a14])
 (.leaf [a14])
 (.leaf [a0,a24,a75,a52,a142,a134,a128,a137])
 (.leaf [a0,a24,a142,a134,a145,a103,a83,a128,a137,a131])))
 (.branch (.leaf [a14])
 (.leaf [a14])
 (.branch (.leaf [a0,a24,a153,a2,a142,a4,a83,a128,a137,a13])
 (.leaf [a146,a30,a153,a2,a142,a156,a4,a83,a128,a137])
 (.leaf [a0,a24,a153,a142,a134,a83,a128,a137,a155,a152,a139])
 (.branch (.leaf [a146,a24,a153,a2,a142,a83,a128,a137,a13])
 (.leaf [a146,a30,a153,a2,a142,a18,a128,a137])
 (.leaf [a146,a24,a153,a2,a142,a83,a128,a137,a13])
 (.leaf [a146,a153,a2,a142,a18,a128,a137])))
 (.branch (.leaf [a146,a30,a153,a2,a142,a18,a128,a137])
 (.leaf [a146,a30,a153,a2,a147,a31,a128,a137])
 (.leaf [a146,a30,a153,a2,a142,a18,a128,a137])
 (.leaf [a146,a153,a2,a142,a18,a128,a137])))
 (.branch (.branch (.branch (.leaf [a0,a24,a75,a52,a54,a128,a137])
 (.branch (.leaf [a0,a24,a75,a52,a54,a128,a137])
 (.leaf [a0,a24,a75,a52,a147,a134,a128,a137])
 (.leaf [a65])
 (.leaf [a65]))
 (.leaf [a65])
 (.leaf [a65]))
 (.leaf [a0,a24,a75,a52,a147,a134,a128,a137])
 (.leaf [a65])
 (.leaf [a65]))
 (.branch (.leaf [a0,a24,a75,a52,a142,a134,a128,a137])
 (.leaf [a75,a52,a142,a134,a160,a103,a154,a83,a128,a137])
 (.leaf [a65])
 (.leaf [a65]))
 (.leaf [a65])
 (.leaf [a65]))
 (.branch (.branch (.leaf [a146,a75,a52,a142,a134,a103,a154,a83,a128,a137])
 (.branch (.leaf [a146,a75,a153,a53,a142,a54,a128,a137])
 (.leaf [a146,a153,a53,a142,a171,a121,a122,a128,a137,a74])
 (.leaf [a146,a75,a153,a53,a142,a54,a128,a137])
 (.leaf [a146,a81,a153,a53,a142,a54,a128,a137]))
 (.leaf [a146,a75,a52,a53,a142,a54,a128,a137])
 (.leaf [a146,a81,a153,a53,a142,a54,a128,a137]))
 (.branch (.leaf [a146,a81,a153,a53,a142,a119,a128,a137])
 (.leaf [a146,a153,a53,a142,a119,a121,a122,a128,a137,a74])
 (.leaf [a146,a81,a153,a53,a142,a54,a128,a137])
 (.leaf [a146,a81,a153,a53,a142,a119,a128,a137]))
 (.leaf [a65])
 (.leaf [a65])))
theorem check4 : ok (0,1,3) (0,0,1) (1,1,0) t4 = true := by decide +kernel

/-- Subdivision tree `t5` for the faces0 case. -/
def t5 : Tree := (.branch (.leaf [a29])
 (.branch (.leaf [a29])
 (.leaf [a29])
 (.leaf [a29])
 (.leaf [a29]))
 (.leaf [a80])
 (.branch (.leaf [a80])
 (.leaf [a29])
 (.leaf [a80])
 (.leaf [a80])))
theorem check5 : ok (0,1,3) (0,0,-1) (1,1,0) t5 = true := by decide +kernel
end Sun273568.Geo
