/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x0 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x0f2` for the tripleq17x0face2 case. -/
noncomputable def q17x0f2 : Tree := (.split [] (.leaf [o17x29])
 (.split [o17x170, o17x378, o17x429, o17x221, o17x419, o17x225, o17x346, o17x11, o17x224,
   o17x430, o17x14, o17x217, o17x431, o17x432, o17x156, o17x433, o17x434, o17x435, o17x227,
   o17x123, o17x213] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x326, o17x32, o17x214, o17x194, o17x119, o17x120, o17x395, o17x436, o17x128,
   o17x437, o17x438, o17x373] (.leaf [o17x29])
 (.split [o17x354,o17x70,o17x173,o17x37,o17x223] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x97,o17x185,o17x45])
 (.leaf [o17x185,o17x439,o17x278]))
 (.split [o17x354,o17x440,o17x185,o17x441,o17x223,o17x141,o17x93] (.leaf [o17x439])
 (.leaf [o17x130])
 (.leaf [o17x130])
 (.leaf [o17x130]))
 (.split [o17x241,o17x440,o17x185,o17x441,o17x439,o17x442,o17x443] (.leaf [o17x29])
 (.leaf [o17x354,o17x173])
 (.leaf [o17x354,o17x141,o17x93])
 (.leaf [o17x444,o17x445,o17x446])))
 (.split [o17x326, o17x32, o17x421, o17x12, o17x447, o17x439, o17x442, o17x448, o17x373, o17x443,
   o17x350] (.leaf [o17x29])
 (.leaf [o17x29])
 (.split [o17x194, o17x119, o17x120, o17x395, o17x436, o17x241, o17x444, o17x185, o17x244,
   o17x182, o17x37] (.leaf [o17x29])
 (.leaf [o17x29])
 (.leaf [o17x446])
 (.leaf [o17x29]))
 (.leaf [o17x29])))
 (.split [o17x170, o17x378, o17x449, o17x221, o17x419, o17x119, o17x421, o17x436, o17x241,
   o17x244, o17x182, o17x416, o17x396, o17x450, o17x451, o17x452, o17x373, o17x443, o17x453,
   o17x350, o17x446] (.split [o17x95, o17x263, o17x225, o17x239, o17x454, o17x444, o17x431,
   o17x156, o17x455, o17x123, o17x445] (.leaf [o17x261])
 (.split [o17x194, o17x345, o17x346, o17x395, o17x269, o17x180, o17x11, o17x224, o17x430, o17x14,
   o17x439] (.leaf [o17x261])
 (.leaf [o17x227])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.split [o17x95, o17x263, o17x194, o17x414, o17x345, o17x346, o17x395, o17x430, o17x156,
   o17x456, o17x218, o17x123] (.split [o17x444, o17x440, o17x180, o17x441, o17x14, o17x431,
   o17x445] (.leaf [o17x439, o17x442, o17x227])
 (.leaf [o17x130,o17x360,o17x311])
 (.leaf [o17x130,o17x379])
 (.leaf [o17x261]))
 (.split [o17x130,o17x181,o17x440,o17x180,o17x441,o17x360,o17x311] (.leaf [o17x354])
 (.leaf [o17x354])
 (.leaf [o17x354])
 (.leaf [o17x444]))
 (.split [o17x130,o17x302,o17x379,o17x181,o17x269] (.leaf [o17x444,o17x180,o17x65])
 (.leaf [o17x131,o17x180,o17x290])
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261]))
 (.leaf [o17x261])
 (.leaf [o17x261]))
 (.leaf [o17x261]))
theorem okq17x0f2 : (covered 17 dirs17 (0, 1, 3) (0, 1, 0) (1, 0, 1) q17x0f2 |||
  (sunMask% [
      "1z117/1z113/180000000cz10/2z1721/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
