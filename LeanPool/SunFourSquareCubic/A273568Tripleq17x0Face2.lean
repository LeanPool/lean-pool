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
noncomputable def q17x0f2Part0000 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0001 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0002 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0003 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0004 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0005 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0006 : Tree := (.leaf [o17x97,o17x185,o17x45])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0007 : Tree := (.leaf [o17x185,o17x439,o17x278])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0008 : Tree := (.split
    [o17x354,o17x70,o17x173,o17x37,o17x223] q17x0f2Part0004 q17x0f2Part0005 q17x0f2Part0006
    q17x0f2Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0009 : Tree := (.leaf [o17x439])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0010 : Tree := (.leaf [o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0011 : Tree := (.leaf [o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0012 : Tree := (.leaf [o17x130])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0013 : Tree := (.split
    [o17x354,o17x440,o17x185,o17x441,o17x223,o17x141,o17x93] q17x0f2Part0009 q17x0f2Part0010
    q17x0f2Part0011 q17x0f2Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0014 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0015 : Tree := (.leaf [o17x354,o17x173])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0016 : Tree := (.leaf [o17x354,o17x141,o17x93])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0017 : Tree := (.leaf [o17x444,o17x445,o17x446])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0018 : Tree := (.split
    [o17x241,o17x440,o17x185,o17x441,o17x439,o17x442,o17x443] q17x0f2Part0014 q17x0f2Part0015
    q17x0f2Part0016 q17x0f2Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0019 : Tree := (.split [o17x326, o17x32, o17x214, o17x194,
    o17x119, o17x120, o17x395, o17x436, o17x128,
   o17x437, o17x438, o17x373] q17x0f2Part0003 q17x0f2Part0008 q17x0f2Part0013
    q17x0f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0020 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0021 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0022 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0023 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0024 : Tree := (.leaf [o17x446])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0025 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0026 : Tree := (.split [o17x194, o17x119, o17x120, o17x395,
    o17x436, o17x241, o17x444, o17x185, o17x244,
   o17x182, o17x37] q17x0f2Part0022 q17x0f2Part0023 q17x0f2Part0024 q17x0f2Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0027 : Tree := (.leaf [o17x29])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0028 : Tree := (.split [o17x326, o17x32, o17x421, o17x12,
    o17x447, o17x439, o17x442, o17x448, o17x373, o17x443,
   o17x350] q17x0f2Part0020 q17x0f2Part0021 q17x0f2Part0026 q17x0f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0029 : Tree := (.split [o17x170, o17x378, o17x429, o17x221,
    o17x419, o17x225, o17x346, o17x11, o17x224,
   o17x430, o17x14, o17x217, o17x431, o17x432, o17x156, o17x433, o17x434, o17x435, o17x227,
   o17x123, o17x213] q17x0f2Part0001 q17x0f2Part0002 q17x0f2Part0019 q17x0f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0030 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0031 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0032 : Tree := (.leaf [o17x227])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0033 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0034 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0035 : Tree := (.split [o17x194, o17x345, o17x346, o17x395,
    o17x269, o17x180, o17x11, o17x224, o17x430, o17x14,
   o17x439] q17x0f2Part0031 q17x0f2Part0032 q17x0f2Part0033 q17x0f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0036 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0037 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0038 : Tree := (.split [o17x95, o17x263, o17x225, o17x239,
    o17x454, o17x444, o17x431,
   o17x156, o17x455, o17x123, o17x445] q17x0f2Part0030 q17x0f2Part0035 q17x0f2Part0036
    q17x0f2Part0037)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0039 : Tree := (.leaf [o17x439, o17x442, o17x227])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0040 : Tree := (.leaf [o17x130,o17x360,o17x311])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0041 : Tree := (.leaf [o17x130,o17x379])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0042 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0043 : Tree := (.split [o17x444, o17x440, o17x180, o17x441,
    o17x14, o17x431,
   o17x445] q17x0f2Part0039 q17x0f2Part0040 q17x0f2Part0041 q17x0f2Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0044 : Tree := (.leaf [o17x354])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0045 : Tree := (.leaf [o17x354])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0046 : Tree := (.leaf [o17x354])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0047 : Tree := (.leaf [o17x444])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0048 : Tree := (.split
    [o17x130,o17x181,o17x440,o17x180,o17x441,o17x360,o17x311] q17x0f2Part0044 q17x0f2Part0045
    q17x0f2Part0046 q17x0f2Part0047)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0049 : Tree := (.leaf [o17x444,o17x180,o17x65])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0050 : Tree := (.leaf [o17x131,o17x180,o17x290])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0051 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0052 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0053 : Tree := (.split
    [o17x130,o17x302,o17x379,o17x181,o17x269] q17x0f2Part0049 q17x0f2Part0050 q17x0f2Part0051
    q17x0f2Part0052)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0054 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0055 : Tree := (.split [o17x95, o17x263, o17x194, o17x414,
    o17x345, o17x346, o17x395, o17x430, o17x156,
   o17x456, o17x218, o17x123] q17x0f2Part0043 q17x0f2Part0048 q17x0f2Part0053
    q17x0f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0056 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0057 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0058 : Tree := (.split [o17x170, o17x378, o17x449, o17x221,
    o17x419, o17x119, o17x421, o17x436, o17x241,
   o17x244, o17x182, o17x416, o17x396, o17x450, o17x451, o17x452, o17x373, o17x443, o17x453,
   o17x350, o17x446] q17x0f2Part0038 q17x0f2Part0055 q17x0f2Part0056 q17x0f2Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0059 : Tree := (.leaf [o17x261])
/-- Generated certificate helper. -/
noncomputable def q17x0f2Part0060 : Tree := (.split [] q17x0f2Part0000 q17x0f2Part0029
    q17x0f2Part0058 q17x0f2Part0059)

/-- Generated certificate tree. -/
noncomputable def q17x0f2 : Tree := q17x0f2Part0060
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
