/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x11 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x11f0` for the tripleq19x11face0 case. -/
noncomputable def q19x11f0_part_0000 : Tree := (.leaf [o19x5659, o19x6586, o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0001 : Tree := (.leaf [o19x6586,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0002 : Tree := (.leaf [o19x5659,o19x6587,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0003 : Tree := (.leaf [o19x5659,o19x6586,o19x6588])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0004 : Tree := (.split [] q19x11f0_part_0000
    q19x11f0_part_0001 q19x11f0_part_0002 q19x11f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0006 : Tree := (.leaf [o19x5610])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0009 : Tree := (.split [o19x6589] q19x11f0_part_0005
    q19x11f0_part_0006 q19x11f0_part_0007 q19x11f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0010 : Tree := (.leaf [o19x5659])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0011 : Tree := (.leaf [o19x5864])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0012 : Tree := (.leaf [o19x5864])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0014 : Tree := (.split [o19x6589] q19x11f0_part_0010
    q19x11f0_part_0011 q19x11f0_part_0012 q19x11f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0015 : Tree := (.leaf [o19x6590])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0016 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0018 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0019 : Tree := (.split [o19x5603] q19x11f0_part_0015
    q19x11f0_part_0016 q19x11f0_part_0017 q19x11f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0020 : Tree := (.split [o19x5824, o19x6568, o19x6569,
    o19x5582, o19x5583, o19x6570, o19x5584, o19x6571, o19x5585,
    o19x6572, o19x6573, o19x5587, o19x5588, o19x6574, o19x6575, o19x6576, o19x6577, o19x5591,
    o19x5592, o19x6578, o19x5593, o19x5594, o19x5854, o19x5595, o19x6579, o19x6580, o19x6581,
    o19x6582, o19x5883, o19x5966, o19x6583, o19x6584, o19x6585, o19x5601, o19x5602]
    q19x11f0_part_0004 q19x11f0_part_0009 q19x11f0_part_0014 q19x11f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0021 : Tree := (.leaf [o19x5583, o19x6602, o19x5605,
   o19x6571, o19x5585, o19x6577, o19x5592, o19x5595, o19x6580, o19x6603, o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0022 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0023 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0024 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0025 : Tree := (.split [o19x5610, o19x6592, o19x6569,
    o19x5582, o19x5584, o19x6572, o19x5588, o19x6574,
   o19x5614, o19x6593, o19x6594, o19x5596, o19x6595, o19x6596, o19x5604, o19x6597, o19x6598,
   o19x6599, o19x5615, o19x5616, o19x6600, o19x6601] q19x11f0_part_0021 q19x11f0_part_0022
    q19x11f0_part_0023 q19x11f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0026 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0027 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0028 : Tree := (.leaf [o19x6607,o19x6598,o19x6003])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0029 : Tree := (.leaf [o19x5824,o19x5654])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0030 : Tree := (.split [o19x5584, o19x6573, o19x5588,
    o19x6577] q19x11f0_part_0026 q19x11f0_part_0027 q19x11f0_part_0028 q19x11f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0031 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0032 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0033 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0034 : Tree := (.split [o19x5864, o19x6602, o19x6589,
    o19x6571, o19x5585, o19x6572, o19x5587, o19x6605,
   o19x6574, o19x5837, o19x5591, o19x5592, o19x5959, o19x5594, o19x5595, o19x6579, o19x5981,
   o19x6580, o19x5596, o19x6581, o19x6606, o19x5599, o19x6585, o19x6587, o19x5600, o19x5601]
    q19x11f0_part_0030 q19x11f0_part_0031 q19x11f0_part_0032 q19x11f0_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0035 : Tree := (.leaf [o19x6568])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0036 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0037 : Tree := (.leaf [o19x6568,o19x6613])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0038 : Tree := (.leaf [o19x5622,o19x5604,o19x6614])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0039 : Tree := (.split [o19x6572, o19x5587, o19x6574,
    o19x5592] q19x11f0_part_0035 q19x11f0_part_0036 q19x11f0_part_0037 q19x11f0_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0040 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0041 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0042 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0043 : Tree := (.split [o19x6591, o19x5605, o19x5603,
    o19x5584, o19x6571, o19x5585, o19x6573, o19x5588,
   o19x6608, o19x6576, o19x6577, o19x6609, o19x6578, o19x6610, o19x5854, o19x6611, o19x5595,
   o19x6580, o19x6594, o19x5966, o19x6603, o19x6584, o19x6612, o19x5636, o19x6588, o19x5602]
    q19x11f0_part_0039 q19x11f0_part_0040 q19x11f0_part_0041 q19x11f0_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0044 : Tree := (.split [o19x6547, o19x5561, o19x5562,
    o19x6548, o19x5563, o19x6549, o19x6550,
    o19x5564, o19x5565, o19x6551, o19x5566, o19x6552, o19x6553, o19x6554, o19x5568, o19x5569,
    o19x6555, o19x6556, o19x5570, o19x5571, o19x5704, o19x6557, o19x6558, o19x5572, o19x5573,
    o19x6559, o19x6560, o19x5575, o19x5576, o19x5577, o19x6561, o19x6562, o19x6563, o19x5847,
    o19x5578, o19x6564, o19x6565, o19x5579, o19x6566, o19x5580, o19x5581, o19x6567]
    q19x11f0_part_0020 q19x11f0_part_0025 q19x11f0_part_0034 q19x11f0_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0045 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0046 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0047 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0048 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0049 : Tree := (.split [o19x5653, o19x6615, o19x5620,
    o19x5780, o19x6605, o19x6616, o19x6608, o19x5939,
   o19x6617, o19x5990, o19x6618, o19x6619, o19x6577, o19x5650, o19x5592, o19x6620, o19x6621,
   o19x6597, o19x6622, o19x6623, o19x6624, o19x5631, o19x5972, o19x6599, o19x5944, o19x5942,
   o19x5655, o19x6625, o19x5621] q19x11f0_part_0045 q19x11f0_part_0046 q19x11f0_part_0047
    q19x11f0_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0050 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0051 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f0_part_0052 : Tree := (.split [] q19x11f0_part_0044
    q19x11f0_part_0049 q19x11f0_part_0050 q19x11f0_part_0051)

/-- Generated certificate tree. -/
noncomputable def q19x11f0 : Tree := q19x11f0_part_0052
theorem okq19x11f0 : (covered 19 dirs19 (5, 3, 3) (1, 0, 0) (0, 1, 1) q19x11f0 |||
  (sunMask% [
      "1z330/8z128/2z47/1z141/2z47/1z283/8z1440/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
