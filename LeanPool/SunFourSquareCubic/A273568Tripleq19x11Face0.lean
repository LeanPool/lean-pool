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
noncomputable def q19x11f0 : Tree :=
  (.split [] (.split [o19x6547, o19x5561, o19x5562, o19x6548, o19x5563, o19x6549, o19x6550,
    o19x5564, o19x5565, o19x6551, o19x5566, o19x6552, o19x6553, o19x6554, o19x5568, o19x5569,
    o19x6555, o19x6556, o19x5570, o19x5571, o19x5704, o19x6557, o19x6558, o19x5572, o19x5573,
    o19x6559, o19x6560, o19x5575, o19x5576, o19x5577, o19x6561, o19x6562, o19x6563, o19x5847,
    o19x5578, o19x6564, o19x6565, o19x5579, o19x6566, o19x5580, o19x5581, o19x6567] (.split
    [o19x5824, o19x6568, o19x6569, o19x5582, o19x5583, o19x6570, o19x5584, o19x6571, o19x5585,
    o19x6572, o19x6573, o19x5587, o19x5588, o19x6574, o19x6575, o19x6576, o19x6577, o19x5591,
    o19x5592, o19x6578, o19x5593, o19x5594, o19x5854, o19x5595, o19x6579, o19x6580, o19x6581,
    o19x6582, o19x5883, o19x5966, o19x6583, o19x6584, o19x6585, o19x5601, o19x5602] (.split []
    (.leaf [o19x5659, o19x6586, o19x5844])
 (.leaf [o19x6586,o19x5844])
 (.leaf [o19x5659,o19x6587,o19x5844])
 (.leaf [o19x5659,o19x6586,o19x6588]))
 (.split [o19x6589] (.leaf [])
 (.leaf [o19x5610])
 (.leaf [])
 (.leaf []))
 (.split [o19x6589] (.leaf [o19x5659])
 (.leaf [o19x5864])
 (.leaf [o19x5864])
 (.leaf []))
 (.split [o19x5603] (.leaf [o19x6590])
 (.leaf [o19x6591])
 (.leaf [])
 (.leaf [o19x6591])))
 (.split [o19x5610, o19x6592, o19x6569, o19x5582, o19x5584, o19x6572, o19x5588, o19x6574,
   o19x5614, o19x6593, o19x6594, o19x5596, o19x6595, o19x6596, o19x5604, o19x6597, o19x6598,
   o19x6599, o19x5615, o19x5616, o19x6600, o19x6601] (.leaf [o19x5583, o19x6602, o19x5605,
   o19x6571, o19x5585, o19x6577, o19x5592, o19x5595, o19x6580, o19x6603, o19x5600])
 (.leaf [o19x6604])
 (.leaf [o19x5619])
 (.leaf [o19x6604]))
 (.split [o19x5864, o19x6602, o19x6589, o19x6571, o19x5585, o19x6572, o19x5587, o19x6605,
   o19x6574, o19x5837, o19x5591, o19x5592, o19x5959, o19x5594, o19x5595, o19x6579, o19x5981,
   o19x6580, o19x5596, o19x6581, o19x6606, o19x5599, o19x6585, o19x6587, o19x5600, o19x5601]
   (.split [o19x5584, o19x6573, o19x5588, o19x6577] (.leaf [o19x5824])
 (.leaf [o19x5619])
 (.leaf [o19x6607,o19x6598,o19x6003])
 (.leaf [o19x5824,o19x5654]))
 (.leaf [o19x5619])
 (.leaf [o19x5619])
 (.leaf [o19x5619]))
 (.split [o19x6591, o19x5605, o19x5603, o19x5584, o19x6571, o19x5585, o19x6573, o19x5588,
   o19x6608, o19x6576, o19x6577, o19x6609, o19x6578, o19x6610, o19x5854, o19x6611, o19x5595,
   o19x6580, o19x6594, o19x5966, o19x6603, o19x6584, o19x6612, o19x5636, o19x6588, o19x5602]
   (.split [o19x6572, o19x5587, o19x6574, o19x5592] (.leaf [o19x6568])
 (.leaf [o19x6604])
 (.leaf [o19x6568,o19x6613])
 (.leaf [o19x5622,o19x5604,o19x6614]))
 (.leaf [o19x6604])
 (.leaf [o19x6604])
 (.leaf [o19x6604])))
 (.split [o19x5653, o19x6615, o19x5620, o19x5780, o19x6605, o19x6616, o19x6608, o19x5939,
   o19x6617, o19x5990, o19x6618, o19x6619, o19x6577, o19x5650, o19x5592, o19x6620, o19x6621,
   o19x6597, o19x6622, o19x6623, o19x6624, o19x5631, o19x5972, o19x6599, o19x5944, o19x5942,
   o19x5655, o19x6625, o19x5621] (.leaf [o19x6604])
 (.leaf [o19x6604])
 (.leaf [o19x6604])
 (.leaf [o19x6604]))
 (.leaf [o19x5619])
 (.leaf [o19x6604]))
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
