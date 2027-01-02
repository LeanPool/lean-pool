/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x8f0` for the tripleq19x8face0 case. -/
noncomputable def q19x8f0Part0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0001 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0002 : Tree := (.leaf [o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0004 : Tree := (.leaf [o19x5154])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0005 : Tree := (.split
    [o19x5148,o19x5368,o19x5603,o19x5149,o19x5604] q19x8f0Part0001 q19x8f0Part0002
    q19x8f0Part0003 q19x8f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0007 : Tree := (.leaf [o19x5368, o19x5607])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0008 : Tree := (.leaf [o19x5148,o19x5190,o19x5608])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0009 : Tree := (.leaf [o19x5148,o19x5368])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0010 : Tree := (.leaf [o19x5190,o19x5609])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0011 : Tree := (.split [o19x5156, o19x5154, o19x5605,
    o19x5603, o19x5149, o19x5606, o19x5155, o19x5382] q19x8f0Part0007 q19x8f0Part0008
    q19x8f0Part0009 q19x8f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0012 : Tree := (.split [o19x5582, o19x5583, o19x5133,
    o19x5584, o19x5585, o19x5135, o19x5586,
    o19x5587, o19x5588, o19x5137, o19x5589, o19x5191, o19x5590, o19x5140, o19x5591, o19x5592,
    o19x5593, o19x5594, o19x5595, o19x5596, o19x5269, o19x5597, o19x5473, o19x5598, o19x5599,
    o19x5146, o19x5600, o19x5601, o19x5418, o19x5602] q19x8f0Part0000 q19x8f0Part0005
    q19x8f0Part0006 q19x8f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0013 : Tree := (.leaf [o19x5167])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0014 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0015 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0016 : Tree := (.leaf [o19x5603,o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0017 : Tree := (.split [o19x5368, o19x5583, o19x5605,
    o19x5133,
   o19x5586, o19x5137, o19x5589, o19x5140, o19x5617, o19x5599, o19x5146, o19x5600, o19x5618]
    q19x8f0Part0013 q19x8f0Part0014 q19x8f0Part0015 q19x8f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0018 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0019 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0020 : Tree := (.leaf [o19x5587, o19x5589, o19x5155,
    o19x5205, o19x5513])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0021 : Tree := (.leaf [o19x5168,o19x5587,o19x5201,o19x5621])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0022 : Tree := (.leaf [o19x5167,o19x5168])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0023 : Tree := (.leaf
    [o19x5595,o19x5224,o19x5155,o19x5205,o19x5201])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0024 : Tree := (.split [o19x5620, o19x5605, o19x5609,
    o19x5137, o19x5150, o19x5140, o19x5170, o19x5196,
   o19x5197, o19x5602, o19x5202] q19x8f0Part0020 q19x8f0Part0021 q19x8f0Part0022
    q19x8f0Part0023)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0025 : Tree := (.split [o19x5610, o19x5611, o19x5582,
    o19x5584, o19x5157, o19x5190, o19x5462, o19x5588,
   o19x5612, o19x5613, o19x5158, o19x5614, o19x5467, o19x5159, o19x5160, o19x5161, o19x5604,
   o19x5503, o19x5615, o19x5616, o19x5601] q19x8f0Part0017 q19x8f0Part0018 q19x8f0Part0019
    q19x8f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0026 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0027 : Tree := (.leaf [o19x5622, o19x5425, o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0028 : Tree := (.leaf [o19x5611,o19x5622,o19x5197])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0029 : Tree := (.leaf [o19x5586,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0030 : Tree := (.leaf [o19x5622,o19x5425])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0031 : Tree := (.split [o19x5583, o19x5609, o19x5589,
    o19x5606, o19x5205, o19x5599,
   o19x5382, o19x5146, o19x5601] q19x8f0Part0027 q19x8f0Part0028 q19x8f0Part0029
    q19x8f0Part0030)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0032 : Tree := (.leaf [o19x5583])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0033 : Tree := (.leaf [o19x5201])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0034 : Tree := (.leaf [o19x5583])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0035 : Tree := (.leaf [o19x5201])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0036 : Tree := (.split [o19x5611, o19x5622, o19x5609,
    o19x5224, o19x5205, o19x5161, o19x5604, o19x5197,
   o19x5202] q19x8f0Part0032 q19x8f0Part0033 q19x8f0Part0034 q19x8f0Part0035)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0037 : Tree := (.leaf [o19x5586, o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0038 : Tree := (.leaf [o19x5586,o19x5161,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0039 : Tree := (.leaf [o19x5368,o19x5586,o19x5600])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0040 : Tree := (.leaf [o19x5197])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0041 : Tree := (.split [o19x5611, o19x5583, o19x5589,
    o19x5269, o19x5205, o19x5599, o19x5604, o19x5146,
   o19x5601] q19x8f0Part0037 q19x8f0Part0038 q19x8f0Part0039 q19x8f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0046 : Tree := (.split
    [o19x5611,o19x5622,o19x5583,o19x5609,o19x5205,o19x5599,o19x5604,o19x5197] q19x8f0Part0042
    q19x8f0Part0043 q19x8f0Part0044 q19x8f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0047 : Tree := (.split [o19x5148, o19x5582, o19x5605,
    o19x5603, o19x5133, o19x5149, o19x5584, o19x5157,
   o19x5135, o19x5190, o19x5588, o19x5137, o19x5150, o19x5140, o19x5595, o19x5155, o19x5513,
   o19x5196, o19x5602] q19x8f0Part0031 q19x8f0Part0036 q19x8f0Part0041 q19x8f0Part0046)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0048 : Tree := (.split [o19x5111, o19x5561, o19x5113,
    o19x5562, o19x5563, o19x5114, o19x5115,
    o19x5564, o19x5565, o19x5117, o19x5566, o19x5567, o19x5118, o19x5119, o19x5120, o19x5568,
    o19x5569, o19x5570, o19x5121, o19x5501, o19x5571, o19x5124, o19x5572, o19x5573, o19x5187,
    o19x5574, o19x5125, o19x5575, o19x5576, o19x5577, o19x5578, o19x5579, o19x5580, o19x5581,
    o19x5131] q19x8f0Part0012 q19x8f0Part0025 q19x8f0Part0026 q19x8f0Part0047)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0049 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0050 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0055 : Tree := (.split [o19x5209, o19x5210, o19x5638,
    o19x5140, o19x5568, o19x5602,
   o19x5162, o19x5639] q19x8f0Part0051 q19x8f0Part0052 q19x8f0Part0053 q19x8f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0056 : Tree := (.leaf [o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0057 : Tree := (.leaf [o19x5643,o19x5213,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0058 : Tree := (.leaf [o19x5213,o19x5215,o19x5644])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0059 : Tree := (.leaf [o19x5213,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0060 : Tree := (.split [o19x5210, o19x5638, o19x5219,
    o19x5212, o19x5640, o19x5602, o19x5162, o19x5641,
   o19x5642] q19x8f0Part0056 q19x8f0Part0057 q19x8f0Part0058 q19x8f0Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0061 : Tree := (.leaf [o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0062 : Tree := (.leaf [o19x5210])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0063 : Tree := (.leaf [o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0064 : Tree := (.leaf [o19x5210])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0065 : Tree := (.split [o19x5209, o19x5638, o19x5140,
    o19x5595, o19x5568, o19x5575, o19x5602, o19x5162,
   o19x5644] q19x8f0Part0061 q19x8f0Part0062 q19x8f0Part0063 q19x8f0Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0066 : Tree := (.leaf [o19x5209, o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0067 : Tree := (.leaf [o19x5213,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0068 : Tree := (.leaf [o19x5209,o19x5638,o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0069 : Tree := (.leaf [o19x5209,o19x5648,o19x5215])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0070 : Tree := (.split [o19x5645, o19x5219, o19x5140,
    o19x5353, o19x5212, o19x5646, o19x5641, o19x5642,
   o19x5647] q19x8f0Part0066 q19x8f0Part0067 q19x8f0Part0068 q19x8f0Part0069)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0071 : Tree := (.split [o19x5610, o19x5203, o19x5113,
    o19x5603, o19x5562, o19x5133, o19x5584, o19x5563,
   o19x5157, o19x5609, o19x5565, o19x5117, o19x5566, o19x5567, o19x5224, o19x5569, o19x5205,
   o19x5636, o19x5637] q19x8f0Part0055 q19x8f0Part0060 q19x8f0Part0065 q19x8f0Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0072 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0073 : Tree := (.leaf [o19x5595,
   o19x5224, o19x5576, o19x5636, o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0074 : Tree := (.leaf [o19x5653,o19x5654])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0075 : Tree := (.leaf [o19x5654,o19x5456,o19x5503,o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0076 : Tree := (.leaf
    [o19x5219,o19x5456,o19x5636,o19x5637,o19x5602])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0077 : Tree := (.split [o19x5111, o19x5113, o19x5609,
    o19x5566,
   o19x5140, o19x5567, o19x5568, o19x5569, o19x5205, o19x5123, o19x5575] q19x8f0Part0073
    q19x8f0Part0074 q19x8f0Part0075 q19x8f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0078 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0079 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0080 : Tree := (.leaf [o19x5133, o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0081 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0082 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0083 : Tree := (.leaf [o19x5653])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0084 : Tree := (.split [o19x5210, o19x5643, o19x5113,
    o19x5603, o19x5213, o19x5219, o19x5609, o19x5567,
   o19x5215, o19x5397, o19x5639, o19x5173, o19x5642] q19x8f0Part0080 q19x8f0Part0081
    q19x8f0Part0082 q19x8f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0085 : Tree := (.split [o19x5610, o19x5203, o19x5638,
    o19x5584, o19x5157, o19x5229, o19x5565, o19x5649,
   o19x5117, o19x5220, o19x5650, o19x5614, o19x5651, o19x5652, o19x5159, o19x5212, o19x5230,
   o19x5231, o19x5162, o19x5644, o19x5621] q19x8f0Part0077 q19x8f0Part0078 q19x8f0Part0079
    q19x8f0Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0086 : Tree := (.leaf [o19x5565, o19x5140])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0087 : Tree := (.leaf [o19x5610,o19x5643])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0088 : Tree := (.leaf [o19x5610,o19x5565,o19x5658])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0089 : Tree := (.leaf [o19x5643,o19x5293])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0090 : Tree := (.split [o19x5656, o19x5113, o19x5657,
    o19x5562,
   o19x5133, o19x5353, o19x5636, o19x5647] q19x8f0Part0086 q19x8f0Part0087 q19x8f0Part0088
    q19x8f0Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0091 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0092 : Tree := (.leaf [o19x5657])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0093 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0094 : Tree := (.leaf [o19x5657])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0095 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0096 : Tree := (.split
    [o19x5610,o19x5643,o19x5562,o19x5133,o19x5162] q19x8f0Part0092 q19x8f0Part0093
    q19x8f0Part0094 q19x8f0Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0097 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0098 : Tree := (.split [o19x5203, o19x5645, o19x5603,
    o19x5134, o19x5563, o19x5213, o19x5157, o19x5219,
   o19x5564, o19x5234, o19x5609, o19x5456, o19x5117, o19x5567, o19x5221, o19x5427, o19x5182,
   o19x5398, o19x5224, o19x5212, o19x5155, o19x5215, o19x5205, o19x5646, o19x5640, o19x5235,
   o19x5500, o19x5655, o19x5641, o19x5642] q19x8f0Part0090 q19x8f0Part0091 q19x8f0Part0096
    q19x8f0Part0097)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0099 : Tree := (.split [o19x5620, o19x5189, o19x5605,
    o19x5149, o19x5135, o19x5190, o19x5588, o19x5137,
   o19x5150, o19x5623, o19x5624, o19x5191, o19x5625, o19x5626, o19x5627, o19x5192, o19x5193,
   o19x5194, o19x5628, o19x5629, o19x5195, o19x5630, o19x5631, o19x5465, o19x5482, o19x5196,
   o19x5197, o19x5632, o19x5633, o19x5199, o19x5127, o19x5634, o19x5200, o19x5201, o19x5635]
    q19x8f0Part0071 q19x8f0Part0072 q19x8f0Part0085 q19x8f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x8f0Part0100 : Tree := (.split [] q19x8f0Part0048 q19x8f0Part0049
    q19x8f0Part0050 q19x8f0Part0099)

/-- Generated certificate tree. -/
noncomputable def q19x8f0 : Tree := q19x8f0Part0100
theorem okq19x8f0 : (covered 19 dirs19 (4, 0, 4) (1, 0, 0) (0, 1, 1) q19x8f0 |||
  (sunMask% [
      "az12/4z413/8008z43/2z47/a00008z262/4z116/a00000001z47/500000008z175/2z91/28026",
      "0000505300008298000144z11/880c1z29/4z181/2z244/1z229/208000004z73/1z237/4z280/",
      "2z94/2000400000002z909/1z47/4008z412/180000004z46/18004z22/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
