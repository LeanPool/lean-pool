/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x4f1` for the tripleq29x4face1 case. -/
noncomputable def q29x4f1_part_0000 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0001 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0002 : Tree := (.leaf
    [o29x5345,o29x5317,o29x5600,o29x5601,o29x5602,o29x5404,o29x5603])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0003 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0004 : Tree := (.leaf [o29x5604,o29x5317,o29x5605])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0005 : Tree := (.split [o29x5585, o29x5586, o29x5587,
    o29x5588, o29x5589, o29x5590, o29x5591, o29x5592,
   o29x5593, o29x5594, o29x5595, o29x5596, o29x5597, o29x5598, o29x5599] q29x4f1_part_0001
    q29x4f1_part_0002 q29x4f1_part_0003 q29x4f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0006 : Tree := (.leaf [o29x5585, o29x5586,
   o29x5602, o29x5592])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0007 : Tree := (.leaf [o29x5585,o29x5297,o29x5284,o29x5616])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0008 : Tree := (.leaf [o29x5585,o29x5284,o29x5616])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0009 : Tree := (.leaf
    [o29x5284,o29x5617,o29x5616,o29x5602,o29x5618,o29x5619,o29x5620])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0010 : Tree := (.split [o29x5345, o29x5600, o29x5606,
    o29x5587, o29x5588, o29x5330, o29x5607, o29x5590,
   o29x5310, o29x5608, o29x5601, o29x5609, o29x5404, o29x5610, o29x5595, o29x5611, o29x5597,
   o29x5612, o29x5613, o29x5614, o29x5598, o29x5615, o29x5599] q29x4f1_part_0006 q29x4f1_part_0007
    q29x4f1_part_0008 q29x4f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0011 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0012 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0013 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0014 : Tree := (.leaf [o29x5600,o29x5591,o29x5592,o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0015 : Tree := (.split [o29x5585, o29x5586, o29x5345,
    o29x5317, o29x5587, o29x5590, o29x5601, o29x5595,
   o29x5597, o29x5621] q29x4f1_part_0011 q29x4f1_part_0012 q29x4f1_part_0013 q29x4f1_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0016 : Tree := (.leaf [o29x5586, o29x5604, o29x5628,
   o29x5629, o29x5590, o29x5630, o29x5594, o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0017 : Tree := (.leaf [o29x5628, o29x5284, o29x5590,
    o29x5310, o29x5601, o29x5609, o29x5404, o29x5610,
   o29x5595, o29x5611, o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0018 : Tree := (.leaf
    [o29x5585,o29x5586,o29x5590,o29x5601,o29x5404,o29x5594,o29x5610,o29x5595,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0019 : Tree := (.leaf
    [o29x5628,o29x5629,o29x5609,o29x5594,o29x5610,o29x5631])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0020 : Tree := (.split [o29x5317, o29x5600, o29x5606,
    o29x5623, o29x5617, o29x5588, o29x5330, o29x5607,
   o29x5591, o29x5608, o29x5592, o29x5619, o29x5593, o29x5605, o29x5603, o29x5624, o29x5613,
   o29x5625, o29x5626, o29x5598, o29x5627, o29x5599] q29x4f1_part_0016 q29x4f1_part_0017
    q29x4f1_part_0018 q29x4f1_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0021 : Tree := (.split [o29x5541, o29x5542, o29x5543,
    o29x5544, o29x5545, o29x5546, o29x5547, o29x5548, o29x5549,
   o29x5550, o29x5551, o29x5405, o29x5552, o29x5553, o29x5554, o29x5555, o29x5556, o29x5557,
   o29x5558, o29x5559, o29x5560, o29x5561, o29x5562, o29x5563, o29x5564, o29x5565, o29x5566,
   o29x5567, o29x5568, o29x5569, o29x5570, o29x5571, o29x5572, o29x5573, o29x5574, o29x5575,
   o29x5576, o29x5577, o29x5578, o29x5579, o29x5580, o29x5581, o29x5582, o29x5583, o29x5584]
    q29x4f1_part_0005 q29x4f1_part_0010 q29x4f1_part_0015 q29x4f1_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0022 : Tree := (.leaf [o29x5617])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0023 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0024 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0025 : Tree := (.leaf [o29x5617])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0026 : Tree := (.split [o29x5541, o29x5345, o29x5606,
    o29x5558, o29x5566,
   o29x5579] q29x4f1_part_0022 q29x4f1_part_0023 q29x4f1_part_0024 q29x4f1_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0027 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0028 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0029 : Tree := (.leaf [o29x5566])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0030 : Tree := (.leaf [o29x5566])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0031 : Tree := (.leaf [o29x5566])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0032 : Tree := (.leaf [o29x5619])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0033 : Tree := (.split [o29x5294,o29x5646,o29x5606,o29x5558]
    q29x4f1_part_0029 q29x4f1_part_0030 q29x4f1_part_0031 q29x4f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0034 : Tree := (.split [o29x5632, o29x5266, o29x5317,
    o29x5445, o29x5284, o29x5330, o29x5607, o29x5310,
   o29x5616, o29x5633, o29x5601, o29x5634, o29x5635, o29x5636, o29x5637, o29x5549, o29x5557,
   o29x5638, o29x5404, o29x5454, o29x5455, o29x5610, o29x5595, o29x5639, o29x5565, o29x5597,
   o29x5567, o29x5640, o29x5612, o29x5641, o29x5642, o29x5613, o29x5643, o29x5458, o29x5614,
   o29x5644, o29x5645, o29x5627] q29x4f1_part_0026 q29x4f1_part_0027 q29x4f1_part_0028
    q29x4f1_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0035 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0036 : Tree := (.leaf [o29x5623, o29x5568, o29x5666,
   o29x5571, o29x5581])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0037 : Tree := (.leaf
    [o29x5294,o29x5464,o29x5595,o29x5568,o29x5667])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0038 : Tree := (.leaf
    [o29x5545,o29x5633,o29x5601,o29x5405,o29x5595,o29x5568,o29x5571,o29x5614])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0039 : Tree := (.leaf [o29x5294,o29x5545])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0040 : Tree := (.split [o29x5628, o29x5297, o29x5284,
    o29x5298,
   o29x5310, o29x5550, o29x5661, o29x5662, o29x5663, o29x5560, o29x5603, o29x5664, o29x5573,
   o29x5576, o29x5625, o29x5580, o29x5631, o29x5665] q29x4f1_part_0036 q29x4f1_part_0037
    q29x4f1_part_0038 q29x4f1_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0041 : Tree := (.leaf [o29x5580])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0042 : Tree := (.leaf [o29x5638,o29x5597])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0043 : Tree := (.leaf [o29x5597,o29x5566])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0044 : Tree := (.leaf [o29x5638])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0045 : Tree := (.split [o29x5294, o29x5464, o29x5266,
    o29x5297, o29x5284, o29x5298, o29x5601, o29x5614,
   o29x5644, o29x5667] q29x4f1_part_0041 q29x4f1_part_0042 q29x4f1_part_0043 q29x4f1_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0046 : Tree := (.leaf [o29x5590, o29x5405, o29x5662,
    o29x5560, o29x5603,
   o29x5640, o29x5576, o29x5625])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0047 : Tree := (.leaf [o29x5464,o29x5266,o29x5405,o29x5560])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0048 : Tree := (.leaf [o29x5464,o29x5345,o29x5266,o29x5405])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0049 : Tree := (.leaf [o29x5294,o29x5464,o29x5266])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0050 : Tree := (.split [o29x5317, o29x5297, o29x5284,
    o29x5298, o29x5543, o29x5310, o29x5633, o29x5601,
   o29x5550, o29x5404, o29x5595, o29x5597, o29x5566, o29x5568, o29x5571, o29x5573, o29x5614,
   o29x5580, o29x5644, o29x5615] q29x4f1_part_0046 q29x4f1_part_0047 q29x4f1_part_0048
    q29x4f1_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0051 : Tree := (.leaf [o29x5664])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0052 : Tree := (.leaf [o29x5266])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0053 : Tree := (.leaf [o29x5266,o29x5580])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0054 : Tree := (.leaf [o29x5266])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0055 : Tree := (.split [o29x5294, o29x5464, o29x5628,
    o29x5297, o29x5284, o29x5298, o29x5638, o29x5667,
   o29x5631, o29x5668, o29x5665] q29x4f1_part_0051 q29x4f1_part_0052 q29x4f1_part_0053
    q29x4f1_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0056 : Tree := (.split [o29x5541, o29x5445, o29x5606,
    o29x5617, o29x5588, o29x5330, o29x5607, o29x5647,
   o29x5616, o29x5648, o29x5608, o29x5547, o29x5635, o29x5321, o29x5649, o29x5602, o29x5637,
   o29x5549, o29x5650, o29x5303, o29x5551, o29x5651, o29x5609, o29x5652, o29x5619, o29x5556,
   o29x5557, o29x5558, o29x5561, o29x5653, o29x5654, o29x5440, o29x5610, o29x5563, o29x5639,
   o29x5612, o29x5655, o29x5572, o29x5575, o29x5624, o29x5656, o29x5657, o29x5613, o29x5658,
   o29x5627, o29x5659, o29x5660, o29x5599] q29x4f1_part_0040 q29x4f1_part_0045 q29x4f1_part_0050
    q29x4f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0057 : Tree := (.split [o29x5482, o29x5483, o29x5484,
    o29x5485, o29x5486, o29x5487, o29x5488, o29x5489,
   o29x5490, o29x5491, o29x5492, o29x5493, o29x5494, o29x5495, o29x5496, o29x5497, o29x5498,
   o29x5499, o29x5500, o29x5501, o29x5502, o29x5335, o29x5503, o29x5504, o29x5505, o29x5506,
   o29x5507, o29x5508, o29x5509, o29x5510, o29x5511, o29x5512, o29x5513, o29x5514, o29x5515,
   o29x5516, o29x5517, o29x5518, o29x5519, o29x5520, o29x5521, o29x5522, o29x5523, o29x5331,
   o29x5524, o29x5525, o29x5526, o29x5527, o29x5528, o29x5529, o29x5530, o29x5531, o29x5532,
   o29x5533, o29x5534, o29x5535, o29x5536, o29x5537, o29x5538, o29x5539, o29x5540] q29x4f1_part_0021
    q29x4f1_part_0034 q29x4f1_part_0035 q29x4f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0058 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0059 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0060 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0061 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0062 : Tree := (.split [o29x5585, o29x5482, o29x5483,
    o29x5542, o29x5543, o29x5544, o29x5488, o29x5545,
   o29x5669, o29x5492, o29x5550, o29x5405, o29x5670, o29x5554, o29x5560, o29x5561, o29x5630,
   o29x5562, o29x5671, o29x5563, o29x5672, o29x5596, o29x5597, o29x5673, o29x5566, o29x5674,
   o29x5675, o29x5676, o29x5677, o29x5528, o29x5529, o29x5678, o29x5679, o29x5680, o29x5681,
   o29x5682, o29x5683, o29x5684, o29x5685] q29x4f1_part_0058 q29x4f1_part_0059 q29x4f1_part_0060
    q29x4f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0063 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0064 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0065 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0066 : Tree := (.leaf [o29x5223,
   o29x5756, o29x5757, o29x5758])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0067 : Tree := (.leaf [o29x5586,o29x5223,o29x5329,o29x5608])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0068 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0069 : Tree := (.leaf
    [o29x5223,o29x5329,o29x5608,o29x5652,o29x5453,o29x5756])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0070 : Tree := (.split [o29x5333, o29x5747, o29x5748,
    o29x5286, o29x5225, o29x5749, o29x5145, o29x5750,
   o29x5751, o29x5752, o29x5291, o29x5753, o29x5668, o29x5754, o29x5755] q29x4f1_part_0066
    q29x4f1_part_0067 q29x4f1_part_0068 q29x4f1_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0071 : Tree := (.split [o29x5479,
   o29x5622, o29x5486, o29x5628, o29x5722, o29x5723, o29x5623, o29x5546, o29x5724, o29x5725,
   o29x5592, o29x5210, o29x5637, o29x5726, o29x5551, o29x5024, o29x5439, o29x5663, o29x5727,
   o29x5055, o29x5728, o29x5729, o29x5499, o29x5430, o29x5730, o29x5731, o29x5732, o29x5630,
   o29x5733, o29x5734, o29x5596, o29x5565, o29x5735, o29x5736, o29x5737, o29x5738, o29x5739,
   o29x5740, o29x5741, o29x5515, o29x5742, o29x5743, o29x5744, o29x5745, o29x5746] q29x4f1_part_0063
    q29x4f1_part_0064 q29x4f1_part_0065 q29x4f1_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0072 : Tree := (.leaf [o29x5009, o29x5024])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0073 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0074 : Tree := (.leaf [o29x5724,o29x5768])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0075 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0076 : Tree := (.split [o29x5541,
   o29x5622, o29x5766, o29x5592, o29x5550, o29x5663, o29x5728, o29x5638, o29x5737, o29x5767,
   o29x5224] q29x4f1_part_0072 q29x4f1_part_0073 q29x4f1_part_0074 q29x4f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0077 : Tree := (.leaf
    [o29x5294,o29x5296,o29x5493,o29x5638,o29x5653])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0078 : Tree := (.leaf [o29x5728])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0079 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0080 : Tree := (.leaf [o29x5519])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0081 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0082 : Tree := (.split [o29x5296, o29x5766, o29x5330,
    o29x5493, o29x5550, o29x5663, o29x5498, o29x5499,
   o29x5653, o29x5502, o29x5610, o29x5576, o29x5518] q29x4f1_part_0078 q29x4f1_part_0079
    q29x4f1_part_0080 q29x4f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0083 : Tree := (.leaf [o29x5294,o29x5632,o29x5622,o29x5653])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0084 : Tree := (.split [o29x5080, o29x5485, o29x5486,
    o29x5628, o29x5606, o29x5333, o29x5623, o29x5629,
   o29x5759, o29x5747, o29x5648, o29x5608, o29x5760, o29x5637, o29x5549, o29x5662, o29x5750,
   o29x5496, o29x5558, o29x5751, o29x5605, o29x5561, o29x5332, o29x5563, o29x5603, o29x5564,
   o29x5505, o29x5507, o29x5761, o29x5666, o29x5762, o29x5572, o29x5516, o29x5743, o29x5656,
   o29x5442, o29x5668, o29x5660, o29x5763, o29x5764, o29x5746, o29x5765] q29x4f1_part_0076
    q29x4f1_part_0077 q29x4f1_part_0082 q29x4f1_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0085 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0086 : Tree := (.leaf [o29x5586])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0087 : Tree := (.leaf [o29x5502,o29x5519])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0088 : Tree := (.leaf [o29x5586,o29x5502,o29x5519])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0089 : Tree := (.leaf [o29x5728,o29x5502])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0090 : Tree := (.split [o29x5482, o29x5485, o29x5606,
    o29x5623, o29x5629, o29x5545, o29x5760, o29x5501,
   o29x5564, o29x5507, o29x5510, o29x5666, o29x5575, o29x5656, o29x5577] q29x4f1_part_0086
    q29x4f1_part_0087 q29x4f1_part_0088 q29x4f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0091 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0092 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0093 : Tree := (.leaf [o29x5747,o29x5564,o29x5507])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0094 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0095 : Tree := (.leaf [o29x5586])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0096 : Tree := (.split [o29x5622, o29x5485, o29x5606,
    o29x5623, o29x5629, o29x5724, o29x5608, o29x5760,
   o29x5727, o29x5728, o29x5730, o29x5775, o29x5768, o29x5761, o29x5736, o29x5668, o29x5744]
    q29x4f1_part_0092 q29x4f1_part_0093 q29x4f1_part_0094 q29x4f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0097 : Tree := (.split [o29x5080, o29x5541, o29x5766,
    o29x5604, o29x5486, o29x5628, o29x5333, o29x5759,
   o29x5592, o29x5493, o29x5550, o29x5769, o29x5555, o29x5663, o29x5652, o29x5556, o29x5558,
   o29x5498, o29x5499, o29x5605, o29x5561, o29x5630, o29x5594, o29x5332, o29x5603, o29x5770,
   o29x5505, o29x5565, o29x5506, o29x5771, o29x5772, o29x5773, o29x5512, o29x5737, o29x5572,
   o29x5516, o29x5576, o29x5774, o29x5764] q29x4f1_part_0085 q29x4f1_part_0090 q29x4f1_part_0091
    q29x4f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0098 : Tree := (.leaf [o29x5223, o29x5453, o29x5499])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0099 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0100 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0101 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0102 : Tree := (.split [o29x5722, o29x5723, o29x5592,
    o29x5737, o29x5740, o29x5744, o29x5755] q29x4f1_part_0098 q29x4f1_part_0099 q29x4f1_part_0100
    q29x4f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0103 : Tree := (.leaf [o29x5294,o29x5632,o29x5592])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0104 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0105 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0106 : Tree := (.leaf [o29x5541,o29x5766])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0107 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0108 : Tree := (.split
    [o29x5632,o29x5592,o29x5550,o29x5499,o29x5764] q29x4f1_part_0104 q29x4f1_part_0105
    q29x4f1_part_0106 q29x4f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0109 : Tree := (.leaf [o29x5294,o29x5632,o29x5592])
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0110 : Tree := (.split [o29x5080, o29x5622, o29x5329,
    o29x5485, o29x5486, o29x5628, o29x5009, o29x5606,
   o29x5333, o29x5623, o29x5629, o29x5759, o29x5747, o29x5648, o29x5608, o29x5286, o29x5549,
   o29x5749, o29x5662, o29x5750, o29x5751, o29x5430, o29x5605, o29x5730, o29x5775, o29x5768,
   o29x5761, o29x5572, o29x5739, o29x5741, o29x5743, o29x5776, o29x5668, o29x5660, o29x5224,
   o29x5746] q29x4f1_part_0102 q29x4f1_part_0103 q29x4f1_part_0108 q29x4f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0111 : Tree := (.split [o29x5686, o29x5600, o29x5687,
    o29x5588, o29x5589, o29x5688, o29x5689, o29x5690,
   o29x5691, o29x5602, o29x5548, o29x5650, o29x5661, o29x5670, o29x5651, o29x5619, o29x5692,
   o29x5560, o29x5500, o29x5693, o29x5694, o29x5695, o29x5696, o29x5697, o29x5504, o29x5698,
   o29x5664, o29x5511, o29x5699, o29x5570, o29x5700, o29x5574, o29x5701, o29x5702, o29x5624,
   o29x5703, o29x5704, o29x5521, o29x5522, o29x5705, o29x5706, o29x5707, o29x5625, o29x5708,
   o29x5709, o29x5710, o29x5711, o29x5712, o29x5713, o29x5714, o29x5715, o29x5716, o29x5717,
   o29x5718, o29x5719, o29x5720, o29x5537, o29x5721, o29x5539, o29x5599] q29x4f1_part_0071
    q29x4f1_part_0084 q29x4f1_part_0097 q29x4f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x4f1_part_0112 : Tree := (.split [] q29x4f1_part_0000 q29x4f1_part_0057
    q29x4f1_part_0062 q29x4f1_part_0111)

/-- Generated certificate tree. -/
noncomputable def q29x4f1 : Tree := q29x4f1_part_0112
theorem okq29x4f1 : (covered 29 dirs29 (2, 1, 4) (-1, 0, 0) (0, 1, 1) q29x4f1 |||
  (sunMask% [
      "88z74/200001z135/8z33/c41z23/2208082z11/8z62/208800088z23/1z657/8z361/2z36/32z",
      "29/4002z210/1100000000220000000008z168/2808z26/1010000008z62/600820000100041z3",
      "6/8z634/6080000404004z117/2z270/10000000004z193/4z1639/40044z14/88z39/2z169/8z",
      "27/5z721/102z27/804z13/5z664/4z220/2z217/1z193/2z257/2z285/14z643/8z100/400000",
      "004z1072/2z13/cz28/8000000"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
