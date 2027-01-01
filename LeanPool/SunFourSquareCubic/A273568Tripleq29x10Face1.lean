/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x10f1` for the tripleq29x10face1 case. -/
noncomputable def q29x10f1_part_0000 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0001 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0002 : Tree := (.leaf [o29x5501])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0003 : Tree := (.leaf [o29x5501])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0004 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0005 : Tree := (.split
    [o29x9284,o29x9285,o29x5588,o29x9361,o29x6053,o29x9296] q29x10f1_part_0001 q29x10f1_part_0002
    q29x10f1_part_0003 q29x10f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0006 : Tree := (.leaf [o29x9457,o29x8959,o29x5954])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0007 : Tree := (.leaf [o29x9284,o29x6053,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0009 : Tree := (.leaf [o29x9284,o29x8959,o29x5954])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0010 : Tree := (.split [o29x9450,o29x5842,o29x4984]
    q29x10f1_part_0006 q29x10f1_part_0007 q29x10f1_part_0008 q29x10f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0011 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0012 : Tree := (.split [o29x5949,
    o29x5008, o29x9275, o29x9302, o29x5096, o29x5623, o29x5488, o29x9609, o29x5013, o29x9359,
    o29x5397, o29x5546, o29x5748, o29x5144, o29x9231, o29x9451, o29x5374, o29x9331, o29x9663,
    o29x6099, o29x9277, o29x9375, o29x9306, o29x5936, o29x5198, o29x5211, o29x9430, o29x9621,
    o29x5951, o29x9307, o29x5864, o29x9435, o29x5193, o29x5782, o29x9629, o29x9664, o29x5895,
    o29x5058, o29x6126, o29x6127, o29x9391, o29x5707, o29x9640, o29x9326, o29x9665, o29x5746,
    o29x5956] q29x10f1_part_0000 q29x10f1_part_0005 q29x10f1_part_0010 q29x10f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0013 : Tree := (.leaf [o29x9299, o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0014 : Tree := (.leaf [o29x9299,o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0015 : Tree := (.leaf [o29x5092,o29x5501,o29x9455])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0016 : Tree := (.leaf [o29x5080,o29x6050])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0017 : Tree := (.split [o29x9297, o29x9275, o29x9302,
    o29x9285, o29x5096, o29x5748,
   o29x9231, o29x9331, o29x6099, o29x9277, o29x5690, o29x9536, o29x5805, o29x9668, o29x5227,
   o29x9307, o29x5895, o29x9391, o29x9669, o29x9670, o29x9640, o29x5046, o29x9671, o29x5684]
    q29x10f1_part_0013 q29x10f1_part_0014 q29x10f1_part_0015 q29x10f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0018 : Tree := (.leaf [o29x9277])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0019 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0020 : Tree := (.leaf [o29x9277])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0021 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0022 : Tree := (.split
    [o29x9299,o29x9298,o29x9536,o29x9668,o29x5895,o29x9336,o29x9386] q29x10f1_part_0018
    q29x10f1_part_0019 q29x10f1_part_0020 q29x10f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0023 : Tree := (.leaf [o29x5096, o29x9231, o29x9663,
   o29x5805, o29x9391])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0024 : Tree := (.leaf [o29x9193,o29x9285,o29x6154])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0025 : Tree := (.leaf [o29x9193,o29x5872])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0026 : Tree := (.leaf [o29x9299,o29x5805,o29x9391])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0027 : Tree := (.split [o29x5092, o29x9297, o29x9302,
    o29x9203, o29x5891, o29x9277, o29x9668, o29x5895,
   o29x9336, o29x9670, o29x9640, o29x5956, o29x9304] q29x10f1_part_0023 q29x10f1_part_0024
    q29x10f1_part_0025 q29x10f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0028 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0029 : Tree := (.leaf [o29x5623,o29x9277,o29x5684])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0030 : Tree := (.leaf [o29x9277,o29x5895,o29x9391])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0031 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0032 : Tree := (.split
    [o29x5080,o29x9298,o29x9536,o29x5805,o29x9585,o29x9336,o29x5599] q29x10f1_part_0028
    q29x10f1_part_0029 q29x10f1_part_0030 q29x10f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0033 : Tree := (.split [o29x9284, o29x5483, o29x9286,
    o29x5687, o29x5588, o29x9312, o29x5546, o29x9375,
   o29x9666, o29x9333, o29x9361, o29x9482, o29x9425, o29x9664, o29x5707, o29x9326, o29x9292,
   o29x5708, o29x9293, o29x9294, o29x9295, o29x9667, o29x5716, o29x5946, o29x6034, o29x5681,
   o29x9296, o29x9282] q29x10f1_part_0017 q29x10f1_part_0022 q29x10f1_part_0027 q29x10f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0034 : Tree := (.leaf [o29x9450, o29x5951,
   o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0035 : Tree := (.leaf [o29x5092,o29x9193])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0036 : Tree := (.leaf [o29x5092,o29x9450])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0037 : Tree := (.leaf [o29x5951,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0038 : Tree := (.split [o29x5949, o29x5008,
   o29x5623, o29x5397, o29x9231, o29x9663, o29x9375, o29x5211, o29x5390, o29x5864, o29x5193,
   o29x6126, o29x9391, o29x5707, o29x9640, o29x9326, o29x9405] q29x10f1_part_0034 q29x10f1_part_0035
    q29x10f1_part_0036 q29x10f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0039 : Tree := (.leaf [o29x9330,o29x9663,o29x9391,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0040 : Tree := (.leaf [o29x9330,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0041 : Tree := (.leaf [o29x9330])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0042 : Tree := (.leaf [o29x9330,o29x9663,o29x9391,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0043 : Tree := (.split [o29x5092,o29x9193,o29x9308,o29x9668]
    q29x10f1_part_0039 q29x10f1_part_0040 q29x10f1_part_0041 q29x10f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0044 : Tree := (.leaf [o29x5817, o29x5623,
   o29x9663])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0046 : Tree := (.leaf [o29x5817,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0047 : Tree := (.leaf [o29x5623,o29x9663])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0048 : Tree := (.split [o29x5092, o29x9193, o29x9308,
    o29x9330, o29x9668, o29x9435] q29x10f1_part_0044 q29x10f1_part_0045 q29x10f1_part_0046
    q29x10f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0049 : Tree := (.leaf [o29x5623, o29x5397, o29x5211,
    o29x9405])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0050 : Tree := (.leaf [o29x5092,o29x5588])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0051 : Tree := (.leaf [o29x5092,o29x5623])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0052 : Tree := (.leaf
    [o29x5623,o29x5588,o29x5397,o29x5211,o29x5716])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0053 : Tree := (.split [o29x5949, o29x9308, o29x5687,
    o29x9231, o29x9663, o29x9375, o29x5805, o29x9668,
   o29x5951, o29x6126, o29x9391, o29x5707, o29x9640, o29x9326, o29x5046, o29x6034, o29x9296]
    q29x10f1_part_0049 q29x10f1_part_0050 q29x10f1_part_0051 q29x10f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0054 : Tree := (.split [o29x9284, o29x9297, o29x9275,
    o29x9302, o29x5096, o29x9203, o29x5543, o29x5488,
   o29x9313, o29x9609, o29x5748, o29x5374, o29x9331, o29x5669, o29x9277, o29x9306, o29x9333,
   o29x9361, o29x9430, o29x5227, o29x9307, o29x5782, o29x5501, o29x9664, o29x5895, o29x5058,
   o29x9672, o29x6053, o29x9182, o29x9673, o29x5872, o29x9670, o29x5943, o29x9292, o29x9674,
   o29x9293, o29x9423, o29x9671, o29x5681, o29x5956, o29x9280] q29x10f1_part_0038 q29x10f1_part_0043
    q29x10f1_part_0048 q29x10f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0055 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0056 : Tree := (.split [o29x9245, o29x5622, o29x9246,
    o29x5722, o29x9247, o29x9248, o29x5591,
    o29x9249, o29x5689, o29x9250, o29x6122, o29x9251, o29x5826, o29x5650, o29x9252, o29x5769,
    o29x5555, o29x5663, o29x6066, o29x9253, o29x5727, o29x5962, o29x9254, o29x5593, o29x5499,
    o29x5630, o29x9256, o29x9257, o29x9258, o29x9660, o29x9259, o29x5694, o29x5770, o29x5696,
    o29x5571, o29x9261, o29x9263, o29x9661, o29x9266, o29x9662, o29x9267, o29x6030, o29x9269,
    o29x9270, o29x9271, o29x5536, o29x6130, o29x5721, o29x9273, o29x9274] q29x10f1_part_0012
    q29x10f1_part_0033 q29x10f1_part_0054 q29x10f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0057 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0058 : Tree := (.leaf [o29x9245, o29x5817,
   o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0059 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0060 : Tree := (.leaf [o29x5817,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0061 : Tree := (.leaf [o29x9245,o29x5096,o29x9670])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0062 : Tree := (.split [o29x9284, o29x9338, o29x9339,
    o29x9156, o29x9308,
   o29x9248, o29x9277, o29x9682, o29x6083, o29x9435, o29x5770] q29x10f1_part_0058 q29x10f1_part_0059
    q29x10f1_part_0060 q29x10f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0063 : Tree := (.leaf [o29x5207, o29x9248, o29x9277,
    o29x6083])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0064 : Tree := (.leaf [o29x5207,o29x9248,o29x9348])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0065 : Tree := (.leaf [o29x5207,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0066 : Tree := (.leaf [o29x5207,o29x9248,o29x9277,o29x6083])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0067 : Tree := (.split [o29x9284, o29x9338, o29x9339,
    o29x6075, o29x5494, o29x9435, o29x5770, o29x9683,
   o29x9684, o29x9296, o29x5615] q29x10f1_part_0063 q29x10f1_part_0064 q29x10f1_part_0065
    q29x10f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0068 : Tree := (.leaf [o29x5817, o29x9156, o29x9556,
    o29x5742])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0069 : Tree := (.leaf
    [o29x5207,o29x5363,o29x6075,o29x5494,o29x9556,o29x5580,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0070 : Tree := (.leaf
    [o29x5207,o29x9156,o29x5363,o29x9556,o29x5196,o29x5580])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0071 : Tree := (.leaf
    [o29x9284,o29x5207,o29x9339,o29x9156,o29x9248])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0072 : Tree := (.split [o29x9338, o29x9340, o29x9308,
    o29x5759, o29x5923, o29x9277, o29x9449, o29x5651,
   o29x5780, o29x9435, o29x9165, o29x9683, o29x9342, o29x9685, o29x5876, o29x5919, o29x5615]
    q29x10f1_part_0068 q29x10f1_part_0069 q29x10f1_part_0070 q29x10f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0073 : Tree := (.leaf [o29x9245, o29x9308, o29x9005,
    o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0074 : Tree := (.leaf [o29x9245,o29x9338])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0075 : Tree := (.leaf [o29x9338,o29x9308,o29x9682,o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0076 : Tree := (.leaf [o29x9245,o29x9296])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0077 : Tree := (.split [o29x9284, o29x9339, o29x9156,
    o29x5759, o29x9248, o29x9277, o29x6083, o29x5770] q29x10f1_part_0073 q29x10f1_part_0074
    q29x10f1_part_0075 q29x10f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0078 : Tree := (.split [o29x5092, o29x5622, o29x9193,
    o29x9297, o29x5722, o29x9302, o29x9203,
   o29x9330, o29x9247, o29x9609, o29x9359, o29x5748, o29x5891, o29x9251, o29x9331, o29x9332,
   o29x5552, o29x5198, o29x5555, o29x9333, o29x9361, o29x9253, o29x9334, o29x5593, o29x5782,
   o29x5501, o29x9257, o29x5696, o29x9366, o29x9163, o29x9673, o29x9336, o29x5786, o29x6118,
   o29x5930, o29x9265, o29x9266, o29x5931, o29x5840, o29x9337, o29x9680, o29x9270, o29x9271,
   o29x9681, o29x6109, o29x5956] q29x10f1_part_0062 q29x10f1_part_0067 q29x10f1_part_0072
    q29x10f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0079 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0080 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0081 : Tree := (.leaf [o29x5622, o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0082 : Tree := (.leaf [o29x5770])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0083 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0084 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0085 : Tree := (.split [o29x5203, o29x9302, o29x9609,
    o29x9107, o29x5319, o29x5383, o29x5843, o29x6050,
   o29x5337, o29x5819, o29x5930, o29x5462] q29x10f1_part_0081 q29x10f1_part_0082 q29x10f1_part_0083
    q29x10f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0086 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0087 : Tree := (.split [o29x9197, o29x5092, o29x5929,
    o29x9193, o29x5317, o29x5759, o29x9345, o29x9096,
   o29x9101, o29x5367, o29x9331, o29x6075, o29x5691, o29x5548, o29x5494, o29x5651, o29x6154,
   o29x9346, o29x5818, o29x9099, o29x9169, o29x5782, o29x5501, o29x5502, o29x9157, o29x5595,
   o29x9554, o29x9348, o29x5696, o29x9686, o29x9687, o29x9349, o29x6177, o29x9350, o29x9265,
   o29x9428, o29x9685, o29x9415, o29x6136, o29x5934, o29x6052, o29x9544, o29x6038, o29x9684,
   o29x9296, o29x5926, o29x9355, o29x9356, o29x5615, o29x9538, o29x9440] q29x10f1_part_0079
    q29x10f1_part_0080 q29x10f1_part_0085 q29x10f1_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0088 : Tree := (.leaf [o29x6075, o29x9277, o29x9449,
    o29x5196])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0089 : Tree := (.leaf
    [o29x6075,o29x5691,o29x5494,o29x9348,o29x6009,o29x6177])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0090 : Tree := (.leaf
    [o29x9277,o29x5494,o29x5781,o29x9348,o29x6009])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0091 : Tree := (.leaf
    [o29x6075,o29x9277,o29x5494,o29x9449,o29x6177,o29x5837])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0092 : Tree := (.split [o29x5622, o29x5363, o29x9065,
    o29x5780, o29x9435, o29x9556, o29x9366, o29x5840,
   o29x5876, o29x9270, o29x9681] q29x10f1_part_0088 q29x10f1_part_0089 q29x10f1_part_0090
    q29x10f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0093 : Tree := (.leaf [o29x5622, o29x6075, o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0094 : Tree := (.leaf [o29x6050,o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0095 : Tree := (.leaf [o29x6050,o29x9435,o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0096 : Tree := (.leaf
    [o29x5622,o29x6075,o29x9435,o29x5462,o29x5837])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0097 : Tree := (.split [o29x5203, o29x9101, o29x6154,
    o29x5502, o29x6177, o29x5876, o29x6052, o29x9356] q29x10f1_part_0093 q29x10f1_part_0094
    q29x10f1_part_0095 q29x10f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0098 : Tree := (.leaf [o29x5622,
   o29x5781, o29x9270])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0099 : Tree := (.leaf [o29x5781,o29x5462,o29x6177,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0100 : Tree := (.leaf [o29x5781,o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0101 : Tree := (.leaf [o29x5622,o29x6177])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0102 : Tree := (.split [o29x5203, o29x9069, o29x6154,
    o29x9435, o29x9556, o29x5876, o29x6052] q29x10f1_part_0098 q29x10f1_part_0099 q29x10f1_part_0100
    q29x10f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0103 : Tree := (.leaf [o29x5363, o29x5780, o29x5770,
   o29x9556])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0104 : Tree := (.leaf [o29x5203,o29x9101,o29x5770])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0105 : Tree := (.leaf [o29x5203,o29x9101,o29x9356])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0106 : Tree := (.leaf [o29x9284,o29x9339,o29x9101,o29x5770])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0107 : Tree := (.split [o29x5622, o29x6075, o29x5691,
    o29x5494, o29x9065, o29x9435, o29x9348, o29x9366,
   o29x6177, o29x5840, o29x5876, o29x9681, o29x5837] q29x10f1_part_0103 q29x10f1_part_0104
    q29x10f1_part_0105 q29x10f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0108 : Tree := (.split [o29x5092, o29x5929, o29x5207,
    o29x9338, o29x9340, o29x9193, o29x9297, o29x9302,
   o29x9330, o29x5759, o29x9247, o29x9609, o29x9359, o29x5748, o29x5838, o29x5923, o29x5891,
   o29x9360, o29x9251, o29x5367, o29x9331, o29x5843, o29x9332, o29x9167, o29x5552, o29x5651,
   o29x9361, o29x9346, o29x9334, o29x9176, o29x9147, o29x5819, o29x5782, o29x5501, o29x9431,
   o29x9291, o29x9157, o29x9554, o29x9362, o29x9161, o29x5696, o29x9349, o29x9673, o29x9683,
   o29x9438, o29x5358, o29x9442, o29x5518, o29x5930, o29x9350, o29x9685, o29x9415, o29x5580,
   o29x5919, o29x5531, o29x6195, o29x9271, o29x9684, o29x9296, o29x5615, o29x9440, o29x9688]
    q29x10f1_part_0092 q29x10f1_part_0097 q29x10f1_part_0102 q29x10f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0109 : Tree := (.leaf [o29x9286,
   o29x9277, o29x9667, o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0110 : Tree := (.leaf [o29x9286,o29x6154,o29x5716,o29x9355])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0111 : Tree := (.leaf [o29x9277,o29x6154,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0112 : Tree := (.leaf
    [o29x9286,o29x9277,o29x6154,o29x5716,o29x9355])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0113 : Tree := (.split [o29x9245, o29x5092, o29x9297,
    o29x9203, o29x9330,
   o29x9247, o29x9609, o29x5891, o29x9253, o29x5782, o29x9270, o29x9296] q29x10f1_part_0109
    q29x10f1_part_0110 q29x10f1_part_0111 q29x10f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0114 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0115 : Tree := (.leaf [o29x9203, o29x9247, o29x9609,
    o29x6083, o29x9681])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0116 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0117 : Tree := (.leaf
    [o29x5207,o29x9203,o29x9345,o29x9247,o29x9609,o29x9101,o29x9348,o29x9681])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0118 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0119 : Tree := (.split [o29x5092, o29x9338, o29x9297,
    o29x9330, o29x5891, o29x9604, o29x6154, o29x9346,
   o29x9334, o29x9147, o29x5696, o29x9686, o29x9687, o29x9296, o29x9356, o29x5615]
    q29x10f1_part_0115 q29x10f1_part_0116 q29x10f1_part_0117 q29x10f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0120 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0121 : Tree := (.split [o29x9284, o29x5622, o29x9329,
    o29x9339, o29x9193, o29x9302, o29x5759, o29x9248,
   o29x9359, o29x5869, o29x9251, o29x6075, o29x5548, o29x5494, o29x9333, o29x9361, o29x5593,
   o29x5499, o29x5501, o29x5770, o29x5565, o29x9349, o29x9673, o29x9336, o29x9368, o29x5806,
   o29x9369, o29x9265, o29x9266, o29x9292, o29x9353, o29x9371, o29x5708, o29x9372, o29x9271,
   o29x6038, o29x5536, o29x5721] q29x10f1_part_0113 q29x10f1_part_0114 q29x10f1_part_0119
    q29x10f1_part_0120)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0122 : Tree := (.split [o29x5483, o29x9311, o29x9275,
    o29x5543, o29x9312, o29x5488, o29x9313, o29x9314,
   o29x5546, o29x5689, o29x5669, o29x9300, o29x9315, o29x5550, o29x5405, o29x5670, o29x9668,
   o29x9290, o29x5630, o29x9256, o29x9675, o29x9318, o29x9258, o29x9319, o29x9664, o29x5895,
   o29x9320, o29x5597, o29x9676, o29x5575, o29x5890, o29x5886, o29x9190, o29x9325, o29x9677,
   o29x5577, o29x5825, o29x5519, o29x5852, o29x9678, o29x5675, o29x9326, o29x9327, o29x9294,
   o29x9627, o29x9679, o29x9268, o29x9447, o29x9269, o29x5946, o29x6034, o29x5681, o29x5683,
   o29x5684] q29x10f1_part_0078 q29x10f1_part_0087 q29x10f1_part_0108 q29x10f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0123 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0124 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0125 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0126 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0127 : Tree := (.split [o29x9299, o29x9245, o29x9286,
    o29x5687, o29x5588, o29x9247, o29x5591, o29x5689,
   o29x5690, o29x5691, o29x9375, o29x5650, o29x9287, o29x5661, o29x5670, o29x5651, o29x9254,
   o29x5692, o29x9310, o29x9290, o29x9376, o29x5693, o29x9377, o29x9591, o29x9291, o29x5694,
   o29x5695, o29x5696, o29x9689, o29x6053, o29x9378, o29x5511, o29x5699, o29x9379, o29x5655,
   o29x5700, o29x9380, o29x9381, o29x9382, o29x9261, o29x5701, o29x9383, o29x9690, o29x9596,
   o29x9691, o29x5713, o29x9385, o29x9386, o29x5721, o29x9296, o29x5539, o29x5599]
    q29x10f1_part_0123 q29x10f1_part_0124 q29x10f1_part_0125 q29x10f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x10f1_part_0128 : Tree := (.split [] q29x10f1_part_0056
    q29x10f1_part_0057 q29x10f1_part_0122 q29x10f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q29x10f1 : Tree := q29x10f1_part_0128
theorem okq29x10f1 : (covered 29 dirs29 (5, 2, 5) (-1, 0, 0) (0, 1, 1) q29x10f1 |||
  (sunMask% [
      "2z224/8z381/444z16/1z197/1500000000500002z928/402z40/1z143/12z70/1z427/128z12/",
      "1z319/8z999/5z78/24100002080000002z28/2z89/2001c20000102000038z63/194040002000",
      "00008z274/16z34/6000001z589/2z556/8z102/5033402066800000000cdz28/9a00d00000002",
      "804z1367/1z202/a00021400000000428z28/500000080000002z538/2z1030/a500814a000000",
      "00294z27/1280000140000001z46/1z217/1z434/4z72/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
