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


/-- Subdivision tree `q19x8f5` for the tripleq19x8face5 case. -/
noncomputable def q19x8f5_part_0000 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0001 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0002 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0004 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0005 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0006 : Tree := (.leaf [o19x5167])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0007 : Tree := (.leaf [o19x5179,o19x5309,o19x5848])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0008 : Tree := (.split [o19x5582, o19x5583, o19x5291,
    o19x5133, o19x5708, o19x5240, o19x5136, o19x5870,
   o19x5419] q19x8f5_part_0004 q19x8f5_part_0005 q19x8f5_part_0006 q19x8f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0009 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0010 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0011 : Tree := (.leaf
    [o19x5582,o19x5291,o19x5133,o19x5708,o19x5240,o19x5419])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0012 : Tree := (.leaf
    [o19x5582,o19x5240,o19x5775,o19x5324,o19x5349,o19x5548])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0013 : Tree := (.split [o19x5723, o19x5711, o19x5136,
    o19x5179, o19x5870, o19x5376, o19x5173, o19x5995] q19x8f5_part_0009 q19x8f5_part_0010
    q19x8f5_part_0011 q19x8f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0014 : Tree := (.split [o19x5368, o19x5586, o19x5835,
    o19x5784, o19x5612, o19x5856, o19x5344, o19x5151,
   o19x5990, o19x5750, o19x5872, o19x5267, o19x5334, o19x5803, o19x5751, o19x5991, o19x5992,
   o19x5599, o19x5842, o19x5145, o19x5705, o19x5540, o19x5146, o19x5871, o19x5993, o19x5350,
   o19x5994, o19x5888, o19x5370, o19x5448, o19x5436, o19x5441] q19x8f5_part_0002 q19x8f5_part_0003
    q19x8f5_part_0008 q19x8f5_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0015 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0016 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0017 : Tree := (.leaf [o19x5653, o19x5247, o19x5870,
    o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0018 : Tree := (.leaf [o19x5653,o19x5999,o19x5752,o19x5202])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0019 : Tree := (.leaf
    [o19x5240,o19x5136,o19x5870,o19x5146,o19x5349,o19x5762,o19x5752])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0020 : Tree := (.leaf
    [o19x5653,o19x5724,o19x5870,o19x5349,o19x5762])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0021 : Tree := (.split [o19x5368, o19x5723, o19x5784,
    o19x5180, o19x5540, o19x5995, o19x5370, o19x5448,
   o19x5441] q19x8f5_part_0017 q19x8f5_part_0018 q19x8f5_part_0019 q19x8f5_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0022 : Tree := (.leaf [o19x5653, o19x5267, o19x5999])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0023 : Tree := (.leaf [o19x5149,o19x5542,o19x5999])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0024 : Tree := (.leaf [o19x5723])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0025 : Tree := (.leaf [o19x5542,o19x5999])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0026 : Tree := (.split [o19x5620, o19x5345, o19x5769,
    o19x5411, o19x5352, o19x5827, o19x5964, o19x5202] q19x8f5_part_0022 q19x8f5_part_0023
    q19x8f5_part_0024 q19x8f5_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0027 : Tree := (.split [o19x5168, o19x5586, o19x5758,
    o19x5835, o19x5179, o19x5612, o19x5856, o19x5344,
   o19x5990, o19x5295, o19x5340, o19x5992, o19x5376, o19x5775, o19x5996, o19x5993, o19x5997,
   o19x5350, o19x5998, o19x5994, o19x5888, o19x5944, o19x5216, o19x5436, o19x5548] q19x8f5_part_0015
    q19x8f5_part_0016 q19x8f5_part_0021 q19x8f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0028 : Tree := (.split [o19x5111, o19x5148, o19x5654,
    o19x5811, o19x5782, o19x5982, o19x5301,
    o19x5320, o19x5486, o19x5881, o19x5740, o19x5801, o19x5861, o19x5739, o19x5874, o19x5983,
    o19x5984, o19x5544, o19x5184, o19x5433, o19x5185, o19x5617, o19x5604, o19x5529, o19x5530,
    o19x5575, o19x5738, o19x5532, o19x5445, o19x5985, o19x5986, o19x5867, o19x5535, o19x5424,
    o19x5987, o19x5536, o19x5537, o19x5644, o19x5988, o19x5989, o19x5538, o19x5794, o19x5446]
    q19x8f5_part_0000 q19x8f5_part_0001 q19x8f5_part_0014 q19x8f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0029 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0030 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0031 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0032 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0033 : Tree := (.leaf [o19x5562, o19x5861, o19x5538])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0034 : Tree := (.leaf [o19x5167,o19x5950,o19x5538])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0035 : Tree := (.leaf [o19x5861,o19x5538])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0036 : Tree := (.leaf [o19x5317])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0037 : Tree := (.split [o19x5111, o19x5810, o19x5301,
    o19x5856, o19x5352, o19x5575, o19x5421, o19x5827] q19x8f5_part_0033 q19x8f5_part_0034
    q19x8f5_part_0035 q19x8f5_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0038 : Tree := (.leaf [o19x5167, o19x5348, o19x5575,
    o19x5538])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0039 : Tree := (.leaf [o19x5167,o19x5725,o19x5334,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0040 : Tree := (.leaf
    [o19x5167,o19x5278,o19x5334,o19x5759,o19x5783])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0041 : Tree := (.leaf
    [o19x5717,o19x5770,o19x5334,o19x5759,o19x5783,o19x5348,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0042 : Tree := (.split [o19x5317, o19x5643, o19x5780,
    o19x5486, o19x5480, o19x5941, o19x6007, o19x5813,
   o19x6008] q19x8f5_part_0038 q19x8f5_part_0039 q19x8f5_part_0040 q19x8f5_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0043 : Tree := (.split [o19x5654, o19x5213, o19x5767,
    o19x5179, o19x5320, o19x5455, o19x5990, o19x5411,
   o19x5220, o19x5796, o19x5750, o19x5559, o19x5359, o19x6006, o19x5806, o19x5992, o19x5228,
   o19x5185, o19x5930, o19x5738, o19x5986, o19x5994, o19x5793, o19x5383, o19x5794] q19x8f5_part_0031
    q19x8f5_part_0032 q19x8f5_part_0037 q19x8f5_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0044 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0045 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0046 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0047 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0048 : Tree := (.leaf
    [o19x5203,o19x5717,o19x5783,o19x5738,o19x5383,o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0049 : Tree := (.leaf
    [o19x5203,o19x5755,o19x5603,o19x5319,o19x5717,o19x5830])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0050 : Tree := (.split [o19x5317, o19x5373, o19x5770,
    o19x5990, o19x5334, o19x5617, o19x6007, o19x5793] q19x8f5_part_0046 q19x8f5_part_0047
    q19x8f5_part_0048 q19x8f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0051 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0052 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0053 : Tree := (.leaf [o19x5768,o19x5990,o19x5322])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0054 : Tree := (.leaf [o19x5653])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0055 : Tree := (.split [o19x5203, o19x5210, o19x5755,
    o19x5603, o19x5319, o19x5717, o19x5770, o19x5830,
   o19x5334] q19x8f5_part_0051 q19x8f5_part_0052 q19x8f5_part_0053 q19x8f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0056 : Tree := (.split [o19x5643, o19x5213, o19x5767,
    o19x5777, o19x5179, o19x5455, o19x5486, o19x5411,
   o19x5220, o19x5374, o19x5295, o19x5870, o19x5950, o19x5480, o19x5559, o19x5806, o19x5992,
   o19x5228, o19x5941, o19x5930, o19x5813, o19x6008, o19x5312, o19x5487, o19x5994, o19x5367,
   o19x5779, o19x5483, o19x5639, o19x5826, o19x5642, o19x5935] q19x8f5_part_0044 q19x8f5_part_0045
    q19x8f5_part_0050 q19x8f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0057 : Tree := (.split [o19x5610, o19x5620, o19x5168,
    o19x5227, o19x5758, o19x5784, o19x5541, o19x5351,
   o19x5171, o19x5769, o19x5355, o19x5471, o19x5542, o19x5543, o19x5877, o19x5790, o19x6000,
   o19x5878, o19x5545, o19x5161, o19x6001, o19x6002, o19x5999, o19x5445, o19x5996, o19x5469,
   o19x5386, o19x6003, o19x5488, o19x5944, o19x5942, o19x6004, o19x5162, o19x5173, o19x6005,
   o19x5943, o19x5989, o19x5216, o19x5381, o19x5485, o19x5202, o19x5548, o19x5876] q19x8f5_part_0029
    q19x8f5_part_0030 q19x8f5_part_0043 q19x8f5_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0058 : Tree := (.leaf [o19x5167, o19x5133])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0059 : Tree := (.leaf [o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0061 : Tree := (.leaf [o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0062 : Tree := (.split [o19x5111, o19x5148, o19x5582,
    o19x5291, o19x5309, o19x5419, o19x5146, o19x5848] q19x8f5_part_0058 q19x8f5_part_0059
    q19x8f5_part_0060 q19x8f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0063 : Tree := (.leaf [o19x5291, o19x5179,
   o19x5419, o19x5848])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0064 : Tree := (.leaf [o19x5179,o19x5324])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0065 : Tree := (.leaf
    [o19x5291,o19x5309,o19x5419,o19x5324,o19x5848])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0066 : Tree := (.leaf
    [o19x5291,o19x5179,o19x5419,o19x5324,o19x5752,o19x5848])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0067 : Tree := (.split [o19x5111, o19x5148, o19x5582,
    o19x5146, o19x5986, o19x5762] q19x8f5_part_0063 q19x8f5_part_0064 q19x8f5_part_0065
    q19x8f5_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0071 : Tree := (.leaf [o19x5280])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0072 : Tree := (.split
    [o19x5111,o19x5148,o19x5317,o19x5291,o19x5309,o19x5419,o19x5146,o19x5848] q19x8f5_part_0068
    q19x8f5_part_0069 q19x8f5_part_0070 q19x8f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0073 : Tree := (.leaf [o19x5111, o19x5148, o19x5582,
    o19x5309, o19x5146, o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0074 : Tree := (.leaf
    [o19x5111,o19x5148,o19x5724,o19x5767,o19x5982,o19x5772,o19x5986])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0075 : Tree := (.leaf [o19x5280,o19x5724,o19x5749,o19x5309])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0076 : Tree := (.leaf [o19x5280,o19x5724,o19x5749,o19x5752])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0077 : Tree := (.split [o19x5731, o19x5291, o19x5662,
    o19x5419, o19x5251, o19x5783, o19x5324, o19x5761,
   o19x5762, o19x5848] q19x8f5_part_0073 q19x8f5_part_0074 q19x8f5_part_0075 q19x8f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0078 : Tree := (.split [o19x5728, o19x5654, o19x5811,
    o19x5708, o19x5586, o19x5835, o19x5240,
   o19x5136, o19x5612, o19x5171, o19x5151, o19x5180, o19x5486, o19x5990, o19x5881, o19x5553,
   o19x5355, o19x5796, o19x5740, o19x5869, o19x5763, o19x5801, o19x5870, o19x5432, o19x5559,
   o19x5297, o19x5380, o19x5984, o19x5184, o19x5185, o19x5617, o19x5145, o19x5311, o19x5540,
   o19x5445, o19x6009, o19x6010, o19x5871, o19x5993, o19x5327, o19x5537, o19x5988, o19x5436]
    q19x8f5_part_0062 q19x8f5_part_0067 q19x8f5_part_0072 q19x8f5_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0079 : Tree := (.leaf [o19x5711, o19x5240,
   o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0080 : Tree := (.leaf [o19x5767,o19x5711])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0081 : Tree := (.leaf [o19x5767,o19x5711,o19x5240,o19x5146])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0082 : Tree := (.leaf [o19x5168,o19x5767,o19x5240])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0083 : Tree := (.split [o19x5111, o19x5148, o19x5728,
    o19x5835, o19x5136, o19x5179,
   o19x5340, o19x5984, o19x5842, o19x5145, o19x5529, o19x5871] q19x8f5_part_0079 q19x8f5_part_0080
    q19x8f5_part_0081 q19x8f5_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0084 : Tree := (.leaf [o19x5111, o19x5723, o19x5136,
    o19x5180, o19x5870,
   o19x5433, o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0085 : Tree := (.leaf [o19x5111,o19x5620,o19x5227,o19x5202])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0086 : Tree := (.leaf [o19x5111,o19x5728,o19x5136,o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0087 : Tree := (.leaf [o19x5728,o19x5280])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0088 : Tree := (.split [o19x5168, o19x5586, o19x5767,
    o19x5777, o19x5179, o19x5411, o19x5553, o19x5880,
   o19x5554, o19x5340, o19x5267, o19x5861, o19x5432, o19x5984, o19x5575, o19x5930, o19x5738,
   o19x5987, o19x5942, o19x5216] q19x8f5_part_0084 q19x8f5_part_0085 q19x8f5_part_0086
    q19x8f5_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0089 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0090 : Tree := (.leaf [o19x5796])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0091 : Tree := (.leaf [o19x5708,o19x5749])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0092 : Tree := (.leaf [o19x5708,o19x6013])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0093 : Tree := (.split [o19x5728, o19x5280, o19x5758,
    o19x5767, o19x5662, o19x5835, o19x5240, o19x5432,
   o19x5145] q19x8f5_part_0089 q19x8f5_part_0090 q19x8f5_part_0091 q19x8f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0094 : Tree := (.leaf [o19x5168,
   o19x5835, o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0095 : Tree := (.leaf [o19x5168,o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0096 : Tree := (.leaf [o19x5662,o19x5240,o19x5745])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0097 : Tree := (.leaf [o19x5168,o19x5480])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0098 : Tree := (.split [o19x5728, o19x5280, o19x5758,
    o19x5767, o19x5179, o19x5297, o19x5871] q19x8f5_part_0094 q19x8f5_part_0095 q19x8f5_part_0096
    q19x8f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0099 : Tree := (.split [o19x5731, o19x5654, o19x5724,
    o19x5811, o19x5982, o19x5810, o19x5612, o19x5171,
   o19x5151, o19x5345, o19x5486, o19x5990, o19x5881, o19x5355, o19x5740, o19x5295, o19x5479,
   o19x5693, o19x5559, o19x5783, o19x5874, o19x5380, o19x6011, o19x5992, o19x5184, o19x5440,
   o19x5185, o19x5617, o19x6002, o19x5445, o19x5986, o19x5324, o19x6012, o19x6009, o19x5993,
   o19x5762, o19x5997, o19x5752, o19x5994, o19x5793, o19x5537, o19x5173, o19x5807, o19x5934,
   o19x5794, o19x5436] q19x8f5_part_0083 q19x8f5_part_0088 q19x8f5_part_0093 q19x8f5_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0100 : Tree := (.leaf [o19x5486, o19x5244, o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0101 : Tree := (.leaf [o19x5486,o19x5984])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0102 : Tree := (.leaf [o19x5702,o19x5797])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0103 : Tree := (.leaf [o19x5724,o19x5767])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0104 : Tree := (.split [o19x5654, o19x5582, o19x5835,
    o19x5612, o19x5309, o19x5559, o19x5145, o19x5993] q19x8f5_part_0100 q19x8f5_part_0101
    q19x8f5_part_0102 q19x8f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0105 : Tree := (.leaf [o19x5582, o19x5835])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0106 : Tree := (.leaf [o19x5835,o19x5537])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0107 : Tree := (.leaf [o19x5835,o19x5537])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0109 : Tree := (.split [o19x5654, o19x5724, o19x5767,
    o19x5612, o19x5559, o19x5874, o19x5145, o19x6010,
   o19x5993, o19x5752] q19x8f5_part_0105 q19x8f5_part_0106 q19x8f5_part_0107 q19x8f5_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0110 : Tree := (.leaf [o19x5835])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0112 : Tree := (.leaf [o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0113 : Tree := (.leaf [o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0114 : Tree := (.split [o19x5702, o19x5724, o19x5612,
    o19x5309, o19x5797, o19x5385, o19x5145, o19x5426,
   o19x5807] q19x8f5_part_0110 q19x8f5_part_0111 q19x8f5_part_0112 q19x8f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0115 : Tree := (.leaf [o19x5654,
   o19x5385, o19x5145, o19x6010, o19x5537])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0116 : Tree := (.leaf [o19x5654,o19x5145,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0117 : Tree := (.leaf
    [o19x5702,o19x5797,o19x5385,o19x5145,o19x5426])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0118 : Tree := (.leaf [o19x5702,o19x5797])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0119 : Tree := (.split [o19x5724, o19x5767, o19x5541,
    o19x5670, o19x5268, o19x5752, o19x5807] q19x8f5_part_0115 q19x8f5_part_0116 q19x8f5_part_0117
    q19x8f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0120 : Tree := (.split [o19x5728, o19x5280, o19x5731,
    o19x5291, o19x5154, o19x5708, o19x5586, o19x5662,
   o19x5749, o19x5240, o19x5136, o19x5151, o19x5180, o19x5539, o19x5796, o19x5395, o19x5295,
   o19x5744, o19x5763, o19x5801, o19x5432, o19x5783, o19x5669, o19x5380, o19x5311, o19x5792,
   o19x5529, o19x5600, o19x5732, o19x5761, o19x5871, o19x5762, o19x5327, o19x6014] q19x8f5_part_0104
    q19x8f5_part_0109 q19x8f5_part_0114 q19x8f5_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0121 : Tree := (.leaf [o19x5982, o19x5835, o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0122 : Tree := (.leaf [o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0123 : Tree := (.leaf [o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0124 : Tree := (.leaf [o19x5982])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0125 : Tree := (.split [o19x5654, o19x5811,
   o19x5708, o19x5662, o19x5240, o19x5612, o19x5151, o19x5180, o19x5559, o19x5380, o19x6012,
   o19x5871, o19x5993] q19x8f5_part_0121 q19x8f5_part_0122 q19x8f5_part_0123 q19x8f5_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0126 : Tree := (.leaf [o19x5811,
   o19x5708, o19x5240, o19x5180, o19x5380, o19x6012, o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0127 : Tree := (.leaf
    [o19x5811,o19x5777,o19x5179,o19x5380,o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0128 : Tree := (.leaf
    [o19x5811,o19x5708,o19x5240,o19x5360,o19x5180,o19x5380,o19x6012])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0129 : Tree := (.leaf [o19x5240,o19x5360,o19x5306,o19x6015])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0130 : Tree := (.split [o19x5654, o19x5982, o19x5662,
    o19x5541, o19x5151, o19x5559, o19x5993] q19x8f5_part_0126 q19x8f5_part_0127 q19x8f5_part_0128
    q19x8f5_part_0129)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0131 : Tree := (.leaf [o19x5654, o19x5612])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0132 : Tree := (.leaf [o19x5654,o19x5982,o19x5541])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0133 : Tree := (.leaf [o19x5586,o19x5541,o19x5689,o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0134 : Tree := (.leaf [o19x5336,o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0135 : Tree := (.split [o19x5291, o19x5811, o19x5708,
    o19x5662, o19x5749, o19x5240, o19x5360, o19x5151,
   o19x5539, o19x5744, o19x5268, o19x5380, o19x5256, o19x6012, o19x5732, o19x5710] q19x8f5_part_0131
    q19x8f5_part_0132 q19x8f5_part_0133 q19x8f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0136 : Tree := (.leaf [o19x5654, o19x5811, o19x5541,
    o19x5151, o19x5380])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0137 : Tree := (.leaf [o19x5661,o19x5541,o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0138 : Tree := (.leaf
    [o19x5811,o19x5715,o19x5265,o19x5661,o19x5151,o19x5306,o19x5710])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0139 : Tree := (.leaf
    [o19x5715,o19x5265,o19x5319,o19x5661,o19x5306])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0140 : Tree := (.split [o19x5708, o19x5662, o19x5240,
    o19x5360, o19x5336, o19x5268, o19x5256, o19x5726,
   o19x5732] q19x8f5_part_0136 q19x8f5_part_0137 q19x8f5_part_0138 q19x8f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0141 : Tree := (.split [o19x5728, o19x5280, o19x5731,
    o19x5724, o19x5372, o19x5767, o19x5810, o19x5345,
   o19x5486, o19x5395, o19x5295, o19x5763, o19x5759, o19x5783, o19x5670, o19x5297, o19x6013,
   o19x5761, o19x5762, o19x5290, o19x5997, o19x5752, o19x5807] q19x8f5_part_0125 q19x8f5_part_0130
    q19x8f5_part_0135 q19x8f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0142 : Tree := (.split [o19x5278, o19x5318, o19x5782,
    o19x5784, o19x5301, o19x5856, o19x5351, o19x5320,
   o19x5344, o19x5374, o19x5750, o19x5771, o19x5872, o19x5348, o19x6006, o19x5946, o19x5803,
   o19x5751, o19x5948, o19x5375, o19x5786, o19x5384, o19x5983, o19x5352, o19x5991, o19x5894,
   o19x5376, o19x5421, o19x5349, o19x5350, o19x5827, o19x5753, o19x5995, o19x5370, o19x5441,
   o19x5446] q19x8f5_part_0078 q19x8f5_part_0099 q19x8f5_part_0120 q19x8f5_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0143 : Tree := (.leaf [o19x5111, o19x5620,
   o19x5811, o19x5575])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0144 : Tree := (.leaf
    [o19x5620,o19x5317,o19x5780,o19x5770,o19x5334,o19x5480,o19x6004])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0145 : Tree := (.leaf [o19x5728,o19x5280])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0146 : Tree := (.leaf [o19x5620,o19x5280,o19x5770,o19x5480])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0147 : Tree := (.split [o19x5654, o19x5213, o19x5856,
    o19x5344, o19x5151,
   o19x5990, o19x5796, o19x5880, o19x5554, o19x5949, o19x5542, o19x5950, o19x6000, o19x5184,
   o19x5986, o19x5469, o19x5932, o19x5202, o19x5436, o19x5548] q19x8f5_part_0143 q19x8f5_part_0144
    q19x8f5_part_0145 q19x8f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0148 : Tree := (.leaf [o19x5344, o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0149 : Tree := (.leaf [o19x5373,o19x5717,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0150 : Tree := (.leaf [o19x5654,o19x5344,o19x5717])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0151 : Tree := (.leaf [o19x5344,o19x5373,o19x5717,o19x5642])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0152 : Tree := (.split [o19x5610, o19x5620, o19x5280,
    o19x5455, o19x5770, o19x5990, o19x5796, o19x5480,
   o19x5469, o19x5779, o19x5483, o19x5943] q19x8f5_part_0148 q19x8f5_part_0149 q19x8f5_part_0150
    q19x8f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0153 : Tree := (.leaf [o19x5654,
   o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0154 : Tree := (.leaf [o19x5654,o19x5455,o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0155 : Tree := (.leaf [o19x5654,o19x5871])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0156 : Tree := (.leaf [o19x5306,o19x5717,o19x5395])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0157 : Tree := (.split [o19x5728, o19x5280, o19x5320,
    o19x5344, o19x5990, o19x5480, o19x5732] q19x8f5_part_0153 q19x8f5_part_0154 q19x8f5_part_0155
    q19x8f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0158 : Tree := (.leaf [o19x5340])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0159 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0160 : Tree := (.leaf [o19x5319,o19x5409])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0161 : Tree := (.leaf [o19x5319,o19x5241])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0162 : Tree := (.split [o19x5728, o19x5280, o19x5320,
    o19x5344, o19x5455, o19x5306, o19x5717, o19x5480,
   o19x5779] q19x8f5_part_0158 q19x8f5_part_0159 q19x8f5_part_0160 q19x8f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0163 : Tree := (.split [o19x5168, o19x5278, o19x5318,
    o19x5227, o19x5982, o19x5777, o19x5810,
   o19x5784, o19x5179, o19x5541, o19x5171, o19x5345, o19x5220, o19x6015, o19x5471, o19x5750,
   o19x5801, o19x5558, o19x5759, o19x5559, o19x5348, o19x6006, o19x6011, o19x6018, o19x5992,
   o19x5617, o19x6001, o19x5337, o19x5376, o19x5930, o19x5859, o19x5324, o19x5488, o19x5773,
   o19x6009, o19x5349, o19x5993, o19x5994, o19x5735, o19x5944, o19x5942, o19x5173, o19x5989,
   o19x5216, o19x5794, o19x5446] q19x8f5_part_0147 q19x8f5_part_0152 q19x8f5_part_0157
    q19x8f5_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0164 : Tree := (.leaf [o19x5990, o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0165 : Tree := (.leaf [o19x5755,o19x5990,o19x5830,o19x5322])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0166 : Tree := (.leaf
    [o19x5755,o19x5990,o19x5830,o19x5348,o19x5322,o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0167 : Tree := (.leaf
    [o19x5755,o19x5768,o19x5830,o19x5322,o19x5794])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0168 : Tree := (.split [o19x5610, o19x5620, o19x5203,
    o19x5759, o19x5642, o19x5216] q19x8f5_part_0164 q19x8f5_part_0165 q19x8f5_part_0166
    q19x8f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0169 : Tree := (.leaf [o19x5216])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0170 : Tree := (.leaf [o19x5653,o19x5603])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0171 : Tree := (.leaf [o19x5216])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0173 : Tree := (.split [o19x5610, o19x5620, o19x5203,
    o19x5755, o19x5768, o19x5830, o19x5322, o19x5642] q19x8f5_part_0169 q19x8f5_part_0170
    q19x8f5_part_0171 q19x8f5_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0174 : Tree := (.leaf [o19x5610, o19x5620, o19x5278,
    o19x5344, o19x5171, o19x5327,
   o19x5216])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0175 : Tree := (.leaf
    [o19x5610,o19x5620,o19x5203,o19x5768,o19x5642,o19x5216])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0176 : Tree := (.leaf [o19x5728,o19x5278,o19x5241,o19x5348])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0177 : Tree := (.leaf [o19x5728,o19x5278,o19x5768,o19x5241])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0178 : Tree := (.split [o19x5318, o19x5755, o19x5306,
    o19x5830, o19x5666, o19x5759, o19x5375, o19x5322,
   o19x5349, o19x5794] q19x8f5_part_0174 q19x8f5_part_0175 q19x8f5_part_0176 q19x8f5_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0181 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0183 : Tree := (.split [o19x5610, o19x5620, o19x5203,
    o19x5723, o19x5755, o19x5768, o19x5830, o19x5322,
   o19x5642] q19x8f5_part_0179 q19x8f5_part_0180 q19x8f5_part_0181 q19x8f5_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0184 : Tree := (.split [o19x5280, o19x5168, o19x5227,
    o19x5213, o19x5319, o19x5982, o19x5777, o19x5780,
   o19x5784, o19x5179, o19x5541, o19x5455, o19x5717, o19x5770, o19x5220, o19x5355, o19x5336,
   o19x5471, o19x5222, o19x5949, o19x5801, o19x5340, o19x5334, o19x5480, o19x5559, o19x5494,
   o19x6011, o19x5545, o19x6001, o19x5772, o19x5930, o19x5469, o19x5732, o19x5773, o19x5993,
   o19x5932, o19x5944, o19x5942, o19x5779, o19x5764, o19x5173, o19x5989, o19x5935] q19x8f5_part_0168
    q19x8f5_part_0173 q19x8f5_part_0178 q19x8f5_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0185 : Tree := (.leaf [o19x5227, o19x5151, o19x5990,
   o19x5480, o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0186 : Tree := (.leaf
    [o19x5227,o19x5319,o19x5780,o19x5717,o19x5480,o19x6018,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0187 : Tree := (.leaf [o19x5661,o19x5662,o19x5717,o19x5479])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0188 : Tree := (.leaf
    [o19x5227,o19x5319,o19x5661,o19x5780,o19x5717,o19x6018,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0189 : Tree := (.split [o19x5168, o19x5777,
   o19x5171, o19x5306, o19x5881, o19x5559, o19x5993] q19x8f5_part_0185 q19x8f5_part_0186
    q19x8f5_part_0187 q19x8f5_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0190 : Tree := (.leaf [o19x5171])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0191 : Tree := (.leaf [o19x5171,o19x5455,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0192 : Tree := (.leaf [o19x5171])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0193 : Tree := (.leaf [o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0194 : Tree := (.split [o19x5168, o19x5227, o19x5319,
    o19x5777, o19x5780, o19x5306, o19x5717, o19x5220,
   o19x5480, o19x5559, o19x6018, o19x5773, o19x5993] q19x8f5_part_0190 q19x8f5_part_0191
    q19x8f5_part_0192 q19x8f5_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0195 : Tree := (.leaf [o19x5662, o19x5360, o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0196 : Tree := (.leaf
    [o19x5168,o19x5227,o19x5777,o19x5881,o19x5773])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0197 : Tree := (.leaf
    [o19x5715,o19x5708,o19x5265,o19x5662,o19x5360])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0198 : Tree := (.leaf
    [o19x5227,o19x5715,o19x5265,o19x5662,o19x5777,o19x5360,o19x5321])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0199 : Tree := (.split [o19x5319, o19x5661, o19x5306,
    o19x5717, o19x5763, o19x5669, o19x5268, o19x5297,
   o19x5726] q19x8f5_part_0195 q19x8f5_part_0196 q19x8f5_part_0197 q19x8f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0200 : Tree := (.leaf [o19x5168, o19x5171, o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0201 : Tree := (.leaf [o19x5168,o19x5220])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0202 : Tree := (.leaf [o19x5763,o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0203 : Tree := (.leaf [o19x5213,o19x5881,o19x5399,o19x5268])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0204 : Tree := (.split [o19x5755, o19x5227, o19x5319,
    o19x5661, o19x5777, o19x5781, o19x5306, o19x5241,
   o19x5717, o19x5283, o19x5669, o19x5321, o19x5297, o19x6018, o19x5726, o19x5773] q19x8f5_part_0200
    q19x8f5_part_0201 q19x8f5_part_0202 q19x8f5_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0205 : Tree := (.split [o19x5728, o19x5280, o19x5278,
    o19x5318, o19x5810, o19x5784, o19x5963, o19x5344,
   o19x5345, o19x5336, o19x5750, o19x5745, o19x5759, o19x5670, o19x5348, o19x6006, o19x5375,
   o19x5337, o19x5409, o19x5732, o19x5349, o19x5762, o19x5290] q19x8f5_part_0189 q19x8f5_part_0194
    q19x8f5_part_0199 q19x8f5_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0206 : Tree := (.leaf [o19x5455, o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0207 : Tree := (.leaf [o19x5203,o19x5455])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0209 : Tree := (.leaf [o19x5455,o19x6001])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0210 : Tree := (.split [o19x5168,
   o19x5278, o19x5344, o19x5220, o19x5559, o19x5348, o19x5494, o19x5337, o19x5993, o19x5779]
    q19x8f5_part_0206 q19x8f5_part_0207 q19x8f5_part_0208 q19x8f5_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0211 : Tree := (.leaf [o19x5784, o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0212 : Tree := (.leaf [o19x5784,o19x5729,o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0213 : Tree := (.leaf [o19x5278,o19x5344])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0214 : Tree := (.leaf [o19x5239,o19x5681])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0215 : Tree := (.split [o19x5168, o19x5203, o19x5768,
    o19x5455, o19x5220, o19x5559, o19x5993, o19x5779] q19x8f5_part_0211 q19x8f5_part_0212
    q19x8f5_part_0213 q19x8f5_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0216 : Tree := (.leaf [o19x5168,
   o19x5778, o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0217 : Tree := (.leaf
    [o19x5168,o19x5494,o19x6001,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0218 : Tree := (.leaf [o19x5239,o19x5681])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0219 : Tree := (.leaf
    [o19x5239,o19x5778,o19x6001,o19x5776,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0220 : Tree := (.split [o19x5278, o19x5344, o19x5881,
    o19x5348, o19x5337, o19x5726, o19x5290] q19x8f5_part_0216 q19x8f5_part_0217 q19x8f5_part_0218
    q19x8f5_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0221 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0222 : Tree := (.leaf [o19x5455])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0223 : Tree := (.leaf [o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0224 : Tree := (.leaf [o19x5726])
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0225 : Tree := (.split [o19x5239, o19x5278, o19x5768,
    o19x5220, o19x5778, o19x6001, o19x5337, o19x5776,
   o19x5779] q19x8f5_part_0221 q19x8f5_part_0222 q19x8f5_part_0223 q19x8f5_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0226 : Tree := (.split [o19x5728, o19x5280, o19x5318,
    o19x5755, o19x5657, o19x5213, o19x5319, o19x5777,
   o19x5780, o19x5781, o19x5306, o19x5241, o19x5717, o19x5770, o19x5355, o19x5336, o19x5750,
   o19x5283, o19x5340, o19x5759, o19x5480, o19x5215, o19x5297, o19x5375, o19x6019, o19x5772,
   o19x5773, o19x5349, o19x5932, o19x5325, o19x5764, o19x5492, o19x5943] q19x8f5_part_0210
    q19x8f5_part_0215 q19x8f5_part_0220 q19x8f5_part_0225)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0227 : Tree := (.split [o19x5731, o19x5724, o19x5758,
    o19x5782, o19x5767, o19x5351, o19x5769, o19x5486,
   o19x5411, o19x5374, o19x5295, o19x5431, o19x5872, o19x5783, o19x5806, o19x5352, o19x5287,
   o19x5941, o19x6007, o19x5813, o19x6002, o19x5386, o19x5882, o19x5312, o19x5487, o19x6016,
   o19x5556, o19x5761, o19x6017, o19x5997, o19x5752, o19x5367, o19x5827, o19x5793, o19x5960,
   o19x5964] q19x8f5_part_0163 q19x8f5_part_0184 q19x8f5_part_0205 q19x8f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x8f5_part_0228 : Tree := (.split [] q19x8f5_part_0028 q19x8f5_part_0057
    q19x8f5_part_0142 q19x8f5_part_0227)

/-- Generated certificate tree. -/
noncomputable def q19x8f5 : Tree := q19x8f5_part_0228
theorem okq19x8f5 : (covered 19 dirs19 (4, 0, 4) (0, 0, -1) (1, 1, 0) q19x8f5 |||
  (sunMask% [
      "2z40/4404420a2z13/8z13/44008z102/101e280e00001018000003cz14/61cc8z90/4z217/28z",
      "12/6000018z17/210002z89/102100000018z21/800000000014080c0888010044z16/1z20/200",
      "8z15/4z103/4c601z156/10280000005z16/1z171/48z12/1z53/1z13/20070000008ez18/3000",
      "00c8z100/640152008200800000000020000410000000040001z818/84a100000142z12/140000",
      "042004z287/1a1z14/284021000000c0000001200201z199/440042002z14/8z13/40000000001",
      "0080004z386/a0000000004z19/482z14/208000000001z13/400000000100002000000008z28/",
      "148528000080050000010a00000002940000000004a01407z67/1z44/cz15/cz12/14z188/1z23",
      "8/12008z13/8260000000044z11/18008z10/41z11/8z24/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
