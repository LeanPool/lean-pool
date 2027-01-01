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


/-- Subdivision tree `q19x11f3` for the tripleq19x11face3 case. -/
noncomputable def q19x11f3_part_0000 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0001 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0002 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0003 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0004 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0005 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0006 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0007 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0008 : Tree := (.leaf
    [o19x5687,o19x5568,o19x6828,o19x6890,o19x5818])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0009 : Tree := (.split [o19x5585, o19x6711, o19x6724,
    o19x6887, o19x5729, o19x5925, o19x5919, o19x5778,
   o19x6888, o19x5920, o19x6889] q19x11f3_part_0005 q19x11f3_part_0006 q19x11f3_part_0007
    q19x11f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0010 : Tree := (.split [o19x5755, o19x5657, o19x6803,
    o19x6882, o19x6883, o19x6884, o19x6618, o19x5830,
   o19x6705, o19x5790, o19x5926, o19x5914, o19x5791, o19x5916, o19x6885, o19x6886, o19x5918]
    q19x11f3_part_0002 q19x11f3_part_0003 q19x11f3_part_0004 q19x11f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0011 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0012 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0013 : Tree := (.leaf [o19x5830,o19x5926])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0014 : Tree := (.leaf [o19x5747])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0015 : Tree := (.split [o19x6591, o19x5622, o19x5687,
    o19x5755,
   o19x6711, o19x5624, o19x6892] q19x11f3_part_0011 q19x11f3_part_0012 q19x11f3_part_0013
    q19x11f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0016 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0017 : Tree := (.leaf [o19x6569, o19x5624, o19x5830,
    o19x6893, o19x6892, o19x6894])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0018 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0019 : Tree := (.leaf [o19x6688,o19x5729,o19x5830,o19x5790])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0020 : Tree := (.leaf [o19x6688,o19x6569,o19x5729,o19x5790])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0021 : Tree := (.split [o19x5687, o19x5755, o19x6711,
    o19x5720, o19x5568, o19x5926, o19x6828, o19x5918] q19x11f3_part_0017 q19x11f3_part_0018
    q19x11f3_part_0019 q19x11f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0022 : Tree := (.leaf [o19x6591, o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0023 : Tree := (.leaf [o19x5755,o19x6893])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0024 : Tree := (.leaf [o19x5824])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0025 : Tree := (.leaf [o19x5824,o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0026 : Tree := (.split [o19x6569, o19x6570, o19x5687,
    o19x6671, o19x5624, o19x6895, o19x5720, o19x6787,
   o19x6828, o19x5747, o19x6894, o19x6896] q19x11f3_part_0022 q19x11f3_part_0023 q19x11f3_part_0024
    q19x11f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0027 : Tree := (.split [o19x5657, o19x6803, o19x5585,
    o19x6882, o19x6883, o19x6884, o19x6618, o19x6724,
   o19x5949, o19x6887, o19x5854, o19x6705, o19x6891, o19x5778, o19x6890, o19x6612, o19x5791,
   o19x6888, o19x5916, o19x5818, o19x5832] q19x11f3_part_0015 q19x11f3_part_0016 q19x11f3_part_0021
    q19x11f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0028 : Tree := (.split [o19x5714, o19x6788, o19x5603,
    o19x5898, o19x6719, o19x6867, o19x5939,
    o19x5899, o19x5770, o19x6868, o19x6869, o19x5900, o19x6784, o19x5901, o19x6798, o19x5902,
    o19x6870, o19x6871, o19x6872, o19x5904, o19x6873, o19x5905, o19x5825, o19x6874, o19x5736,
    o19x5646, o19x6875, o19x6598, o19x5908, o19x6876, o19x5909, o19x5910, o19x6877, o19x6878,
    o19x6879, o19x5748, o19x5912, o19x6880, o19x6881, o19x6783] q19x11f3_part_0000
    q19x11f3_part_0001 q19x11f3_part_0010 q19x11f3_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0029 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0030 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0031 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0032 : Tree := (.leaf [o19x5653,o19x6664])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0033 : Tree := (.leaf
    [o19x6688,o19x5715,o19x6869,o19x6801,o19x6874,o19x6664,o19x5832])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0034 : Tree := (.split [o19x5714, o19x6883, o19x6884,
    o19x5939,
   o19x5899, o19x6618, o19x5900, o19x5650, o19x6775, o19x6870, o19x5614, o19x5825, o19x5646,
   o19x6876] q19x11f3_part_0030 q19x11f3_part_0031 q19x11f3_part_0032 q19x11f3_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0035 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0036 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0037 : Tree := (.leaf
    [o19x5723,o19x6703,o19x5750,o19x5941,o19x6910,o19x5677])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0038 : Tree := (.leaf [o19x6613,o19x5899,o19x5900,o19x5650])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0039 : Tree := (.split [o19x5653, o19x6615, o19x6592,
    o19x6907, o19x5780, o19x6616, o19x6883, o19x5939,
   o19x5769, o19x6618, o19x6784, o19x6908, o19x6909] q19x11f3_part_0035 q19x11f3_part_0036
    q19x11f3_part_0037 q19x11f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0040 : Tree := (.leaf [o19x6883, o19x5939,
   o19x6618, o19x5650, o19x6911, o19x5831])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0041 : Tree := (.leaf
    [o19x5653,o19x6615,o19x6592,o19x5939,o19x6618])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0042 : Tree := (.leaf [o19x5728,o19x6710,o19x6911,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0043 : Tree := (.leaf [o19x5728,o19x5715,o19x5650,o19x6664])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0044 : Tree := (.split [o19x6688, o19x6907, o19x5723,
    o19x5749, o19x5777, o19x6616, o19x6703, o19x5750,
   o19x6775, o19x6694, o19x5751, o19x5743, o19x5772, o19x6909] q19x11f3_part_0040 q19x11f3_part_0041
    q19x11f3_part_0042 q19x11f3_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0045 : Tree := (.leaf [o19x5900, o19x5614, o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0046 : Tree := (.leaf [o19x6616,o19x5831])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0047 : Tree := (.leaf [o19x5728,o19x6616])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0048 : Tree := (.leaf [o19x5614,o19x5825,o19x6912])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0049 : Tree := (.split [o19x5714, o19x6688, o19x5715,
    o19x6883, o19x6884, o19x5939, o19x5899, o19x6618,
   o19x5650, o19x6775, o19x6694, o19x6801, o19x5751, o19x6876, o19x6642, o19x6664, o19x5832]
    q19x11f3_part_0045 q19x11f3_part_0046 q19x11f3_part_0047 q19x11f3_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0050 : Tree := (.split [o19x5755, o19x6867, o19x6732,
    o19x5781, o19x6749, o19x6900, o19x6868,
   o19x6901, o19x6785, o19x6902, o19x5790, o19x6903, o19x5786, o19x5936, o19x6904, o19x6905,
   o19x6623, o19x5996, o19x6906, o19x6730, o19x5915, o19x5910, o19x6877, o19x5779, o19x5807,
   o19x5642, o19x5964, o19x5635, o19x6783] q19x11f3_part_0034 q19x11f3_part_0039 q19x11f3_part_0044
    q19x11f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0051 : Tree := (.leaf [o19x5603, o19x5939, o19x6618,
   o19x6005, o19x6783])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0052 : Tree := (.leaf
    [o19x5723,o19x6710,o19x6716,o19x5603,o19x6726,o19x5677,o19x6005])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0053 : Tree := (.leaf
    [o19x5723,o19x6710,o19x6716,o19x6726,o19x5677,o19x6005,o19x6783])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0054 : Tree := (.leaf
    [o19x5723,o19x6710,o19x6716,o19x5677,o19x6005,o19x6783])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0055 : Tree := (.split [o19x5653, o19x6615, o19x6592,
    o19x6910, o19x6916] q19x11f3_part_0051 q19x11f3_part_0052 q19x11f3_part_0053 q19x11f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0059 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0060 : Tree := (.split [o19x5653, o19x5610, o19x5620,
    o19x6710, o19x6716, o19x5784, o19x5881, o19x6726,
   o19x5677, o19x6642, o19x6916, o19x6005] q19x11f3_part_0056 q19x11f3_part_0057 q19x11f3_part_0058
    q19x11f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0061 : Tree := (.leaf [o19x5653,
   o19x6005])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0062 : Tree := (.leaf
    [o19x5653,o19x5784,o19x5881,o19x6916,o19x6005])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0063 : Tree := (.leaf [o19x5749,o19x5784,o19x5881])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0064 : Tree := (.leaf [o19x5653])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0065 : Tree := (.split [o19x6615, o19x5620, o19x6686,
    o19x5723, o19x6710, o19x6716, o19x5758, o19x6766,
   o19x6633, o19x5759, o19x6903, o19x6917, o19x5980, o19x6726, o19x5732] q19x11f3_part_0061
    q19x11f3_part_0062 q19x11f3_part_0063 q19x11f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0066 : Tree := (.leaf [o19x5653, o19x6615, o19x6592])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0067 : Tree := (.leaf [o19x5653,o19x6615,o19x5620])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0068 : Tree := (.leaf
    [o19x5724,o19x6654,o19x5759,o19x5831,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0069 : Tree := (.leaf [o19x6654,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0070 : Tree := (.split [o19x5723, o19x6710, o19x6716,
    o19x5749, o19x6694, o19x6766, o19x6633, o19x6903,
   o19x5743, o19x6917, o19x6726, o19x5677, o19x6783] q19x11f3_part_0066 q19x11f3_part_0067
    q19x11f3_part_0068 q19x11f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0071 : Tree := (.split [o19x6907, o19x5755, o19x5767,
    o19x6867, o19x6732, o19x5777, o19x5780, o19x5781,
   o19x6616, o19x6749, o19x6900, o19x6703, o19x5769, o19x6868, o19x6700, o19x6775, o19x6911,
   o19x6913, o19x6914, o19x5870, o19x5991, o19x5941, o19x6779, o19x5772, o19x6623, o19x6915,
   o19x6906, o19x6730, o19x5735, o19x6908, o19x5942, o19x6731, o19x6909, o19x6687]
    q19x11f3_part_0055 q19x11f3_part_0060 q19x11f3_part_0065 q19x11f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0072 : Tree := (.leaf [o19x6911, o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0073 : Tree := (.leaf [o19x5731,o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0074 : Tree := (.leaf [o19x5731,o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0075 : Tree := (.leaf [o19x5661])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0076 : Tree := (.split [o19x6867, o19x5777, o19x6749,
    o19x6868, o19x5759] q19x11f3_part_0072 q19x11f3_part_0073 q19x11f3_part_0074 q19x11f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0077 : Tree := (.leaf [o19x6749])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0078 : Tree := (.leaf [o19x6749])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0080 : Tree := (.leaf [o19x6749])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0081 : Tree := (.split
    [o19x5731,o19x5724,o19x5758,o19x5777,o19x6868,o19x5759,o19x6730] q19x11f3_part_0077
    q19x11f3_part_0078 q19x11f3_part_0079 q19x11f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0082 : Tree := (.leaf [o19x6868])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0083 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0085 : Tree := (.leaf [o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0086 : Tree := (.split
    [o19x5731,o19x5724,o19x5758,o19x6627,o19x5777,o19x6730] q19x11f3_part_0082 q19x11f3_part_0083
    q19x11f3_part_0084 q19x11f3_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0087 : Tree := (.leaf [o19x5777, o19x6749,
   o19x6635])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0088 : Tree := (.leaf [o19x5731,o19x5777,o19x6700,o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0089 : Tree := (.leaf
    [o19x5731,o19x5724,o19x5758,o19x5777,o19x6730])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0090 : Tree := (.leaf [o19x5724,o19x5790,o19x6635])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0091 : Tree := (.split [o19x6627, o19x5661, o19x6868,
    o19x5664, o19x6708, o19x6685] q19x11f3_part_0087 q19x11f3_part_0088 q19x11f3_part_0089
    q19x11f3_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0092 : Tree := (.split [o19x5728, o19x6688, o19x6710,
    o19x6716, o19x5755, o19x6732, o19x5749, o19x5780,
   o19x5781, o19x6616, o19x6900, o19x6703, o19x5769, o19x5691, o19x6694, o19x6654, o19x5745,
   o19x6903, o19x5751, o19x5786, o19x6726, o19x6727, o19x5732, o19x6739, o19x6731, o19x6909]
    q19x11f3_part_0076 q19x11f3_part_0081 q19x11f3_part_0086 q19x11f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0093 : Tree := (.leaf [o19x5714, o19x6884, o19x5939,
   o19x6618, o19x6775, o19x5825, o19x6876])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0094 : Tree := (.leaf [o19x6616,o19x6884,o19x6703,o19x6775])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0095 : Tree := (.leaf
    [o19x6627,o19x6616,o19x6703,o19x5690,o19x6775,o19x6748,o19x5732,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0096 : Tree := (.leaf
    [o19x5714,o19x6627,o19x6884,o19x6703,o19x5825,o19x6876,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0097 : Tree := (.split [o19x6867, o19x6732, o19x5780,
    o19x5781, o19x6868, o19x6901,
   o19x6801, o19x6635, o19x6794, o19x6685, o19x5754] q19x11f3_part_0093 q19x11f3_part_0094
    q19x11f3_part_0095 q19x11f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0098 : Tree := (.leaf [o19x6794, o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0099 : Tree := (.leaf [o19x6710,o19x6700,o19x6726])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0100 : Tree := (.leaf
    [o19x6710,o19x6627,o19x6726,o19x6727,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0101 : Tree := (.leaf [o19x6627,o19x6685])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0102 : Tree := (.split [o19x6867, o19x6732, o19x5780,
    o19x5781, o19x6616, o19x6703, o19x6868, o19x6901,
   o19x6775, o19x6654, o19x6635, o19x5732] q19x11f3_part_0098 q19x11f3_part_0099 q19x11f3_part_0100
    q19x11f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0103 : Tree := (.leaf [o19x6867, o19x6868, o19x5690,
    o19x5720,
   o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0104 : Tree := (.leaf
    [o19x6867,o19x6868,o19x5720,o19x6726,o19x6727,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0105 : Tree := (.leaf
    [o19x5724,o19x6868,o19x5690,o19x6726,o19x6727,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0106 : Tree := (.leaf [o19x5724,o19x5690,o19x6748,o19x5684])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0107 : Tree := (.split [o19x6710, o19x6627, o19x5661,
    o19x6732, o19x5780, o19x5781, o19x6703, o19x6654,
   o19x6635, o19x6708, o19x5732, o19x6685] q19x11f3_part_0103 q19x11f3_part_0104 q19x11f3_part_0105
    q19x11f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0108 : Tree := (.leaf [o19x5714, o19x6867, o19x6884,
   o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0109 : Tree := (.leaf
    [o19x6867,o19x6732,o19x5781,o19x6868,o19x6775,o19x5732])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0110 : Tree := (.leaf [o19x5724,o19x6669,o19x6732,o19x5648])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0111 : Tree := (.leaf
    [o19x5724,o19x6669,o19x6671,o19x5737,o19x6884])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0112 : Tree := (.split [o19x6627, o19x5661, o19x5780,
    o19x6703, o19x5690, o19x6748, o19x6654, o19x5720,
   o19x6801, o19x6708, o19x5640, o19x6685, o19x5684] q19x11f3_part_0108 q19x11f3_part_0109
    q19x11f3_part_0110 q19x11f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0113 : Tree := (.split [o19x5728, o19x6688, o19x5755,
    o19x5715, o19x6745, o19x6749, o19x5769, o19x5750,
   o19x5691, o19x6694, o19x5729, o19x5790, o19x6903, o19x5751, o19x5786, o19x5772, o19x5726,
   o19x5910, o19x6664] q19x11f3_part_0097 q19x11f3_part_0102 q19x11f3_part_0107 q19x11f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0114 : Tree := (.split [o19x6689, o19x5643, o19x6684,
    o19x5657, o19x6714, o19x6719, o19x6720, o19x5768,
   o19x5810, o19x5717, o19x6722, o19x5770, o19x5725, o19x5771, o19x6724, o19x5756, o19x5901,
   o19x5925, o19x5830, o19x5919, o19x5783, o19x6746, o19x5926, o19x5778, o19x5927, o19x6001,
   o19x5928, o19x6709, o19x6897, o19x6715, o19x5929, o19x6898, o19x6899, o19x5930, o19x5791,
   o19x6790, o19x5773, o19x5916, o19x6004, o19x5819, o19x5764, o19x5933, o19x6856, o19x5912,
   o19x5935] q19x11f3_part_0050 q19x11f3_part_0071 q19x11f3_part_0092 q19x11f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0115 : Tree := (.leaf [o19x5660, o19x6891, o19x6878])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0116 : Tree := (.leaf [o19x5660,o19x6891,o19x6878])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0117 : Tree := (.leaf [o19x6891,o19x6878])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0118 : Tree := (.leaf [o19x5660])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0119 : Tree := (.split [o19x5824, o19x6569,
   o19x5585, o19x6628, o19x6798, o19x5902, o19x5829, o19x6630, o19x6921, o19x6888, o19x5958]
    q19x11f3_part_0115 q19x11f3_part_0116 q19x11f3_part_0117 q19x11f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0120 : Tree := (.leaf [o19x6628, o19x6798, o19x5829,
    o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0121 : Tree := (.leaf [o19x5755,o19x6798])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0122 : Tree := (.leaf
    [o19x5715,o19x5963,o19x5829,o19x6630,o19x5764,o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0123 : Tree := (.leaf
    [o19x6628,o19x5963,o19x6798,o19x5829,o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0124 : Tree := (.split [o19x6569, o19x5585, o19x6867,
    o19x5902, o19x5729, o19x5790, o19x5568, o19x6891,
   o19x5961, o19x6612, o19x6888, o19x6878] q19x11f3_part_0120 q19x11f3_part_0121 q19x11f3_part_0122
    q19x11f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0125 : Tree := (.leaf [o19x5585, o19x5804,
   o19x6878])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0126 : Tree := (.leaf [o19x6684,o19x5585,o19x6720,o19x6867])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0127 : Tree := (.leaf [o19x6684,o19x6720,o19x6867,o19x6697])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0128 : Tree := (.leaf [o19x6684,o19x6720,o19x6697])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0129 : Tree := (.split [o19x6689, o19x5715, o19x6628,
    o19x5963, o19x5725, o19x5829, o19x5729, o19x6891,
   o19x5961, o19x5699, o19x6922, o19x6646, o19x5764, o19x5958] q19x11f3_part_0125 q19x11f3_part_0126
    q19x11f3_part_0127 q19x11f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0130 : Tree := (.leaf [o19x5585, o19x6921])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0131 : Tree := (.leaf [o19x5585,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0132 : Tree := (.leaf [o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0133 : Tree := (.leaf [o19x5625,o19x5627,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0134 : Tree := (.split [o19x5824, o19x5622, o19x6569,
    o19x5715, o19x6628, o19x6798, o19x5829, o19x5804,
   o19x5699, o19x6922, o19x5958] q19x11f3_part_0130 q19x11f3_part_0131 q19x11f3_part_0132
    q19x11f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0135 : Tree := (.split [o19x6688, o19x5687, o19x6788,
    o19x6803, o19x6671,
   o19x5898, o19x6882, o19x6883, o19x6920, o19x6618, o19x6868, o19x6869, o19x6784, o19x6748,
   o19x6785, o19x6887, o19x5854, o19x6787, o19x5614, o19x6873, o19x6874, o19x5736, o19x6890,
   o19x6875, o19x5791, o19x5908, o19x5747, o19x5916, o19x6880] q19x11f3_part_0119 q19x11f3_part_0124
    q19x11f3_part_0129 q19x11f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0136 : Tree := (.leaf [o19x6888])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0137 : Tree := (.leaf [o19x6888,o19x6885])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0138 : Tree := (.leaf [o19x5715,o19x6720,o19x6885])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0139 : Tree := (.leaf [o19x5715,o19x6720])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0140 : Tree := (.split [o19x6688, o19x5687, o19x5755,
    o19x6803, o19x5585, o19x6714, o19x6882, o19x6784,
   o19x6748, o19x5925, o19x6874, o19x6890] q19x11f3_part_0136 q19x11f3_part_0137 q19x11f3_part_0138
    q19x11f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0141 : Tree := (.leaf [o19x5585, o19x6882])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0142 : Tree := (.leaf [o19x5619])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0143 : Tree := (.leaf [o19x6688,o19x5715,o19x5756])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0144 : Tree := (.leaf [o19x6688,o19x5715,o19x5756])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0145 : Tree := (.split [o19x5755, o19x6803, o19x6714,
    o19x6720, o19x6732, o19x5810, o19x6900, o19x6722,
   o19x5925, o19x6870, o19x6871, o19x5904, o19x6874, o19x5909, o19x6923, o19x5779]
    q19x11f3_part_0141 q19x11f3_part_0142 q19x11f3_part_0143 q19x11f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0146 : Tree := (.leaf [o19x5687, o19x6803, o19x6732,
    o19x6874])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0147 : Tree := (.leaf
    [o19x6803,o19x6732,o19x6694,o19x6874,o19x5779])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0148 : Tree := (.leaf [o19x6732,o19x6694,o19x5751])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0149 : Tree := (.leaf [o19x5687,o19x6803,o19x6694,o19x5751])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0150 : Tree := (.split [o19x6688, o19x5715, o19x6714,
    o19x6720, o19x5810, o19x6722, o19x6748, o19x5756,
   o19x5925, o19x5830, o19x6787, o19x5783] q19x11f3_part_0146 q19x11f3_part_0147 q19x11f3_part_0148
    q19x11f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0151 : Tree := (.leaf [o19x6920, o19x6784, o19x5829,
   o19x6922, o19x6646, o19x5958])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0152 : Tree := (.leaf [o19x6784,o19x5925,o19x6885])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0153 : Tree := (.leaf [o19x5925,o19x5815,o19x6658,o19x6885])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0154 : Tree := (.leaf
    [o19x6697,o19x6920,o19x6784,o19x5829,o19x5815,o19x6646])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0155 : Tree := (.split [o19x6688, o19x5687, o19x5715,
    o19x6803, o19x6714, o19x6720, o19x6628, o19x6748,
   o19x6787, o19x5783, o19x6874, o19x6890, o19x6924] q19x11f3_part_0151 q19x11f3_part_0152
    q19x11f3_part_0153 q19x11f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0156 : Tree := (.split [o19x6689, o19x6684, o19x6788,
    o19x6867, o19x5768, o19x5963, o19x6883, o19x5939,
   o19x5770, o19x6618, o19x6868, o19x6869, o19x5900, o19x5902, o19x5729, o19x6656, o19x5614,
   o19x6873, o19x5790, o19x6746, o19x5926, o19x5961, o19x5736, o19x5927, o19x5914, o19x5915,
   o19x5791, o19x5916, o19x6877, o19x6878, o19x6886, o19x6793, o19x5764, o19x5814, o19x5964]
    q19x11f3_part_0140 q19x11f3_part_0145 q19x11f3_part_0150 q19x11f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0157 : Tree := (.leaf [o19x6867, o19x6880])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0158 : Tree := (.leaf [o19x6867])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0159 : Tree := (.leaf [o19x6867,o19x6654])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0160 : Tree := (.leaf [o19x5702,o19x6747])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0161 : Tree := (.split [o19x5687, o19x6788,
   o19x6803, o19x6671, o19x6697, o19x6628, o19x6883, o19x5829, o19x6630, o19x6890, o19x6875,
   o19x5747, o19x6802, o19x5820] q19x11f3_part_0157 q19x11f3_part_0158 q19x11f3_part_0159
    q19x11f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0162 : Tree := (.leaf [o19x5687, o19x6788, o19x6803,
    o19x6671, o19x6883, o19x6722, o19x6618, o19x6890])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0163 : Tree := (.leaf
    [o19x5728,o19x5737,o19x6732,o19x5810,o19x6883,o19x5939])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0164 : Tree := (.leaf [o19x5728,o19x5737,o19x5810])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0165 : Tree := (.leaf
    [o19x5728,o19x6671,o19x5737,o19x6883,o19x5939,o19x6890])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0166 : Tree := (.split [o19x6867, o19x6628, o19x6868,
    o19x6902, o19x5925, o19x5664, o19x5915, o19x6004] q19x11f3_part_0162 q19x11f3_part_0163
    q19x11f3_part_0164 q19x11f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0167 : Tree := (.leaf [o19x6802])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0168 : Tree := (.leaf [o19x5810])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0169 : Tree := (.leaf [o19x6627,o19x6703,o19x5690])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0170 : Tree := (.leaf [o19x6627,o19x6747,o19x5690])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0171 : Tree := (.split [o19x5728,o19x5702,o19x5724,o19x6671]
    q19x11f3_part_0167 q19x11f3_part_0168 q19x11f3_part_0169 q19x11f3_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0172 : Tree := (.leaf [o19x6803, o19x6883])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0173 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0174 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0175 : Tree := (.leaf [o19x5728])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0176 : Tree := (.split [o19x5702, o19x5724, o19x5687,
    o19x6671, o19x6697, o19x6628, o19x6747, o19x5747,
   o19x6802, o19x5820] q19x11f3_part_0172 q19x11f3_part_0173 q19x11f3_part_0174 q19x11f3_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0177 : Tree := (.split [o19x6688, o19x6689, o19x6684,
    o19x5715, o19x6714, o19x6720, o19x5768, o19x5963,
   o19x5769, o19x5725, o19x6748, o19x5756, o19x5729, o19x6656, o19x5830, o19x6787, o19x5783,
   o19x6746, o19x6903, o19x6778, o19x5816, o19x6658, o19x5726, o19x5916, o19x5817, o19x6922,
   o19x6642, o19x6793, o19x5684, o19x5764, o19x5814, o19x5935] q19x11f3_part_0161 q19x11f3_part_0166
    q19x11f3_part_0171 q19x11f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0178 : Tree := (.leaf [o19x6874])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0179 : Tree := (.leaf [o19x6874])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0180 : Tree := (.leaf [o19x6684,o19x6720,o19x6790,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0181 : Tree := (.leaf [o19x6752,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0182 : Tree := (.split [o19x5824, o19x6569, o19x6883,
    o19x6920, o19x6798, o19x5568] q19x11f3_part_0178 q19x11f3_part_0179 q19x11f3_part_0180
    q19x11f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0183 : Tree := (.leaf [o19x6569, o19x6920, o19x6868])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0184 : Tree := (.leaf [o19x6920,o19x6868,o19x6926])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0185 : Tree := (.leaf [o19x5702,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0186 : Tree := (.leaf [o19x5702,o19x6920,o19x6926,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0187 : Tree := (.split [o19x6684, o19x6720, o19x5963,
    o19x5783, o19x6873, o19x5961, o19x6793, o19x6880] q19x11f3_part_0183 q19x11f3_part_0184
    q19x11f3_part_0185 q19x11f3_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0188 : Tree := (.leaf [o19x6777])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0190 : Tree := (.leaf [o19x6669,o19x6777])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0191 : Tree := (.leaf [o19x6669,o19x6777])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0192 : Tree := (.split [o19x5702, o19x6684, o19x6720,
    o19x5963, o19x5830, o19x5783, o19x6778, o19x5820] q19x11f3_part_0188 q19x11f3_part_0189
    q19x11f3_part_0190 q19x11f3_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0193 : Tree := (.leaf [o19x6920])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0194 : Tree := (.leaf [o19x6920])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0195 : Tree := (.leaf [o19x6669])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0196 : Tree := (.leaf [o19x6669])
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0197 : Tree := (.split [o19x5824, o19x5702, o19x6684,
    o19x6720, o19x6777, o19x6752, o19x6880, o19x5820] q19x11f3_part_0193 q19x11f3_part_0194
    q19x11f3_part_0195 q19x11f3_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0198 : Tree := (.split [o19x6688, o19x5622, o19x5687,
    o19x6788, o19x5715, o19x6803, o19x6671, o19x6714,
   o19x6697, o19x6628, o19x5725, o19x6747, o19x6784, o19x5691, o19x6748, o19x6785, o19x5829,
   o19x5729, o19x6630, o19x5854, o19x6787, o19x5815, o19x5804, o19x5975, o19x5736, o19x6890,
   o19x6925, o19x5957, o19x5699, o19x5747, o19x5916, o19x5684, o19x6802, o19x5764, o19x5960]
    q19x11f3_part_0182 q19x11f3_part_0187 q19x11f3_part_0192 q19x11f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0199 : Tree := (.split [o19x5714, o19x5657, o19x6719,
    o19x6749, o19x6884, o19x5899, o19x6724, o19x6717,
   o19x5949, o19x5950, o19x5919, o19x6801, o19x6705, o19x5825, o19x6918, o19x5778, o19x6734,
   o19x6919, o19x5646, o19x5952, o19x6876, o19x6794, o19x5910, o19x6664, o19x5754, o19x5826,
   o19x5954, o19x5832, o19x5757] q19x11f3_part_0135 q19x11f3_part_0156 q19x11f3_part_0177
    q19x11f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x11f3_part_0200 : Tree := (.split [] q19x11f3_part_0028
    q19x11f3_part_0029 q19x11f3_part_0114 q19x11f3_part_0199)

/-- Generated certificate tree. -/
noncomputable def q19x11f3 : Tree := q19x11f3_part_0200
theorem okq19x11f3 : (covered 19 dirs19 (5, 3, 3) (0, -1, 0) (1, 0, 1) q19x11f3 |||
  (sunMask% [
      "811240409z23/24000000080002000001z48/85000000028z15/4z113/81z35/2z13/4z420/200",
      "4d8051z24/900008001000298200008z10/2z29/2z85/20000000028z49/20000008z15/408000",
      "00004z10/2z38/1z15/1848z27/2424000002001z112/1z26/az85/5000000002z97/124z27/24",
      "000000090002z54/840c000002z17/1z17/48z28/40000000200001z73/1z69/2014c804z30/80",
      "030002z224/30002z107/55b80000000002b7000015b80000005b800b7006e05dc700442z32/84",
      "000001z147/e42z28/190c84840001z445/2d8000006400000016e0000001b81771cz52/841200",
      "000208z15/4z11/4z161/8z15/c000000000484z383/805z12/b6000001900000005b80000006e",
      "05dc7z119/4z70/c48831220091z13/441000000208z47/4z16/32z16/40000000002492000000",
      "800202200088z26/8z66/882z25/82z11/80880022z26/2z49/4z105/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
