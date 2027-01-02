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


/-- Subdivision tree `q19x11f4` for the tripleq19x11face4 case. -/
noncomputable def q19x11f4Part0000 : Tree := (.leaf [o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0001 : Tree := (.leaf [o19x6588])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0002 : Tree := (.leaf [o19x6819,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0003 : Tree := (.leaf [o19x6819,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0004 : Tree := (.split [o19x6602, o19x6548, o19x6636,
    o19x5704, o19x6557, o19x5575] q19x11f4Part0000 q19x11f4Part0001 q19x11f4Part0002
    q19x11f4Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0005 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0006 : Tree := (.leaf [o19x5603])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0009 : Tree := (.split
    [o19x6548,o19x6636,o19x5704,o19x6557,o19x6560,o19x5575,o19x6819] q19x11f4Part0005
    q19x11f4Part0006 q19x11f4Part0007 q19x11f4Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0010 : Tree := (.leaf [o19x6548])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0011 : Tree := (.leaf [o19x6548])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0012 : Tree := (.leaf [o19x6804])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0013 : Tree := (.leaf [o19x5665])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0014 : Tree := (.split
    [o19x6602,o19x5688,o19x6572,o19x6557,o19x6819,o19x5844] q19x11f4Part0010 q19x11f4Part0011
    q19x11f4Part0012 q19x11f4Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0015 : Tree := (.leaf [o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0016 : Tree := (.leaf [o19x6560])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0017 : Tree := (.leaf [o19x5727,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0018 : Tree := (.leaf [o19x5727])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0019 : Tree := (.split [o19x5665,o19x6636,o19x6557]
    q19x11f4Part0015 q19x11f4Part0016 q19x11f4Part0017 q19x11f4Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0020 : Tree := (.split [o19x6568,
    o19x6547, o19x5561, o19x5582, o19x5583, o19x6590, o19x6571, o19x6549, o19x5587, o19x5588,
    o19x6807, o19x5565, o19x6574, o19x6551, o19x5649, o19x6931, o19x6577, o19x5593, o19x6887,
    o19x6610, o19x6611, o19x6579, o19x5966, o19x6583, o19x5697, o19x6559, o19x5576]
    q19x11f4Part0004 q19x11f4Part0009 q19x11f4Part0014 q19x11f4Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0021 : Tree := (.leaf [o19x6579])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0022 : Tree := (.leaf [o19x6614,o19x6935])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0025 : Tree := (.split [o19x6568, o19x6547, o19x5603,
    o19x5587, o19x6550, o19x6574, o19x6931,
   o19x5592, o19x6583, o19x6560, o19x5576] q19x11f4Part0021 q19x11f4Part0022 q19x11f4Part0023
    q19x11f4Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0026 : Tree := (.leaf [o19x6547, o19x6558, o19x5575])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0027 : Tree := (.leaf [o19x5645,o19x6871])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0028 : Tree := (.leaf
    [o19x6568,o19x6547,o19x5903,o19x6558,o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0029 : Tree := (.leaf [o19x5645,o19x5903])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0030 : Tree := (.split [o19x5603, o19x6550, o19x5952,
    o19x5599, o19x6614, o19x6935, o19x6560, o19x5631] q19x11f4Part0026 q19x11f4Part0027
    q19x11f4Part0028 q19x11f4Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0031 : Tree := (.leaf [o19x5659, o19x5587,
   o19x6574, o19x6931, o19x6560, o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0032 : Tree := (.leaf
    [o19x5603,o19x6574,o19x6931,o19x6560,o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0033 : Tree := (.leaf
    [o19x5659,o19x5587,o19x6574,o19x6931,o19x5576])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0034 : Tree := (.leaf
    [o19x5656,o19x5659,o19x5603,o19x5788,o19x5640])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0035 : Tree := (.split [o19x6568, o19x6547, o19x6590,
    o19x6583, o19x5599, o19x5697] q19x11f4Part0031 q19x11f4Part0032 q19x11f4Part0033
    q19x11f4Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0036 : Tree := (.leaf [o19x6547])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0037 : Tree := (.leaf [o19x5645])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0038 : Tree := (.leaf [o19x5900])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0039 : Tree := (.leaf [o19x5645])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0040 : Tree := (.split [o19x6568, o19x5656, o19x5603,
    o19x5788, o19x5903, o19x5952, o19x6935, o19x5640,
   o19x5847] q19x11f4Part0036 q19x11f4Part0037 q19x11f4Part0038 q19x11f4Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0041 : Tree := (.split [o19x6591, o19x5561, o19x5622,
    o19x5562, o19x6549, o19x5588, o19x5609, o19x5565,
   o19x6551, o19x5624, o19x6577, o19x5839, o19x6610, o19x6893, o19x6611, o19x5595, o19x6932,
   o19x5569, o19x5571, o19x6557, o19x6933, o19x6934, o19x6584, o19x5573, o19x6559, o19x6819,
   o19x6588] q19x11f4Part0025 q19x11f4Part0030 q19x11f4Part0035 q19x11f4Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0042 : Tree := (.leaf [o19x6807, o19x5649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0043 : Tree := (.leaf [o19x6807,o19x5649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0044 : Tree := (.leaf [o19x5888])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0045 : Tree := (.leaf [o19x6751,o19x6827])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0046 : Tree := (.split [o19x6602, o19x6571, o19x6549,
    o19x5844, o19x6937] q19x11f4Part0042 q19x11f4Part0043 q19x11f4Part0044 q19x11f4Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0047 : Tree := (.leaf [o19x6807,o19x5649,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0048 : Tree := (.leaf [o19x5562,o19x6807])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0049 : Tree := (.leaf [o19x6807,o19x6751,o19x6827,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0050 : Tree := (.leaf [o19x5622,o19x6807,o19x6827])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0051 : Tree := (.split [o19x6571,o19x6549,o19x6937]
    q19x11f4Part0047 q19x11f4Part0048 q19x11f4Part0049 q19x11f4Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0056 : Tree := (.split
    [o19x6602,o19x5589,o19x5815,o19x5852,o19x5704,o19x6827,o19x5844,o19x5849] q19x11f4Part0052
    q19x11f4Part0053 q19x11f4Part0054 q19x11f4Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0057 : Tree := (.leaf [o19x6571,o19x6549,o19x5815,o19x6937])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0058 : Tree := (.leaf [o19x5622,o19x5660,o19x5589,o19x6747])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0059 : Tree := (.leaf
    [o19x6668,o19x5660,o19x5763,o19x5704,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0060 : Tree := (.leaf [o19x6668,o19x5622,o19x5660,o19x5849])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0061 : Tree := (.split [o19x6751,o19x6662,o19x5673,o19x6827]
    q19x11f4Part0057 q19x11f4Part0058 q19x11f4Part0059 q19x11f4Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0062 : Tree := (.split [o19x6591, o19x6568, o19x6547,
    o19x5561, o19x5659, o19x6590, o19x5687, o19x5727,
   o19x5587, o19x5588, o19x6931, o19x6676, o19x5593, o19x6863, o19x5665, o19x6611, o19x6864,
   o19x6828, o19x6557, o19x5968, o19x6583, o19x5697, o19x6809, o19x5706, o19x6936]
    q19x11f4Part0046 q19x11f4Part0051 q19x11f4Part0056 q19x11f4Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0063 : Tree := (.leaf [o19x5727, o19x5587, o19x6574,
    o19x6931])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0064 : Tree := (.leaf [o19x5656,o19x5562,o19x5900])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0065 : Tree := (.leaf [o19x5687,o19x5727,o19x5587,o19x6931])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0066 : Tree := (.leaf [o19x5656,o19x6671,o19x5737])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0067 : Tree := (.split [o19x6547, o19x5561,
   o19x5659, o19x6590, o19x6549, o19x5609, o19x5624, o19x6676, o19x6932, o19x6828, o19x5599,
   o19x6936] q19x11f4Part0063 q19x11f4Part0064 q19x11f4Part0065 q19x11f4Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0068 : Tree := (.leaf [o19x6547, o19x5659, o19x6590,
    o19x5603, o19x5562, o19x5599, o19x5640])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0069 : Tree := (.leaf [o19x5645,o19x5603,o19x5562,o19x6935])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0070 : Tree := (.leaf
    [o19x5659,o19x6590,o19x6671,o19x5737,o19x5678,o19x5682])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0071 : Tree := (.leaf [o19x6547,o19x5645,o19x5737,o19x5682])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0072 : Tree := (.split [o19x5656, o19x5561, o19x5660,
    o19x6549, o19x5609, o19x5648, o19x5900, o19x6940] q19x11f4Part0068 q19x11f4Part0069
    q19x11f4Part0070 q19x11f4Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0073 : Tree := (.leaf
    [o19x5714,o19x5561,o19x5687,o19x5688,o19x6864])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0074 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0075 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0076 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0078 : Tree := (.split
    [o19x5714,o19x5688,o19x5660,o19x6671,o19x5737,o19x6941,o19x6852] q19x11f4Part0074
    q19x11f4Part0075 q19x11f4Part0076 q19x11f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0079 : Tree := (.split [o19x6591, o19x6568, o19x5622,
    o19x5588, o19x6869, o19x5788, o19x6762, o19x5665,
   o19x5667, o19x5595, o19x6636, o19x6938, o19x5721, o19x6767, o19x6557, o19x6583, o19x6933,
   o19x6559, o19x5891, o19x6809, o19x6939, o19x6922, o19x5868] q19x11f4Part0067 q19x11f4Part0072
    q19x11f4Part0073 q19x11f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0080 : Tree := (.split [o19x5824, o19x6569, o19x6570,
    o19x5605, o19x6651, o19x5584, o19x5563,
    o19x5585, o19x6882, o19x6573, o19x5828, o19x6927, o19x5590, o19x5733, o19x6609, o19x5719,
    o19x5606, o19x6655, o19x5854, o19x6580, o19x5597, o19x6928, o19x6929, o19x6586, o19x6890,
    o19x5747, o19x5637, o19x6894, o19x5602, o19x6665, o19x6930, o19x5581] q19x11f4Part0020
    q19x11f4Part0041 q19x11f4Part0062 q19x11f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0081 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0082 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0083 : Tree := (.leaf [o19x5606])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0084 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0085 : Tree := (.split [o19x5824, o19x5561, o19x6548,
   o19x6551, o19x6921, o19x5569, o19x5906, o19x5571] q19x11f4Part0081 q19x11f4Part0082
    q19x11f4Part0083 q19x11f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0086 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0087 : Tree := (.leaf [o19x5569])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0088 : Tree := (.leaf [o19x5569])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0089 : Tree := (.leaf [o19x5569])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0090 : Tree := (.leaf [o19x6877])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0091 : Tree := (.split
    [o19x5824,o19x5561,o19x6551,o19x5606,o19x6921,o19x6584,o19x5573] q19x11f4Part0087
    q19x11f4Part0088 q19x11f4Part0089 q19x11f4Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0092 : Tree := (.leaf [o19x5719, o19x5573])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0093 : Tree := (.leaf [o19x6719,o19x5573])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0094 : Tree := (.leaf [o19x5719])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0095 : Tree := (.leaf [o19x6671,o19x6719,o19x5719,o19x6794])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0096 : Tree := (.split [o19x5824, o19x6551, o19x5648,
    o19x5900, o19x5904, o19x6921, o19x5906, o19x6877] q19x11f4Part0092 q19x11f4Part0093
    q19x11f4Part0094 q19x11f4Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0097 : Tree := (.split [o19x5605, o19x5603, o19x5562,
    o19x5584,
   o19x5563, o19x6549, o19x6882, o19x6573, o19x5564, o19x5609, o19x6608, o19x6577, o19x6609,
   o19x5595, o19x5951, o19x5789, o19x6928, o19x5952, o19x6942, o19x6933, o19x6614, o19x6934,
   o19x6904, o19x5640, o19x6588, o19x6943, o19x5602] q19x11f4Part0085 q19x11f4Part0086
    q19x11f4Part0091 q19x11f4Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0098 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0099 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0100 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0101 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0102 : Tree := (.leaf [o19x5824,o19x6671])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0103 : Tree := (.leaf [o19x5824,o19x5687,o19x6671,o19x6603])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0104 : Tree := (.split [o19x5562,o19x5900,o19x6785]
    q19x11f4Part0100 q19x11f4Part0101 q19x11f4Part0102 q19x11f4Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0105 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0106 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0107 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0108 : Tree := (.leaf [o19x6604])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0109 : Tree := (.split [o19x5714,o19x5818]
    q19x11f4Part0105 q19x11f4Part0106 q19x11f4Part0107 q19x11f4Part0108)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0110 : Tree := (.split [o19x6788, o19x5657, o19x5603,
    o19x5563, o19x5898, o19x6719, o19x6882, o19x6573,
   o19x5609, o19x5648, o19x6577, o19x6812, o19x6609, o19x6784, o19x6871, o19x5904, o19x6873,
   o19x5831, o19x6921, o19x5825, o19x5789, o19x6938, o19x5736, o19x6944, o19x5646, o19x6934,
   o19x6904, o19x6875, o19x5640, o19x6888, o19x6877, o19x5637] q19x11f4Part0098 q19x11f4Part0099
    q19x11f4Part0104 q19x11f4Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0111 : Tree := (.leaf [o19x5561, o19x5562, o19x6549,
    o19x6679, o19x6584])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0112 : Tree := (.leaf [o19x5562,o19x6549,o19x6921])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0113 : Tree := (.leaf
    [o19x5561,o19x5737,o19x6735,o19x6636,o19x5804,o19x6679,o19x5682])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0114 : Tree := (.leaf
    [o19x5737,o19x6921,o19x6735,o19x5804,o19x6583])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0115 : Tree := (.split [o19x5603, o19x5660, o19x6941,
   o19x6609, o19x5606, o19x5667, o19x5904, o19x6942, o19x6603, o19x6933, o19x6934, o19x5602]
    q19x11f4Part0111 q19x11f4Part0112 q19x11f4Part0113 q19x11f4Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0116 : Tree := (.leaf [o19x5660, o19x6549, o19x5906,
   o19x6943])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0117 : Tree := (.leaf [o19x6719,o19x6785])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0118 : Tree := (.leaf
    [o19x5660,o19x5737,o19x6785,o19x5606,o19x6858])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0119 : Tree := (.leaf [o19x5687,o19x5660,o19x6719,o19x6858])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0120 : Tree := (.split [o19x5603, o19x6609, o19x5904,
    o19x6921, o19x5804, o19x5736, o19x5646, o19x6942,
   o19x6603, o19x6933, o19x6934, o19x6888, o19x5818] q19x11f4Part0116 q19x11f4Part0117
    q19x11f4Part0118 q19x11f4Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0121 : Tree := (.leaf [o19x5603, o19x6941])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0122 : Tree := (.leaf [o19x5603])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0123 : Tree := (.leaf [o19x5706])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0124 : Tree := (.leaf [o19x5623])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0125 : Tree := (.split [o19x5714, o19x5688, o19x5737,
    o19x6609, o19x5667, o19x6735, o19x6858, o19x5804,
   o19x5602, o19x5818] q19x11f4Part0121 q19x11f4Part0122 q19x11f4Part0123 q19x11f4Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0126 : Tree := (.leaf [o19x5714, o19x5688, o19x6609,
    o19x6735,
   o19x5646])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0127 : Tree := (.leaf
    [o19x6609,o19x5736,o19x5646,o19x5712,o19x6933,o19x6888])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0128 : Tree := (.leaf
    [o19x5714,o19x5688,o19x6609,o19x6735,o19x5736])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0129 : Tree := (.leaf
    [o19x5714,o19x6735,o19x5825,o19x5736,o19x5646,o19x5916,o19x6644])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0130 : Tree := (.split [o19x5687, o19x5660, o19x5623,
    o19x6785, o19x5904, o19x6858, o19x5804, o19x5975,
   o19x6603, o19x5697, o19x6795, o19x5818] q19x11f4Part0126 q19x11f4Part0127 q19x11f4Part0128
    q19x11f4Part0129)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0131 : Tree := (.split [o19x5824, o19x5605, o19x6651,
    o19x5563, o19x6671, o19x5898, o19x6882, o19x5828,
   o19x5648, o19x6784, o19x5719, o19x5720, o19x5665, o19x5568, o19x6938, o19x6557, o19x6596,
   o19x5974, o19x6929, o19x6586, o19x6794, o19x6877] q19x11f4Part0115 q19x11f4Part0120
    q19x11f4Part0125 q19x11f4Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0132 : Tree := (.leaf [o19x6929])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0133 : Tree := (.leaf [o19x5714,o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0134 : Tree := (.leaf [o19x5660,o19x5690,o19x6858])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0135 : Tree := (.leaf [o19x5714,o19x5825])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0136 : Tree := (.split [o19x5828, o19x6577, o19x6609,
    o19x6938, o19x6934] q19x11f4Part0132 q19x11f4Part0133 q19x11f4Part0134 q19x11f4Part0135)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0138 : Tree := (.leaf [o19x5830])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0139 : Tree := (.leaf [o19x5747])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0140 : Tree := (.leaf [o19x5747])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0141 : Tree := (.split [o19x5714,o19x6609,o19x5825,o19x6938]
    q19x11f4Part0137 q19x11f4Part0138 q19x11f4Part0139 q19x11f4Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0143 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0144 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0145 : Tree := (.leaf [o19x5714])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0146 : Tree := (.split
    [o19x6613,o19x5660,o19x6938,o19x6858,o19x5747,o19x5916] q19x11f4Part0142 q19x11f4Part0143
    q19x11f4Part0144 q19x11f4Part0145)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0151 : Tree := (.split
    [o19x5714,o19x5825,o19x6858,o19x5747,o19x5916] q19x11f4Part0147 q19x11f4Part0148
    q19x11f4Part0149 q19x11f4Part0150)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0152 : Tree := (.split [o19x5824, o19x5687, o19x5657,
    o19x5563, o19x6671, o19x5898, o19x6719, o19x6882,
   o19x5623, o19x5648, o19x6784, o19x6785, o19x5901, o19x5720, o19x5904, o19x6921, o19x5568,
   o19x6945, o19x5975, o19x5736, o19x5646, o19x6603, o19x5974, o19x6586, o19x6875, o19x6888,
   o19x5818] q19x11f4Part0136 q19x11f4Part0141 q19x11f4Part0146 q19x11f4Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0153 : Tree := (.split [o19x6591, o19x5656, o19x5645,
    o19x5622, o19x5585, o19x6750, o19x6927, o19x5624,
   o19x6869, o19x5788, o19x6901, o19x5591, o19x5959, o19x6798, o19x6887, o19x5854, o19x5903,
   o19x5981, o19x6553, o19x6874, o19x6556, o19x5966, o19x5598, o19x6935, o19x5572, o19x5698,
   o19x5971, o19x6890, o19x6879, o19x6894] q19x11f4Part0097 q19x11f4Part0110 q19x11f4Part0131
    q19x11f4Part0152)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0154 : Tree := (.leaf [o19x6602, o19x6821, o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0155 : Tree := (.leaf
    [o19x6668,o19x6602,o19x5828,o19x6821,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0156 : Tree := (.leaf [o19x6602,o19x6626,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0157 : Tree := (.leaf [o19x6668,o19x5828,o19x6872])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0158 : Tree := (.split [o19x5587, o19x6863, o19x5763,
    o19x6580,
   o19x6864, o19x5597, o19x6829, o19x5637] q19x11f4Part0154 q19x11f4Part0155 q19x11f4Part0156
    q19x11f4Part0157)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0159 : Tree := (.leaf [o19x6882, o19x6821, o19x5763])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0160 : Tree := (.leaf [o19x5714,o19x5622])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0161 : Tree := (.leaf [o19x6821,o19x5763])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0162 : Tree := (.leaf [o19x5714,o19x5622])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0163 : Tree := (.split [o19x5716, o19x5828, o19x6884,
    o19x6863, o19x6872, o19x6864, o19x6951, o19x6829,
   o19x5637] q19x11f4Part0159 q19x11f4Part0160 q19x11f4Part0161 q19x11f4Part0162)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0164 : Tree := (.leaf [o19x6806, o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0165 : Tree := (.leaf [o19x6884])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0166 : Tree := (.leaf [o19x6668,o19x6806,o19x5844])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0167 : Tree := (.leaf [o19x6821,o19x6884,o19x5675])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0168 : Tree := (.split [o19x6626, o19x6627, o19x6863,
    o19x6872, o19x6864, o19x6829, o19x6952, o19x5637] q19x11f4Part0164 q19x11f4Part0165
    q19x11f4Part0166 q19x11f4Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0169 : Tree := (.leaf [o19x6864, o19x5637])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0170 : Tree := (.leaf [o19x5714,o19x5622])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0171 : Tree := (.leaf [o19x6627,o19x6630,o19x6864])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0172 : Tree := (.leaf [o19x5714,o19x5622])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0173 : Tree := (.split [o19x5716, o19x5828, o19x6821,
    o19x6884, o19x6629, o19x5763, o19x5804, o19x5695,
   o19x5675] q19x11f4Part0169 q19x11f4Part0170 q19x11f4Part0171 q19x11f4Part0172)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0174 : Tree := (.split [o19x6591, o19x5824,
   o19x6568, o19x6547, o19x5561, o19x6590, o19x6650, o19x5584, o19x6572, o19x6573, o19x5851,
   o19x6656, o19x5651, o19x6751, o19x5704, o19x5598, o19x6949, o19x6586, o19x6662, o19x5673,
   o19x6825, o19x5706, o19x6950, o19x5849] q19x11f4Part0158 q19x11f4Part0163 q19x11f4Part0168
    q19x11f4Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0175 : Tree := (.leaf [o19x5561, o19x6882])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0176 : Tree := (.leaf
    [o19x6803,o19x6671,o19x6882,o19x5597,o19x5804])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0177 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0178 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0179 : Tree := (.leaf [o19x5561])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0180 : Tree := (.leaf [o19x6671])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0181 : Tree := (.split [o19x5691,o19x6751,o19x5804,o19x5694]
    q19x11f4Part0177 q19x11f4Part0178 q19x11f4Part0179 q19x11f4Part0180)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0182 : Tree := (.leaf
    [o19x6671,o19x5691,o19x6751,o19x5804,o19x5812])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0183 : Tree := (.split [o19x5714, o19x6591, o19x5824,
    o19x6568, o19x5622, o19x5584, o19x6573, o19x6927,
   o19x5625, o19x5627, o19x6872, o19x6951, o19x6858, o19x6949] q19x11f4Part0175 q19x11f4Part0176
    q19x11f4Part0181 q19x11f4Part0182)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0184 : Tree := (.leaf [o19x5824, o19x5666, o19x5651,
   o19x6645])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0185 : Tree := (.leaf [o19x5824,o19x5666,o19x5651])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0186 : Tree := (.leaf [o19x5824,o19x5666,o19x6645])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0187 : Tree := (.leaf [o19x5666,o19x6872,o19x6659,o19x6645])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0188 : Tree := (.split [o19x6568, o19x5561, o19x6572,
    o19x6884, o19x6654] q19x11f4Part0184 q19x11f4Part0185 q19x11f4Part0186 q19x11f4Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0189 : Tree := (.leaf [o19x5714,o19x6568,o19x6884,o19x5666])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0190 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0191 : Tree := (.leaf [o19x6572])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0192 : Tree := (.leaf [o19x5702])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0193 : Tree := (.leaf [o19x5715])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0194 : Tree := (.split
    [o19x5561,o19x6669,o19x6884,o19x5666,o19x6659,o19x6645] q19x11f4Part0190 q19x11f4Part0191
    q19x11f4Part0192 q19x11f4Part0193)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0195 : Tree := (.leaf
    [o19x5714,o19x6669,o19x6711,o19x6884,o19x6654])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0196 : Tree := (.split [o19x6591, o19x6668, o19x6547,
    o19x6590, o19x6650, o19x6626, o19x5584, o19x6627,
   o19x6628, o19x5716, o19x6821, o19x5690, o19x5691, o19x5593, o19x6629, o19x5663, o19x5664,
   o19x6656, o19x6630, o19x5693, o19x6631, o19x6657, o19x5669, o19x6635, o19x5978, o19x5804,
   o19x6637, o19x5694, o19x5695, o19x6824, o19x5675, o19x5700, o19x5706, o19x5977]
    q19x11f4Part0188 q19x11f4Part0189 q19x11f4Part0194 q19x11f4Part0195)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0197 : Tree := (.leaf [o19x6591, o19x6568, o19x6650,
    o19x5669, o19x6809])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0198 : Tree := (.leaf [o19x6568,o19x6692])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0199 : Tree := (.leaf [o19x6568,o19x6927])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0200 : Tree := (.leaf [o19x6568,o19x6692])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0201 : Tree := (.leaf [o19x6692])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0202 : Tree := (.split [o19x6591,o19x5824]
    q19x11f4Part0198 q19x11f4Part0199 q19x11f4Part0200 q19x11f4Part0201)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0203 : Tree := (.leaf [o19x6591,o19x6650,o19x6627,o19x5694])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0204 : Tree := (.leaf [o19x6591,
   o19x5694])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0205 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0206 : Tree := (.leaf [o19x5708,o19x5694])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0207 : Tree := (.leaf [o19x5708])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0208 : Tree := (.split [o19x6688, o19x5824, o19x5702,
    o19x6626, o19x6671, o19x6627, o19x6692] q19x11f4Part0204 q19x11f4Part0205 q19x11f4Part0206
    q19x11f4Part0207)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0209 : Tree := (.split [o19x5714, o19x5622, o19x6590,
    o19x6669, o19x5662, o19x6628, o19x6711, o19x6884,
   o19x6747, o19x5690, o19x6784, o19x5691, o19x6771, o19x6629, o19x5663, o19x6798, o19x6953,
   o19x6630, o19x5666, o19x6751, o19x6632, o19x6872, o19x6657, o19x5670, o19x6635, o19x6954,
   o19x5804, o19x6013, o19x5736, o19x6925, o19x6876, o19x5977, o19x5683, o19x6702, o19x5820]
    q19x11f4Part0197 q19x11f4Part0202 q19x11f4Part0203 q19x11f4Part0208)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0210 : Tree := (.split [o19x5659, o19x5687, o19x5605,
    o19x5688, o19x6651, o19x5660, o19x6713, o19x6575,
   o19x6762, o19x6655, o19x5665, o19x5667, o19x6852, o19x5722, o19x6735, o19x6938, o19x5696,
   o19x6557, o19x6660, o19x5712, o19x6661, o19x6583, o19x5697, o19x5698, o19x6946, o19x5973,
   o19x6947, o19x6827, o19x6826, o19x6674, o19x5855, o19x5893, o19x5636, o19x6640, o19x5747,
   o19x5602, o19x5868, o19x5970, o19x6649, o19x6948, o19x5834] q19x11f4Part0174 q19x11f4Part0183
    q19x11f4Part0196 q19x11f4Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0211 : Tree := (.leaf [o19x6609,
   o19x5722])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0212 : Tree := (.leaf [o19x6749,o19x5916])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0213 : Tree := (.leaf [o19x6777,o19x5722])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0214 : Tree := (.leaf [o19x6749,o19x6777,o19x5722])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0215 : Tree := (.split [o19x6591, o19x5688, o19x5584,
    o19x6874, o19x6938, o19x6557] q19x11f4Part0211 q19x11f4Part0212 q19x11f4Part0213
    q19x11f4Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0216 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0217 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0218 : Tree := (.leaf [o19x5722])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0219 : Tree := (.leaf [o19x6688])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0220 : Tree := (.split
    [o19x6591,o19x5688,o19x6749,o19x5959,o19x5981,o19x6874,o19x5916] q19x11f4Part0216
    q19x11f4Part0217 q19x11f4Part0218 q19x11f4Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0221 : Tree := (.leaf [o19x5584])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0222 : Tree := (.leaf [o19x5959])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0225 : Tree := (.split
    [o19x6591,o19x6688,o19x5688,o19x5691,o19x6777,o19x6752] q19x11f4Part0221 q19x11f4Part0222
    q19x11f4Part0223 q19x11f4Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0226 : Tree := (.leaf [o19x6591, o19x5959])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0227 : Tree := (.leaf [o19x6591,o19x5959])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0228 : Tree := (.leaf [o19x6591])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0229 : Tree := (.leaf [o19x6724,o19x5778])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0230 : Tree := (.split [o19x6688, o19x5688, o19x6749,
    o19x6955, o19x5821, o19x6629, o19x6887, o19x6655,
   o19x6777, o19x6787, o19x5722, o19x5699, o19x5633] q19x11f4Part0226 q19x11f4Part0227
    q19x11f4Part0228 q19x11f4Part0229)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0231 : Tree := (.split [o19x5605,
   o19x5660, o19x6803, o19x6681, o19x6882, o19x6884, o19x6575, o19x5625, o19x5854, o19x5627,
   o19x5903, o19x5568, o19x6735, o19x5966, o19x5636, o19x6640, o19x6563, o19x6644, o19x5833]
    q19x11f4Part0215 q19x11f4Part0220 q19x11f4Part0225 q19x11f4Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0232 : Tree := (.leaf [o19x6591, o19x6719, o19x6927])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0233 : Tree := (.leaf [o19x6591,o19x6719,o19x6927])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0234 : Tree := (.leaf [o19x6591,o19x6927,o19x6676])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0235 : Tree := (.leaf [o19x6719,o19x6628])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0236 : Tree := (.split [o19x6883, o19x5614, o19x6921,
    o19x5743,
   o19x6944, o19x5633] q19x11f4Part0232 q19x11f4Part0233 q19x11f4Part0234 q19x11f4Part0235)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0237 : Tree := (.leaf [o19x6927])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0238 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0239 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0241 : Tree := (.split
    [o19x6719,o19x6883,o19x6618,o19x6868,o19x5650,o19x6921,o19x6944] q19x11f4Part0237
    q19x11f4Part0238 q19x11f4Part0239 q19x11f4Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0242 : Tree := (.leaf [o19x5959,
   o19x6777, o19x5636, o19x5633])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0243 : Tree := (.leaf [o19x6883,o19x5633])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0244 : Tree := (.leaf [o19x5821,o19x6752,o19x5633])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0245 : Tree := (.leaf [o19x6883,o19x6777,o19x5722])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0246 : Tree := (.split [o19x5715, o19x6628, o19x6676,
    o19x6655, o19x5699, o19x5754, o19x5826] q19x11f4Part0242 q19x11f4Part0243 q19x11f4Part0244
    q19x11f4Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0248 : Tree := (.leaf [o19x6618,o19x6868])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0251 : Tree := (.split
    [o19x5715,o19x6719,o19x6628,o19x6883,o19x6655,o19x6921,o19x5699,o19x5754] q19x11f4Part0247
    q19x11f4Part0248 q19x11f4Part0249 q19x11f4Part0250)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0252 : Tree := (.split [o19x6688, o19x6788, o19x5657,
    o19x5660, o19x6803, o19x6882, o19x6749, o19x6724,
   o19x5625, o19x5901, o19x6887, o19x5854, o19x6787, o19x5627, o19x5568, o19x6874, o19x5778,
   o19x5966, o19x6640, o19x5916, o19x6880] q19x11f4Part0236 q19x11f4Part0241 q19x11f4Part0246
    q19x11f4Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0253 : Tree := (.leaf [o19x6591, o19x6635])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0254 : Tree := (.leaf [o19x6591,o19x6803])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0255 : Tree := (.leaf [o19x6591,o19x6635])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0256 : Tree := (.leaf [o19x6786])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0257 : Tree := (.split [o19x6575, o19x6760,
   o19x5663, o19x5666, o19x5568, o19x5636, o19x6563, o19x6649] q19x11f4Part0253 q19x11f4Part0254
    q19x11f4Part0255 q19x11f4Part0256)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0258 : Tree := (.leaf [o19x6760,o19x5966,o19x6649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0259 : Tree := (.leaf [o19x5715,o19x6724,o19x5966])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0260 : Tree := (.leaf [o19x6760,o19x5666,o19x6649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0261 : Tree := (.leaf [o19x5715,o19x6724,o19x6649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0262 : Tree := (.split
    [o19x6803,o19x6749,o19x6787,o19x5568,o19x5636] q19x11f4Part0258 q19x11f4Part0259
    q19x11f4Part0260 q19x11f4Part0261)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0263 : Tree := (.leaf [o19x5659, o19x5662, o19x6575,
    o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0264 : Tree := (.leaf [o19x6786,o19x6575,o19x6787,o19x5568])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0265 : Tree := (.leaf [o19x5659,o19x6627,o19x5662])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0266 : Tree := (.leaf [o19x6627,o19x6787,o19x5754])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0267 : Tree := (.split [o19x6760, o19x6771, o19x5663,
    o19x5666, o19x6635, o19x5857, o19x5636, o19x6649] q19x11f4Part0263 q19x11f4Part0264
    q19x11f4Part0265 q19x11f4Part0266)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0268 : Tree := (.leaf [o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0269 : Tree := (.leaf [o19x6724,o19x5729,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0270 : Tree := (.leaf [o19x5729,o19x5636])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0271 : Tree := (.leaf [o19x5729])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0272 : Tree := (.split [o19x6786, o19x6760, o19x6787,
    o19x5666, o19x6635, o19x5568, o19x5754, o19x6649] q19x11f4Part0268 q19x11f4Part0269
    q19x11f4Part0270 q19x11f4Part0271)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0273 : Tree := (.split [o19x6688, o19x6590, o19x6788,
    o19x5688, o19x5660, o19x6669, o19x6628, o19x6884,
   o19x6682, o19x5821, o19x6683, o19x5691, o19x6629, o19x5766, o19x6655, o19x6777, o19x6752,
   o19x5913, o19x6640, o19x5977, o19x6702, o19x5833, o19x5820] q19x11f4Part0257 q19x11f4Part0262
    q19x11f4Part0267 q19x11f4Part0272)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0274 : Tree := (.leaf [o19x5821, o19x6887, o19x6880])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0275 : Tree := (.leaf [o19x5901,o19x5729])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0276 : Tree := (.leaf [o19x5688,o19x5821,o19x5729,o19x5977])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0277 : Tree := (.leaf [o19x5821,o19x5901,o19x5729,o19x5977])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0278 : Tree := (.split [o19x6777, o19x6752,
   o19x5778, o19x5966, o19x6640, o19x5820] q19x11f4Part0274 q19x11f4Part0275 q19x11f4Part0276
    q19x11f4Part0277)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0279 : Tree := (.leaf [o19x6883,
   o19x6777, o19x6752, o19x6640, o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0280 : Tree := (.leaf [o19x6883,o19x6874,o19x6640,o19x5764])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0281 : Tree := (.leaf [o19x6752,o19x6640,o19x5764,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0282 : Tree := (.leaf
    [o19x6883,o19x6752,o19x5764,o19x5960,o19x5820])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0283 : Tree := (.split [o19x6719, o19x5901, o19x5949,
    o19x6887, o19x5729, o19x5778, o19x5826] q19x11f4Part0279 q19x11f4Part0280 q19x11f4Part0281
    q19x11f4Part0282)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0284 : Tree := (.leaf [o19x5688,
   o19x6640, o19x6800])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0285 : Tree := (.leaf [o19x5778,o19x6734,o19x6640,o19x6800])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0286 : Tree := (.leaf [o19x5688,o19x6760,o19x6640,o19x6649])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0287 : Tree := (.leaf [o19x5778,o19x6734,o19x5764,o19x6800])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0288 : Tree := (.split [o19x5821, o19x5729, o19x6777,
    o19x6752, o19x5977, o19x5833, o19x5820] q19x11f4Part0284 q19x11f4Part0285 q19x11f4Part0286
    q19x11f4Part0287)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0289 : Tree := (.leaf [o19x5821])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0290 : Tree := (.leaf [o19x6719])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0291 : Tree := (.leaf [o19x6720,o19x5821,o19x6790])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0292 : Tree := (.leaf [o19x6684,o19x6719,o19x6720])
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0293 : Tree := (.split [o19x5901, o19x5949, o19x5729,
    o19x6777, o19x6752, o19x5778, o19x5977, o19x5764,
   o19x5826, o19x5820] q19x11f4Part0289 q19x11f4Part0290 q19x11f4Part0291 q19x11f4Part0292)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0294 : Tree := (.split [o19x6688, o19x6590, o19x6788,
    o19x5657, o19x5715, o19x5768, o19x6697, o19x6628,
   o19x6749, o19x6786, o19x6884, o19x6676, o19x5691, o19x6724, o19x5829, o19x6655, o19x6787,
   o19x5815, o19x5627, o19x5568, o19x5916, o19x5754, o19x6956] q19x11f4Part0278 q19x11f4Part0283
    q19x11f4Part0288 q19x11f4Part0293)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0295 : Tree := (.split [o19x5714, o19x5824, o19x5622,
    o19x6569, o19x6570, o19x5687, o19x6671, o19x5898,
   o19x5899, o19x5591, o19x6784, o19x6748, o19x6785, o19x6798, o19x6953, o19x5720, o19x6630,
   o19x6954, o19x5825, o19x6858, o19x5804, o19x5975, o19x5736, o19x5695, o19x5696, o19x5747,
   o19x6894, o19x5748, o19x5707, o19x5979, o19x6693, o19x5818, o19x5923] q19x11f4Part0231
    q19x11f4Part0252 q19x11f4Part0273 q19x11f4Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x11f4Part0296 : Tree := (.split [] q19x11f4Part0080
    q19x11f4Part0153 q19x11f4Part0210 q19x11f4Part0295)

/-- Generated certificate tree. -/
noncomputable def q19x11f4 : Tree := q19x11f4Part0296
theorem okq19x11f4 : (covered 19 dirs19 (5, 3, 3) (0, 0, 1) (1, 1, 0) q19x11f4 |||
  (sunMask% [
      "2z13/7040000006z13/1080c0000004z13/4z61/208z14/2z62/102z58/3z39/2004z47/280002",
      "z47/az303/84z74/a6028z12/80a000000802008000400010080000008000000010000002z73/2",
      "4020c1z93/1082z34/8z64/400000002z11/4z275/104z21/483z21/41z20/2000080002z34/4z",
      "75/12400000010000002z13/48z32/8z94/8z124/28z20/82z24/8z102/a02000000004z35/23z",
      "13/400001a0821000100100000008z14/1z140/202z275/1a4000000000404z952/c4883122089",
      "1z13/441000000208z64/6308z22/40208z112/98az24/18a00000a28002z190/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
