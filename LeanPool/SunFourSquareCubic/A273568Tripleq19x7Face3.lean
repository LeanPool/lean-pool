/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x7 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x7f3` for the tripleq19x7face3 case. -/
noncomputable def q19x7f3_part_0000 : Tree := (.leaf [o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0002 : Tree := (.leaf [o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0003 : Tree := (.leaf [o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0004 : Tree := (.split [o19x818, o19x5214, o19x5212,
    o19x5236, o19x5464] q19x7f3_part_0000 q19x7f3_part_0001 q19x7f3_part_0002 q19x7f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0005 : Tree := (.leaf [o19x762,o19x5236,o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0006 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0007 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0008 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0010 : Tree := (.split [o19x935,o19x5212] q19x7f3_part_0006
    q19x7f3_part_0007 q19x7f3_part_0008 q19x7f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0011 : Tree := (.leaf [o19x5264,o19x818,o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0012 : Tree := (.leaf [o19x935,o19x818])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0013 : Tree := (.leaf [o19x5264,o19x935])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0014 : Tree := (.leaf [o19x818,o19x1405])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0015 : Tree := (.split [o19x5218,o19x1061,o19x5212]
    q19x7f3_part_0011 q19x7f3_part_0012 q19x7f3_part_0013 q19x7f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0016 : Tree := (.split [o19x969, o19x5189, o19x876, o19x5238,
    o19x5134, o19x5135, o19x5462,
    o19x1090, o19x5221, o19x851, o19x5182, o19x1064, o19x1048, o19x5142, o19x5217, o19x1051,
    o19x5205, o19x1581, o19x5463, o19x1053, o19x5197, o19x928, o19x1056, o19x1544] q19x7f3_part_0004
    q19x7f3_part_0005 q19x7f3_part_0010 q19x7f3_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0020 : Tree := (.leaf [o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0021 : Tree := (.split [o19x5189, o19x762, o19x894, o19x5193]
    q19x7f3_part_0017 q19x7f3_part_0018 q19x7f3_part_0019 q19x7f3_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0022 : Tree := (.leaf
    [o19x762,o19x894,o19x768,o19x1302,o19x5470])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0023 : Tree := (.leaf [o19x768])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0024 : Tree := (.leaf [o19x768])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0027 : Tree := (.split [o19x762,o19x894,o19x1302,o19x5470]
    q19x7f3_part_0023 q19x7f3_part_0024 q19x7f3_part_0025 q19x7f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0028 : Tree := (.leaf [o19x5193])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0029 : Tree := (.leaf [o19x894,o19x5193])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0032 : Tree := (.split [o19x5189,o19x1235,o19x5197,o19x1544]
    q19x7f3_part_0028 q19x7f3_part_0029 q19x7f3_part_0030 q19x7f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0033 : Tree := (.split [o19x5218, o19x1102, o19x5135,
    o19x766, o19x851, o19x5214, o19x5182, o19x5466, o19x5222,
   o19x1064, o19x5467, o19x958, o19x5119, o19x5212, o19x5236, o19x5468, o19x5410, o19x5228,
   o19x5469, o19x5465, o19x1053, o19x1100] q19x7f3_part_0021 q19x7f3_part_0022 q19x7f3_part_0027
    q19x7f3_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0034 : Tree := (.leaf [o19x5463])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0035 : Tree := (.leaf [o19x1053])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0036 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0037 : Tree := (.leaf [o19x5205,o19x1053])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0038 : Tree := (.split [o19x5189,
   o19x5238, o19x5135, o19x851, o19x958, o19x5119, o19x5473] q19x7f3_part_0034 q19x7f3_part_0035
    q19x7f3_part_0036 q19x7f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0039 : Tree := (.leaf [o19x5189,o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0040 : Tree := (.leaf [o19x762,o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0041 : Tree := (.leaf [o19x5189,o19x5319,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0042 : Tree := (.leaf [o19x5189,o19x5319,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0043 : Tree := (.split
    [o19x5135,o19x766,o19x5467,o19x958,o19x5119,o19x5474] q19x7f3_part_0039 q19x7f3_part_0040
    q19x7f3_part_0041 q19x7f3_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0045 : Tree := (.leaf [o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0048 : Tree := (.split
    [o19x5189,o19x5319,o19x766,o19x5336,o19x1596,o19x958] q19x7f3_part_0044 q19x7f3_part_0045
    q19x7f3_part_0046 q19x7f3_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0049 : Tree := (.leaf [o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0052 : Tree := (.leaf [o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0053 : Tree := (.split
    [o19x5189,o19x5238,o19x5319,o19x1395,o19x5336,o19x1596,o19x5474] q19x7f3_part_0049
    q19x7f3_part_0050 q19x7f3_part_0051 q19x7f3_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0054 : Tree := (.split [o19x5218, o19x969, o19x935, o19x1235,
    o19x1239, o19x1635, o19x5471, o19x1114, o19x1198,
   o19x5472, o19x1064, o19x1302, o19x5293, o19x5294, o19x5235, o19x1351] q19x7f3_part_0038
    q19x7f3_part_0043 q19x7f3_part_0048 q19x7f3_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0055 : Tree := (.leaf [o19x5113, o19x5264, o19x1270,
    o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0056 : Tree := (.leaf [o19x5264,o19x5462,o19x1051])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0057 : Tree := (.leaf [o19x5462])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0058 : Tree := (.leaf [o19x1395,o19x5462,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0059 : Tree := (.leaf [o19x5264,o19x5462,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0060 : Tree := (.split [o19x5197] q19x7f3_part_0056
    q19x7f3_part_0057 q19x7f3_part_0058 q19x7f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0061 : Tree := (.leaf [o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0064 : Tree := (.leaf [o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0065 : Tree := (.split [o19x5264,o19x1287,o19x1270,o19x1545]
    q19x7f3_part_0061 q19x7f3_part_0062 q19x7f3_part_0063 q19x7f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0066 : Tree := (.leaf [o19x5113,o19x5264,o19x1270,o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0067 : Tree := (.split [o19x5218, o19x969, o19x5189,
    o19x5238, o19x1235, o19x1405, o19x5221, o19x1635,
   o19x5475, o19x1064, o19x5160, o19x5205, o19x5293, o19x5476, o19x1053, o19x5294, o19x1544]
    q19x7f3_part_0055 q19x7f3_part_0060 q19x7f3_part_0065 q19x7f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0068 : Tree := (.split [o19x967, o19x5203, o19x5210,
    o19x5315, o19x933, o19x1397, o19x5219,
    o19x1074, o19x5455, o19x5456, o19x1289, o19x1080, o19x5211, o19x5398, o19x5223, o19x1065,
    o19x5215, o19x1283, o19x5170, o19x902, o19x5457, o19x1567, o19x5389, o19x907, o19x1244,
    o19x1526, o19x5397, o19x5458, o19x5405, o19x5459, o19x950, o19x5460, o19x5461, o19x802,
    o19x1535] q19x7f3_part_0016 q19x7f3_part_0033 q19x7f3_part_0054 q19x7f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0069 : Tree := (.leaf [o19x967, o19x762, o19x888, o19x5213,
    o19x5135,
   o19x766, o19x1235, o19x1397, o19x971, o19x5219, o19x894, o19x5455, o19x961, o19x1592,
   o19x1064, o19x5467, o19x780, o19x5119, o19x5470, o19x1244, o19x871, o19x1535])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0070 : Tree := (.leaf [o19x1018,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0071 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0072 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0073 : Tree := (.leaf [o19x5181])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0074 : Tree := (.leaf [o19x5181])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0077 : Tree := (.split [o19x844,o19x1016] q19x7f3_part_0073
    q19x7f3_part_0074 q19x7f3_part_0075 q19x7f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0078 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0079 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0080 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0081 : Tree := (.leaf [o19x5489])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0082 : Tree := (.split [o19x967,o19x5367] q19x7f3_part_0078
    q19x7f3_part_0079 q19x7f3_part_0080 q19x7f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0083 : Tree := (.split [o19x1007, o19x762, o19x1387,
    o19x1388, o19x5213, o19x5319, o19x1395, o19x5351,
   o19x1238, o19x5455, o19x961, o19x948, o19x5486, o19x5355, o19x1285, o19x5374, o19x1636,
   o19x1390, o19x1222, o19x1552, o19x1265, o19x5487, o19x5488] q19x7f3_part_0071 q19x7f3_part_0072
    q19x7f3_part_0077 q19x7f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0084 : Tree := (.leaf [o19x762, o19x766, o19x894, o19x5456,
    o19x5211, o19x1064, o19x5467, o19x907])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0085 : Tree := (.leaf
    [o19x844,o19x762,o19x766,o19x894,o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0086 : Tree := (.leaf [o19x762,o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0087 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0088 : Tree := (.leaf [o19x1191,o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0089 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0090 : Tree := (.split
    [o19x1279,o19x894,o19x961,o19x5336,o19x5472,o19x5491,o19x5356] q19x7f3_part_0086
    q19x7f3_part_0087 q19x7f3_part_0088 q19x7f3_part_0089)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0091 : Tree := (.leaf [o19x5189,
   o19x766, o19x5211, o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0092 : Tree := (.leaf [o19x766,o19x894,o19x5211,o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0093 : Tree := (.leaf [o19x5189,o19x1281])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0094 : Tree := (.leaf [o19x5189,o19x766,o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0095 : Tree := (.split [o19x1279, o19x5336, o19x5472,
    o19x5491, o19x5215, o19x5356, o19x907] q19x7f3_part_0091 q19x7f3_part_0092 q19x7f3_part_0093
    q19x7f3_part_0094)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0096 : Tree := (.split [o19x967, o19x5315, o19x5213,
    o19x5319, o19x1395, o19x1235, o19x1397, o19x5219,
   o19x5455, o19x1635, o19x1592, o19x1222, o19x5170, o19x1244, o19x5490, o19x1012] q19x7f3_part_0084
    q19x7f3_part_0085 q19x7f3_part_0090 q19x7f3_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0097 : Tree := (.split [o19x5218, o19x969, o19x935, o19x5477,
    o19x1289, o19x5478, o19x1104, o19x5479, o19x5335,
   o19x5466, o19x1092, o19x939, o19x1302, o19x1065, o19x958, o19x5480, o19x5481, o19x5177,
   o19x1623, o19x5469, o19x5482, o19x5474, o19x965, o19x5196, o19x1056, o19x1351, o19x5483,
   o19x5484, o19x5328, o19x5485, o19x5226] q19x7f3_part_0069 q19x7f3_part_0070 q19x7f3_part_0083
    q19x7f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0102 : Tree := (.split [o19x5218, o19x5189, o19x1592]
    q19x7f3_part_0098 q19x7f3_part_0099 q19x7f3_part_0100 q19x7f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0103 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0104 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0105 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0106 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0107 : Tree := (.split [o19x5218,o19x5227,o19x5374,o19x1592]
    q19x7f3_part_0103 q19x7f3_part_0104 q19x7f3_part_0105 q19x7f3_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0108 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0109 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0110 : Tree := (.leaf [o19x5353])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0111 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0112 : Tree := (.split [o19x1120, o19x5227, o19x1275,
    o19x5248, o19x5359, o19x5494, o19x5253, o19x5259,
   o19x5367] q19x7f3_part_0108 q19x7f3_part_0109 q19x7f3_part_0110 q19x7f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0113 : Tree := (.leaf [o19x1592,o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0114 : Tree := (.leaf [o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0115 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0116 : Tree := (.leaf [o19x5238,o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0117 : Tree := (.split [o19x5218,o19x5189] q19x7f3_part_0113
    q19x7f3_part_0114 q19x7f3_part_0115 q19x7f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0118 : Tree := (.split [o19x967, o19x969, o19x935, o19x5213,
    o19x1235, o19x1397, o19x5219, o19x5234,
   o19x5305, o19x5455, o19x1239, o19x1080, o19x5479, o19x5472, o19x939, o19x1596, o19x5356,
   o19x5322, o19x5493, o19x5474] q19x7f3_part_0102 q19x7f3_part_0107 q19x7f3_part_0112
    q19x7f3_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0119 : Tree := (.leaf [o19x5218, o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0120 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0121 : Tree := (.leaf [o19x967,o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0122 : Tree := (.leaf [o19x5218,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0123 : Tree := (.split [o19x5168, o19x876,
   o19x5219, o19x948, o19x1239, o19x1596, o19x1065] q19x7f3_part_0119 q19x7f3_part_0120
    q19x7f3_part_0121 q19x7f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0124 : Tree := (.leaf [o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0125 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0127 : Tree := (.leaf [o19x967,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0128 : Tree := (.split [o19x5168,o19x1220,o19x876,o19x948]
    q19x7f3_part_0124 q19x7f3_part_0125 q19x7f3_part_0126 q19x7f3_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0129 : Tree := (.leaf [o19x5219,o19x1539])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0131 : Tree := (.leaf [o19x5238,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0132 : Tree := (.leaf [o19x5238,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0133 : Tree := (.split [o19x967,o19x1296,o19x1220,o19x1596]
    q19x7f3_part_0129 q19x7f3_part_0130 q19x7f3_part_0131 q19x7f3_part_0132)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0134 : Tree := (.leaf [o19x5168,o19x876])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0135 : Tree := (.leaf [o19x5168,o19x1220,o19x876])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0136 : Tree := (.leaf [o19x5168,o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0137 : Tree := (.leaf [o19x5238,o19x1124])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0138 : Tree := (.split
    [o19x967,o19x5219,o19x1239,o19x1596,o19x1539,o19x1096] q19x7f3_part_0134 q19x7f3_part_0135
    q19x7f3_part_0136 q19x7f3_part_0137)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0139 : Tree := (.split [o19x969, o19x1120, o19x1387,
    o19x5227, o19x935, o19x5213, o19x1275, o19x936, o19x1288,
   o19x1282, o19x1238, o19x5455, o19x1016, o19x5374, o19x1130, o19x1390, o19x939, o19x5322,
   o19x5333, o19x5469, o19x5386, o19x5474, o19x5487, o19x5490] q19x7f3_part_0123 q19x7f3_part_0128
    q19x7f3_part_0133 q19x7f3_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0144 : Tree := (.split [o19x5213, o19x936, o19x1124]
    q19x7f3_part_0140 q19x7f3_part_0141 q19x7f3_part_0142 q19x7f3_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0147 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0149 : Tree := (.split [o19x1296,o19x1102,o19x936]
    q19x7f3_part_0145 q19x7f3_part_0146 q19x7f3_part_0147 q19x7f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0151 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0152 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0153 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0154 : Tree := (.split [o19x1296,o19x936,o19x1124]
    q19x7f3_part_0150 q19x7f3_part_0151 q19x7f3_part_0152 q19x7f3_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0155 : Tree := (.leaf [o19x936,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0156 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0157 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0158 : Tree := (.leaf [o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0159 : Tree := (.split [o19x1192,o19x1124] q19x7f3_part_0155
    q19x7f3_part_0156 q19x7f3_part_0157 q19x7f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0160 : Tree := (.split [o19x967, o19x5239, o19x1220,
    o19x1120, o19x5238, o19x5227, o19x1275, o19x5346,
   o19x1235, o19x1397, o19x5219, o19x1288, o19x1282, o19x1238, o19x5374, o19x1332, o19x5399,
   o19x1596, o19x5285, o19x5297, o19x5342, o19x1294] q19x7f3_part_0144 q19x7f3_part_0149
    q19x7f3_part_0154 q19x7f3_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0161 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0162 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0164 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0165 : Tree := (.split [o19x1102, o19x933, o19x5346,
    o19x5282, o19x5274, o19x5359] q19x7f3_part_0161 q19x7f3_part_0162 q19x7f3_part_0163
    q19x7f3_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0166 : Tree := (.leaf [o19x935,o19x5282,o19x5494])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0167 : Tree := (.leaf [o19x935,o19x5494])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0168 : Tree := (.leaf [o19x1192])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0169 : Tree := (.leaf [o19x1192,o19x5274])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0170 : Tree := (.split [o19x1102,o19x5213,o19x5346,o19x5359]
    q19x7f3_part_0166 q19x7f3_part_0167 q19x7f3_part_0168 q19x7f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0172 : Tree := (.leaf [o19x5213])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0175 : Tree := (.split
    [o19x1102,o19x1192,o19x5346,o19x5274,o19x5359] q19x7f3_part_0171 q19x7f3_part_0172
    q19x7f3_part_0173 q19x7f3_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0176 : Tree := (.leaf
    [o19x1102,o19x5315,o19x5234,o19x1405,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0177 : Tree := (.leaf [o19x1102,o19x5346,o19x5234,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0178 : Tree := (.leaf [o19x1102,o19x5359,o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0179 : Tree := (.leaf [o19x5281,o19x5332,o19x1370])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0180 : Tree := (.split [o19x1192,o19x5274] q19x7f3_part_0176
    q19x7f3_part_0177 q19x7f3_part_0178 q19x7f3_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0181 : Tree := (.split [o19x967, o19x5239, o19x1120,
    o19x5238, o19x5227, o19x1275, o19x5265, o19x1235,
   o19x1397, o19x1124, o19x1239, o19x5353, o19x1063, o19x5399, o19x5401, o19x1596, o19x5248,
   o19x5403, o19x5356, o19x5322, o19x1402, o19x5257, o19x5342, o19x1155, o19x5474, o19x5402,
   o19x1294] q19x7f3_part_0165 q19x7f3_part_0170 q19x7f3_part_0175 q19x7f3_part_0180)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0182 : Tree := (.split [o19x1191, o19x5203, o19x1388,
    o19x1281, o19x5319, o19x1287, o19x1395, o19x1279,
   o19x1289, o19x5355, o19x1285, o19x1635, o19x1104, o19x5283, o19x5335, o19x1375, o19x1092,
   o19x1552, o19x5246, o19x5340, o19x1302, o19x5237, o19x5321, o19x5215, o19x1411, o19x1550,
   o19x965, o19x1553, o19x1382, o19x1209, o19x5358, o19x1301, o19x5483, o19x5492, o19x5407]
    q19x7f3_part_0118 q19x7f3_part_0139 q19x7f3_part_0160 q19x7f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0183 : Tree := (.leaf [o19x1058, o19x5475, o19x1135,
    o19x1270, o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0184 : Tree := (.leaf [o19x5455,o19x1270,o19x950,o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0185 : Tree := (.leaf [o19x5455,o19x950])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0187 : Tree := (.leaf [o19x1362,o19x1591])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0188 : Tree := (.split [o19x5475,o19x770] q19x7f3_part_0184
    q19x7f3_part_0185 q19x7f3_part_0186 q19x7f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0189 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0190 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0192 : Tree := (.leaf [o19x5360,o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0193 : Tree := (.split [o19x1191,o19x1362,o19x5219]
    q19x7f3_part_0189 q19x7f3_part_0190 q19x7f3_part_0191 q19x7f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0194 : Tree := (.leaf [o19x1362,o19x1058,o19x5360,o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0195 : Tree := (.split [o19x5218, o19x969, o19x5189,
    o19x5238, o19x933, o19x5157,
   o19x5456, o19x1063, o19x1537, o19x5217, o19x1234, o19x1580, o19x5155, o19x5215, o19x5170,
   o19x5205, o19x5314, o19x1545] q19x7f3_part_0183 q19x7f3_part_0188 q19x7f3_part_0193
    q19x7f3_part_0194)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0196 : Tree := (.leaf [o19x5427, o19x5211, o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0197 : Tree := (.leaf [o19x5319,o19x1592,o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0198 : Tree := (.leaf [o19x1191,o19x5319,o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0199 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0200 : Tree := (.split [o19x5238, o19x5455, o19x5475,
   o19x1064] q19x7f3_part_0196 q19x7f3_part_0197 q19x7f3_part_0198 q19x7f3_part_0199)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0201 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0202 : Tree := (.leaf [o19x1191,o19x1279])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0203 : Tree := (.leaf [o19x1191,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0204 : Tree := (.leaf [o19x1191,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0205 : Tree := (.split
    [o19x5319,o19x5455,o19x1592,o19x965,o19x5314] q19x7f3_part_0201 q19x7f3_part_0202
    q19x7f3_part_0203 q19x7f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0206 : Tree := (.leaf [o19x963])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0207 : Tree := (.leaf [o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0208 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0209 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0210 : Tree := (.split
    [o19x1191,o19x1281,o19x5319,o19x1063,o19x965,o19x5314] q19x7f3_part_0206 q19x7f3_part_0207
    q19x7f3_part_0208 q19x7f3_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0212 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0213 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0214 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0215 : Tree := (.split
    [o19x1191,o19x5238,o19x1281,o19x1063,o19x5314] q19x7f3_part_0211 q19x7f3_part_0212
    q19x7f3_part_0213 q19x7f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0216 : Tree := (.split [o19x5218, o19x969, o19x5189, o19x933,
    o19x5219, o19x5456, o19x1289, o19x1635, o19x1596,
   o19x1537, o19x5215, o19x5170, o19x5343, o19x5474] q19x7f3_part_0200 q19x7f3_part_0205
    q19x7f3_part_0210 q19x7f3_part_0215)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0217 : Tree := (.leaf [o19x5218,
   o19x933, o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0218 : Tree := (.leaf [o19x5218,o19x933,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0219 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0220 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0221 : Tree := (.leaf [o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0222 : Tree := (.leaf [o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0223 : Tree := (.split
    [o19x5189,o19x5203,o19x1275,o19x5360,o19x5308,o19x1137,o19x1370] q19x7f3_part_0219
    q19x7f3_part_0220 q19x7f3_part_0221 q19x7f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0224 : Tree := (.leaf [o19x5499])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0225 : Tree := (.leaf [o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0228 : Tree := (.split [o19x5218,o19x5360] q19x7f3_part_0224
    q19x7f3_part_0225 q19x7f3_part_0226 q19x7f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0229 : Tree := (.split [o19x1191, o19x5239, o19x5238,
    o19x1281, o19x5265, o19x1122, o19x5282, o19x5306,
   o19x5266, o19x5242, o19x1635, o19x1197, o19x5471, o19x1063, o19x5335, o19x5404, o19x5246,
   o19x5399, o19x5340, o19x1596, o19x5248, o19x5321, o19x1216, o19x5253, o19x1609, o19x1402,
   o19x5338, o19x1155, o19x1349, o19x5358, o19x1301, o19x5314, o19x1595] q19x7f3_part_0217
    q19x7f3_part_0218 q19x7f3_part_0223 q19x7f3_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0230 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0233 : Tree := (.leaf [o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0234 : Tree := (.split [o19x1306] q19x7f3_part_0230
    q19x7f3_part_0231 q19x7f3_part_0232 q19x7f3_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0235 : Tree := (.leaf [o19x1306])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0236 : Tree := (.leaf [o19x5170,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0237 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0238 : Tree := (.leaf [o19x1306,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0239 : Tree := (.split [] q19x7f3_part_0235 q19x7f3_part_0236
    q19x7f3_part_0237 q19x7f3_part_0238)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0240 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0241 : Tree := (.leaf [o19x5449])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0242 : Tree := (.leaf [o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0243 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0244 : Tree := (.leaf [o19x5449])
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0245 : Tree := (.split [o19x1306] q19x7f3_part_0241
    q19x7f3_part_0242 q19x7f3_part_0243 q19x7f3_part_0244)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0246 : Tree := (.split [o19x5218, o19x1191, o19x5189,
    o19x5239, o19x5238, o19x1362, o19x1440, o19x1195,
   o19x5219, o19x5360, o19x5242, o19x1197, o19x1063, o19x1596, o19x1537, o19x1580, o19x5314]
    q19x7f3_part_0234 q19x7f3_part_0239 q19x7f3_part_0240 q19x7f3_part_0245)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0247 : Tree := (.split [o19x967, o19x5315, o19x1287,
    o19x1395, o19x1235, o19x1397, o19x5234, o19x1172,
   o19x1405, o19x1239, o19x1080, o19x5336, o19x1420, o19x1114, o19x1198, o19x5472, o19x5398,
   o19x5491, o19x5481, o19x5495, o19x5496, o19x5497, o19x5356, o19x5228, o19x1574, o19x5307,
   o19x1556, o19x1527, o19x1557, o19x5498, o19x5293, o19x5294, o19x1553, o19x5288, o19x1561,
   o19x5326, o19x1535] q19x7f3_part_0195 q19x7f3_part_0216 q19x7f3_part_0229 q19x7f3_part_0246)
/-- Generated certificate helper. -/
noncomputable def q19x7f3_part_0248 : Tree := (.split [] q19x7f3_part_0068 q19x7f3_part_0097
    q19x7f3_part_0182 q19x7f3_part_0247)

/-- Generated certificate tree. -/
noncomputable def q19x7f3 : Tree := q19x7f3_part_0248
theorem okq19x7f3 : (covered 19 dirs19 (3, 3, 5) (0, -1, 0) (1, 0, 1) q19x7f3 |||
  (sunMask% [
      "280002008z100/2z332/8280000000002z228/1z125/4004z19/2z22/8z153/484z18/20000000",
      "400004z12/1z27/2z250/43000118000000000800000040000000008z60/2z833/4000004z424/",
      "8z1532/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
