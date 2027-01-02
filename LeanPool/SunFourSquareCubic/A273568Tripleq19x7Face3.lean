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
noncomputable def q19x7f3Part0000 : Tree := (.leaf [o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0002 : Tree := (.leaf [o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0003 : Tree := (.leaf [o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0004 : Tree := (.split [o19x818, o19x5214, o19x5212,
    o19x5236, o19x5464] q19x7f3Part0000 q19x7f3Part0001 q19x7f3Part0002 q19x7f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0005 : Tree := (.leaf [o19x762,o19x5236,o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0006 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0007 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0008 : Tree := (.leaf [o19x5465])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0010 : Tree := (.split [o19x935,o19x5212] q19x7f3Part0006
    q19x7f3Part0007 q19x7f3Part0008 q19x7f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0011 : Tree := (.leaf [o19x5264,o19x818,o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0012 : Tree := (.leaf [o19x935,o19x818])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0013 : Tree := (.leaf [o19x5264,o19x935])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0014 : Tree := (.leaf [o19x818,o19x1405])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0015 : Tree := (.split [o19x5218,o19x1061,o19x5212]
    q19x7f3Part0011 q19x7f3Part0012 q19x7f3Part0013 q19x7f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0016 : Tree := (.split [o19x969, o19x5189, o19x876, o19x5238,
    o19x5134, o19x5135, o19x5462,
    o19x1090, o19x5221, o19x851, o19x5182, o19x1064, o19x1048, o19x5142, o19x5217, o19x1051,
    o19x5205, o19x1581, o19x5463, o19x1053, o19x5197, o19x928, o19x1056, o19x1544] q19x7f3Part0004
    q19x7f3Part0005 q19x7f3Part0010 q19x7f3Part0015)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0017 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0018 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0019 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0020 : Tree := (.leaf [o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0021 : Tree := (.split [o19x5189, o19x762, o19x894, o19x5193]
    q19x7f3Part0017 q19x7f3Part0018 q19x7f3Part0019 q19x7f3Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0022 : Tree := (.leaf
    [o19x762,o19x894,o19x768,o19x1302,o19x5470])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0023 : Tree := (.leaf [o19x768])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0024 : Tree := (.leaf [o19x768])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0026 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0027 : Tree := (.split [o19x762,o19x894,o19x1302,o19x5470]
    q19x7f3Part0023 q19x7f3Part0024 q19x7f3Part0025 q19x7f3Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0028 : Tree := (.leaf [o19x5193])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0029 : Tree := (.leaf [o19x894,o19x5193])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0032 : Tree := (.split [o19x5189,o19x1235,o19x5197,o19x1544]
    q19x7f3Part0028 q19x7f3Part0029 q19x7f3Part0030 q19x7f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0033 : Tree := (.split [o19x5218, o19x1102, o19x5135,
    o19x766, o19x851, o19x5214, o19x5182, o19x5466, o19x5222,
   o19x1064, o19x5467, o19x958, o19x5119, o19x5212, o19x5236, o19x5468, o19x5410, o19x5228,
   o19x5469, o19x5465, o19x1053, o19x1100] q19x7f3Part0021 q19x7f3Part0022 q19x7f3Part0027
    q19x7f3Part0032)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0034 : Tree := (.leaf [o19x5463])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0035 : Tree := (.leaf [o19x1053])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0036 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0037 : Tree := (.leaf [o19x5205,o19x1053])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0038 : Tree := (.split [o19x5189,
   o19x5238, o19x5135, o19x851, o19x958, o19x5119, o19x5473] q19x7f3Part0034 q19x7f3Part0035
    q19x7f3Part0036 q19x7f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0039 : Tree := (.leaf [o19x5189,o19x851])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0040 : Tree := (.leaf [o19x762,o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0041 : Tree := (.leaf [o19x5189,o19x5319,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0042 : Tree := (.leaf [o19x5189,o19x5319,o19x1596])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0043 : Tree := (.split
    [o19x5135,o19x766,o19x5467,o19x958,o19x5119,o19x5474] q19x7f3Part0039 q19x7f3Part0040
    q19x7f3Part0041 q19x7f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0045 : Tree := (.leaf [o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0047 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0048 : Tree := (.split
    [o19x5189,o19x5319,o19x766,o19x5336,o19x1596,o19x958] q19x7f3Part0044 q19x7f3Part0045
    q19x7f3Part0046 q19x7f3Part0047)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0049 : Tree := (.leaf [o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0052 : Tree := (.leaf [o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0053 : Tree := (.split
    [o19x5189,o19x5238,o19x5319,o19x1395,o19x5336,o19x1596,o19x5474] q19x7f3Part0049
    q19x7f3Part0050 q19x7f3Part0051 q19x7f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0054 : Tree := (.split [o19x5218, o19x969, o19x935, o19x1235,
    o19x1239, o19x1635, o19x5471, o19x1114, o19x1198,
   o19x5472, o19x1064, o19x1302, o19x5293, o19x5294, o19x5235, o19x1351] q19x7f3Part0038
    q19x7f3Part0043 q19x7f3Part0048 q19x7f3Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0055 : Tree := (.leaf [o19x5113, o19x5264, o19x1270,
    o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0056 : Tree := (.leaf [o19x5264,o19x5462,o19x1051])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0057 : Tree := (.leaf [o19x5462])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0058 : Tree := (.leaf [o19x1395,o19x5462,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0059 : Tree := (.leaf [o19x5264,o19x5462,o19x1545])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0060 : Tree := (.split [o19x5197] q19x7f3Part0056
    q19x7f3Part0057 q19x7f3Part0058 q19x7f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0061 : Tree := (.leaf [o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0064 : Tree := (.leaf [o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0065 : Tree := (.split [o19x5264,o19x1287,o19x1270,o19x1545]
    q19x7f3Part0061 q19x7f3Part0062 q19x7f3Part0063 q19x7f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0066 : Tree := (.leaf [o19x5113,o19x5264,o19x1270,o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0067 : Tree := (.split [o19x5218, o19x969, o19x5189,
    o19x5238, o19x1235, o19x1405, o19x5221, o19x1635,
   o19x5475, o19x1064, o19x5160, o19x5205, o19x5293, o19x5476, o19x1053, o19x5294, o19x1544]
    q19x7f3Part0055 q19x7f3Part0060 q19x7f3Part0065 q19x7f3Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0068 : Tree := (.split [o19x967, o19x5203, o19x5210,
    o19x5315, o19x933, o19x1397, o19x5219,
    o19x1074, o19x5455, o19x5456, o19x1289, o19x1080, o19x5211, o19x5398, o19x5223, o19x1065,
    o19x5215, o19x1283, o19x5170, o19x902, o19x5457, o19x1567, o19x5389, o19x907, o19x1244,
    o19x1526, o19x5397, o19x5458, o19x5405, o19x5459, o19x950, o19x5460, o19x5461, o19x802,
    o19x1535] q19x7f3Part0016 q19x7f3Part0033 q19x7f3Part0054 q19x7f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0069 : Tree := (.leaf [o19x967, o19x762, o19x888, o19x5213,
    o19x5135,
   o19x766, o19x1235, o19x1397, o19x971, o19x5219, o19x894, o19x5455, o19x961, o19x1592,
   o19x1064, o19x5467, o19x780, o19x5119, o19x5470, o19x1244, o19x871, o19x1535])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0070 : Tree := (.leaf [o19x1018,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0071 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0072 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0073 : Tree := (.leaf [o19x5181])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0074 : Tree := (.leaf [o19x5181])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0077 : Tree := (.split [o19x844,o19x1016] q19x7f3Part0073
    q19x7f3Part0074 q19x7f3Part0075 q19x7f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0078 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0079 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0080 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0081 : Tree := (.leaf [o19x5489])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0082 : Tree := (.split [o19x967,o19x5367] q19x7f3Part0078
    q19x7f3Part0079 q19x7f3Part0080 q19x7f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0083 : Tree := (.split [o19x1007, o19x762, o19x1387,
    o19x1388, o19x5213, o19x5319, o19x1395, o19x5351,
   o19x1238, o19x5455, o19x961, o19x948, o19x5486, o19x5355, o19x1285, o19x5374, o19x1636,
   o19x1390, o19x1222, o19x1552, o19x1265, o19x5487, o19x5488] q19x7f3Part0071 q19x7f3Part0072
    q19x7f3Part0077 q19x7f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0084 : Tree := (.leaf [o19x762, o19x766, o19x894, o19x5456,
    o19x5211, o19x1064, o19x5467, o19x907])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0085 : Tree := (.leaf
    [o19x844,o19x762,o19x766,o19x894,o19x961])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0086 : Tree := (.leaf [o19x762,o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0087 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0088 : Tree := (.leaf [o19x1191,o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0089 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0090 : Tree := (.split
    [o19x1279,o19x894,o19x961,o19x5336,o19x5472,o19x5491,o19x5356] q19x7f3Part0086
    q19x7f3Part0087 q19x7f3Part0088 q19x7f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0091 : Tree := (.leaf [o19x5189,
   o19x766, o19x5211, o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0092 : Tree := (.leaf [o19x766,o19x894,o19x5211,o19x5467])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0093 : Tree := (.leaf [o19x5189,o19x1281])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0094 : Tree := (.leaf [o19x5189,o19x766,o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0095 : Tree := (.split [o19x1279, o19x5336, o19x5472,
    o19x5491, o19x5215, o19x5356, o19x907] q19x7f3Part0091 q19x7f3Part0092 q19x7f3Part0093
    q19x7f3Part0094)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0096 : Tree := (.split [o19x967, o19x5315, o19x5213,
    o19x5319, o19x1395, o19x1235, o19x1397, o19x5219,
   o19x5455, o19x1635, o19x1592, o19x1222, o19x5170, o19x1244, o19x5490, o19x1012] q19x7f3Part0084
    q19x7f3Part0085 q19x7f3Part0090 q19x7f3Part0095)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0097 : Tree := (.split [o19x5218, o19x969, o19x935, o19x5477,
    o19x1289, o19x5478, o19x1104, o19x5479, o19x5335,
   o19x5466, o19x1092, o19x939, o19x1302, o19x1065, o19x958, o19x5480, o19x5481, o19x5177,
   o19x1623, o19x5469, o19x5482, o19x5474, o19x965, o19x5196, o19x1056, o19x1351, o19x5483,
   o19x5484, o19x5328, o19x5485, o19x5226] q19x7f3Part0069 q19x7f3Part0070 q19x7f3Part0083
    q19x7f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0102 : Tree := (.split [o19x5218, o19x5189, o19x1592]
    q19x7f3Part0098 q19x7f3Part0099 q19x7f3Part0100 q19x7f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0103 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0104 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0105 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0106 : Tree := (.leaf [o19x5367])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0107 : Tree := (.split [o19x5218,o19x5227,o19x5374,o19x1592]
    q19x7f3Part0103 q19x7f3Part0104 q19x7f3Part0105 q19x7f3Part0106)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0108 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0109 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0110 : Tree := (.leaf [o19x5353])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0111 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0112 : Tree := (.split [o19x1120, o19x5227, o19x1275,
    o19x5248, o19x5359, o19x5494, o19x5253, o19x5259,
   o19x5367] q19x7f3Part0108 q19x7f3Part0109 q19x7f3Part0110 q19x7f3Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0113 : Tree := (.leaf [o19x1592,o19x5314])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0114 : Tree := (.leaf [o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0115 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0116 : Tree := (.leaf [o19x5238,o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0117 : Tree := (.split [o19x5218,o19x5189] q19x7f3Part0113
    q19x7f3Part0114 q19x7f3Part0115 q19x7f3Part0116)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0118 : Tree := (.split [o19x967, o19x969, o19x935, o19x5213,
    o19x1235, o19x1397, o19x5219, o19x5234,
   o19x5305, o19x5455, o19x1239, o19x1080, o19x5479, o19x5472, o19x939, o19x1596, o19x5356,
   o19x5322, o19x5493, o19x5474] q19x7f3Part0102 q19x7f3Part0107 q19x7f3Part0112
    q19x7f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0119 : Tree := (.leaf [o19x5218, o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0120 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0121 : Tree := (.leaf [o19x967,o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0122 : Tree := (.leaf [o19x5218,o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0123 : Tree := (.split [o19x5168, o19x876,
   o19x5219, o19x948, o19x1239, o19x1596, o19x1065] q19x7f3Part0119 q19x7f3Part0120
    q19x7f3Part0121 q19x7f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0124 : Tree := (.leaf [o19x762])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0125 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0127 : Tree := (.leaf [o19x967,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0128 : Tree := (.split [o19x5168,o19x1220,o19x876,o19x948]
    q19x7f3Part0124 q19x7f3Part0125 q19x7f3Part0126 q19x7f3Part0127)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0129 : Tree := (.leaf [o19x5219,o19x1539])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0131 : Tree := (.leaf [o19x5238,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0132 : Tree := (.leaf [o19x5238,o19x5219])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0133 : Tree := (.split [o19x967,o19x1296,o19x1220,o19x1596]
    q19x7f3Part0129 q19x7f3Part0130 q19x7f3Part0131 q19x7f3Part0132)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0134 : Tree := (.leaf [o19x5168,o19x876])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0135 : Tree := (.leaf [o19x5168,o19x1220,o19x876])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0136 : Tree := (.leaf [o19x5168,o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0137 : Tree := (.leaf [o19x5238,o19x1124])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0138 : Tree := (.split
    [o19x967,o19x5219,o19x1239,o19x1596,o19x1539,o19x1096] q19x7f3Part0134 q19x7f3Part0135
    q19x7f3Part0136 q19x7f3Part0137)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0139 : Tree := (.split [o19x969, o19x1120, o19x1387,
    o19x5227, o19x935, o19x5213, o19x1275, o19x936, o19x1288,
   o19x1282, o19x1238, o19x5455, o19x1016, o19x5374, o19x1130, o19x1390, o19x939, o19x5322,
   o19x5333, o19x5469, o19x5386, o19x5474, o19x5487, o19x5490] q19x7f3Part0123 q19x7f3Part0128
    q19x7f3Part0133 q19x7f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0144 : Tree := (.split [o19x5213, o19x936, o19x1124]
    q19x7f3Part0140 q19x7f3Part0141 q19x7f3Part0142 q19x7f3Part0143)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0145 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0146 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0147 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0149 : Tree := (.split [o19x1296,o19x1102,o19x936]
    q19x7f3Part0145 q19x7f3Part0146 q19x7f3Part0147 q19x7f3Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0151 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0152 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0153 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0154 : Tree := (.split [o19x1296,o19x936,o19x1124]
    q19x7f3Part0150 q19x7f3Part0151 q19x7f3Part0152 q19x7f3Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0155 : Tree := (.leaf [o19x936,o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0156 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0157 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0158 : Tree := (.leaf [o19x1402])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0159 : Tree := (.split [o19x1192,o19x1124] q19x7f3Part0155
    q19x7f3Part0156 q19x7f3Part0157 q19x7f3Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0160 : Tree := (.split [o19x967, o19x5239, o19x1220,
    o19x1120, o19x5238, o19x5227, o19x1275, o19x5346,
   o19x1235, o19x1397, o19x5219, o19x1288, o19x1282, o19x1238, o19x5374, o19x1332, o19x5399,
   o19x1596, o19x5285, o19x5297, o19x5342, o19x1294] q19x7f3Part0144 q19x7f3Part0149
    q19x7f3Part0154 q19x7f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0161 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0162 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0164 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0165 : Tree := (.split [o19x1102, o19x933, o19x5346,
    o19x5282, o19x5274, o19x5359] q19x7f3Part0161 q19x7f3Part0162 q19x7f3Part0163
    q19x7f3Part0164)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0166 : Tree := (.leaf [o19x935,o19x5282,o19x5494])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0167 : Tree := (.leaf [o19x935,o19x5494])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0168 : Tree := (.leaf [o19x1192])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0169 : Tree := (.leaf [o19x1192,o19x5274])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0170 : Tree := (.split [o19x1102,o19x5213,o19x5346,o19x5359]
    q19x7f3Part0166 q19x7f3Part0167 q19x7f3Part0168 q19x7f3Part0169)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0172 : Tree := (.leaf [o19x5213])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0175 : Tree := (.split
    [o19x1102,o19x1192,o19x5346,o19x5274,o19x5359] q19x7f3Part0171 q19x7f3Part0172
    q19x7f3Part0173 q19x7f3Part0174)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0176 : Tree := (.leaf
    [o19x1102,o19x5315,o19x5234,o19x1405,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0177 : Tree := (.leaf [o19x1102,o19x5346,o19x5234,o19x5359])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0178 : Tree := (.leaf [o19x1102,o19x5359,o19x5332])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0179 : Tree := (.leaf [o19x5281,o19x5332,o19x1370])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0180 : Tree := (.split [o19x1192,o19x5274] q19x7f3Part0176
    q19x7f3Part0177 q19x7f3Part0178 q19x7f3Part0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0181 : Tree := (.split [o19x967, o19x5239, o19x1120,
    o19x5238, o19x5227, o19x1275, o19x5265, o19x1235,
   o19x1397, o19x1124, o19x1239, o19x5353, o19x1063, o19x5399, o19x5401, o19x1596, o19x5248,
   o19x5403, o19x5356, o19x5322, o19x1402, o19x5257, o19x5342, o19x1155, o19x5474, o19x5402,
   o19x1294] q19x7f3Part0165 q19x7f3Part0170 q19x7f3Part0175 q19x7f3Part0180)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0182 : Tree := (.split [o19x1191, o19x5203, o19x1388,
    o19x1281, o19x5319, o19x1287, o19x1395, o19x1279,
   o19x1289, o19x5355, o19x1285, o19x1635, o19x1104, o19x5283, o19x5335, o19x1375, o19x1092,
   o19x1552, o19x5246, o19x5340, o19x1302, o19x5237, o19x5321, o19x5215, o19x1411, o19x1550,
   o19x965, o19x1553, o19x1382, o19x1209, o19x5358, o19x1301, o19x5483, o19x5492, o19x5407]
    q19x7f3Part0118 q19x7f3Part0139 q19x7f3Part0160 q19x7f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0183 : Tree := (.leaf [o19x1058, o19x5475, o19x1135,
    o19x1270, o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0184 : Tree := (.leaf [o19x5455,o19x1270,o19x950,o19x1589])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0185 : Tree := (.leaf [o19x5455,o19x950])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0187 : Tree := (.leaf [o19x1362,o19x1591])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0188 : Tree := (.split [o19x5475,o19x770] q19x7f3Part0184
    q19x7f3Part0185 q19x7f3Part0186 q19x7f3Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0189 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0190 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0192 : Tree := (.leaf [o19x5360,o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0193 : Tree := (.split [o19x1191,o19x1362,o19x5219]
    q19x7f3Part0189 q19x7f3Part0190 q19x7f3Part0191 q19x7f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0194 : Tree := (.leaf [o19x1362,o19x1058,o19x5360,o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0195 : Tree := (.split [o19x5218, o19x969, o19x5189,
    o19x5238, o19x933, o19x5157,
   o19x5456, o19x1063, o19x1537, o19x5217, o19x1234, o19x1580, o19x5155, o19x5215, o19x5170,
   o19x5205, o19x5314, o19x1545] q19x7f3Part0183 q19x7f3Part0188 q19x7f3Part0193
    q19x7f3Part0194)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0196 : Tree := (.leaf [o19x5427, o19x5211, o19x5205])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0197 : Tree := (.leaf [o19x5319,o19x1592,o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0198 : Tree := (.leaf [o19x1191,o19x5319,o19x1592])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0199 : Tree := (.leaf [o19x1191])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0200 : Tree := (.split [o19x5238, o19x5455, o19x5475,
   o19x1064] q19x7f3Part0196 q19x7f3Part0197 q19x7f3Part0198 q19x7f3Part0199)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0201 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0202 : Tree := (.leaf [o19x1191,o19x1279])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0203 : Tree := (.leaf [o19x1191,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0204 : Tree := (.leaf [o19x1191,o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0205 : Tree := (.split
    [o19x5319,o19x5455,o19x1592,o19x965,o19x5314] q19x7f3Part0201 q19x7f3Part0202
    q19x7f3Part0203 q19x7f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0206 : Tree := (.leaf [o19x963])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0207 : Tree := (.leaf [o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0208 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0209 : Tree := (.leaf [o19x5238])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0210 : Tree := (.split
    [o19x1191,o19x1281,o19x5319,o19x1063,o19x965,o19x5314] q19x7f3Part0206 q19x7f3Part0207
    q19x7f3Part0208 q19x7f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0212 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0213 : Tree := (.leaf [o19x5319])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0214 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0215 : Tree := (.split
    [o19x1191,o19x5238,o19x1281,o19x1063,o19x5314] q19x7f3Part0211 q19x7f3Part0212
    q19x7f3Part0213 q19x7f3Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0216 : Tree := (.split [o19x5218, o19x969, o19x5189, o19x933,
    o19x5219, o19x5456, o19x1289, o19x1635, o19x1596,
   o19x1537, o19x5215, o19x5170, o19x5343, o19x5474] q19x7f3Part0200 q19x7f3Part0205
    q19x7f3Part0210 q19x7f3Part0215)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0217 : Tree := (.leaf [o19x5218,
   o19x933, o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0218 : Tree := (.leaf [o19x5218,o19x933,o19x1275])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0219 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0220 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0221 : Tree := (.leaf [o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0222 : Tree := (.leaf [o19x1384])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0223 : Tree := (.split
    [o19x5189,o19x5203,o19x1275,o19x5360,o19x5308,o19x1137,o19x1370] q19x7f3Part0219
    q19x7f3Part0220 q19x7f3Part0221 q19x7f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0224 : Tree := (.leaf [o19x5499])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0225 : Tree := (.leaf [o19x5170])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0228 : Tree := (.split [o19x5218,o19x5360] q19x7f3Part0224
    q19x7f3Part0225 q19x7f3Part0226 q19x7f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0229 : Tree := (.split [o19x1191, o19x5239, o19x5238,
    o19x1281, o19x5265, o19x1122, o19x5282, o19x5306,
   o19x5266, o19x5242, o19x1635, o19x1197, o19x5471, o19x1063, o19x5335, o19x5404, o19x5246,
   o19x5399, o19x5340, o19x1596, o19x5248, o19x5321, o19x1216, o19x5253, o19x1609, o19x1402,
   o19x5338, o19x1155, o19x1349, o19x5358, o19x1301, o19x5314, o19x1595] q19x7f3Part0217
    q19x7f3Part0218 q19x7f3Part0223 q19x7f3Part0228)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0230 : Tree := (.leaf [o19x5475])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0233 : Tree := (.leaf [o19x1160])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0234 : Tree := (.split [o19x1306] q19x7f3Part0230
    q19x7f3Part0231 q19x7f3Part0232 q19x7f3Part0233)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0235 : Tree := (.leaf [o19x1306])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0236 : Tree := (.leaf [o19x5170,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0237 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0238 : Tree := (.leaf [o19x1306,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0239 : Tree := (.split [] q19x7f3Part0235 q19x7f3Part0236
    q19x7f3Part0237 q19x7f3Part0238)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0240 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0241 : Tree := (.leaf [o19x5449])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0242 : Tree := (.leaf [o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0243 : Tree := (.leaf [o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0244 : Tree := (.leaf [o19x5449])
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0245 : Tree := (.split [o19x1306] q19x7f3Part0241
    q19x7f3Part0242 q19x7f3Part0243 q19x7f3Part0244)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0246 : Tree := (.split [o19x5218, o19x1191, o19x5189,
    o19x5239, o19x5238, o19x1362, o19x1440, o19x1195,
   o19x5219, o19x5360, o19x5242, o19x1197, o19x1063, o19x1596, o19x1537, o19x1580, o19x5314]
    q19x7f3Part0234 q19x7f3Part0239 q19x7f3Part0240 q19x7f3Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0247 : Tree := (.split [o19x967, o19x5315, o19x1287,
    o19x1395, o19x1235, o19x1397, o19x5234, o19x1172,
   o19x1405, o19x1239, o19x1080, o19x5336, o19x1420, o19x1114, o19x1198, o19x5472, o19x5398,
   o19x5491, o19x5481, o19x5495, o19x5496, o19x5497, o19x5356, o19x5228, o19x1574, o19x5307,
   o19x1556, o19x1527, o19x1557, o19x5498, o19x5293, o19x5294, o19x1553, o19x5288, o19x1561,
   o19x5326, o19x1535] q19x7f3Part0195 q19x7f3Part0216 q19x7f3Part0229 q19x7f3Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x7f3Part0248 : Tree := (.split [] q19x7f3Part0068 q19x7f3Part0097
    q19x7f3Part0182 q19x7f3Part0247)

/-- Generated certificate tree. -/
noncomputable def q19x7f3 : Tree := q19x7f3Part0248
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
