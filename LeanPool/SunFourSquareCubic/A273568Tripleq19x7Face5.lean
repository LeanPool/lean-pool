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


/-- Subdivision tree `q19x7f5` for the tripleq19x7face5 case. -/
noncomputable def q19x7f5Part0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0001 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0002 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0004 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0005 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0006 : Tree := (.leaf [o19x5167])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0007 : Tree := (.leaf [o19x5179,o19x5277])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0008 : Tree := (.split
    [o19x5154,o19x5133,o19x5240,o19x1466,o19x5419,o19x5376,o19x1162] q19x7f5Part0004
    q19x7f5Part0005 q19x7f5Part0006 q19x7f5Part0007)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0009 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0010 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0011 : Tree := (.leaf [o19x5240,o19x5419,o19x5277])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0012 : Tree := (.leaf [o19x5240,o19x5277,o19x1393,o19x1491])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0013 : Tree := (.split
    [o19x1227,o19x5179,o19x1466,o19x1321,o19x5376,o19x1634,o19x1162] q19x7f5Part0009
    q19x7f5Part0010 q19x7f5Part0011 q19x7f5Part0012)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0014 : Tree := (.split [o19x1296, o19x1275, o19x5344,
    o19x5180, o19x5539, o19x848, o19x1020, o19x5267,
   o19x5334, o19x1292, o19x1476, o19x1247, o19x5361, o19x5379, o19x5540, o19x5146, o19x5421,
   o19x1310, o19x5350, o19x1479, o19x5448, o19x5436] q19x7f5Part0002 q19x7f5Part0003
    q19x7f5Part0008 q19x7f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0015 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0016 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0017 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0018 : Tree := (.leaf [o19x844,o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0019 : Tree := (.leaf [o19x5240,o19x1291,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0020 : Tree := (.leaf [o19x1291,o19x1294,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0021 : Tree := (.split [o19x1227, o19x1329, o19x5180,
    o19x857, o19x1020, o19x1292, o19x1320, o19x1321,
   o19x1479, o19x1103, o19x1162] q19x7f5Part0017 q19x7f5Part0018 q19x7f5Part0019
    q19x7f5Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0022 : Tree := (.leaf [o19x844, o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0023 : Tree := (.leaf [o19x844,o19x5180])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0024 : Tree := (.leaf [o19x1302,o19x1292])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0025 : Tree := (.leaf [o19x844,o19x1329])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0026 : Tree := (.split [o19x922, o19x1227, o19x5345,
    o19x5411, o19x1291, o19x1321, o19x1294, o19x1393,
   o19x5370] q19x7f5Part0022 q19x7f5Part0023 q19x7f5Part0024 q19x7f5Part0025)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0027 : Tree := (.split [o19x1296, o19x1275, o19x5179,
    o19x894, o19x5344, o19x5539, o19x5340, o19x1466,
   o19x1476, o19x5376, o19x5379, o19x1499, o19x1638, o19x5421, o19x5350, o19x1456, o19x1634,
   o19x5436] q19x7f5Part0015 q19x7f5Part0016 q19x7f5Part0021 q19x7f5Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0028 : Tree := (.split [o19x1018, o19x5111, o19x5148,
    o19x5301, o19x819, o19x5320, o19x1026,
    o19x1016, o19x948, o19x895, o19x1019, o19x991, o19x911, o19x5529, o19x5530, o19x1445,
    o19x1626, o19x5531, o19x5532, o19x1447, o19x5533, o19x5534, o19x5535, o19x5424, o19x5536,
    o19x1505, o19x1630, o19x5537, o19x5538, o19x1443, o19x5439, o19x5446] q19x7f5Part0000
    q19x7f5Part0001 q19x7f5Part0014 q19x7f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0029 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0030 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0031 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0032 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0035 : Tree := (.split [o19x5111, o19x5148, o19x780]
    q19x7f5Part0031 q19x7f5Part0032 q19x7f5Part0033 q19x7f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0036 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0037 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0038 : Tree := (.leaf [o19x5148,o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0039 : Tree := (.leaf [o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0040 : Tree := (.split
    [o19x5167,o19x5181,o19x780,o19x5493,o19x5333] q19x7f5Part0036 q19x7f5Part0037
    q19x7f5Part0038 q19x7f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0041 : Tree := (.leaf [o19x1227,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0042 : Tree := (.leaf [o19x5167])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0043 : Tree := (.leaf [o19x1227,o19x1329,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0044 : Tree := (.leaf [o19x1227,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0045 : Tree := (.split [o19x5111,o19x5148] q19x7f5Part0041
    q19x7f5Part0042 q19x7f5Part0043 q19x7f5Part0044)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0046 : Tree := (.leaf [o19x5167,o19x5148,o19x780])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0047 : Tree := (.leaf [o19x5167,o19x1090,o19x780])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0048 : Tree := (.leaf [o19x5167,o19x5148])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0049 : Tree := (.leaf [o19x1090,o19x1238,o19x5349])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0050 : Tree := (.split [o19x1220,o19x5373,o19x5333,o19x5550]
    q19x7f5Part0046 q19x7f5Part0047 q19x7f5Part0048 q19x7f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0051 : Tree := (.split [o19x1018, o19x1296, o19x1281,
    o19x5213, o19x1275, o19x5179, o19x5455, o19x895,
   o19x1019, o19x5411, o19x1285, o19x5431, o19x991, o19x1466, o19x1625, o19x5549, o19x5376,
   o19x1626, o19x1345, o19x5383, o19x5446] q19x7f5Part0035 q19x7f5Part0040 q19x7f5Part0045
    q19x7f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0052 : Tree := (.leaf [o19x5478, o19x5223])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0053 : Tree := (.leaf [o19x5218])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0054 : Tree := (.leaf [o19x1220])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0055 : Tree := (.leaf [o19x1220,o19x5226])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0056 : Tree := (.split [o19x1018, o19x5167, o19x5181,
    o19x780, o19x1625] q19x7f5Part0052 q19x7f5Part0053 q19x7f5Part0054 q19x7f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0057 : Tree := (.leaf [o19x1018,o19x5218,o19x969,o19x5373])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0058 : Tree := (.leaf [o19x1018, o19x780,
   o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0059 : Tree := (.leaf [o19x1018,o19x876,o19x780,o19x5226])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0060 : Tree := (.leaf [o19x1018,o19x5280,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0061 : Tree := (.leaf [o19x5280,o19x5319,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0062 : Tree := (.split [o19x1220, o19x1238, o19x5373,
    o19x1321, o19x862, o19x5446] q19x7f5Part0058 q19x7f5Part0059 q19x7f5Part0060
    q19x7f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0063 : Tree := (.leaf [o19x1018,o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0064 : Tree := (.leaf [o19x969,o19x5181])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0065 : Tree := (.leaf [o19x5280])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0066 : Tree := (.leaf [o19x969])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0067 : Tree := (.split
    [o19x1220,o19x876,o19x5210,o19x5319,o19x1238] q19x7f5Part0063 q19x7f5Part0064
    q19x7f5Part0065 q19x7f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0068 : Tree := (.split [o19x1296, o19x1006, o19x762,
    o19x1281, o19x5213, o19x1275, o19x1395, o19x936, o19x5179,
   o19x1282, o19x1090, o19x5455, o19x5486, o19x5411, o19x776, o19x5480, o19x5333, o19x5551]
    q19x7f5Part0056 q19x7f5Part0057 q19x7f5Part0062 q19x7f5Part0067)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0069 : Tree := (.split [o19x844, o19x5168, o19x1007,
    o19x5227, o19x935, o19x1288, o19x5541, o19x5351, o19x5171,
   o19x961, o19x1016, o19x948, o19x942, o19x5355, o19x989, o19x1635, o19x1636, o19x5471,
   o19x5335, o19x1552, o19x939, o19x970, o19x5340, o19x5542, o19x5543, o19x5494, o19x5544,
   o19x5545, o19x5161, o19x1638, o19x5445, o19x5324, o19x5469, o19x1639, o19x5386, o19x864,
   o19x5488, o19x955, o19x1294, o19x5162, o19x1041, o19x5225, o19x879, o19x5546, o19x5547,
   o19x5202, o19x5548] q19x7f5Part0029 q19x7f5Part0030 q19x7f5Part0051 q19x7f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0070 : Tree := (.leaf [o19x5167])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0074 : Tree := (.split [o19x5111, o19x5148, o19x819, o19x848,
   o19x1465, o19x5419, o19x1470, o19x1479, o19x5313] q19x7f5Part0070 q19x7f5Part0071
    q19x7f5Part0072 q19x7f5Part0073)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0075 : Tree := (.leaf [o19x5179,
   o19x5419, o19x1470])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0076 : Tree := (.leaf [o19x819,o19x5179,o19x1466,o19x1393])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0077 : Tree := (.leaf [o19x5419,o19x1470,o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0078 : Tree := (.leaf [o19x5179,o19x1126,o19x1291,o19x5419])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0079 : Tree := (.split [o19x5111, o19x5148, o19x848,
    o19x1626, o19x1447, o19x5533, o19x1479] q19x7f5Part0075 q19x7f5Part0076 q19x7f5Part0077
    q19x7f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0080 : Tree := (.leaf [o19x1291, o19x5533])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0081 : Tree := (.leaf [o19x5533])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0082 : Tree := (.leaf [o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0083 : Tree := (.leaf [o19x5280,o19x1291])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0084 : Tree := (.split [o19x5148, o19x1126, o19x848,
    o19x5419, o19x885, o19x1470, o19x1479, o19x5313] q19x7f5Part0080 q19x7f5Part0081
    q19x7f5Part0082 q19x7f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0085 : Tree := (.leaf [o19x5148,
   o19x1626, o19x1470, o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0086 : Tree := (.leaf [o19x5148,o19x1626,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0087 : Tree := (.leaf [o19x5280,o19x1288,o19x885,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0088 : Tree := (.leaf [o19x5280,o19x1288,o19x898])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0089 : Tree := (.split [o19x1126, o19x1291, o19x5419,
    o19x5533, o19x5324, o19x5313, o19x1393] q19x7f5Part0085 q19x7f5Part0086 q19x7f5Part0087
    q19x7f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0090 : Tree := (.split [o19x1296, o19x5240, o19x5136,
    o19x5171, o19x1026, o19x5345,
   o19x5180, o19x986, o19x5553, o19x1033, o19x5430, o19x1132, o19x1552, o19x1020, o19x991,
   o19x5267, o19x5334, o19x5249, o19x1320, o19x1476, o19x1431, o19x1499, o19x1111, o19x998,
   o19x1310, o19x1491, o19x5327, o19x5436] q19x7f5Part0074 q19x7f5Part0079 q19x7f5Part0084
    q19x7f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0091 : Tree := (.leaf [o19x5240, o19x1479, o19x1491])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0092 : Tree := (.leaf [o19x1294])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0093 : Tree := (.leaf [o19x5240,o19x1126,o19x1020,o19x1272])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0094 : Tree := (.leaf [o19x5240,o19x1126,o19x1272])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0095 : Tree := (.split [o19x5111, o19x5148, o19x5179,
    o19x5180, o19x991, o19x1466,
   o19x1292, o19x1626, o19x5258, o19x5532, o19x1111] q19x7f5Part0091 q19x7f5Part0092
    q19x7f5Part0093 q19x7f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0096 : Tree := (.leaf [o19x5111, o19x5148, o19x5180,
    o19x5531, o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0097 : Tree := (.leaf [o19x5111,o19x5148,o19x922,o19x5227])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0098 : Tree := (.leaf
    [o19x5111,o19x5148,o19x5180,o19x1272,o19x5531,o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0099 : Tree := (.leaf
    [o19x5280,o19x922,o19x1288,o19x5469,o19x5327])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0100 : Tree := (.split [o19x936, o19x5179, o19x1126,
    o19x5411, o19x5554, o19x991, o19x5267, o19x1302, o19x1466,
   o19x5333, o19x998, o19x1294] q19x7f5Part0096 q19x7f5Part0097 q19x7f5Part0098
    q19x7f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0101 : Tree := (.leaf [o19x5148, o19x5179])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0102 : Tree := (.leaf [o19x5179,o19x5555])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0103 : Tree := (.leaf [o19x5313])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0104 : Tree := (.leaf [o19x5555])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0105 : Tree := (.split [o19x5280, o19x5240, o19x936,
    o19x1288, o19x5180, o19x1126, o19x5395, o19x1020, o19x991,
   o19x5267, o19x5334, o19x5333, o19x1111, o19x5327] q19x7f5Part0101 q19x7f5Part0102
    q19x7f5Part0103 q19x7f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0106 : Tree := (.leaf [o19x5180, o19x5531])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0107 : Tree := (.leaf [o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0108 : Tree := (.leaf [o19x5180,o19x1020])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0109 : Tree := (.leaf [o19x1238,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0110 : Tree := (.split [o19x5280, o19x936, o19x1288,
    o19x5179, o19x1126, o19x5395, o19x5267, o19x5334,
   o19x5333, o19x5555, o19x1294, o19x5327, o19x5547] q19x7f5Part0106 q19x7f5Part0107
    q19x7f5Part0108 q19x7f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0111 : Tree := (.split [o19x1296, o19x1281, o19x5171,
    o19x5345, o19x895, o19x5539, o19x850, o19x5431, o19x5466,
   o19x1552, o19x1291, o19x958, o19x1320, o19x5549, o19x1499, o19x5533, o19x5324, o19x1654,
   o19x1393, o19x5436] q19x7f5Part0095 q19x7f5Part0100 q19x7f5Part0105 q19x7f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0112 : Tree := (.leaf [o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0113 : Tree := (.leaf [o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0114 : Tree := (.leaf [o19x5241,o19x1479])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0115 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0116 : Tree := (.split [o19x5171, o19x1111, o19x5426,
    o19x885] q19x7f5Part0112 q19x7f5Part0113 q19x7f5Part0114 q19x7f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0117 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0118 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0119 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0120 : Tree := (.leaf [o19x936])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0121 : Tree := (.split [o19x5171,o19x1111,o19x5426]
    q19x7f5Part0117 q19x7f5Part0118 q19x7f5Part0119 q19x7f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0122 : Tree := (.leaf [o19x5241])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0124 : Tree := (.leaf [o19x5265])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0125 : Tree := (.leaf [o19x1120])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0126 : Tree := (.split [o19x1228,o19x5247,o19x5276,o19x5426]
    q19x7f5Part0122 q19x7f5Part0123 q19x7f5Part0124 q19x7f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0127 : Tree := (.leaf [o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0129 : Tree := (.leaf [o19x5247])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0130 : Tree := (.leaf [o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0131 : Tree := (.split [o19x1120,o19x5276] q19x7f5Part0127
    q19x7f5Part0128 q19x7f5Part0129 q19x7f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0132 : Tree := (.split [o19x1296, o19x5280, o19x5291,
    o19x5240, o19x5136, o19x1288, o19x5345, o19x5180,
   o19x1126, o19x986, o19x5395, o19x5245, o19x1132, o19x1291, o19x1020, o19x5334, o19x1499,
   o19x1490, o19x1310, o19x5313, o19x5304, o19x1393, o19x5327, o19x5383, o19x5377] q19x7f5Part0116
    q19x7f5Part0121 q19x7f5Part0126 q19x7f5Part0131)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0133 : Tree := (.leaf [o19x5466, o19x1552,
   o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0134 : Tree := (.leaf [o19x1120,o19x1111,o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0135 : Tree := (.leaf [o19x1120,o19x1111])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0136 : Tree := (.leaf [o19x1120,o19x1238])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0137 : Tree := (.split [o19x1296, o19x5240, o19x5136,
    o19x5171,
   o19x5180, o19x5245, o19x1020, o19x5267, o19x1499, o19x5325] q19x7f5Part0133 q19x7f5Part0134
    q19x7f5Part0135 q19x7f5Part0136)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0138 : Tree := (.leaf [o19x5180,
   o19x1020, o19x1499, o19x1654])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0139 : Tree := (.leaf [o19x5179,o19x1289,o19x1363,o19x1499])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0140 : Tree := (.leaf [o19x5360,o19x1020,o19x1499])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0141 : Tree := (.leaf [o19x5360,o19x1289,o19x1020])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0142 : Tree := (.split [o19x1296, o19x1120, o19x1238,
    o19x5171, o19x5267, o19x1294, o19x5325] q19x7f5Part0138 q19x7f5Part0139 q19x7f5Part0140
    q19x7f5Part0141)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0143 : Tree := (.leaf [o19x5171, o19x5311])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0144 : Tree := (.leaf [o19x1296,o19x5171])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0145 : Tree := (.leaf [o19x1137,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0146 : Tree := (.leaf [o19x1137,o19x5276])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0147 : Tree := (.split [o19x1120, o19x5291, o19x5240,
    o19x5136, o19x5360, o19x1238, o19x1332, o19x1020,
   o19x1343, o19x1499, o19x5325] q19x7f5Part0143 q19x7f5Part0144 q19x7f5Part0145
    q19x7f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0148 : Tree := (.leaf [o19x5171, o19x5553])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0149 : Tree := (.leaf [o19x5171,o19x1289])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0150 : Tree := (.leaf [o19x5306,o19x1363])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0151 : Tree := (.leaf [o19x5319,o19x1289])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0152 : Tree := (.split [o19x1296, o19x1120, o19x5240,
    o19x5360, o19x1238, o19x1020, o19x1499, o19x5325] q19x7f5Part0148 q19x7f5Part0149
    q19x7f5Part0150 q19x7f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0153 : Tree := (.split [o19x5280, o19x1350, o19x936,
    o19x1288, o19x5345, o19x1126, o19x986, o19x5395, o19x5295,
   o19x5431, o19x5408, o19x1291, o19x5347, o19x5334, o19x1412, o19x5333, o19x1489, o19x5304,
   o19x1393, o19x5327, o19x1164, o19x5377] q19x7f5Part0137 q19x7f5Part0142 q19x7f5Part0147
    q19x7f5Part0152)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0154 : Tree := (.split [o19x1018, o19x5278, o19x5318,
    o19x1227, o19x1275, o19x1329, o19x5301, o19x5320,
   o19x5344, o19x961, o19x1019, o19x5374, o19x1321, o19x1643, o19x1445, o19x1644, o19x5376,
   o19x1454, o19x5379, o19x5421, o19x5349, o19x5277, o19x5350, o19x1505, o19x1647, o19x1162,
   o19x1254, o19x1458, o19x5552, o19x1473, o19x956, o19x5370, o19x917, o19x5188, o19x5441,
   o19x1261, o19x5446] q19x7f5Part0090 q19x7f5Part0111 q19x7f5Part0132 q19x7f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0155 : Tree := (.leaf [o19x5111, o19x1126])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0156 : Tree := (.leaf [o19x1639,o19x998])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0157 : Tree := (.leaf [o19x1126,o19x998,o19x5327])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0158 : Tree := (.leaf [o19x1238,o19x1126])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0159 : Tree := (.split [o19x922, o19x1227, o19x5213,
    o19x1329, o19x5320, o19x5344, o19x5539,
   o19x939, o19x5469, o19x5370, o19x5436, o19x5548] q19x7f5Part0155 q19x7f5Part0156
    q19x7f5Part0157 q19x7f5Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0160 : Tree := (.leaf [o19x844,
   o19x1329, o19x1639])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0161 : Tree := (.leaf [o19x844,o19x1120,o19x1639])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0162 : Tree := (.leaf [o19x1120,o19x1126,o19x5370])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0163 : Tree := (.leaf [o19x1120,o19x1388])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0164 : Tree := (.split [o19x5280, o19x922, o19x1238,
    o19x5455, o19x1289, o19x939, o19x5469] q19x7f5Part0160 q19x7f5Part0161 q19x7f5Part0162
    q19x7f5Part0163)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0165 : Tree := (.leaf [o19x922, o19x5395, o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0166 : Tree := (.leaf [o19x922,o19x1289,o19x5469])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0167 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0168 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0169 : Tree := (.split [o19x5280, o19x1120, o19x1227,
    o19x1329, o19x1238, o19x1126, o19x5539, o19x5325,
   o19x5370] q19x7f5Part0165 q19x7f5Part0166 q19x7f5Part0167 q19x7f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0171 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0172 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0173 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0174 : Tree := (.split [o19x5280, o19x1120, o19x1227,
    o19x5213, o19x1329, o19x1238, o19x5455, o19x1289,
   o19x1126, o19x5469, o19x5325, o19x5370] q19x7f5Part0170 q19x7f5Part0171 q19x7f5Part0172
    q19x7f5Part0173)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0175 : Tree := (.split [o19x1018, o19x5318, o19x5227,
    o19x1275, o19x5179,
   o19x5171, o19x5345, o19x1016, o19x895, o19x5220, o19x878, o19x5408, o19x5558, o19x1644,
   o19x5376, o19x5379, o19x1638, o19x5349, o19x1654, o19x1393, o19x5551, o19x917, o19x5216,
   o19x5446] q19x7f5Part0159 q19x7f5Part0164 q19x7f5Part0169 q19x7f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0176 : Tree := (.leaf [o19x5335, o19x1639])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0177 : Tree := (.leaf [o19x5335,o19x1639])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0178 : Tree := (.leaf [o19x1013])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0179 : Tree := (.leaf [o19x5335])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0180 : Tree := (.split [o19x1018, o19x922, o19x1644]
    q19x7f5Part0176 q19x7f5Part0177 q19x7f5Part0178 q19x7f5Part0179)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0181 : Tree := (.leaf [o19x844,o19x762,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0182 : Tree := (.leaf [o19x969,o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0183 : Tree := (.leaf [o19x844,o19x5399])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0184 : Tree := (.leaf [o19x969,o19x1375])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0185 : Tree := (.split [o19x5335,o19x1209] q19x7f5Part0181
    q19x7f5Part0182 q19x7f5Part0183 q19x7f5Part0184)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0186 : Tree := (.leaf [o19x1018,o19x967,o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0187 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0189 : Tree := (.leaf [o19x1018])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0190 : Tree := (.leaf [o19x1192,o19x1644])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0191 : Tree := (.split [o19x967,o19x1375,o19x5325]
    q19x7f5Part0187 q19x7f5Part0188 q19x7f5Part0189 q19x7f5Part0190)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0192 : Tree := (.split [o19x5280, o19x1006, o19x1120,
    o19x1388, o19x5227, o19x5213, o19x1275, o19x5319,
   o19x1287, o19x5179, o19x1282, o19x1238, o19x1289, o19x1016, o19x948, o19x5220, o19x878,
   o19x5355, o19x5222, o19x1552, o19x939, o19x5559, o19x5237, o19x5560, o19x5342, o19x5469,
   o19x879] q19x7f5Part0180 q19x7f5Part0185 q19x7f5Part0186 q19x7f5Part0191)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0193 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0194 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0195 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0196 : Tree := (.leaf [o19x967])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0197 : Tree := (.split [o19x1018, o19x5280, o19x1120,
    o19x5318, o19x1227, o19x1329, o19x1238, o19x5344,
   o19x5345, o19x1289, o19x1126, o19x895, o19x1363, o19x1291, o19x1137, o19x1265, o19x1248,
   o19x5409, o19x5349, o19x1310, o19x5325, o19x1393] q19x7f5Part0193 q19x7f5Part0194
    q19x7f5Part0195 q19x7f5Part0196)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0198 : Tree := (.leaf [o19x1018, o19x967, o19x5280, o19x1120,
    o19x5227, o19x1275, o19x5319, o19x1282, o19x1238,
   o19x1289, o19x5342, o19x5325])
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0199 : Tree := (.split [o19x1296, o19x1220, o19x1281,
    o19x936, o19x1288, o19x5351, o19x961, o19x5486, o19x5411,
   o19x1285, o19x5374, o19x1636, o19x5431, o19x970, o19x1302, o19x958, o19x1321, o19x5287,
   o19x5333, o19x1652, o19x1550, o19x1489, o19x5386, o19x5556, o19x1294, o19x5367, o19x1103,
   o19x1313, o19x5557, o19x5547] q19x7f5Part0175 q19x7f5Part0192 q19x7f5Part0197
    q19x7f5Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x7f5Part0200 : Tree := (.split [] q19x7f5Part0028 q19x7f5Part0069
    q19x7f5Part0154 q19x7f5Part0199)

/-- Generated certificate tree. -/
noncomputable def q19x7f5 : Tree := q19x7f5Part0200
theorem okq19x7f5 : (covered 19 dirs19 (3, 3, 5) (0, 0, -1) (1, 1, 0) q19x7f5 |||
  (sunMask% [
      "9010000008080000000002z357/4z617/2z1165/8z101/a001z19/8z64/8z115/1z431/2z68/8z",
      "12/18a000000500008z32/8z159/800080000001z10/1200000000018008000000000220020004",
      "z14/4z10/4z389/1000a040a0014z13/1z10/1z10/1000001z13/4z27/8z37/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
