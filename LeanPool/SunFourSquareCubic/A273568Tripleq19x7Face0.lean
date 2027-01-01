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


/-- Subdivision tree `q19x7f0` for the tripleq19x7face0 case. -/
noncomputable def q19x7f0Part0000 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0001 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0002 : Tree := (.leaf [o19x5154,o19x1440,o19x846,o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0003 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0004 : Tree := (.leaf
    [o19x5154,o19x888,o19x1440,o19x846,o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0005 : Tree := (.split [o19x5148, o19x844, o19x841, o19x5149,
    o19x5150, o19x5151, o19x5152, o19x5153] q19x7f0Part0001 q19x7f0Part0002 q19x7f0Part0003
    q19x7f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0006 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0007 : Tree := (.leaf [o19x1574])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0009 : Tree := (.leaf [o19x5151])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0010 : Tree := (.leaf [o19x1574])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0011 : Tree := (.split [o19x841, o19x5156, o19x5154, o19x888,
    o19x5149, o19x1440, o19x5152, o19x5155] q19x7f0Part0007 q19x7f0Part0008 q19x7f0Part0009
    q19x7f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0012 : Tree := (.split [o19x814, o19x815, o19x5132,
    o19x5133, o19x5134, o19x5135, o19x818, o19x5136, o19x5137, o19x5138, o19x821, o19x962,
    o19x823, o19x5139, o19x5140, o19x1060, o19x1035, o19x889, o19x5141, o19x5142, o19x831,
    o19x1438, o19x5143, o19x5144, o19x5145, o19x5146, o19x1589, o19x1506, o19x1463]
    q19x7f0Part0000 q19x7f0Part0005 q19x7f0Part0006 q19x7f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0013 : Tree := (.leaf [o19x5167, o19x5144])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0014 : Tree := (.leaf [o19x5167,o19x5168])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0015 : Tree := (.leaf [o19x5167,o19x5169])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0016 : Tree := (.leaf [o19x5151,o19x5155,o19x5144])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0017 : Tree := (.split [o19x5149, o19x5136, o19x5164,
    o19x5150,
   o19x5165, o19x5140, o19x1060, o19x5166, o19x839] q19x7f0Part0013 q19x7f0Part0014
    q19x7f0Part0015 q19x7f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0018 : Tree := (.leaf [o19x5164,o19x5140])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0019 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0020 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0021 : Tree := (.leaf [o19x5164,o19x5140])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0022 : Tree := (.split
    [o19x5167,o19x5168,o19x5149,o19x5150,o19x5165] q19x7f0Part0018 q19x7f0Part0019
    q19x7f0Part0020 q19x7f0Part0021)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0023 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0024 : Tree := (.leaf [o19x5149,o19x823])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0025 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0026 : Tree := (.leaf [o19x5149,o19x5164,o19x5150])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0027 : Tree := (.split
    [o19x5167,o19x5168,o19x5136,o19x5140,o19x1001] q19x7f0Part0023 q19x7f0Part0024
    q19x7f0Part0025 q19x7f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0028 : Tree := (.leaf [o19x888, o19x5155])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0029 : Tree := (.leaf
    [o19x5168,o19x888,o19x5171,o19x5172,o19x913,o19x1053,o19x5173])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0030 : Tree := (.leaf [o19x5167,o19x5168])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0031 : Tree := (.leaf [o19x888,o19x5155,o19x913,o19x1053])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0032 : Tree := (.split [o19x5149, o19x5164, o19x5150,
    o19x5165, o19x5140, o19x1060, o19x5170, o19x839] q19x7f0Part0028 q19x7f0Part0029
    q19x7f0Part0030 q19x7f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0033 : Tree := (.split [o19x5148, o19x844, o19x5157, o19x818,
    o19x821, o19x846, o19x848, o19x5158, o19x856,
   o19x857, o19x5159, o19x5160, o19x5161, o19x5145, o19x861, o19x981, o19x916, o19x1054,
   o19x1589, o19x5162, o19x5163, o19x1577] q19x7f0Part0017 q19x7f0Part0022 q19x7f0Part0027
    q19x7f0Part0032)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0034 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0035 : Tree := (.leaf [o19x5156, o19x1440, o19x823, o19x5176,
    o19x1574])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0036 : Tree := (.leaf [o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0037 : Tree := (.leaf [o19x844,o19x1440,o19x5136,o19x823])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0038 : Tree := (.leaf
    [o19x1440,o19x823,o19x891,o19x1574,o19x1068])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0039 : Tree := (.split [o19x841,
   o19x5132, o19x831, o19x1463] q19x7f0Part0035 q19x7f0Part0036 q19x7f0Part0037
    q19x7f0Part0038)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0040 : Tree := (.leaf [o19x841,o19x1068])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0041 : Tree := (.leaf [o19x857,o19x1068,o19x913])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0042 : Tree := (.leaf [o19x857,o19x5145])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0043 : Tree := (.leaf [o19x969,o19x1068])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0044 : Tree := (.split [o19x844,o19x848,o19x5161,o19x1053]
    q19x7f0Part0040 q19x7f0Part0041 q19x7f0Part0042 q19x7f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0045 : Tree := (.leaf [o19x841,o19x5136,o19x823])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0046 : Tree := (.leaf [o19x5161])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0047 : Tree := (.leaf [o19x5136,o19x5151])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0048 : Tree := (.leaf [o19x841])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0049 : Tree := (.split [o19x844,o19x848,o19x5145,o19x5146]
    q19x7f0Part0045 q19x7f0Part0046 q19x7f0Part0047 q19x7f0Part0048)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0050 : Tree := (.leaf [o19x969, o19x5132,
   o19x5156, o19x831])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0051 : Tree := (.leaf [o19x969,o19x844])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0052 : Tree := (.leaf [o19x844,o19x1463])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0053 : Tree := (.leaf
    [o19x969,o19x5132,o19x5156,o19x1058,o19x5177])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0054 : Tree := (.split [o19x841, o19x891, o19x892, o19x1574,
    o19x1068, o19x1053] q19x7f0Part0050 q19x7f0Part0051 q19x7f0Part0052 q19x7f0Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0055 : Tree := (.split [o19x5148, o19x814, o19x888, o19x5133,
    o19x5149, o19x5157, o19x5135, o19x818, o19x5164,
   o19x5137, o19x5150, o19x821, o19x846, o19x5140, o19x1060, o19x1061, o19x830, o19x5152,
   o19x5155, o19x5174, o19x834, o19x5175, o19x861, o19x1054, o19x1589] q19x7f0Part0039
    q19x7f0Part0044 q19x7f0Part0049 q19x7f0Part0054)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0056 : Tree := (.split [o19x5111, o19x5112, o19x5113,
    o19x763, o19x766, o19x5114, o19x5115,
    o19x5116, o19x768, o19x5117, o19x5118, o19x775, o19x776, o19x1064, o19x781, o19x782,
    o19x5119, o19x5120, o19x1424, o19x5121, o19x786, o19x5122, o19x5123, o19x5124, o19x791,
    o19x5125, o19x5126, o19x793, o19x1446, o19x928, o19x802, o19x804, o19x1087, o19x806, o19x807,
    o19x5127, o19x5128, o19x5129, o19x5130, o19x5131] q19x7f0Part0012 q19x7f0Part0033
    q19x7f0Part0034 q19x7f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0057 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0058 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0059 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0060 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0061 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0062 : Tree := (.split [o19x5167, o19x5111, o19x844, o19x971,
    o19x5178, o19x5179, o19x5180, o19x5181, o19x823,
   o19x848, o19x5182, o19x5158, o19x889, o19x857, o19x973, o19x5183, o19x977, o19x5184, o19x5185,
   o19x5186, o19x5187, o19x981, o19x5163, o19x5127, o19x5188] q19x7f0Part0058 q19x7f0Part0059
    q19x7f0Part0060 q19x7f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0064 : Tree := (.leaf [o19x5211,o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0065 : Tree := (.leaf [o19x804])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0066 : Tree := (.leaf [o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0067 : Tree := (.split [o19x840, o19x969, o19x5209, o19x5210,
    o19x5114, o19x5140, o19x830, o19x782, o19x1087] q19x7f0Part0063 q19x7f0Part0064
    q19x7f0Part0065 q19x7f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0068 : Tree := (.leaf [o19x969, o19x5114, o19x5140, o19x830,
    o19x804,
   o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0069 : Tree := (.leaf
    [o19x5213,o19x848,o19x878,o19x5214,o19x873,o19x907,o19x1535,o19x882])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0070 : Tree := (.leaf
    [o19x5213,o19x848,o19x5140,o19x5215,o19x873,o19x907,o19x837,o19x1577,o19x5216])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0071 : Tree := (.leaf
    [o19x969,o19x5213,o19x5140,o19x5215,o19x907,o19x837])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0072 : Tree := (.split [o19x5148, o19x5210, o19x5116,
    o19x1080, o19x5182, o19x5211, o19x857, o19x5212,
   o19x1581, o19x1084, o19x802, o19x1097] q19x7f0Part0068 q19x7f0Part0069 q19x7f0Part0070
    q19x7f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0073 : Tree := (.leaf [o19x969, o19x5126])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0074 : Tree := (.leaf [o19x5210,o19x848])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0075 : Tree := (.leaf [o19x848,o19x5126])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0076 : Tree := (.leaf [o19x969,o19x5210,o19x5211])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0077 : Tree := (.split [o19x5148, o19x5209, o19x5114,
    o19x5116, o19x5140, o19x857, o19x830, o19x782, o19x802,
   o19x804, o19x1087, o19x1577, o19x5216] q19x7f0Part0073 q19x7f0Part0074 q19x7f0Part0075
    q19x7f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0078 : Tree := (.leaf [o19x5209, o19x5114])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0079 : Tree := (.leaf [o19x5213,o19x5215,o19x907,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0080 : Tree := (.leaf [o19x5209,o19x5114,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0081 : Tree := (.leaf
    [o19x5209,o19x5114,o19x5217,o19x5215,o19x1097])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0082 : Tree := (.split [o19x840, o19x969, o19x5210, o19x5140,
    o19x1080, o19x5182, o19x5211, o19x5212, o19x837,
   o19x1581, o19x1087] q19x7f0Part0078 q19x7f0Part0079 q19x7f0Part0080 q19x7f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0083 : Tree := (.split [o19x5203, o19x5113, o19x888,
    o19x5133, o19x5134,
   o19x763, o19x5157, o19x1058, o19x818, o19x5117, o19x846, o19x770, o19x1060, o19x1061, o19x889,
   o19x775, o19x776, o19x1064, o19x5152, o19x781, o19x1067, o19x5204, o19x892, o19x5205,
   o19x5122, o19x5123, o19x858, o19x5206, o19x913, o19x1446, o19x869, o19x5207, o19x5208]
    q19x7f0Part0067 q19x7f0Part0072 q19x7f0Part0077 q19x7f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0084 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0085 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0086 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0088 : Tree := (.leaf [o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0089 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0090 : Tree := (.leaf [o19x5228])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0091 : Tree := (.split [o19x967,o19x1102,o19x5227]
    q19x7f0Part0087 q19x7f0Part0088 q19x7f0Part0089 q19x7f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0092 : Tree := (.split [o19x5218, o19x888, o19x5134,
    o19x5213, o19x1397, o19x5219, o19x894, o19x846, o19x5220,
   o19x5221, o19x1080, o19x878, o19x5214, o19x5182, o19x5211, o19x898, o19x5222, o19x5141,
   o19x5223, o19x857, o19x1082, o19x1064, o19x5142, o19x780, o19x5224, o19x873, o19x907,
   o19x1571, o19x1096, o19x802, o19x1535, o19x5225, o19x882, o19x1097, o19x5226] q19x7f0Part0084
    q19x7f0Part0085 q19x7f0Part0086 q19x7f0Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0093 : Tree := (.leaf [o19x844, o19x5114, o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0094 : Tree := (.leaf
    [o19x5168,o19x5213,o19x5219,o19x894,o19x5171,o19x5173])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0095 : Tree := (.leaf
    [o19x844,o19x5168,o19x5171,o19x5173,o19x1087])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0096 : Tree := (.leaf
    [o19x5114,o19x5219,o19x892,o19x1087,o19x5208])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0097 : Tree := (.split [o19x5111, o19x888, o19x5133,
    o19x5134, o19x818, o19x5140, o19x1060, o19x775,
   o19x1064, o19x782, o19x873, o19x5205, o19x5233, o19x5122, o19x5123, o19x913, o19x1446,
   o19x916, o19x1577] q19x7f0Part0093 q19x7f0Part0094 q19x7f0Part0095 q19x7f0Part0096)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0098 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0099 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0100 : Tree := (.leaf [o19x5140, o19x782,
   o19x5208])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0101 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0102 : Tree := (.leaf [o19x5147])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0103 : Tree := (.leaf
    [o19x894,o19x5152,o19x5205,o19x1084,o19x1535])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0104 : Tree := (.split [o19x5210, o19x888, o19x5134,
    o19x5213, o19x5219, o19x818, o19x1080, o19x878, o19x1060,
   o19x5214, o19x5182, o19x5211, o19x775, o19x1064, o19x1065, o19x5215, o19x873, o19x907,
   o19x5233, o19x5123, o19x1581, o19x913, o19x5173, o19x882, o19x1097] q19x7f0Part0100
    q19x7f0Part0101 q19x7f0Part0102 q19x7f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0105 : Tree := (.split [o19x5148, o19x5203, o19x763,
    o19x5157, o19x5229, o19x5116, o19x5117, o19x846, o19x848,
   o19x857, o19x776, o19x780, o19x781, o19x5159, o19x5212, o19x5230, o19x5231, o19x5204, o19x858,
   o19x5232, o19x1099, o19x802, o19x804, o19x5207, o19x1101, o19x5162, o19x5163, o19x5216]
    q19x7f0Part0097 q19x7f0Part0098 q19x7f0Part0099 q19x7f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0106 : Tree := (.leaf [o19x5140, o19x5217, o19x5207])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0107 : Tree := (.leaf [o19x5214,o19x5217,o19x5236])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0108 : Tree := (.leaf [o19x5217,o19x5207])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0109 : Tree := (.leaf [o19x5217])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0110 : Tree := (.split [o19x5113,
   o19x5133, o19x818, o19x889, o19x781, o19x837, o19x858] q19x7f0Part0106 q19x7f0Part0107
    q19x7f0Part0108 q19x7f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0112 : Tree := (.leaf [o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0113 : Tree := (.leaf [o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0114 : Tree := (.leaf [o19x894,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0115 : Tree := (.split [o19x967,o19x5214,o19x5236]
    q19x7f0Part0111 q19x7f0Part0112 q19x7f0Part0113 q19x7f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0116 : Tree := (.leaf [o19x889,
   o19x837, o19x5207])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0117 : Tree := (.leaf [o19x894])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0118 : Tree := (.leaf [o19x5148,o19x5122,o19x5207])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0119 : Tree := (.leaf [o19x5217])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0120 : Tree := (.split [o19x5113, o19x5133, o19x818,
    o19x5214, o19x781, o19x5236, o19x858] q19x7f0Part0116 q19x7f0Part0117 q19x7f0Part0118
    q19x7f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0121 : Tree := (.leaf [o19x5238,
   o19x837, o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0122 : Tree := (.leaf [o19x967,o19x5236,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0123 : Tree := (.leaf [o19x5214,o19x5236])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0124 : Tree := (.leaf
    [o19x5238,o19x5214,o19x5236,o19x837,o19x1544])
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0125 : Tree := (.split [o19x5113, o19x818, o19x1061, o19x889,
    o19x5217, o19x5237, o19x1623] q19x7f0Part0121 q19x7f0Part0122 q19x7f0Part0123
    q19x7f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0126 : Tree := (.split [o19x969, o19x5203, o19x5210, o19x888,
    o19x5134, o19x5213, o19x5157, o19x5219, o19x5234,
   o19x5117, o19x846, o19x5221, o19x1080, o19x770, o19x1060, o19x5182, o19x5211, o19x1114,
   o19x5222, o19x1064, o19x1065, o19x5152, o19x5224, o19x5212, o19x5215, o19x5205, o19x907,
   o19x5123, o19x1581, o19x5235, o19x802, o19x1535, o19x1418, o19x1097] q19x7f0Part0110
    q19x7f0Part0115 q19x7f0Part0120 q19x7f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0127 : Tree := (.split [o19x5189, o19x876, o19x762, o19x5149,
    o19x5135, o19x5190, o19x5137, o19x5150, o19x5191,
   o19x1592, o19x856, o19x973, o19x1047, o19x963, o19x1048, o19x5192, o19x1050, o19x5193,
   o19x5177, o19x5194, o19x861, o19x862, o19x981, o19x5195, o19x1602, o19x1053, o19x1054,
   o19x5196, o19x5197, o19x928, o19x1056, o19x5198, o19x5199, o19x5127, o19x5200, o19x808,
   o19x1057, o19x5201, o19x5202] q19x7f0Part0083 q19x7f0Part0092 q19x7f0Part0105
    q19x7f0Part0126)
/-- Generated certificate helper. -/
noncomputable def q19x7f0Part0128 : Tree := (.split [] q19x7f0Part0056 q19x7f0Part0057
    q19x7f0Part0062 q19x7f0Part0127)

/-- Generated certificate tree. -/
noncomputable def q19x7f0 : Tree := q19x7f0Part0128
theorem okq19x7f0 : (covered 19 dirs19 (3, 3, 5) (1, 0, 0) (0, 1, 1) q19x7f0 |||
  (sunMask% [
      "2z118/11z35/200000001004z11/4z31/4z301/1z318/64z34/4880000000018z34/1000000002",
      "002400000002z180/4z39/800040001z44/902z13/408z41/42z12/8z140/2z522/8z306/1004z",
      "18/800011z11/8z51/611z26/211044000000008z150/1z73/44z10/2z24/41000000001z175/1",
      "84z10/21004z233/8001z560/202z10/8z33/2z54/4z42/80021104z134/2z16/2z48/4z33/42z",
      "10/1z30/20c41880000000004440"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
