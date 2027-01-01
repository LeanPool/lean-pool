/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p53 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool53` for the quad geo pool6p53 case. -/
noncomputable abbrev gPool6p53_pool53_part_0000 : BasePool := (.leaf ⟨((6335, 2180, 4840), (-5308,
    2681, 5740), (-56, -7508, 3455)), 2, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0001 : BasePool := (.leaf ⟨((-2345, -1160, -7840),
    (-3448,
    7511,
    -80), (7136, 3248, -2615)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0002 : BasePool := (.node gPool6p53_pool53_part_0000
    gPool6p53_pool53_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0003 : BasePool := (.leaf ⟨((6047, 4196, 3760), (3196,
    -7097,
    2780), (4640, -580, -6815)), 2, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0004 : BasePool := (.leaf ⟨((-8063, 1000, -1516), (680,
    -4735,
    -6740), (-1684, -6700, 4537)), 2, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0005 : BasePool := (.node gPool6p53_pool53_part_0003
    gPool6p53_pool53_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0006 : BasePool := (.node gPool6p53_pool53_part_0002
    gPool6p53_pool53_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0007 : BasePool := (.leaf ⟨((-3935, 3760, -6220),
    (3104, 7265, 2428), (6572, -1180, -4871)), 2, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0008 : BasePool := (.leaf ⟨((-6599, 4900, -868), (4732,
    6625, 1424), (1540, 640, -8095)), 2, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0009 : BasePool := (.node gPool6p53_pool53_part_0007
    gPool6p53_pool53_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0010 : BasePool := (.leaf ⟨((-5695, -1240, 5860), (5704,
    1345, 5828), (-1828, 8060, -71)), 2, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0011 : BasePool := (.leaf ⟨((1193, 8120, 976), (-200,
    1015,
    -8200), (-8176, 1160, 343)), 2, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0012 : BasePool := (.node gPool6p53_pool53_part_0010
    gPool6p53_pool53_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0013 : BasePool := (.node gPool6p53_pool53_part_0009
    gPool6p53_pool53_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0014 : BasePool := (.node gPool6p53_pool53_part_0006
    gPool6p53_pool53_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0015 : BasePool := (.leaf ⟨((6185, -160,
    -5480), (1504, -7895, 1928), (-5272, -2440, -5879)), 2, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0016 : BasePool := (.leaf ⟨((5921, 3380,
    4672), (4372, 1735, -6796), (-3760, 7340, -545)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0017 : BasePool := (.node gPool6p53_pool53_part_0015
    gPool6p53_pool53_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0018 : BasePool := (.leaf ⟨((7895, -160,
    2440), (-1504, 6185, 5272), (-1928, -5480, 5879)), 2, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0019 : BasePool := (.leaf ⟨((3847, 6580,
    -3196), (6580, -1535, 4760), (3196, -4760, -5953)), 2, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0020 : BasePool := (.node gPool6p53_pool53_part_0018
    gPool6p53_pool53_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0021 : BasePool := (.node gPool6p53_pool53_part_0017
    gPool6p53_pool53_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0022 : BasePool := (.leaf ⟨((-7169, -200, -4108), (-2792,
    -5825, 5156), (-3020, 5860, 4985)), 2, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0023 : BasePool := (.leaf ⟨((-4703, -80, -6796), (-3200,
    -7265, 2300), (-5996, 3940, 4103)), 2, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0024 : BasePool := (.node gPool6p53_pool53_part_0022
    gPool6p53_pool53_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0025 : BasePool := (.leaf ⟨((5831, 3740, -4508), (-1508,
    7105, 3944), (5660, -1960, 5695)), 2, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0026 : BasePool := (.leaf ⟨((-8095, -1660, 160), (1436,
    -6535, 4852), (-848, 4780, 6689)), 2, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0027 : BasePool := (.node gPool6p53_pool53_part_0025
    gPool6p53_pool53_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0028 : BasePool := (.node gPool6p53_pool53_part_0024
    gPool6p53_pool53_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0029 : BasePool := (.node gPool6p53_pool53_part_0021
    gPool6p53_pool53_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0030 : BasePool := (.node gPool6p53_pool53_part_0014
    gPool6p53_pool53_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0031 : BasePool := (.leaf ⟨((-7423, 3464, -1100), (-1336,
    -4927, -6500), (-3380, -5660,
    4985)), 2, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0032 : BasePool := (.leaf ⟨((-7777, -1564, 2320), (2564,
    -6727, 4060), (1120, 4540, 6815)),
    2, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0033 : BasePool := (.node gPool6p53_pool53_part_0031
    gPool6p53_pool53_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0034 : BasePool := (.leaf ⟨((-8119, -1408, 640), (-640,
    -55,
    -8240), (1408, -8144, -55)), 2,
    4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0035 : BasePool := (.leaf ⟨((-5825, -200, -5860), (-2792,
    -7169, 3020), (-5156, 4108, 4985)), 2, 4, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0036 : BasePool := (.node gPool6p53_pool53_part_0034
    gPool6p53_pool53_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0037 : BasePool := (.node gPool6p53_pool53_part_0033
    gPool6p53_pool53_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0038 : BasePool := (.leaf ⟨((7673, 2036, -2300), (-2836,
    7073, -3200), (1180, 3760, 7265)),
    2, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0039 : BasePool := (.leaf ⟨((-8225, -800, 140), (-592,
    6881,
    4540), (-556, 4508, -6905)), 2, 4, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0040 : BasePool := (.node gPool6p53_pool53_part_0038
    gPool6p53_pool53_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0041 : BasePool := (.leaf ⟨((-7255, -3760, 1240), (-3632,
    7351, 1040), (-1576, 368, -8105)), 2, 4,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0042 : BasePool := (.leaf ⟨((2233, 4756, 6380), (2156,
    6017,
    -5240), (-7660, 3080, 385)), 2, 4, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0043 : BasePool := (.node gPool6p53_pool53_part_0041
    gPool6p53_pool53_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0044 : BasePool := (.node gPool6p53_pool53_part_0040
    gPool6p53_pool53_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0045 : BasePool := (.node gPool6p53_pool53_part_0037
    gPool6p53_pool53_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0046 : BasePool := (.leaf ⟨((3455, 4460, 6040), (-428,
    -6521, 5060), (7496, -2428,
    -2495)), 2, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0047 : BasePool := (.leaf ⟨((5855, 4460, 3760), (-2612,
    -2759, 7340), (5216, -6388,
    -545)), 2, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0048 : BasePool := (.node gPool6p53_pool53_part_0046
    gPool6p53_pool53_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0049 : BasePool := (.leaf ⟨((-97, 4196, 7120), (-7804,
    2297,
    -1460), (-2720,
    -6740, 3935)), 2, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0050 : BasePool := (.leaf ⟨((-6665, -680, -4840), (-4840,
    2057, 6376), (680, 7976,
    -2057)), 2, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0051 : BasePool := (.node gPool6p53_pool53_part_0049
    gPool6p53_pool53_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0052 : BasePool := (.node gPool6p53_pool53_part_0048
    gPool6p53_pool53_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0053 : BasePool := (.leaf ⟨((-4865, -5960, 3020), (6680,
    -4417, 2044),
    (140, 3644, 7417)), 2, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0054 : BasePool := (.leaf ⟨((7615, -3140, 680), (580,
    -377,
    -8236), (3160,
    7636, -127)), 2, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0055 : BasePool := (.node gPool6p53_pool53_part_0053
    gPool6p53_pool53_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0056 : BasePool := (.leaf ⟨((-575, -7064, -4252), (-2360,
    4225, -6700),
    (7900, 748, -2311)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0057 : BasePool := (.leaf ⟨((1535, 8120, -140), (-8120,
    1537, 116), (140, 116,
    8263)), 2, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0058 : BasePool := (.node gPool6p53_pool53_part_0056
    gPool6p53_pool53_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0059 : BasePool := (.node gPool6p53_pool53_part_0055
    gPool6p53_pool53_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0060 : BasePool := (.node gPool6p53_pool53_part_0052
    gPool6p53_pool53_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0061 : BasePool := (.node gPool6p53_pool53_part_0045
    gPool6p53_pool53_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0062 : BasePool := (.node gPool6p53_pool53_part_0030
    gPool6p53_pool53_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0063 : BasePool := (.leaf ⟨((5545, 4456, 4208),
    (-4840, 6665, -680), (-3760, -2008, 7081)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0064 : BasePool := (.leaf ⟨((3265, -1700, 7400),
    (-1700, 7687, 2516), (-7400, -2516, 2687)), 2, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0065 : BasePool := (.node gPool6p53_pool53_part_0063
    gPool6p53_pool53_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0066 : BasePool := (.leaf ⟨((-6215, -4820,
    2540), (-1420, 5153, 6304), (-5260, 4304, -4703)), 2, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0067 : BasePool := (.leaf ⟨((4735, -4760,
    4820), (5800, 5887, 116), (-3500, 3316, 6713)), 2, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0068 : BasePool := (.node gPool6p53_pool53_part_0066
    gPool6p53_pool53_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0069 : BasePool := (.node gPool6p53_pool53_part_0065
    gPool6p53_pool53_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0070 : BasePool := (.leaf ⟨((65,
    -4732, -6776), (7420, -2951, 2132), (-3640, -6100, 4225)), 2, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0071 : BasePool := (.leaf ⟨((-3385,
    -5524, -5132), (-7540, 2465, 2320), (-20, 5632, -6049)), 2, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0072 : BasePool := (.node gPool6p53_pool53_part_0070
    gPool6p53_pool53_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0073 : BasePool := (.leaf ⟨((7255, 3928, -496), (1240,
    -1271, 8072), (3760, -7160, -1705)), 2, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0074 : BasePool := (.leaf ⟨((-1985, -7400, -3100),
    (-5480,
    3583, -5044), (5860, 844, -5767)), 2, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0075 : BasePool := (.node gPool6p53_pool53_part_0073
    gPool6p53_pool53_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0076 : BasePool := (.node gPool6p53_pool53_part_0072
    gPool6p53_pool53_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0077 : BasePool := (.node gPool6p53_pool53_part_0069
    gPool6p53_pool53_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0078 : BasePool := (.leaf ⟨((-2785, -580, -7760), (7780,
    -377, -2764), (-160, -8236, 673)), 2, 6,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0079 : BasePool := (.leaf ⟨((-185, 8212, -916), (-4780,
    641,
    6712), (6740, 680, 4735)), 2, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0080 : BasePool := (.node gPool6p53_pool53_part_0078
    gPool6p53_pool53_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0081 : BasePool := (.leaf ⟨((-2975, -4508, -6256),
    (-2300,
    6919, -3892), (7360, 340, -3745)), 2, 6, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0082 : BasePool := (.leaf ⟨((3335, 6380, 4060), (-1460,
    4897, -6496), (-7420, 1904, 3103)), 2, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0083 : BasePool := (.node gPool6p53_pool53_part_0081
    gPool6p53_pool53_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0084 : BasePool := (.node gPool6p53_pool53_part_0080
    gPool6p53_pool53_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0085 : BasePool := (.leaf ⟨((7175, -3364, -2348), (-2140,
    -7105, 3640), (-3500, -2552, -7039)), 2,
    6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0086 : BasePool := (.leaf ⟨((4255, 1072, 7004), (-5440,
    5729, 2428), (-4540, -5860, 3655)), 2, 6, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0087 : BasePool := (.node gPool6p53_pool53_part_0085
    gPool6p53_pool53_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0088 : BasePool := (.leaf ⟨((7295, -2668, 2824), (2260,
    7801, 1532), (-3160, -580, 7615)), 2, 6, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0089 : BasePool := (.leaf ⟨((-6215, 4924, -2332), (-5060,
    -3905, 5240), (2020, 5368, 5951)), 2, 6, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0090 : BasePool := (.node gPool6p53_pool53_part_0088
    gPool6p53_pool53_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0091 : BasePool := (.node gPool6p53_pool53_part_0087
    gPool6p53_pool53_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0092 : BasePool := (.node gPool6p53_pool53_part_0084
    gPool6p53_pool53_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0093 : BasePool := (.node gPool6p53_pool53_part_0077
    gPool6p53_pool53_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0094 : BasePool := (.leaf ⟨((-6985, 4400, 400), (-3760,
    -6313, 3784), (2320,
    3016, 7337)), 2, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0095 : BasePool := (.leaf ⟨((5473, -5200, 3364), (2720,
    -2015, -7540), (5564, 6100,
    377)), 3, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0096 : BasePool := (.node gPool6p53_pool53_part_0094
    gPool6p53_pool53_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0097 : BasePool := (.leaf ⟨((71, 5860, 5828), (-1828,
    5695,
    -5704), (-8060, -1240,
    1345)), 3, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0098 : BasePool := (.leaf ⟨((-7489, -1880, 2948), (3448,
    -2815, 6964), (-580, 7540, 3335)),
    3, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0099 : BasePool := (.node gPool6p53_pool53_part_0097
    gPool6p53_pool53_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0100 : BasePool := (.node gPool6p53_pool53_part_0096
    gPool6p53_pool53_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0101 : BasePool := (.leaf ⟨((-7511, 1160, -3248), (-248,
    -7945, -2264), (-3440,
    -1960, 7255)), 3, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0102 : BasePool := (.leaf ⟨((6335, 4840, 2180), (56,
    -3455,
    7508), (5308, -5740,
    -2681)), 3, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0103 : BasePool := (.node gPool6p53_pool53_part_0101
    gPool6p53_pool53_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0104 : BasePool := (.leaf ⟨((7255, -1960, -3440), (-2264,
    -7945, -248), (-3248,
    1160, -7511)), 3, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0105 : BasePool := (.leaf ⟨((7673, -2300, 2036), (1180,
    7265, 3760), (-2836, -3200,
    7073)), 3, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0106 : BasePool := (.node gPool6p53_pool53_part_0104
    gPool6p53_pool53_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0107 : BasePool := (.node gPool6p53_pool53_part_0103
    gPool6p53_pool53_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0108 : BasePool := (.node gPool6p53_pool53_part_0100
    gPool6p53_pool53_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0109 : BasePool := (.leaf ⟨((-8095, 640, -1540), (-1424,
    -6625,
    4732), (-868, 4900, 6599)), 3, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0110 : BasePool := (.leaf ⟨((5825, 5860, 200), (5156,
    -4985,
    -4108),
    (-2792, 3020, -7169)), 3, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0111 : BasePool := (.node gPool6p53_pool53_part_0109
    gPool6p53_pool53_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0112 : BasePool := (.leaf ⟨((-5473, -2720, 5564), (5200,
    2015, 6100),
    (-3364, 7540, 377)), 3, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0113 : BasePool := (.leaf ⟨((-3455, -6040, -4460), (7496,
    -2495, -2428), (428,
    -5060, 6521)), 3, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0114 : BasePool := (.node gPool6p53_pool53_part_0112
    gPool6p53_pool53_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0115 : BasePool := (.node gPool6p53_pool53_part_0111
    gPool6p53_pool53_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0116 : BasePool := (.leaf ⟨((-7615, 3160, -580), (-2824,
    -7295,
    -2668), (-1532, -2260, 7801)), 3, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0117 : BasePool := (.leaf ⟨((6433, -844, -5120), (2156,
    -6983,
    3860), (-4720, -4340, -5215)), 3, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0118 : BasePool := (.node gPool6p53_pool53_part_0116
    gPool6p53_pool53_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0119 : BasePool := (.leaf ⟨((-7199, 3332, 2320), (4060,
    5945, 4060), (-32, 4676, -6815)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0120 : BasePool := (.leaf ⟨((-4255, -5060, -4960),
    (-1628,
    6329,
    -5060), (6896, -1628, -4255)), 3, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0121 : BasePool := (.node gPool6p53_pool53_part_0119
    gPool6p53_pool53_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0122 : BasePool := (.node gPool6p53_pool53_part_0118
    gPool6p53_pool53_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0123 : BasePool := (.node gPool6p53_pool53_part_0115
    gPool6p53_pool53_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0124 : BasePool := (.node gPool6p53_pool53_part_0108
    gPool6p53_pool53_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0125 : BasePool := (.node gPool6p53_pool53_part_0093
    gPool6p53_pool53_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0126 : BasePool := (.node gPool6p53_pool53_part_0062
    gPool6p53_pool53_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0127 : BasePool := (.leaf ⟨((7175, -4100, 140), (-3812,
    -6559, 3280), (-1516, -2912, -7585)), 3, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0128 : BasePool := (.leaf ⟨((-5695, 5860, -1240), (1828,
    71,
    -8060), (-5704, -5828, -1345)), 3, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0129 : BasePool := (.node gPool6p53_pool53_part_0127
    gPool6p53_pool53_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0130 : BasePool := (.leaf ⟨((6185, -5480, -160), (5272,
    5879, 2440), (-1504, -1928, 7895)), 3, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0131 : BasePool := (.leaf ⟨((5921, 4672, 3380), (3760,
    545,
    -7340), (-4372, 6796, -1735)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0132 : BasePool := (.node gPool6p53_pool53_part_0130
    gPool6p53_pool53_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0133 : BasePool := (.node gPool6p53_pool53_part_0129
    gPool6p53_pool53_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0134 : BasePool := (.leaf ⟨((4703, 6796, 80), (-5996,
    4103,
    3940), (3200, -2300, 7265)), 3, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0135 : BasePool := (.leaf ⟨((-3647, -5404, 5080), (-7004,
    647, -4340), (2440, -6220, -4865)), 3, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0136 : BasePool := (.node gPool6p53_pool53_part_0134
    gPool6p53_pool53_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0137 : BasePool := (.leaf ⟨((1985, 3100, 7400), (5860,
    -5767, 844), (5480, 5044, -3583)), 3, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0138 : BasePool := (.leaf ⟨((6535, 5060, -20), (1660,
    -2113,
    7816), (4780, -6184, -2687)), 3, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0139 : BasePool := (.node gPool6p53_pool53_part_0137
    gPool6p53_pool53_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0140 : BasePool := (.node gPool6p53_pool53_part_0136
    gPool6p53_pool53_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0141 : BasePool := (.node gPool6p53_pool53_part_0133
    gPool6p53_pool53_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0142 : BasePool := (.leaf ⟨((2785, 7760, 580), (-160,
    673,
    -8236), (-7780, 2764, 377)), 3,
    5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0143 : BasePool := (.leaf ⟨((-6185, -5272, 1504), (5480,
    -5879, 1928), (-160, 2440, 7895)), 3, 5, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0144 : BasePool := (.node gPool6p53_pool53_part_0142
    gPool6p53_pool53_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0145 : BasePool := (.leaf ⟨((-185, -916, 8212), (6740,
    4735,
    680), (-4780, 6712, 641)), 3, 5, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0146 : BasePool := (.leaf ⟨((-2975, -6256, -4508), (7360,
    -3745, 340), (-2300, -3892, 6919)), 3, 5, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0147 : BasePool := (.node gPool6p53_pool53_part_0145
    gPool6p53_pool53_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0148 : BasePool := (.node gPool6p53_pool53_part_0144
    gPool6p53_pool53_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0149 : BasePool := (.leaf ⟨((-6215, -2332, 4924), (2020,
    5951, 5368), (-5060, 5240, -3905)),
    3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0150 : BasePool := (.leaf ⟨((-7895, 1856, -1592), (-640,
    3625, 7400), (2360, 7192, -3319)), 3, 5,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0151 : BasePool := (.node gPool6p53_pool53_part_0149
    gPool6p53_pool53_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0152 : BasePool := (.leaf ⟨((-7175, 2348, 3364), (3500,
    7039, 2552), (-2140, 3640, -7105)), 3, 5,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0153 : BasePool := (.leaf ⟨((-4255, -7004, -1072), (4540,
    -3655, 5860), (-5440, 2428, 5729)), 3, 5, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0154 : BasePool := (.node gPool6p53_pool53_part_0152
    gPool6p53_pool53_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0155 : BasePool := (.node gPool6p53_pool53_part_0151
    gPool6p53_pool53_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0156 : BasePool := (.node gPool6p53_pool53_part_0148
    gPool6p53_pool53_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0157 : BasePool := (.node gPool6p53_pool53_part_0141
    gPool6p53_pool53_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0158 : BasePool := (.leaf ⟨((6665, -2360, 4280), (4280,
    6313, -3184),
    (-2360, 4784, 6313)), 3, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0159 : BasePool := (.leaf ⟨((7615, -3196, 328), (3140,
    7225,
    -2500), (680,
    2428, 7871)), 3, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0160 : BasePool := (.node gPool6p53_pool53_part_0158
    gPool6p53_pool53_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0161 : BasePool := (.leaf ⟨((-1505, -7072, -4004),
    (-1040,
    -3871, 7228),
    (-8060, 1820, -185)), 3, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0162 : BasePool := (.leaf ⟨((-4865, 3020, -5960), (140,
    7417, 3644), (6680,
    2044, -4417)), 3, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0163 : BasePool := (.node gPool6p53_pool53_part_0161
    gPool6p53_pool53_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0164 : BasePool := (.node gPool6p53_pool53_part_0160
    gPool6p53_pool53_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0165 : BasePool := (.leaf ⟨((7615, 680, -3140), (3160,
    -127,
    7636),
    (580, -8236, -377)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0166 : BasePool := (.leaf ⟨((6905, 3676, -2668), (860,
    -5825, -5800), (-4460,
    4568, -5249)), 3, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0167 : BasePool := (.node gPool6p53_pool53_part_0165
    gPool6p53_pool53_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0168 : BasePool := (.leaf ⟨((-2345, -3448, -7136), (1160,
    -7511, 3248),
    (-7840, -80, 2615)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0169 : BasePool := (.leaf ⟨((-4865, -6580, -1160), (5260,
    -2887, -5684), (4120,
    -4084, 5887)), 3, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0170 : BasePool := (.node gPool6p53_pool53_part_0168
    gPool6p53_pool53_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0171 : BasePool := (.node gPool6p53_pool53_part_0167
    gPool6p53_pool53_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0172 : BasePool := (.node gPool6p53_pool53_part_0164
    gPool6p53_pool53_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0173 : BasePool := (.leaf ⟨((-8135, -892, 1156), (-580,
    -4031, -7192), (1340, -7160, 3905)), 3, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0174 : BasePool := (.leaf ⟨((6665, 4840, 680), (-680,
    2057,
    -7976), (-4840, 6376, 2057)), 3, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0175 : BasePool := (.node gPool6p53_pool53_part_0173
    gPool6p53_pool53_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0176 : BasePool := (.leaf ⟨((-1535, 140, -8120), (140,
    8263,
    116), (8120, -116, -1537)), 3, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0177 : BasePool := (.leaf ⟨((-3265, -7400, 1700), (-7400,
    2687, -2516),
    (1700, -2516, -7687)), 3, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0178 : BasePool := (.node gPool6p53_pool53_part_0176
    gPool6p53_pool53_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0179 : BasePool := (.node gPool6p53_pool53_part_0175
    gPool6p53_pool53_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0180 : BasePool := (.leaf ⟨((-6535, 1660, -4780), (5060,
    2113, -6184), (-20, -7816, -2687)), 3, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0181 : BasePool := (.leaf ⟨((-1375, -2576, -7732), (7360,
    2975,
    -2300), (3500, -7268, 1799)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0182 : BasePool := (.node gPool6p53_pool53_part_0180
    gPool6p53_pool53_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0183 : BasePool := (.leaf ⟨((6665, -3464, -3448), (2360,
    -2825, 7400), (-4280, -6952, -1289)), 3, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0184 : BasePool := (.leaf ⟨((4735, 4820, -4760), (-3500,
    6713, 3316), (5800, 116, 5887)), 3, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0185 : BasePool := (.node gPool6p53_pool53_part_0183
    gPool6p53_pool53_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0186 : BasePool := (.node gPool6p53_pool53_part_0182
    gPool6p53_pool53_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0187 : BasePool := (.node gPool6p53_pool53_part_0179
    gPool6p53_pool53_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0188 : BasePool := (.node gPool6p53_pool53_part_0172
    gPool6p53_pool53_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0189 : BasePool := (.node gPool6p53_pool53_part_0157
    gPool6p53_pool53_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0190 : BasePool := (.leaf ⟨((-7423, 1336, -3380), (3464,
    4927, -5660), (1100, -6500, -4985)), 4, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0191 : BasePool := (.leaf ⟨((-3335, -580, -7540), (6812,
    -3809, -2720), (-3284, -7312, 2015)), 4, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0192 : BasePool := (.node gPool6p53_pool53_part_0190
    gPool6p53_pool53_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0193 : BasePool := (.leaf ⟨((-3079, -1172, -7580),
    (-3860,
    7295, 440), (6628, 3704, -3265)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0194 : BasePool := (.leaf ⟨((3167, 5356, 5440), (6644,
    967,
    -4820), (-3760, 6220, -3935)), 4, 1, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0195 : BasePool := (.node gPool6p53_pool53_part_0193
    gPool6p53_pool53_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0196 : BasePool := (.node gPool6p53_pool53_part_0192
    gPool6p53_pool53_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0197 : BasePool := (.leaf ⟨((4105, 6440, -3160), (-4648,
    5161, 4480), (5464, -448, 6185)), 4, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0198 : BasePool := (.leaf ⟨((1537, 116, 8120), (-8116,
    -263,
    1540), (280, -8260, 65)), 4, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0199 : BasePool := (.node gPool6p53_pool53_part_0197
    gPool6p53_pool53_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0200 : BasePool := (.leaf ⟨((6665, -680, 4840), (-2008,
    7081, 3760), (-4456, -4208, 5545)), 4, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0201 : BasePool := (.leaf ⟨((-1375, -4400, -6860),
    (-6272,
    -3871, 3740), (-5204, 5828, -2695)), 4, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0202 : BasePool := (.node gPool6p53_pool53_part_0200
    gPool6p53_pool53_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0203 : BasePool := (.node gPool6p53_pool53_part_0199
    gPool6p53_pool53_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0204 : BasePool := (.node gPool6p53_pool53_part_0196
    gPool6p53_pool53_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0205 : BasePool := (.leaf ⟨((-8191, 1012, -440), (1100,
    7225, -3860), (-88, -3884, -7295)), 4, 1,
    20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0206 : BasePool := (.leaf ⟨((-7423, -3380, 1336), (1100,
    -4985, -6500), (3464, -5660, 4927)), 4, 2, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0207 : BasePool := (.node gPool6p53_pool53_part_0205
    gPool6p53_pool53_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0208 : BasePool := (.leaf ⟨((-3335, -7540, -580), (3284,
    -2015, 7312), (-6812, 2720, 3809)), 4, 2,
    3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0209 : BasePool := (.leaf ⟨((4105, -3160, 6440), (5464,
    6185, -448), (-4648, 4480, 5161)), 4, 2, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0210 : BasePool := (.node gPool6p53_pool53_part_0208
    gPool6p53_pool53_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0211 : BasePool := (.node gPool6p53_pool53_part_0207
    gPool6p53_pool53_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0212 : BasePool := (.leaf ⟨((-1537, -8120, -116), (-280,
    -65, 8260), (-8116, 1540, -263)),
    4, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0213 : BasePool := (.leaf ⟨((7945, -1960, 1160), (-2264,
    -7255, 3248), (248, -3440, -7511)), 4, 2,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0214 : BasePool := (.node gPool6p53_pool53_part_0212
    gPool6p53_pool53_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0215 : BasePool := (.leaf ⟨((3079, 7580, 1172), (-6628,
    3265, -3704), (-3860, 440, 7295)), 4, 2,
    7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0216 : BasePool := (.leaf ⟨((-3167, -5440, -5356), (3760,
    3935, -6220), (6644, -4820, 967)), 4, 2, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0217 : BasePool := (.node gPool6p53_pool53_part_0215
    gPool6p53_pool53_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0218 : BasePool := (.node gPool6p53_pool53_part_0214
    gPool6p53_pool53_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0219 : BasePool := (.node gPool6p53_pool53_part_0211
    gPool6p53_pool53_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0220 : BasePool := (.node gPool6p53_pool53_part_0204
    gPool6p53_pool53_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0221 : BasePool := (.leaf ⟨((1375, 6860, 4400), (-5204,
    -2695, 5828), (6272,
    -3740, 3871)), 4, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0222 : BasePool := (.leaf ⟨((8191, 440, -1012), (-88,
    -7295,
    -3884), (-1100, 3860,
    -7225)), 4, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0223 : BasePool := (.node gPool6p53_pool53_part_0221
    gPool6p53_pool53_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0224 : BasePool := (.leaf ⟨((-7865, 2540, 20), (2444,
    7585,
    -2192), (-692, -2080,
    -7969)), 4, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0225 : BasePool := (.leaf ⟨((-2057, -2440, -7624),
    (-6920,
    -3415, 2960), (-4024, 7120,
    -1193)), 4, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0226 : BasePool := (.node gPool6p53_pool53_part_0224
    gPool6p53_pool53_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0227 : BasePool := (.node gPool6p53_pool53_part_0223
    gPool6p53_pool53_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0228 : BasePool := (.leaf ⟨((3457, 7340, -1576), (-6100,
    1735, -5300),
    (-4376, 3380, 6143)), 4, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0229 : BasePool := (.leaf ⟨((7073, -3200, 2836), (-3760,
    -7265, 1180), (2036,
    -2300, -7673)), 4, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0230 : BasePool := (.node gPool6p53_pool53_part_0228
    gPool6p53_pool53_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0231 : BasePool := (.leaf ⟨((-4001, -7120, 1268), (7232,
    -3935, 724), (-20,
    1460, 8135)), 4, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0232 : BasePool := (.leaf ⟨((1337, 7060, 4084), (-8020,
    385,
    1960), (1484, -4280,
    6913)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0233 : BasePool := (.node gPool6p53_pool53_part_0231
    gPool6p53_pool53_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0234 : BasePool := (.node gPool6p53_pool53_part_0230
    gPool6p53_pool53_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0235 : BasePool := (.node gPool6p53_pool53_part_0227
    gPool6p53_pool53_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0236 : BasePool := (.leaf ⟨((1025, 8140, 1000), (-6644,
    1415,
    -4708), (-4808, -220, 6719)), 4, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0237 : BasePool := (.leaf ⟨((-5161, -6440, 448), (-4648,
    4105,
    5464), (-4480, 3160, -6185)), 4, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0238 : BasePool := (.node gPool6p53_pool53_part_0236
    gPool6p53_pool53_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0239 : BasePool := (.leaf ⟨((-2057, -7624, -2440), (4024,
    1193, -7120), (6920, -2960, 3415)), 4, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0240 : BasePool := (.leaf ⟨((1111, 3752, 7280), (1960,
    -7255,
    3440), (7952, 1264, -1865)), 4, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0241 : BasePool := (.node gPool6p53_pool53_part_0239
    gPool6p53_pool53_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0242 : BasePool := (.node gPool6p53_pool53_part_0238
    gPool6p53_pool53_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0243 : BasePool := (.leaf ⟨((5825, -200, 5860),
    (-4168, -5951, 3940), (4124, -5732, -4295)), 4, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0244 : BasePool := (.leaf ⟨((3457, -1576, 7340),
    (4376, -6143, -3380), (6100, 5300, -1735)), 4, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0245 : BasePool := (.node gPool6p53_pool53_part_0243
    gPool6p53_pool53_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0246 : BasePool := (.leaf ⟨((-4001, 1268,
    -7120), (20, -8135, -1460), (-7232, -724, 3935)), 4, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0247 : BasePool := (.leaf ⟨((727, 4064, 7160),
    (-736, -7127, 4120), (8200, -1000, -265)), 4, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0248 : BasePool := (.node gPool6p53_pool53_part_0246
    gPool6p53_pool53_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0249 : BasePool := (.node gPool6p53_pool53_part_0245
    gPool6p53_pool53_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0250 : BasePool := (.node gPool6p53_pool53_part_0242
    gPool6p53_pool53_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0251 : BasePool := (.node gPool6p53_pool53_part_0235
    gPool6p53_pool53_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0252 : BasePool := (.node gPool6p53_pool53_part_0220
    gPool6p53_pool53_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0253 : BasePool := (.node gPool6p53_pool53_part_0189
    gPool6p53_pool53_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0254 : BasePool := (.node gPool6p53_pool53_part_0126
    gPool6p53_pool53_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0255 : BasePool := (.leaf ⟨((-1375, -4400, -6860),
    (-6752,
    4511, -1540), (4564, 5348,
    -4345)), 4, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0256 : BasePool := (.leaf ⟨((-1025, -1000, -8140),
    (-4808,
    6719, -220), (6644, 4708,
    -1415)), 4, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0257 : BasePool := (.node gPool6p53_pool53_part_0255
    gPool6p53_pool53_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0258 : BasePool := (.leaf ⟨((5161, -448, 6440), (-4480,
    -6185, 3160), (4648,
    -5464, -4105)), 4, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0259 : BasePool := (.leaf ⟨((4255, 6896, 1628), (4960,
    -4255, 5060), (5060, -1628,
    -6329)), 4, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0260 : BasePool := (.node gPool6p53_pool53_part_0258
    gPool6p53_pool53_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0261 : BasePool := (.node gPool6p53_pool53_part_0257
    gPool6p53_pool53_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0262 : BasePool := (.leaf ⟨((2425, 6236, -4852), (-5860,
    -1985, -5480),
    (-5300, 5048, 3839)), 4, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0263 : BasePool := (.leaf ⟨((-185, -8212, -916), (4780,
    641,
    -6712), (6740,
    -680, 4735)), 4, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0264 : BasePool := (.node gPool6p53_pool53_part_0262
    gPool6p53_pool53_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0265 : BasePool := (.leaf ⟨((-6335, -4840, 2180), (-5080,
    4543, -4676),
    (1540, -4924, -6457)), 4, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0266 : BasePool := (.leaf ⟨((2465, 7888, -116), (-6880,
    2209, 4012), (3860,
    -1100, 7225)), 4, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0267 : BasePool := (.node gPool6p53_pool53_part_0265
    gPool6p53_pool53_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0268 : BasePool := (.node gPool6p53_pool53_part_0264
    gPool6p53_pool53_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0269 : BasePool := (.node gPool6p53_pool53_part_0261
    gPool6p53_pool53_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0270 : BasePool := (.leaf ⟨((8225, -212, 784), (500,
    7609,
    -3188), (-640, 3220, 7585)), 4, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0271 : BasePool := (.leaf ⟨((3905, 6532, -3224), (5060,
    199,
    6532),
    (5240, -5060, -3905)), 4, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0272 : BasePool := (.node gPool6p53_pool53_part_0270
    gPool6p53_pool53_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0273 : BasePool := (.leaf ⟨((-8225, 368, -724), (800,
    2401,
    -7868),
    (-140, -7900, -2425)), 4, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0274 : BasePool := (.leaf ⟨((-6535, -5060, -20), (1660,
    -2113, -7816), (4780,
    -6184, 2687)), 4, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0275 : BasePool := (.node gPool6p53_pool53_part_0273
    gPool6p53_pool53_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0276 : BasePool := (.node gPool6p53_pool53_part_0272
    gPool6p53_pool53_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0277 : BasePool := (.leaf ⟨((3905, -3224, 6532), (5240,
    -3905,
    -5060), (5060, 6532, 199)), 4, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0278 : BasePool := (.leaf ⟨((-5825, 4808, 3356), (5800,
    4031, 4292),
    (860, 5380, -6215)), 4, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0279 : BasePool := (.node gPool6p53_pool53_part_0277
    gPool6p53_pool53_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0280 : BasePool := (.leaf ⟨((-4985, -4540, -4780), (2500,
    -6847,
    3896), (-6100, 904, 5503)), 4, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0281 : BasePool := (.leaf ⟨((4865, 5080, -4340), (-2440,
    -3647,
    -7004), (-6220, 5404, -647)), 4, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0282 : BasePool := (.node gPool6p53_pool53_part_0280
    gPool6p53_pool53_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0283 : BasePool := (.node gPool6p53_pool53_part_0279
    gPool6p53_pool53_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0284 : BasePool := (.node gPool6p53_pool53_part_0276
    gPool6p53_pool53_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0285 : BasePool := (.node gPool6p53_pool53_part_0269
    gPool6p53_pool53_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0286 : BasePool := (.leaf ⟨((2755,
    5510, 5510), (-7714, 2755, 1102), (-1102, -5510, 6061)), 4, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0287 : BasePool := (.leaf ⟨((-2349, 7830,
    -1218), (-2610, 435, 7830), (7482, 2610, 2349)), 0, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0288 : BasePool := (.node gPool6p53_pool53_part_0286
    gPool6p53_pool53_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0289 : BasePool := (.leaf ⟨((-6815, -4640,
    -580), (-2320, 2465, 7540), (-4060, 6380, -3335)), 2, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0290 : BasePool := (.leaf ⟨((-6525, -4350,
    2610), (5046, -6003, 2610), (522, 3654, 7395)), 0, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0291 : BasePool := (.node gPool6p53_pool53_part_0289
    gPool6p53_pool53_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0292 : BasePool := (.node gPool6p53_pool53_part_0288
    gPool6p53_pool53_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0293 : BasePool := (.leaf ⟨((2755,
    -5510, -5510), (7790, 1805, 2090), (-190, -5890, 5795)), 1, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0294 : BasePool := (.leaf ⟨((-3135, -3420,
    -6840), (7524, -57, -3420), (1368, -7524, 3135)), 0, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0295 : BasePool := (.node gPool6p53_pool53_part_0293
    gPool6p53_pool53_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0296 : BasePool := (.leaf ⟨((3335, -7540,
    -580), (-580, 377, -8236), (7540, 3364, -377)), 1, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0297 : BasePool := (.leaf ⟨((-1015, -5800, -5800),
    (-8120, 1537, -116), (1160, 5684, -5887)), 1, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0298 : BasePool := (.node gPool6p53_pool53_part_0296
    gPool6p53_pool53_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0299 : BasePool := (.node gPool6p53_pool53_part_0295
    gPool6p53_pool53_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0300 : BasePool := (.node gPool6p53_pool53_part_0292
    gPool6p53_pool53_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0301 : BasePool := (.leaf ⟨((931,
    -2090, 7942), (7942, -1805, -1406), (2090, 7790, 1805)), 1, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0302 : BasePool := (.leaf ⟨((7885, -1862,
    1634), (-2470, -5491, 5662), (-190, -5890, -5795)), 2, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0303 : BasePool := (.node gPool6p53_pool53_part_0301
    gPool6p53_pool53_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0304 : BasePool := (.leaf ⟨((7885,
    -190, 2470), (1634, -5795, -5662), (1862, 5890, -5491)), 3, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0305 : BasePool := (.leaf ⟨((1245, -3690,
    -7290), (-6210, 4365, -3270), (5310, 5970, -2115)), 0, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0306 : BasePool := (.node gPool6p53_pool53_part_0304
    gPool6p53_pool53_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0307 : BasePool := (.node gPool6p53_pool53_part_0303
    gPool6p53_pool53_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0308 : BasePool := (.leaf ⟨((-3885, 7290, 270), (-4590,
    -2205, -6510), (-5670, -3210, 5085)), 0, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0309 : BasePool := (.leaf ⟨((931, 7942, 2090), (2090,
    1805,
    -7790), (-7942, 1406, -1805)), 2, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0310 : BasePool := (.node gPool6p53_pool53_part_0308
    gPool6p53_pool53_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0311 : BasePool := (.leaf ⟨((-4365, 3690, 5970), (-6210,
    1245, -5310), (-3270, -7290, 2115)), 0, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0312 : BasePool := (.leaf ⟨((1245, 3690, 7290), (6210,
    4365,
    -3270), (-5310, 5970, -2115)), 0, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0313 : BasePool := (.node gPool6p53_pool53_part_0311
    gPool6p53_pool53_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0314 : BasePool := (.node gPool6p53_pool53_part_0310
    gPool6p53_pool53_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0315 : BasePool := (.node gPool6p53_pool53_part_0307
    gPool6p53_pool53_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0316 : BasePool := (.node gPool6p53_pool53_part_0300
    gPool6p53_pool53_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0317 : BasePool := (.node gPool6p53_pool53_part_0285
    gPool6p53_pool53_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0318 : BasePool := (.leaf ⟨((6525, 4350, -2610), (-4890,
    6525, -1350), (1350, 2610,
    7725)), 0, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0319 : BasePool := (.leaf ⟨((893, -8170, -874), (-6650,
    -1235, 4750), (-4826, 190, -6707)),
    1, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0320 : BasePool := (.node gPool6p53_pool53_part_0318
    gPool6p53_pool53_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0321 : BasePool := (.leaf ⟨((893, -874, -8170), (-4826,
    -6707, 190), (-6650, 4750, -1235)),
    1, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0322 : BasePool := (.leaf ⟨((-3555, 7290, 1590), (-2610,
    435, -7830), (-6990, -3870, 2115)), 0, 0,
    9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0323 : BasePool := (.node gPool6p53_pool53_part_0321
    gPool6p53_pool53_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0324 : BasePool := (.node gPool6p53_pool53_part_0320
    gPool6p53_pool53_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0325 : BasePool := (.leaf ⟨((-3905, -7160, -1340), (5240,
    -1705, -6160), (5060, -3760,
    5345)), 1, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0326 : BasePool := (.leaf ⟨((7945, -1160, 1960), (-1960,
    -7105, 3740), (1160, -4060,
    -7105)), 1, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0327 : BasePool := (.node gPool6p53_pool53_part_0325
    gPool6p53_pool53_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0328 : BasePool := (.leaf ⟨((-185, 8260, 220), (1420,
    -185,
    8140), (8140, 220,
    -1415)), 1, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0329 : BasePool := (.leaf ⟨((-1145, 6940, 4340), (-8140,
    -505, -1340), (-860, -4460,
    6905)), 2, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0330 : BasePool := (.node gPool6p53_pool53_part_0328
    gPool6p53_pool53_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0331 : BasePool := (.node gPool6p53_pool53_part_0327
    gPool6p53_pool53_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0332 : BasePool := (.node gPool6p53_pool53_part_0324
    gPool6p53_pool53_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0333 : BasePool := (.leaf ⟨((1505, -1040, 8060), (1040,
    -8105,
    -1240), (8060, 1240, -1345)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0334 : BasePool := (.leaf ⟨((6185, 2920, 4640), (-3160,
    7615, -580),
    (-4480, -1340, 6815)), 3, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0335 : BasePool := (.node gPool6p53_pool53_part_0333
    gPool6p53_pool53_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0336 : BasePool := (.leaf ⟨((-65, 8120, 1540), (-6440,
    -1015, 5080),
    (5180, -1160, 6335)), 3, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0337 : BasePool := (.leaf ⟨((-4749, -6210, 2682), (-4050,
    5235, 4950),
    (-5418, 1530, -6051)), 0, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0338 : BasePool := (.node gPool6p53_pool53_part_0336
    gPool6p53_pool53_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0339 : BasePool := (.node gPool6p53_pool53_part_0335
    gPool6p53_pool53_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0340 : BasePool := (.leaf ⟨((4851, -6618, 990), (-1782,
    -99,
    8070), (-6450, -4950, -1485)), 0, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0341 : BasePool := (.leaf ⟨((-5619, 2142, -5670), (-2142,
    6531,
    4590), (5670, 4590, -3885)), 0, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0342 : BasePool := (.node gPool6p53_pool53_part_0340
    gPool6p53_pool53_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0343 : BasePool := (.leaf ⟨((-3501, 4518, -5970), (-7482,
    -2349, 2610), (-270, 6510, 5085)), 0, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0344 : BasePool := (.leaf ⟨((-2835, 4230, 6510), (294,
    -6867,
    4590), (7758, 1806, 2205)), 0, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0345 : BasePool := (.node gPool6p53_pool53_part_0343
    gPool6p53_pool53_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0346 : BasePool := (.node gPool6p53_pool53_part_0342
    gPool6p53_pool53_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0347 : BasePool := (.node gPool6p53_pool53_part_0339
    gPool6p53_pool53_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0348 : BasePool := (.node gPool6p53_pool53_part_0332
    gPool6p53_pool53_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0349 : BasePool := (.leaf ⟨((-5715,
    1134, -5862), (-5970, -963, 5634), (90, 8130, 1485)), 0, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0350 : BasePool := (.leaf ⟨((2205, 6510,
    4590), (-3210, 5085, -5670), (-7290, -270, 3885)), 0, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0351 : BasePool := (.node gPool6p53_pool53_part_0349
    gPool6p53_pool53_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0352 : BasePool := (.leaf ⟨((3935,
    -6220, -3760), (-1460, -4865, 6520), (-7120, -2440, -3415)), 1, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0353 : BasePool := (.leaf ⟨((7865,
    2540, 20), (2020, -6215, -5060), (-1540, 4820, -6535)), 1, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0354 : BasePool := (.node gPool6p53_pool53_part_0352
    gPool6p53_pool53_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0355 : BasePool := (.node gPool6p53_pool53_part_0351
    gPool6p53_pool53_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0356 : BasePool := (.leaf ⟨((-7865, -20, -2540), (-1540,
    -6535, 4820), (-2020, 5060, 6215)), 1, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0357 : BasePool := (.leaf ⟨((-5575, -5860, -1700), (140,
    -2425, 7900), (-6100, 5300, 1735)), 2, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0358 : BasePool := (.node gPool6p53_pool53_part_0356
    gPool6p53_pool53_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0359 : BasePool := (.leaf ⟨((6625, 4900, -640), (1700,
    -3265, -7400), (-4640, 5800, -3625)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0360 : BasePool := (.leaf ⟨((-55, -640, -8240), (-7360,
    -3745, 340), (-3760, 7340, -545)), 2, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0361 : BasePool := (.node gPool6p53_pool53_part_0359
    gPool6p53_pool53_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0362 : BasePool := (.node gPool6p53_pool53_part_0358
    gPool6p53_pool53_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0363 : BasePool := (.node gPool6p53_pool53_part_0355
    gPool6p53_pool53_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0364 : BasePool := (.leaf ⟨((-6535, -4780, 1660), (-4060,
    3335, -6380), (3020, -5860, -4985)), 2,
    0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0365 : BasePool := (.leaf ⟨((-2425, 7900, 140), (5300,
    1735,
    -6100), (-5860, -1700, -5575)), 3, 0, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0366 : BasePool := (.node gPool6p53_pool53_part_0364
    gPool6p53_pool53_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0367 : BasePool := (.leaf ⟨((3655, -2260, 7060), (4540,
    6905, -140), (-5860, 3940, 4295)), 3, 0, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0368 : BasePool := (.leaf ⟨((3335, 4060, 6380), (-5620,
    -3335, 5060), (5060, -6380, 1415)), 3, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0369 : BasePool := (.node gPool6p53_pool53_part_0367
    gPool6p53_pool53_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0370 : BasePool := (.node gPool6p53_pool53_part_0366
    gPool6p53_pool53_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0371 : BasePool := (.leaf ⟨((2695, -7660, -1540), (-3740,
    -2695, 6860), (-6860, -1540, -4345)), 4,
    0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0372 : BasePool := (.leaf ⟨((-185, 1820, 8060), (-7540,
    -3335, 580), (3380, -7340, 1735)), 4, 0, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0373 : BasePool := (.node gPool6p53_pool53_part_0371
    gPool6p53_pool53_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0374 : BasePool := (.leaf ⟨((4865, 6220, 2440), (-1460,
    3935, -7120), (-6520, 3760, 3415)), 4, 0,
    13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0375 : BasePool := (.leaf ⟨((-7735, -2720, -1040),
    (-1760,
    2015, 7820), (-2320, 7540, -2465)), 4, 0, 15,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0376 : BasePool := (.node gPool6p53_pool53_part_0374
    gPool6p53_pool53_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0377 : BasePool := (.node gPool6p53_pool53_part_0373
    gPool6p53_pool53_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0378 : BasePool := (.node gPool6p53_pool53_part_0370
    gPool6p53_pool53_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0379 : BasePool := (.node gPool6p53_pool53_part_0363
    gPool6p53_pool53_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0380 : BasePool := (.node gPool6p53_pool53_part_0348
    gPool6p53_pool53_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0381 : BasePool := (.node gPool6p53_pool53_part_0317
    gPool6p53_pool53_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0382 : BasePool := (.leaf ⟨((4865, 2440, 6220), (-6520,
    3415,
    3760), (-1460, -7120, 3935)), 4, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0383 : BasePool := (.leaf ⟨((-861, 7830, -2502), (7290,
    -435,
    -3870), (-3798, -2610, -6861)), 0, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0384 : BasePool := (.node gPool6p53_pool53_part_0382
    gPool6p53_pool53_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0385 : BasePool := (.leaf ⟨((-5235, 6390, -270), (-2502,
    -1725, 7686), (5886, 4950, 3027)), 0, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0386 : BasePool := (.leaf ⟨((-1731, -6930, 4158), (6930,
    915,
    4410), (-4158, 4410, 5619)), 0, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0387 : BasePool := (.node gPool6p53_pool53_part_0385
    gPool6p53_pool53_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0388 : BasePool := (.node gPool6p53_pool53_part_0384
    gPool6p53_pool53_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0389 : BasePool := (.leaf ⟨((1485, 7470, -3210),
    (-2946, -2547, -7290), (-7578, 2454, 2205)), 0, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0390 : BasePool := (.leaf ⟨((861, 2502, -7830),
    (-3798, -6861, -2610), (-7290, 3870, 435)), 0, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0391 : BasePool := (.node gPool6p53_pool53_part_0389
    gPool6p53_pool53_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0392 : BasePool := (.leaf ⟨((333, -7794, 2730),
    (-5970, -2115, -5310), (5706, -1758, -5715)), 0, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0393 : BasePool := (.leaf ⟨((4323, 5886, 3870),
    (-1890, -3405, 7290), (6786, -4698, -435)), 0, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0394 : BasePool := (.node gPool6p53_pool53_part_0392
    gPool6p53_pool53_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0395 : BasePool := (.node gPool6p53_pool53_part_0391
    gPool6p53_pool53_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0396 : BasePool := (.node gPool6p53_pool53_part_0388
    gPool6p53_pool53_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0397 : BasePool := (.leaf ⟨((-1731, 4158, -6930), (-4158,
    5619, 4410), (6930, 4410, 915)), 0, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0398 : BasePool := (.leaf ⟨((45,
    -5802, -5886), (4410, 4995, -4890), (6990, -3114, 3123)), 0, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0399 : BasePool := (.node gPool6p53_pool53_part_0397
    gPool6p53_pool53_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0400 : BasePool := (.leaf ⟨((2115, -7962, -666), (-7290,
    -2205, 3210), (-3270, -234, -7587)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0401 : BasePool := (.leaf ⟨((4995, 3654, -5478), (1590,
    6003, 5454), (6390, -4350, 2925)), 0, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0402 : BasePool := (.node gPool6p53_pool53_part_0400
    gPool6p53_pool53_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0403 : BasePool := (.node gPool6p53_pool53_part_0399
    gPool6p53_pool53_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0404 : BasePool := (.leaf ⟨((-2115, 666, 7962), (-3270,
    -7587, -234), (7290, -3210, 2205)), 0, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0405 : BasePool := (.leaf ⟨((915, -2898, -7686), (8190,
    915,
    630), (630, -7686, 2973)), 0, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0406 : BasePool := (.node gPool6p53_pool53_part_0404
    gPool6p53_pool53_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0407 : BasePool := (.leaf ⟨((-5715, -2730, -5310), (90,
    -7389, 3702), (-5970, 2502, 5139)), 0, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0408 : BasePool := (.leaf ⟨((4639, 1120, 6748), (3248,
    6815,
    -3364), (-6020, 4540, 3385)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0409 : BasePool := (.node gPool6p53_pool53_part_0407
    gPool6p53_pool53_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0410 : BasePool := (.node gPool6p53_pool53_part_0406
    gPool6p53_pool53_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0411 : BasePool := (.node gPool6p53_pool53_part_0403
    gPool6p53_pool53_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0412 : BasePool := (.node gPool6p53_pool53_part_0396
    gPool6p53_pool53_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0413 : BasePool := (.leaf ⟨((4639, 6748, 1120), (-6020,
    3385, 4540), (3248, -3364, 6815)),
    1, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0414 : BasePool := (.leaf ⟨((-545, -7340, 3760), (6388,
    -2759, -4460), (5216, 2612, 5855)), 1, 4,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0415 : BasePool := (.node gPool6p53_pool53_part_0413
    gPool6p53_pool53_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0416 : BasePool := (.leaf ⟨((-4985, 4780, 4540), (-692,
    5281, -6320), (-6556, -4192, -2785)), 1,
    4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0417 : BasePool := (.leaf ⟨((5545, 4840, 3760), (2792,
    2519,
    -7360), (-5456, 6208, 55)), 1, 4, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0418 : BasePool := (.node gPool6p53_pool53_part_0416
    gPool6p53_pool53_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0419 : BasePool := (.node gPool6p53_pool53_part_0415
    gPool6p53_pool53_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0420 : BasePool := (.leaf ⟨((-7735, 1760, -2320), (800,
    -5047, -6496), (-2800, -6304, 4553)),
    1, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0421 : BasePool := (.leaf ⟨((-4985, 4108, -5156), (-3020,
    -7169, -2792), (-5860, 200, 5825)), 1, 5,
    3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0422 : BasePool := (.node gPool6p53_pool53_part_0420
    gPool6p53_pool53_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0423 : BasePool := (.leaf ⟨((-3265, 3704, -6628), (-440,
    -7295, -3860), (-7580, -1172, 3079)), 1,
    5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0424 : BasePool := (.leaf ⟨((3455, 7316, 1688), (4460,
    -505,
    -6940), (-6040, 3812, -4159)), 1, 5, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0425 : BasePool := (.node gPool6p53_pool53_part_0423
    gPool6p53_pool53_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0426 : BasePool := (.node gPool6p53_pool53_part_0422
    gPool6p53_pool53_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0427 : BasePool := (.node gPool6p53_pool53_part_0419
    gPool6p53_pool53_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0428 : BasePool := (.leaf ⟨((-3415, -6520, -3760),
    (-7160,
    4087, -584), (2320, 3016,
    -7337)), 1, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0429 : BasePool := (.leaf ⟨((4985, 5156, -4108), (-5860,
    5825, 200), (3020, 2792, 7169)),
    1, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0430 : BasePool := (.node gPool6p53_pool53_part_0428
    gPool6p53_pool53_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0431 : BasePool := (.leaf ⟨((-3455, -1688, -7316),
    (-6040,
    -4159, 3812), (-4460, 6940,
    505)), 1, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0432 : BasePool := (.leaf ⟨((-385, 8216, 812), (-5240,
    385,
    -6380), (-6380, -812, 5191)), 1,
    6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0433 : BasePool := (.node gPool6p53_pool53_part_0431
    gPool6p53_pool53_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0434 : BasePool := (.node gPool6p53_pool53_part_0430
    gPool6p53_pool53_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0435 : BasePool := (.leaf ⟨((3415, 3760, 6520), (-2320,
    7337, -3016), (-7160, -584,
    4087)), 1, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0436 : BasePool := (.leaf ⟨((-4255, -5440, 4540), (7024,
    -3935, 1868), (932, 4820, 6649)),
    2, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0437 : BasePool := (.node gPool6p53_pool53_part_0435
    gPool6p53_pool53_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0438 : BasePool := (.leaf ⟨((1033, -8120, -1144), (-8200,
    -1015, -200), (56, 1160, -8183)),
    2, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0439 : BasePool := (.leaf ⟨((6569, -280, 5008), (-2408,
    -7415, 2744), (4400, -3640, -5975)), 2, 3,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0440 : BasePool := (.node gPool6p53_pool53_part_0438
    gPool6p53_pool53_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0441 : BasePool := (.node gPool6p53_pool53_part_0437
    gPool6p53_pool53_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0442 : BasePool := (.node gPool6p53_pool53_part_0434
    gPool6p53_pool53_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0443 : BasePool := (.node gPool6p53_pool53_part_0427
    gPool6p53_pool53_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0444 : BasePool := (.node gPool6p53_pool53_part_0412
    gPool6p53_pool53_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0445 : BasePool := (.leaf ⟨((3071, 140, 7672), (4172,
    6905,
    -1796), (-6440, 4540, 2495)), 2, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0446 : BasePool := (.leaf ⟨((5407, 5860, -2176), (580,
    -3335, -7540),
    (-6224, 4780, -2593)), 2, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0447 : BasePool := (.node gPool6p53_pool53_part_0445
    gPool6p53_pool53_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0448 : BasePool := (.leaf ⟨((-6217, -5440, 256), (-5440,
    6185,
    -680), (256, -680, -8233)), 2, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0449 : BasePool := (.leaf ⟨((4897, -1460, -6496), (-6380,
    -3335,
    -4060), (-1904, 7420, -3103)), 2, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0450 : BasePool := (.node gPool6p53_pool53_part_0448
    gPool6p53_pool53_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0451 : BasePool := (.node gPool6p53_pool53_part_0447
    gPool6p53_pool53_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0452 : BasePool := (.leaf ⟨((-4735, 680, -6740),
    (-6712, 641, 4780), (916, 8212, 185)), 2, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0453 : BasePool := (.leaf ⟨((1663, -8084, 440), (3284,
    263,
    -7580), (7400, 1700, 3265)), 2, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0454 : BasePool := (.node gPool6p53_pool53_part_0452
    gPool6p53_pool53_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0455 : BasePool := (.leaf ⟨((-2887, -4084, 6580), (5684,
    -5887, -1160), (5260, 4120, 4865)), 2, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0456 : BasePool := (.leaf ⟨((-2815, 3020, -7160), (-7732,
    -1849, 2260), (-776, 7468, 3455)), 2, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0457 : BasePool := (.node gPool6p53_pool53_part_0455
    gPool6p53_pool53_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0458 : BasePool := (.node gPool6p53_pool53_part_0454
    gPool6p53_pool53_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0459 : BasePool := (.node gPool6p53_pool53_part_0451
    gPool6p53_pool53_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0460 : BasePool := (.leaf ⟨((-5279,
    -6128, 1700), (5120, -2785, 5860), (-3772, 4796, 5575)), 2, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0461 : BasePool := (.leaf ⟨((377, -8236,
    580), (7636, 127, -3160), (3140, 680, 7615)), 2, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0462 : BasePool := (.node gPool6p53_pool53_part_0460
    gPool6p53_pool53_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0463 : BasePool := (.leaf ⟨((-1975, 7808,
    -1856), (-3200, -2519, -7192), (-7360, -1000, 3625)), 2, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0464 : BasePool := (.leaf ⟨((6535, 1540,
    4820), (4060, 3103, -6496), (-3020, 7504, 1697)), 2, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0465 : BasePool := (.node gPool6p53_pool53_part_0463
    gPool6p53_pool53_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0466 : BasePool := (.node gPool6p53_pool53_part_0462
    gPool6p53_pool53_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0467 : BasePool := (.leaf ⟨((-2345, 5632, 5576), (7040,
    4151, -1232), (-3640, 4400, -5975)), 2, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0468 : BasePool := (.leaf ⟨((-3265, -4900, 5800), (4900,
    3463, 5684), (-5800, 5684, 1537)), 2, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0469 : BasePool := (.node gPool6p53_pool53_part_0467
    gPool6p53_pool53_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0470 : BasePool := (.leaf ⟨((-1015, 1160, -8120), (-200,
    -8183, -1144), (-8200, 56, 1033)), 2, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0471 : BasePool := (.leaf ⟨((-1415, 4708, 6644), (220,
    -6719, 4808), (8140, 1000, 1025)), 2, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0472 : BasePool := (.node gPool6p53_pool53_part_0470
    gPool6p53_pool53_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0473 : BasePool := (.node gPool6p53_pool53_part_0469
    gPool6p53_pool53_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0474 : BasePool := (.node gPool6p53_pool53_part_0466
    gPool6p53_pool53_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0475 : BasePool := (.node gPool6p53_pool53_part_0459
    gPool6p53_pool53_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0476 : BasePool := (.leaf ⟨((3625, 7192, 1856), (1000,
    -2519, 7808), (7360, -3200, -1975)),
    2, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0477 : BasePool := (.leaf ⟨((-641, -8200, -812), (5912,
    -1025, 5684), (-5740, -140, 5945)), 3, 3,
    3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0478 : BasePool := (.node gPool6p53_pool53_part_0476
    gPool6p53_pool53_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0479 : BasePool := (.leaf ⟨((-4735, -6740, 680), (916,
    185,
    8212), (-6712, 4780, 641)), 3, 3, 3,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0480 : BasePool := (.leaf ⟨((-1663, -440, 8084), (7400,
    3265, 1700), (-3284, 7580, -263)), 3, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0481 : BasePool := (.node gPool6p53_pool53_part_0479
    gPool6p53_pool53_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0482 : BasePool := (.node gPool6p53_pool53_part_0478
    gPool6p53_pool53_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0483 : BasePool := (.leaf ⟨((2887, -6580, 4084), (5260,
    4865, 4120), (-5684, 1160, 5887)), 3, 3, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0484 : BasePool := (.leaf ⟨((377, 580, -8236), (-3140,
    -7615, -680), (-7636, 3160, -127)), 3, 3, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0485 : BasePool := (.node gPool6p53_pool53_part_0483
    gPool6p53_pool53_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0486 : BasePool := (.leaf ⟨((-7969, -20, 2192), (692,
    -7865,
    2444), (2080, 2540, 7585)), 3, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0487 : BasePool := (.leaf ⟨((1033, -1144, -8120), (-56,
    8183, -1160), (8200, 200, 1015)), 3, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0488 : BasePool := (.node gPool6p53_pool53_part_0486
    gPool6p53_pool53_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0489 : BasePool := (.node gPool6p53_pool53_part_0485
    gPool6p53_pool53_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0490 : BasePool := (.node gPool6p53_pool53_part_0482
    gPool6p53_pool53_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0491 : BasePool := (.leaf ⟨((3071, 7672, 140), (6440,
    -2495,
    -4540), (-4172, 1796, -6905)), 3, 4,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0492 : BasePool := (.leaf ⟨((5407, -2176, 5860), (6224,
    2593, -4780), (-580, 7540, 3335)), 3, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0493 : BasePool := (.node gPool6p53_pool53_part_0491
    gPool6p53_pool53_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0494 : BasePool := (.leaf ⟨((3265, 3080, 6940), (-6328,
    -3071, 4340), (4196, -7028, 1145)), 3, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0495 : BasePool := (.leaf ⟨((-6217, 256, -5440), (-256,
    8233, 680), (5440, 680, -6185)), 3, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0496 : BasePool := (.node gPool6p53_pool53_part_0494
    gPool6p53_pool53_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0497 : BasePool := (.node gPool6p53_pool53_part_0493
    gPool6p53_pool53_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0498 : BasePool := (.leaf ⟨((1345, -5704, -5828), (1240,
    -5695, 5860), (-8060, -1828, -71)), 3, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0499 : BasePool := (.leaf ⟨((-4735, 5800, 3500), (-4760,
    -5887, 3316), (4820, -116, 6713)), 3, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0500 : BasePool := (.node gPool6p53_pool53_part_0498
    gPool6p53_pool53_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0501 : BasePool := (.leaf ⟨((-1975, -1856, 7808), (-7360,
    3625, -1000), (-3200, -7192, -2519)), 3, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0502 : BasePool := (.leaf ⟨((6535, 4820, 1540), (-3020,
    1697, 7504), (4060, -6496, 3103)), 3, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0503 : BasePool := (.node gPool6p53_pool53_part_0501
    gPool6p53_pool53_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0504 : BasePool := (.node gPool6p53_pool53_part_0500
    gPool6p53_pool53_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0505 : BasePool := (.node gPool6p53_pool53_part_0497
    gPool6p53_pool53_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0506 : BasePool := (.node gPool6p53_pool53_part_0490
    gPool6p53_pool53_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0507 : BasePool := (.node gPool6p53_pool53_part_0475
    gPool6p53_pool53_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0508 : BasePool := (.node gPool6p53_pool53_part_0444
    gPool6p53_pool53_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0509 : BasePool := (.node gPool6p53_pool53_part_0381
    gPool6p53_pool53_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p53_pool53_part_0510 : BasePool := (.node gPool6p53_pool53_part_0254
    gPool6p53_pool53_part_0509)

/-- Generated certificate root. -/
noncomputable def pool53 : BasePool := gPool6p53_pool53_part_0510

theorem pool53_ok : poolValid 19 29 dirs19 dirs29 pool53 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
