/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p9 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool9` for the quad geo pool8p9 case. -/
noncomputable abbrev gPool8p9_pool9Part0000 : BasePool := (.leaf ⟨((1675, -9800, 1120), (-392,
    1069, 9940), (-9856, -1708, -205)), 1, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0001 : BasePool := (.leaf ⟨((8659, -4088, -2900), (-40,
    -5845,
    8120), (-5012, -7016, -5075)), 1, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0002 : BasePool := (.node gPool8p9_pool9Part0000
    gPool8p9_pool9Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0003 : BasePool := (.leaf ⟨((955, -6860, -7220), (5468,
    -5701, 6140), (-8324, -4532, 3205)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0004 : BasePool := (.leaf ⟨((-7637, 6184, -1880), (-3784,
    -6637, -6460), (-5240, -4220, 7405)), 1, 1, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0005 : BasePool := (.node gPool8p9_pool9Part0003
    gPool8p9_pool9Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0006 : BasePool := (.node gPool8p9_pool9Part0002
    gPool8p9_pool9Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0007 : BasePool := (.leaf ⟨((2885, 20,
    -9580), (4388, 8891, 1340), (8516, -4588, 2555)), 1, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0008 : BasePool := (.leaf ⟨((-8525, 5104, -1172),
    (-4880, -8555, -1760), (-1900, -928, 9779)), 1, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0009 : BasePool := (.node gPool8p9_pool9Part0007
    gPool8p9_pool9Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0010 : BasePool := (.leaf ⟨((725, 1400, 9880),
    (232, 9901, -1420), (-9976, 332, 685)), 2, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0011 : BasePool := (.leaf ⟨((-3341, 8512, -4060), (5600,
    -1675, -8120), (-7588, -4984, -4205)), 2, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0012 : BasePool := (.node gPool8p9_pool9Part0010
    gPool8p9_pool9Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0013 : BasePool := (.node gPool8p9_pool9Part0009
    gPool8p9_pool9Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0014 : BasePool := (.node gPool8p9_pool9Part0006
    gPool8p9_pool9Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0015 : BasePool := (.leaf ⟨((9715,
    2320, -580), (-848, 5611, 8240), (2236, -7952, 5645)), 2, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0016 : BasePool := (.leaf ⟨((-3781, -8908,
    -2540), (9020, -4165, 1180), (-2108, -1844, 9605)), 2, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0017 : BasePool := (.node gPool8p9_pool9Part0015
    gPool8p9_pool9Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0018 : BasePool := (.leaf ⟨((-4213,
    -8800, -2216), (-1280, 2995, -9460), (8984, -3700, -2387)), 2, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0019 : BasePool := (.leaf ⟨((-83, 9460,
    -3256), (-1100, -3245, -9400), (-9944, 280, 1067)), 2, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0020 : BasePool := (.node gPool8p9_pool9Part0018
    gPool8p9_pool9Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0021 : BasePool := (.node gPool8p9_pool9Part0017
    gPool8p9_pool9Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0022 : BasePool := (.leaf ⟨((1285, 8980, 4220), (7004,
    -3835,
    6028), (7028, 2180, -6779)), 2, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0023 : BasePool := (.leaf ⟨((-3461, -5300, 7748), (-5852,
    7675, 2636), (-7340, -3620, -5755)), 2, 3, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0024 : BasePool := (.node gPool8p9_pool9Part0022
    gPool8p9_pool9Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0025 : BasePool := (.leaf ⟨((-9019, 4292, 580), (3980,
    7685,
    5020), (1708, 4756, -8635)), 2, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0026 : BasePool := (.leaf ⟨((3461, 5852, -7340), (5300,
    -7675,
    -3620), (-7748, -2636, -5755)), 2, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0027 : BasePool := (.node gPool8p9_pool9Part0025
    gPool8p9_pool9Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0028 : BasePool := (.node gPool8p9_pool9Part0024
    gPool8p9_pool9Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0029 : BasePool := (.node gPool8p9_pool9Part0021
    gPool8p9_pool9Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0030 : BasePool := (.node gPool8p9_pool9Part0014
    gPool8p9_pool9Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0031 : BasePool := (.leaf ⟨((-2605, 6920, -6740), (-4360,
    5387, 7216), (8620, 4816, 1613)),
    2, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0032 : BasePool := (.leaf ⟨((-3595, 5144, 7792), (-8680,
    1235,
    -4820), (-3440, -8492, 4019)), 2,
    5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0033 : BasePool := (.node gPool8p9_pool9Part0031
    gPool8p9_pool9Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0034 : BasePool := (.leaf ⟨((965, -4684, 8788), (-5380,
    -7675,
    -3500), (8380, -4388, -3259)),
    2, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0035 : BasePool := (.leaf ⟨((-3205, 9260, 2020), (-6140,
    -3653, 7004), (7220, 1004, 6853)), 2, 6,
    13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0036 : BasePool := (.node gPool8p9_pool9Part0034
    gPool8p9_pool9Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0037 : BasePool := (.node gPool8p9_pool9Part0033
    gPool8p9_pool9Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0038 : BasePool := (.leaf ⟨((2885, 9580, 20), (-8516, 2555,
    4588), (4388, -1340, 8891)),
    3, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0039 : BasePool := (.leaf ⟨((-9083, 2660, 3244), (-4180,
    -6395, -6460), (356, -7220, 6917)), 3, 3,
    10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0040 : BasePool := (.node gPool8p9_pool9Part0038
    gPool8p9_pool9Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0041 : BasePool := (.leaf ⟨((5971, -3880, -7028), (-6328,
    3115, -7096), (4940, 8680, -595)), 3,
    3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0042 : BasePool := (.leaf ⟨((-6989, 4640, 5452), (-2048,
    6005,
    -7736), (-6860, -6520, -3245)), 3, 3,
    22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0043 : BasePool := (.node gPool8p9_pool9Part0041
    gPool8p9_pool9Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0044 : BasePool := (.node gPool8p9_pool9Part0040
    gPool8p9_pool9Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0045 : BasePool := (.node gPool8p9_pool9Part0037
    gPool8p9_pool9Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0046 : BasePool := (.leaf ⟨((365, 9820, 1880), (-9764, 755,
    -2048), (-2152,
    -1760, 9611)), 3, 3, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0047 : BasePool := (.leaf ⟨((-9211, 3748, 1100), (3700,
    9275,
    -620), (-1252, -164,
    -9925)), 3, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0048 : BasePool := (.node gPool8p9_pool9Part0046
    gPool8p9_pool9Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0049 : BasePool := (.leaf ⟨((-2995, -9440, -1420), (1088,
    1141, -9880), (9484,
    -3112, 685)), 3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0050 : BasePool := (.leaf ⟨((-1595, 6380, 7540), (-9860,
    -1477, -836), (580, -7564,
    6523)), 3, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0051 : BasePool := (.node gPool8p9_pool9Part0049
    gPool8p9_pool9Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0052 : BasePool := (.node gPool8p9_pool9Part0048
    gPool8p9_pool9Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0053 : BasePool := (.leaf ⟨((2699, -200, -9632), (-5368,
    8275,
    -1676),
    (8000, 5620, 2125)), 4, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0054 : BasePool := (.leaf ⟨((493, 9860, -1624), (-7300,
    -755,
    -6800), (-6824,
    1520, 7157)), 4, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0055 : BasePool := (.node gPool8p9_pool9Part0053
    gPool8p9_pool9Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0056 : BasePool := (.leaf ⟨((-8051, 5468, -2320), (-4700,
    -3475, 8120),
    (3632, 7624, 5365)), 4, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0057 : BasePool := (.leaf ⟨((4819, -8392, 2540), (-8120,
    -5365, -2320), (3308,
    -944, -9395)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0058 : BasePool := (.node gPool8p9_pool9Part0056
    gPool8p9_pool9Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0059 : BasePool := (.node gPool8p9_pool9Part0055
    gPool8p9_pool9Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0060 : BasePool := (.node gPool8p9_pool9Part0052
    gPool8p9_pool9Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0061 : BasePool := (.node gPool8p9_pool9Part0045
    gPool8p9_pool9Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0062 : BasePool := (.node gPool8p9_pool9Part0030
    gPool8p9_pool9Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0063 : BasePool := (.leaf ⟨((8491, 2312,
    4760), (4760, 595, -8780), (-2312, 9716, -595)), 4, 4, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0064 : BasePool := (.leaf ⟨((-245, 9800, 2000),
    (7880, -1043, 6076), (6160, 1724, -7693)), 4, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0065 : BasePool := (.node gPool8p9_pool9Part0063
    gPool8p9_pool9Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0066 : BasePool := (.leaf ⟨((-685, -8756, 4792),
    (8180, -3245, -4760), (5720, 3592, 7381)), 4, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0067 : BasePool := (.leaf ⟨((8315, -5156, 2092), (4820,
    4795, -7340), (2780, 7108, 6469)), 4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0068 : BasePool := (.node gPool8p9_pool9Part0066
    gPool8p9_pool9Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0069 : BasePool := (.node gPool8p9_pool9Part0065
    gPool8p9_pool9Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0070 : BasePool := (.leaf ⟨((755, -9860,
    -1520), (-7300, 493, -6824), (6800, 1624, -7157)), 4, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0071 : BasePool := (.leaf ⟨((-7435, 5128,
    -4304), (6280, 7571, -1828), (2320, -4060, -8845)), 4, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0072 : BasePool := (.node gPool8p9_pool9Part0070
    gPool8p9_pool9Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0073 : BasePool := (.leaf ⟨((-6805,
    7120, -1760), (-7120, -5837, 3916), (1760, 3916, 9037)), 4, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0074 : BasePool := (.leaf ⟨((8555, 5104,
    928), (-1520, 755, 9860), (4960, -8572, 1421)), 4, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0075 : BasePool := (.node gPool8p9_pool9Part0073
    gPool8p9_pool9Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0076 : BasePool := (.node gPool8p9_pool9Part0072
    gPool8p9_pool9Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0077 : BasePool := (.node gPool8p9_pool9Part0069
    gPool8p9_pool9Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0078 : BasePool := (.leaf ⟨((3335, 6670, 6670), (1334,
    -7337,
    6670), (9338, -1334, -3335)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0079 : BasePool := (.leaf ⟨((-5655, 7830, -2610), (2610,
    -1305, -9570), (-7830, -6090, -1305)), 0, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0080 : BasePool := (.node gPool8p9_pool9Part0078
    gPool8p9_pool9Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0081 : BasePool := (.leaf ⟨((-7245, 4140, 5520), (4140,
    -3795,
    8280), (5520, 8280, 1035)), 0, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0082 : BasePool := (.leaf ⟨((-4205, -8120, 4060), (-8120,
    5365, 2320), (-4060, -2320, -8845)), 1, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0083 : BasePool := (.node gPool8p9_pool9Part0081
    gPool8p9_pool9Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0084 : BasePool := (.node gPool8p9_pool9Part0080
    gPool8p9_pool9Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0085 : BasePool := (.leaf ⟨((7245, 6900, 0), (-4140, 4347,
    8004), (5520, -5796, 6003)), 0, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0086 : BasePool := (.leaf ⟨((-4025, -5750, -7130), (8050,
    1495, -5750), (4370, -8050, 4025)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0087 : BasePool := (.node gPool8p9_pool9Part0085
    gPool8p9_pool9Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0088 : BasePool := (.leaf ⟨((-7015, -7130, -230), (2530,
    -2185, -9430), (6670, -6670, 3335)), 4, 0, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0089 : BasePool := (.leaf ⟨((6873, 2610, 6786), (-6786,
    5655,
    4698), (-2610, -7830, 5655)), 0, 3, 24,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0090 : BasePool := (.node gPool8p9_pool9Part0088
    gPool8p9_pool9Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0091 : BasePool := (.node gPool8p9_pool9Part0087
    gPool8p9_pool9Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0092 : BasePool := (.node gPool8p9_pool9Part0084
    gPool8p9_pool9Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0093 : BasePool := (.node gPool8p9_pool9Part0077
    gPool8p9_pool9Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0094 : BasePool := (.leaf ⟨((2185, -2530, -9430), (7130,
    7015,
    -230), (6670,
    -6670, 3335)), 4, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0095 : BasePool := (.leaf ⟨((9545, -1610, -2530), (2530,
    8855,
    3910), (1610, -4370,
    8855)), 3, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0096 : BasePool := (.node gPool8p9_pool9Part0094
    gPool8p9_pool9Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0097 : BasePool := (.leaf ⟨((5655, 7830, -2610), (-7830,
    4089,
    -4698), (-2610,
    4698, 8439)), 0, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0098 : BasePool := (.leaf ⟨((-9715, 580, 2320), (2204,
    -1595,
    9628), (928, 9860,
    1421)), 4, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0099 : BasePool := (.node gPool8p9_pool9Part0097
    gPool8p9_pool9Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0100 : BasePool := (.node gPool8p9_pool9Part0096
    gPool8p9_pool9Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0101 : BasePool := (.leaf ⟨((5075, 7192, 4756), (5800,
    -6931,
    4292), (6380,
    580, -7685)), 4, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0102 : BasePool := (.leaf ⟨((-3335, -7682, 5474), (6670,
    2185,
    7130), (-6670, 6026,
    4393)), 2, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0103 : BasePool := (.node gPool8p9_pool9Part0101
    gPool8p9_pool9Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0104 : BasePool := (.leaf ⟨((-725, 5800, 8120), (232, 8149,
    -5800), (-9976, -232,
    -725)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0105 : BasePool := (.leaf ⟨((8845, 580, 4640), (-4060,
    -3973,
    8236), (2320, -9164, -3277)),
    2, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0106 : BasePool := (.node gPool8p9_pool9Part0104
    gPool8p9_pool9Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0107 : BasePool := (.node gPool8p9_pool9Part0103
    gPool8p9_pool9Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0108 : BasePool := (.node gPool8p9_pool9Part0100
    gPool8p9_pool9Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0109 : BasePool := (.leaf ⟨((8845, -580, 4640), (4060,
    -3973,
    -8236), (2320,
    9164, -3277)), 4, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0110 : BasePool := (.leaf ⟨((-1495, -5750, -8050), (-9430,
    3289, -598), (2990, 7498,
    -5911)), 3, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0111 : BasePool := (.node gPool8p9_pool9Part0109
    gPool8p9_pool9Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0112 : BasePool := (.leaf ⟨((-9715, 1856, 1508), (2320,
    8845,
    4060), (-580, 4292,
    -9019)), 1, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0113 : BasePool := (.leaf ⟨((-1595, -6380, -7540), (-8236,
    5075, -2552), (5452, 5800,
    -6061)), 2, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0114 : BasePool := (.node gPool8p9_pool9Part0112
    gPool8p9_pool9Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0115 : BasePool := (.node gPool8p9_pool9Part0111
    gPool8p9_pool9Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0116 : BasePool := (.leaf ⟨((9545, 1978, 2254), (-230,
    -7015,
    7130),
    (2990, -6854, -6647)), 4, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0117 : BasePool := (.leaf ⟨((9019, -4292, -580), (4060,
    8845,
    -2320), (1508,
    1856, 9715)), 2, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0118 : BasePool := (.node gPool8p9_pool9Part0116
    gPool8p9_pool9Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0119 : BasePool := (.leaf ⟨((-4147, -6380, 6496), (7540,
    1595,
    6380), (-5104,
    7540, 4147)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0120 : BasePool := (.leaf ⟨((7545, 6570, -90), (-6390,
    7305,
    -2430), (-1530, 1890,
    9705)), 0, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0121 : BasePool := (.node gPool8p9_pool9Part0119
    gPool8p9_pool9Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0122 : BasePool := (.node gPool8p9_pool9Part0118
    gPool8p9_pool9Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0123 : BasePool := (.node gPool8p9_pool9Part0115
    gPool8p9_pool9Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0124 : BasePool := (.node gPool8p9_pool9Part0108
    gPool8p9_pool9Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0125 : BasePool := (.node gPool8p9_pool9Part0093
    gPool8p9_pool9Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0126 : BasePool := (.node gPool8p9_pool9Part0062
    gPool8p9_pool9Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0127 : BasePool := (.leaf ⟨((-8855, -1610,
    4370), (-1610, -7751, -6118), (4370, -6118, 6601)), 2, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0128 : BasePool := (.leaf ⟨((-1305, -9810,
    -1470), (-9570, 855, 2790), (-2610, 1770, -9495)), 0, 0, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0129 : BasePool := (.node gPool8p9_pool9Part0127
    gPool8p9_pool9Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0130 : BasePool := (.leaf ⟨((-1495,
    -9430, 2990), (5750, -3289, -7498), (8050, 598, 5911)), 1, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0131 : BasePool := (.leaf ⟨((-3245, -8840,
    3380), (-8840, 1555, -4420), (3380, -4420, -8315)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0132 : BasePool := (.node gPool8p9_pool9Part0130
    gPool8p9_pool9Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0133 : BasePool := (.node gPool8p9_pool9Part0129
    gPool8p9_pool9Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0134 : BasePool := (.leaf ⟨((-725, 5800, -8120), (232,
    8149,
    5800), (9976, 232, -725)), 1, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0135 : BasePool := (.leaf ⟨((855,
    1770, -9810), (-2790, 9495, 1470), (9570, 2610, 1305)), 0, 0, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0136 : BasePool := (.node gPool8p9_pool9Part0134
    gPool8p9_pool9Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0137 : BasePool := (.leaf ⟨((2185,
    9614, -1702), (-2530, -1127, -9614), (-9430, 2530, 2185)), 4, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0138 : BasePool := (.leaf ⟨((9595, 1540,
    2380), (2660, -7795, -5680), (980, 6080, -7885)), 1, 0, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0139 : BasePool := (.node gPool8p9_pool9Part0137
    gPool8p9_pool9Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0140 : BasePool := (.node gPool8p9_pool9Part0136
    gPool8p9_pool9Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0141 : BasePool := (.node gPool8p9_pool9Part0133
    gPool8p9_pool9Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0142 : BasePool := (.leaf ⟨((7685, 5020, 3980), (580, 5645,
    -8240), (-6380, 6560, 4045)), 3, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0143 : BasePool := (.leaf ⟨((-5365, -7280, -4280), (-2320,
    -3605, 9040), (-8120, 5840, 245)), 4, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0144 : BasePool := (.node gPool8p9_pool9Part0142
    gPool8p9_pool9Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0145 : BasePool := (.leaf ⟨((2295, 5790, -7830), (-9654,
    297,
    -2610), (-1278, 8154, 5655)), 0, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0146 : BasePool := (.leaf ⟨((-4455, 5778, 6846), (6570,
    7305,
    -1890), (-6090, 3654, -7047)), 0, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0147 : BasePool := (.node gPool8p9_pool9Part0145
    gPool8p9_pool9Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0148 : BasePool := (.node gPool8p9_pool9Part0144
    gPool8p9_pool9Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0149 : BasePool := (.leaf ⟨((7335, -6630, -1530), (-1530,
    585,
    -9870), (6630, 7470, -585)), 0, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0150 : BasePool := (.leaf ⟨((1065, 8730, -4770), (6570,
    2985,
    6930), (7470, -3870, -5415)), 0, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0151 : BasePool := (.node gPool8p9_pool9Part0149
    gPool8p9_pool9Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0152 : BasePool := (.leaf ⟨((-5655, 3870, 7290), (-2610,
    7545,
    -6030), (-7830, -5310, -3255)), 0, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0153 : BasePool := (.leaf ⟨((-5165, -5720, -6380), (-5720,
    -3245, 7540), (-6380, 7540, -1595)), 1, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0154 : BasePool := (.node gPool8p9_pool9Part0152
    gPool8p9_pool9Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0155 : BasePool := (.node gPool8p9_pool9Part0151
    gPool8p9_pool9Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0156 : BasePool := (.node gPool8p9_pool9Part0148
    gPool8p9_pool9Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0157 : BasePool := (.node gPool8p9_pool9Part0141
    gPool8p9_pool9Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0158 : BasePool := (.leaf ⟨((-1915, -9820, 20), (9220,
    -1805,
    -3440), (3380, -640,
    9395)), 1, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0159 : BasePool := (.leaf ⟨((8005, 4420, 4060), (-5380,
    2285,
    8120), (2660, -8680, 4205)),
    1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0160 : BasePool := (.node gPool8p9_pool9Part0158
    gPool8p9_pool9Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0161 : BasePool := (.leaf ⟨((205, 1120, 9940), (7280,
    -6835,
    620), (6860, 7220, -955)), 1,
    0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0162 : BasePool := (.leaf ⟨((9485, -2320, 2180), (1120,
    8845,
    4540), (-2980, -4060, 8645)), 1, 0, 23,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0163 : BasePool := (.node gPool8p9_pool9Part0161
    gPool8p9_pool9Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0164 : BasePool := (.node gPool8p9_pool9Part0160
    gPool8p9_pool9Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0165 : BasePool := (.leaf ⟨((7405, 6460, 1880), (1660, 955,
    -9820), (-6520, 7580, -365)), 2,
    0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0166 : BasePool := (.leaf ⟨((3955, 6160, -6820), (1760,
    -7795,
    -6020), (-9020, 1180, -4165)), 2, 0, 13,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0167 : BasePool := (.node gPool8p9_pool9Part0165
    gPool8p9_pool9Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0168 : BasePool := (.leaf ⟨((-9965, 580, 680), (-580, 1595,
    -9860), (-680, -9860, -1555)), 2, 0, 24,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0169 : BasePool := (.leaf ⟨((-205, -7280, 6860), (1120,
    -6835,
    -7220), (9940, 620, 955)), 3, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0170 : BasePool := (.node gPool8p9_pool9Part0168
    gPool8p9_pool9Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0171 : BasePool := (.node gPool8p9_pool9Part0167
    gPool8p9_pool9Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0172 : BasePool := (.node gPool8p9_pool9Part0164
    gPool8p9_pool9Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0173 : BasePool := (.leaf ⟨((-1595, 6380, 7540), (-7220,
    -5965, 3520), (6740, -4880, 5555)),
    3, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0174 : BasePool := (.leaf ⟨((-1675, -8120, 5600), (-9800,
    725,
    -1880), (1120, -5800, -8075)), 3,
    0, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0175 : BasePool := (.node gPool8p9_pool9Part0173
    gPool8p9_pool9Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0176 : BasePool := (.leaf ⟨((-9715, -1280, -2020), (-2320,
    2995, 9260), (-580, 9460, -3205)),
    3, 0, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0177 : BasePool := (.leaf ⟨((-8075, -5800, -1120), (-1880,
    725, 9800), (-5600, 8120, -1675)), 4,
    0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0178 : BasePool := (.node gPool8p9_pool9Part0176
    gPool8p9_pool9Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0179 : BasePool := (.node gPool8p9_pool9Part0175
    gPool8p9_pool9Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0180 : BasePool := (.leaf ⟨((-3445, -8480, -4040), (2080,
    -4885, 8480), (-9160, 2080,
    3445)), 4, 0, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0181 : BasePool := (.leaf ⟨((2005, 5720, -7960), (7720,
    4085,
    4880), (6040, -7120, -3595)),
    4, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0182 : BasePool := (.node gPool8p9_pool9Part0180
    gPool8p9_pool9Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0183 : BasePool := (.leaf ⟨((-8645, 4820, 1460), (980,
    -1235,
    9880), (4940, 8680, 595)),
    4, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0184 : BasePool := (.leaf ⟨((1595, 580, -9860), (-580,
    -9965,
    -680), (-9860, 680, -1555)), 4, 0,
    18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0185 : BasePool := (.node gPool8p9_pool9Part0183
    gPool8p9_pool9Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0186 : BasePool := (.node gPool8p9_pool9Part0182
    gPool8p9_pool9Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0187 : BasePool := (.node gPool8p9_pool9Part0179
    gPool8p9_pool9Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0188 : BasePool := (.node gPool8p9_pool9Part0172
    gPool8p9_pool9Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0189 : BasePool := (.node gPool8p9_pool9Part0157
    gPool8p9_pool9Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0190 : BasePool := (.leaf ⟨((7641, 3762, 5250), (-4662,
    8841,
    450), (-4470, -2790, 8505)), 0, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0191 : BasePool := (.leaf ⟨((-2871, -9222, 2610), (6222,
    279,
    7830),
    (-7290, 3870, 5655)), 0, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0192 : BasePool := (.node gPool8p9_pool9Part0190
    gPool8p9_pool9Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0193 : BasePool := (.leaf ⟨((-4617, -4794, -7470), (2850,
    -8775,
    3870), (-8406, -342, 5415)), 0, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0194 : BasePool := (.leaf ⟨((9705, -90, 2430), (594, 9783,
    -2010),
    (-2358, 2094, 9495)), 0, 4, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0195 : BasePool := (.node gPool8p9_pool9Part0193
    gPool8p9_pool9Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0196 : BasePool := (.node gPool8p9_pool9Part0192
    gPool8p9_pool9Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0197 : BasePool := (.leaf ⟨((-3465, -8298, 4386), (6930,
    -5415, -4770), (6330, 1386, 7623)), 0, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0198 : BasePool := (.leaf ⟨((2745, 4950, -8250), (8910,
    1929,
    4122), (3630, -8478, -3879)), 0, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0199 : BasePool := (.node gPool8p9_pool9Part0197
    gPool8p9_pool9Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0200 : BasePool := (.leaf ⟨((-3225, 7182, -6174), (630,
    -6345, -7710), (-9450, -2874, 1593)), 0, 5, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0201 : BasePool := (.leaf ⟨((3255, 9450, 450), (-6030,
    2439,
    -7602), (-7290, 2202, 6489)), 0, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0202 : BasePool := (.node gPool8p9_pool9Part0200
    gPool8p9_pool9Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0203 : BasePool := (.node gPool8p9_pool9Part0199
    gPool8p9_pool9Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0204 : BasePool := (.node gPool8p9_pool9Part0196
    gPool8p9_pool9Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0205 : BasePool := (.leaf ⟨((-5655, -1674,
    8082), (-2610, 9657, 174), (-7830, -2010, -5895)), 0, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0206 : BasePool := (.leaf ⟨((-1305, -5130,
    8490), (-2610, 8439, 4698), (-9570, -1602, -2439)), 0, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0207 : BasePool := (.node gPool8p9_pool9Part0205
    gPool8p9_pool9Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0208 : BasePool := (.leaf ⟨((5625,
    5454, -6222), (-4950, 8247, 2754), (6630, 1530, 7335)), 0, 6, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0209 : BasePool := (.leaf ⟨((2629, 9628,
    700), (-7540, 1595, 6380), (6028, -2204, 7675)), 1, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0210 : BasePool := (.node gPool8p9_pool9Part0208
    gPool8p9_pool9Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0211 : BasePool := (.node gPool8p9_pool9Part0207
    gPool8p9_pool9Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0212 : BasePool := (.leaf ⟨((187,
    -9716, 2380), (9884, -187, -1540), (1540, 2380, 9595)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0213 : BasePool := (.leaf ⟨((-1555, 2108,
    9656), (-6460, 7181, -2608), (-7480, -6640, 245)), 1, 6, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0214 : BasePool := (.node gPool8p9_pool9Part0212
    gPool8p9_pool9Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0215 : BasePool := (.leaf ⟨((2165, 4256,
    8792), (-4480, 8435, -2980), (-8680, -3292, 3731)), 1, 6, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0216 : BasePool := (.leaf ⟨((-3269, -6020,
    7292), (6508, 4165, 6356), (-6860, 6820, 2555)), 2, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0217 : BasePool := (.node gPool8p9_pool9Part0215
    gPool8p9_pool9Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0218 : BasePool := (.node gPool8p9_pool9Part0214
    gPool8p9_pool9Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0219 : BasePool := (.node gPool8p9_pool9Part0211
    gPool8p9_pool9Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0220 : BasePool := (.node gPool8p9_pool9Part0204
    gPool8p9_pool9Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0221 : BasePool := (.leaf ⟨((-8845, 4640, 580), (1120,
    3307,
    -9376), (-4540, -8224, -3443)), 2, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0222 : BasePool := (.leaf ⟨((9715, -928, -2204), (-2080,
    -7829, -5872), (-1180, 6160, -7795)), 3, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0223 : BasePool := (.node gPool8p9_pool9Part0221
    gPool8p9_pool9Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0224 : BasePool := (.leaf ⟨((5365, -3256, 7792), (8120,
    4525,
    -3700), (-2320, 8308, 5069)), 3, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0225 : BasePool := (.leaf ⟨((-9605, 2108, -1844), (-2540,
    -3781, 8908), (1180, 9020, 4165)), 3, 6, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0226 : BasePool := (.node gPool8p9_pool9Part0224
    gPool8p9_pool9Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0227 : BasePool := (.node gPool8p9_pool9Part0223
    gPool8p9_pool9Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0228 : BasePool := (.leaf ⟨((-5075, -6508, -5656), (2900,
    -7469, 5992), (-8120, 1400, 5675)), 4, 6,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0229 : BasePool := (.leaf ⟨((8555, -4880, -1760), (-2320,
    -563, -9716), (4640, 8716, -1613)), 4, 6, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0230 : BasePool := (.node gPool8p9_pool9Part0228
    gPool8p9_pool9Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0231 : BasePool := (.leaf ⟨((-5655, -2610, -7830), (-7830,
    -1305, 6090), (-2610, 9570, -1305)), 0,
    0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0232 : BasePool := (.leaf ⟨((-1305, 6090, 7830), (9570,
    -1305,
    2610), (2610, 7830, -5655)), 0, 0, 24,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0233 : BasePool := (.node gPool8p9_pool9Part0231
    gPool8p9_pool9Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0234 : BasePool := (.node gPool8p9_pool9Part0230
    gPool8p9_pool9Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0235 : BasePool := (.node gPool8p9_pool9Part0227
    gPool8p9_pool9Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0236 : BasePool := (.leaf ⟨((4025, -4370, -8050), (7130,
    -4025, 5750), (-5750, -8050,
    1495)), 3, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0237 : BasePool := (.leaf ⟨((3335, -230, 9430), (6670,
    -7015,
    -2530), (6670, 7130, -2185)),
    4, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0238 : BasePool := (.node gPool8p9_pool9Part0236
    gPool8p9_pool9Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0239 : BasePool := (.leaf ⟨((-1495, -9430, 2990), (-9890,
    1495, -230), (-230, -2990,
    -9545)), 1, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0240 : BasePool := (.leaf ⟨((-5075, 8120, 2900), (-5800,
    -725,
    -8120), (-6380, -5800,
    5075)), 4, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0241 : BasePool := (.node gPool8p9_pool9Part0239
    gPool8p9_pool9Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0242 : BasePool := (.node gPool8p9_pool9Part0238
    gPool8p9_pool9Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0243 : BasePool := (.leaf ⟨((5037, -2484, -8280), (-2484,
    8763, -4140),
    (8280, 4140, 3795)), 0, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0244 : BasePool := (.leaf ⟨((69, -4140, -9108), (9108,
    3795,
    -1656), (4140,
    -8280, 3795)), 0, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0245 : BasePool := (.node gPool8p9_pool9Part0243
    gPool8p9_pool9Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0246 : BasePool := (.leaf ⟨((-3795, -8280, -4140), (1656,
    3795, -9108),
    (9108, -4140, -69)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0247 : BasePool := (.leaf ⟨((5481, 6090, 5742), (-7830,
    1305,
    6090), (2958,
    -7830, 5481)), 0, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0248 : BasePool := (.node gPool8p9_pool9Part0246
    gPool8p9_pool9Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0249 : BasePool := (.node gPool8p9_pool9Part0245
    gPool8p9_pool9Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0250 : BasePool := (.node gPool8p9_pool9Part0242
    gPool8p9_pool9Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0251 : BasePool := (.node gPool8p9_pool9Part0235
    gPool8p9_pool9Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0252 : BasePool := (.node gPool8p9_pool9Part0220
    gPool8p9_pool9Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0253 : BasePool := (.node gPool8p9_pool9Part0189
    gPool8p9_pool9Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0254 : BasePool := (.node gPool8p9_pool9Part0126
    gPool8p9_pool9Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0255 : BasePool := (.leaf ⟨((1305, -174, 9918), (-2610,
    -9657,
    174), (9570, -2610, -1305)), 0, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0256 : BasePool := (.leaf ⟨((1305, 174, -9918), (2610,
    -9657,
    174), (-9570, -2610, -1305)), 0, 5, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0257 : BasePool := (.node gPool8p9_pool9Part0255
    gPool8p9_pool9Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0258 : BasePool := (.leaf ⟨((-1035, -9936, 552), (5520,
    -1035,
    -8280), (8280, -552, 5589)), 0, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0259 : BasePool := (.leaf ⟨((-9495, -630, 3090), (-2010,
    -6345, -7470), (2430, -7710, 5895)), 0, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0260 : BasePool := (.node gPool8p9_pool9Part0258
    gPool8p9_pool9Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0261 : BasePool := (.node gPool8p9_pool9Part0257
    gPool8p9_pool9Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0262 : BasePool := (.leaf ⟨((-6345, 7470, 2010), (7710,
    5895,
    2430), (630, 3090, -9495)), 0, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0263 : BasePool := (.leaf ⟨((6931, -7192, -580), (-5800,
    -5075, -6380), (4292, 4756, -7685)), 4, 1, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0264 : BasePool := (.node gPool8p9_pool9Part0262
    gPool8p9_pool9Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0265 : BasePool := (.leaf ⟨((493, -580, -9976), (-9860,
    1595,
    -580), (1624, 9860, -493)), 4, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0266 : BasePool := (.leaf ⟨((2185, 9430, 2530), (1702,
    2185,
    -9614), (-9614, 2530, -1127)), 1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0267 : BasePool := (.node gPool8p9_pool9Part0265
    gPool8p9_pool9Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0268 : BasePool := (.node gPool8p9_pool9Part0264
    gPool8p9_pool9Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0269 : BasePool := (.node gPool8p9_pool9Part0261
    gPool8p9_pool9Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0270 : BasePool := (.leaf ⟨((4025, 5750, 7130), (8326,
    -5543,
    -230), (3818, 6026, -7015)),
    1, 4, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0271 : BasePool := (.leaf ⟨((-5543, 230, 8326), (6026,
    7015,
    3818), (-5750, 7130, -4025)), 3, 2, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0272 : BasePool := (.node gPool8p9_pool9Part0270
    gPool8p9_pool9Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0273 : BasePool := (.leaf ⟨((-9545, 230, 2990), (-2990,
    -1495,
    -9430), (230, -9890, 1495)), 4, 0, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0274 : BasePool := (.leaf ⟨((-5365, -7888, -3016), (2320,
    2059, -9512), (8120, -5800, 725)), 1, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0275 : BasePool := (.node gPool8p9_pool9Part0273
    gPool8p9_pool9Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0276 : BasePool := (.node gPool8p9_pool9Part0272
    gPool8p9_pool9Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0277 : BasePool := (.leaf ⟨((3451, -8932, 2900), (4060,
    4205,
    8120), (-8468, -1624, 5075)), 4, 1,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0278 : BasePool := (.leaf ⟨((1065, 4770, 8730), (-7470,
    -5415,
    3870), (6570, -6930, 2985)), 0, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0279 : BasePool := (.node gPool8p9_pool9Part0277
    gPool8p9_pool9Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0280 : BasePool := (.leaf ⟨((-3255, -9270, 1890), (4410,
    -3255, -8370), (8370, -1890, 5145)), 0, 0, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0281 : BasePool := (.leaf ⟨((-8119, 5750, 1058), (230,
    -1495,
    9890), (5842, 8050, 1081)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0282 : BasePool := (.node gPool8p9_pool9Part0280
    gPool8p9_pool9Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0283 : BasePool := (.node gPool8p9_pool9Part0279
    gPool8p9_pool9Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0284 : BasePool := (.node gPool8p9_pool9Part0276
    gPool8p9_pool9Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0285 : BasePool := (.node gPool8p9_pool9Part0269
    gPool8p9_pool9Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0286 : BasePool := (.leaf ⟨((4025, -7130, -5750), (-3818,
    -7015, 6026), (-8326, -230,
    -5543)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0287 : BasePool := (.leaf ⟨((3451, 8932, 2900), (-4060,
    4205,
    -8120), (-8468, 1624,
    5075)), 2, 4, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0288 : BasePool := (.node gPool8p9_pool9Part0286
    gPool8p9_pool9Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0289 : BasePool := (.leaf ⟨((9715, 580, -2320), (1508,
    -9019,
    4060), (-1856, -4292,
    -8845)), 2, 4, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0290 : BasePool := (.leaf ⟨((5771, -4640, 6728), (-928,
    -8555,
    -5104), (8120, 2320,
    -5365)), 3, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0291 : BasePool := (.node gPool8p9_pool9Part0289
    gPool8p9_pool9Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0292 : BasePool := (.node gPool8p9_pool9Part0288
    gPool8p9_pool9Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0293 : BasePool := (.leaf ⟨((-7163, -4060, 5684), (4060,
    4205,
    8120),
    (-5684, 8120, -1363)), 4, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0294 : BasePool := (.leaf ⟨((4439, 2530, 8602), (2530,
    8855,
    -3910), (-8602,
    3910, 3289)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0295 : BasePool := (.node gPool8p9_pool9Part0293
    gPool8p9_pool9Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0296 : BasePool := (.leaf ⟨((5037, -8280, -2484), (8280,
    3795,
    4140), (-2484,
    -4140, 8763)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0297 : BasePool := (.leaf ⟨((-8845, -580, 4640), (-3364,
    7685,
    -5452), (-3248,
    -6380, -6989)), 1, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0298 : BasePool := (.node gPool8p9_pool9Part0296
    gPool8p9_pool9Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0299 : BasePool := (.node gPool8p9_pool9Part0295
    gPool8p9_pool9Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0300 : BasePool := (.node gPool8p9_pool9Part0292
    gPool8p9_pool9Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0301 : BasePool := (.leaf ⟨((-5075, -5800, -6380), (2552,
    6061, -7540), (8236, -5452, -1595)), 3, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0302 : BasePool := (.leaf ⟨((3335, 9430, 230), (9338,
    -3335,
    1334), (1334, -230, -9913)), 3, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0303 : BasePool := (.node gPool8p9_pool9Part0301
    gPool8p9_pool9Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0304 : BasePool := (.leaf ⟨((4025, 8878, -2254), (4370,
    -4025,
    -8050), (-8050, 2254, -5497)), 3, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0305 : BasePool := (.leaf ⟨((1127, -9614, 2530), (-2530,
    2185,
    9430), (-9614, -1702, -2185)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0306 : BasePool := (.node gPool8p9_pool9Part0304
    gPool8p9_pool9Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0307 : BasePool := (.node gPool8p9_pool9Part0303
    gPool8p9_pool9Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0308 : BasePool := (.leaf ⟨((4843, -7424, -4640),
    (7424, 6293, -2320), (4640, -2320, 8555)), 1, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0309 : BasePool := (.leaf ⟨((-2745, 990, 9570), (9570,
    1305, 2610), (-990, 9870, -1305)), 0, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0310 : BasePool := (.node gPool8p9_pool9Part0308
    gPool8p9_pool9Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0311 : BasePool := (.leaf ⟨((7545, -2610, 6030), (3870,
    -5655, -7290), (5310, 7830, -3255)), 0, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0312 : BasePool := (.leaf ⟨((-8855, 4646, 322), (1610,
    3703,
    -9154), (-4370, -8050, -4025)), 3, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0313 : BasePool := (.node gPool8p9_pool9Part0311
    gPool8p9_pool9Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0314 : BasePool := (.node gPool8p9_pool9Part0310
    gPool8p9_pool9Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0315 : BasePool := (.node gPool8p9_pool9Part0307
    gPool8p9_pool9Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0316 : BasePool := (.node gPool8p9_pool9Part0300
    gPool8p9_pool9Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0317 : BasePool := (.node gPool8p9_pool9Part0285
    gPool8p9_pool9Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0318 : BasePool := (.leaf ⟨((-3335, -6670, -6670), (-7682,
    -2185, 6026), (-5474, 7130, -4393)), 4, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0319 : BasePool := (.leaf ⟨((-6233, -7406, 2530), (6670,
    -3335, 6670), (-4094, 5842, 7015)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0320 : BasePool := (.node gPool8p9_pool9Part0318
    gPool8p9_pool9Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0321 : BasePool := (.leaf ⟨((9545, -2990, -230), (-2254,
    -6647, -7130), (1978, 6854, -7015)), 4, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0322 : BasePool := (.leaf ⟨((9545, 2530, -1610), (2990,
    -8441,
    4462), (-230, -4738, -8809)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0323 : BasePool := (.node gPool8p9_pool9Part0321
    gPool8p9_pool9Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0324 : BasePool := (.node gPool8p9_pool9Part0320
    gPool8p9_pool9Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0325 : BasePool := (.leaf ⟨((-1595, -7540, -6380), (-5452,
    6061, -5800), (8236, 2552, -5075)), 3,
    4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0326 : BasePool := (.leaf ⟨((9225, 3630, -1350), (-3870,
    8775,
    -2850), (150, 3150, 9495)), 0, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0327 : BasePool := (.node gPool8p9_pool9Part0325
    gPool8p9_pool9Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0328 : BasePool := (.leaf ⟨((855, -9810, 1770), (9570,
    1305,
    2610), (-2790, 1470, 9495)), 0, 0, 7,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0329 : BasePool := (.leaf ⟨((1575, -5250, -8370), (-450,
    -8505, 5250), (-9870, -450, -1575)), 0, 0, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0330 : BasePool := (.node gPool8p9_pool9Part0328
    gPool8p9_pool9Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0331 : BasePool := (.node gPool8p9_pool9Part0327
    gPool8p9_pool9Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0332 : BasePool := (.node gPool8p9_pool9Part0324
    gPool8p9_pool9Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0333 : BasePool := (.leaf ⟨((-3255, 9450, -450), (9450,
    3225,
    -630), (-450, -630,
    -9975)), 0, 0, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0334 : BasePool := (.leaf ⟨((-4025, 7130, -5750), (9062,
    2185,
    -3634), (-1334, -6670,
    -7337)), 3, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0335 : BasePool := (.node gPool8p9_pool9Part0333
    gPool8p9_pool9Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0336 : BasePool := (.leaf ⟨((1817, 2806, 9430), (1610,
    -9545,
    2530), (9706, 1058,
    -2185)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0337 : BasePool := (.leaf ⟨((-5645, -8260, 80), (6940,
    -4795,
    -5380), (4480, -2980,
    8435)), 4, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0338 : BasePool := (.node gPool8p9_pool9Part0336
    gPool8p9_pool9Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0339 : BasePool := (.node gPool8p9_pool9Part0335
    gPool8p9_pool9Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0340 : BasePool := (.leaf ⟨((7305, -6570, 1890), (6390,
    7545,
    1530), (-2430,
    90, 9705)), 0, 0, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0341 : BasePool := (.leaf ⟨((-5625, 630, 8250), (6630,
    -5625,
    4950), (4950, 8250,
    2745)), 0, 0, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0342 : BasePool := (.node gPool8p9_pool9Part0340
    gPool8p9_pool9Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0343 : BasePool := (.leaf ⟨((2295, 2790, 9330), (-3930,
    -8505,
    3510), (8910,
    -4470, -855)), 0, 0, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0344 : BasePool := (.leaf ⟨((955, -620, 9940), (7220,
    -6835,
    -1120), (6860, 7280,
    -205)), 1, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0345 : BasePool := (.node gPool8p9_pool9Part0343
    gPool8p9_pool9Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0346 : BasePool := (.node gPool8p9_pool9Part0342
    gPool8p9_pool9Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0347 : BasePool := (.node gPool8p9_pool9Part0339
    gPool8p9_pool9Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0348 : BasePool := (.node gPool8p9_pool9Part0332
    gPool8p9_pool9Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0349 : BasePool := (.leaf ⟨((1555, 6460, 7480), (6460,
    -6395, 4180), (7480, 4180, -5165)), 1, 0, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0350 : BasePool := (.leaf ⟨((-9965, -680, -580), (680,
    -1555,
    -9860), (580, -9860, 1595)), 2, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0351 : BasePool := (.node gPool8p9_pool9Part0349
    gPool8p9_pool9Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0352 : BasePool := (.leaf ⟨((205, 9940, -1120), (6860,
    -955,
    -7220), (-7280, -620, -6835)), 2, 0, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0353 : BasePool := (.leaf ⟨((5645, 4480, -6940), (-80,
    8435,
    5380),
    (8260, -2980, 4795)), 3, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0354 : BasePool := (.node gPool8p9_pool9Part0352
    gPool8p9_pool9Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0355 : BasePool := (.node gPool8p9_pool9Part0351
    gPool8p9_pool9Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0356 : BasePool := (.leaf ⟨((-1555, -4040, 9020), (-5240,
    -7405, -4220), (8380, -5380, -965)), 3, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0357 : BasePool := (.leaf ⟨((6005, 4960, 6280), (4640,
    -8555,
    2320), (6520, 1520, -7435)), 4, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0358 : BasePool := (.node gPool8p9_pool9Part0356
    gPool8p9_pool9Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0359 : BasePool := (.leaf ⟨((-4795, -8780, -140), (-4820,
    2765, -8320), (7340, -3920, -5555)), 4, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0360 : BasePool := (.leaf ⟨((-279, -3870, -9222), (-7830,
    -5655, 2610), (-6222, 7290, -2871)), 0, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0361 : BasePool := (.node gPool8p9_pool9Part0359
    gPool8p9_pool9Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0362 : BasePool := (.node gPool8p9_pool9Part0358
    gPool8p9_pool9Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0363 : BasePool := (.node gPool8p9_pool9Part0355
    gPool8p9_pool9Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0364 : BasePool := (.leaf ⟨((-7305,
    6570, 1890), (1890, 4599, -8682), (-6570, -5982, -4599)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0365 : BasePool := (.leaf ⟨((-7335, 1422,
    6654), (-6570, 1065, -7470), (-1770, -9846, 153)), 0, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0366 : BasePool := (.node gPool8p9_pool9Part0364
    gPool8p9_pool9Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0367 : BasePool := (.leaf ⟨((585, 1530,
    -9870), (6630, 7335, 1530), (7470, -6630, -585)), 0, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0368 : BasePool := (.leaf ⟨((9495, -2430, -2010),
    (3090, 5895, 7470), (-630, -7710, 6345)), 0, 0, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0369 : BasePool := (.node gPool8p9_pool9Part0367
    gPool8p9_pool9Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0370 : BasePool := (.node gPool8p9_pool9Part0366
    gPool8p9_pool9Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0371 : BasePool := (.leaf ⟨((-9975, 630,
    -450), (630, 3225, -9450), (-450, -9450, -3255)), 0, 0, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0372 : BasePool := (.leaf ⟨((9595, -2660, -980),
    (1540, 7795, -6080), (2380, 5680, 7885)), 1, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0373 : BasePool := (.node gPool8p9_pool9Part0371
    gPool8p9_pool9Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0374 : BasePool := (.leaf ⟨((-5645, -80, 8260),
    (-4480, 8435, -2980), (-6940, -5380, -4795)), 1, 0, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0375 : BasePool := (.leaf ⟨((9595, 1540, -2380),
    (2660, -7795, 5680), (-980, -6080, -7885)), 2, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0376 : BasePool := (.node gPool8p9_pool9Part0374
    gPool8p9_pool9Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0377 : BasePool := (.node gPool8p9_pool9Part0373
    gPool8p9_pool9Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0378 : BasePool := (.node gPool8p9_pool9Part0370
    gPool8p9_pool9Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0379 : BasePool := (.node gPool8p9_pool9Part0363
    gPool8p9_pool9Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0380 : BasePool := (.node gPool8p9_pool9Part0348
    gPool8p9_pool9Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0381 : BasePool := (.node gPool8p9_pool9Part0317
    gPool8p9_pool9Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0382 : BasePool := (.leaf ⟨((3205, 2020, 9260), (-580,
    -9715,
    2320), (9460, -1280, -2995)), 2, 0,
    9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0383 : BasePool := (.leaf ⟨((-6035, -2780, -7480), (-2020,
    9605, -1940), (7720, 340, -6355)), 2, 0, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0384 : BasePool := (.node gPool8p9_pool9Part0382
    gPool8p9_pool9Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0385 : BasePool := (.leaf ⟨((2285, 5380, 8120), (-4420,
    8005,
    -4060), (-8680, -2660, 4205)), 3, 0,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0386 : BasePool := (.leaf ⟨((3475, 9380, -200), (-4700,
    1925,
    8620), (8120, -2900, 5075)), 3, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0387 : BasePool := (.node gPool8p9_pool9Part0385
    gPool8p9_pool9Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0388 : BasePool := (.node gPool8p9_pool9Part0384
    gPool8p9_pool9Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0389 : BasePool := (.leaf ⟨((3725, 4000, -8380), (4880,
    -8525,
    -1900), (-7900, -3380, -5125)), 3,
    0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0390 : BasePool := (.leaf ⟨((-7795, 3940, 4880), (6140,
    3205,
    7220), (1280, 8620, -4915)), 3, 0, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0391 : BasePool := (.node gPool8p9_pool9Part0389
    gPool8p9_pool9Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0392 : BasePool := (.leaf ⟨((-5075, -5800, -6380), (3880,
    5075, -7700), (7700, -6380, -325)), 3, 0,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0393 : BasePool := (.leaf ⟨((7795, -1540, -6080), (2660,
    9595,
    980), (5680, -2380, 7885)), 3, 0, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0394 : BasePool := (.node gPool8p9_pool9Part0392
    gPool8p9_pool9Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0395 : BasePool := (.node gPool8p9_pool9Part0391
    gPool8p9_pool9Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0396 : BasePool := (.node gPool8p9_pool9Part0388
    gPool8p9_pool9Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0397 : BasePool := (.leaf ⟨((-3115, -7880, -5320), (6520,
    -5845, 4840), (-6920,
    -1960, 6955)), 3, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0398 : BasePool := (.leaf ⟨((5075, -7700, -3880), (-6380,
    -325, -7700), (5800,
    6380, -5075)), 3, 0, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0399 : BasePool := (.node gPool8p9_pool9Part0397
    gPool8p9_pool9Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0400 : BasePool := (.leaf ⟨((955, 620, -9940), (-7220,
    -6835,
    -1120),
    (-6860, 7280, -205)), 4, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0401 : BasePool := (.leaf ⟨((-755, 4700, -8800), (7300,
    -5755,
    -3700),
    (-6800, -6700, -2995)), 4, 0, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0402 : BasePool := (.node gPool8p9_pool9Part0400
    gPool8p9_pool9Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0403 : BasePool := (.node gPool8p9_pool9Part0399
    gPool8p9_pool9Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0404 : BasePool := (.leaf ⟨((-6355, -4820, 6040), (-6380,
    7685, -580), (-4360, -4220, -7955)), 4, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0405 : BasePool := (.leaf ⟨((9783, 2094, -90), (2010,
    -9495,
    -2430), (-594, 2358, -9705)), 0, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0406 : BasePool := (.node gPool8p9_pool9Part0404
    gPool8p9_pool9Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0407 : BasePool := (.leaf ⟨((4311, 8898, -1530), (7302,
    -2439, 6390), (5310, -3870, -7545)), 0, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0408 : BasePool := (.leaf ⟨((9495, -3090, -630), (3066,
    9513,
    -450), (738, 234, 9975)), 0, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0409 : BasePool := (.node gPool8p9_pool9Part0407
    gPool8p9_pool9Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0410 : BasePool := (.node gPool8p9_pool9Part0406
    gPool8p9_pool9Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0411 : BasePool := (.node gPool8p9_pool9Part0403
    gPool8p9_pool9Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0412 : BasePool := (.node gPool8p9_pool9Part0396
    gPool8p9_pool9Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0413 : BasePool := (.leaf ⟨((-8775, 3150,
    3630), (-1386, 5577, -8190), (-4602, -7686, -4455)), 0, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0414 : BasePool := (.leaf ⟨((2985, 6930,
    -6570), (-4662, 7065, 5334), (8334, 1470, 5337)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0415 : BasePool := (.node gPool8p9_pool9Part0413
    gPool8p9_pool9Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0416 : BasePool := (.leaf ⟨((3417, -1350,
    9306), (3006, -9225, -2442), (8910, 3630, -2745)), 0, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0417 : BasePool := (.leaf ⟨((5895, -6570, 4710),
    (-5058, -7545, -4194), (6306, 90, -7767)), 0, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0418 : BasePool := (.node gPool8p9_pool9Part0416
    gPool8p9_pool9Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0419 : BasePool := (.node gPool8p9_pool9Part0415
    gPool8p9_pool9Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0420 : BasePool := (.leaf ⟨((8505, 3930,
    -3510), (-1902, 8505, 4914), (4914, -3510, 7977)), 0, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0421 : BasePool := (.leaf ⟨((-5337, 1470,
    8334), (-5334, 7065, -4662), (-6570, -6930, -2985)), 0, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0422 : BasePool := (.node gPool8p9_pool9Part0420
    gPool8p9_pool9Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0423 : BasePool := (.leaf ⟨((4455,
    -3630, 8190), (-4602, -8775, -1386), (7686, -3150, -5577)), 0, 2, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0424 : BasePool := (.leaf ⟨((231,
    -8190, -5742), (-6570, -4455, 6090), (-7542, 3630, -5481)), 0, 2, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0425 : BasePool := (.node gPool8p9_pool9Part0423
    gPool8p9_pool9Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0426 : BasePool := (.node gPool8p9_pool9Part0422
    gPool8p9_pool9Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0427 : BasePool := (.node gPool8p9_pool9Part0419
    gPool8p9_pool9Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0428 : BasePool := (.leaf ⟨((-393, 6030, 7974), (-1926,
    7785,
    -5982), (-9810, -1770, 855)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0429 : BasePool := (.leaf ⟨((-903, -450, 9954), (9846,
    -1575,
    822), (1530, 9870, 585)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0430 : BasePool := (.node gPool8p9_pool9Part0428
    gPool8p9_pool9Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0431 : BasePool := (.leaf ⟨((-1719, -2358, -9570), (8658,
    4281, -2610), (4710, -8730, 1305)), 0, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0432 : BasePool := (.leaf ⟨((567, 7194, 6930), (3630,
    -6615,
    6570), (9306, 2142, -2985)), 0, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0433 : BasePool := (.node gPool8p9_pool9Part0431
    gPool8p9_pool9Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0434 : BasePool := (.node gPool8p9_pool9Part0430
    gPool8p9_pool9Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0435 : BasePool := (.leaf ⟨((2169, -9342, 2850), (-9558,
    -2631, -1350), (2010, -2430, -9495)), 0, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0436 : BasePool := (.leaf ⟨((-1305, 2610, -9570), (-8730,
    4281, 2358), (4710, 8658, 1719)), 0, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0437 : BasePool := (.node gPool8p9_pool9Part0435
    gPool8p9_pool9Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0438 : BasePool := (.leaf ⟨((-7335, 5202, 4386), (-1530,
    -7545, 6390), (6630, 4014, 6327)), 0, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0439 : BasePool := (.leaf ⟨((855, -8922, -4446), (9330,
    -855,
    3510), (-3510, -4446, 8247)), 0, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0440 : BasePool := (.node gPool8p9_pool9Part0438
    gPool8p9_pool9Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0441 : BasePool := (.node gPool8p9_pool9Part0437
    gPool8p9_pool9Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0442 : BasePool := (.node gPool8p9_pool9Part0434
    gPool8p9_pool9Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0443 : BasePool := (.node gPool8p9_pool9Part0427
    gPool8p9_pool9Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0444 : BasePool := (.node gPool8p9_pool9Part0412
    gPool8p9_pool9Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0445 : BasePool := (.leaf ⟨((-855, 6786, 7302), (-2790,
    6873,
    -6714), (-9570, -2610,
    1305)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0446 : BasePool := (.leaf ⟨((-9705, 90, 2430), (-2430,
    -729,
    -9678), (90, -9978, 729)), 0,
    6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0447 : BasePool := (.node gPool8p9_pool9Part0445
    gPool8p9_pool9Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0448 : BasePool := (.leaf ⟨((585, -1998, -9786), (1530,
    9705,
    -1890), (9870, -1386, 873)), 0,
    6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0449 : BasePool := (.leaf ⟨((5895, -8082, -174), (7830,
    5655,
    2610), (-2010, -1674, 9657)), 0, 6, 5,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0450 : BasePool := (.node gPool8p9_pool9Part0448
    gPool8p9_pool9Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0451 : BasePool := (.node gPool8p9_pool9Part0447
    gPool8p9_pool9Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0452 : BasePool := (.leaf ⟨((9975, 774, 18), (-450, 5607,
    8274), (630, -8250, 5625)), 0, 6,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0453 : BasePool := (.leaf ⟨((-4455, 3630, 8190), (-8910,
    -2745, -3630), (930, -8910, 4455)), 0, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0454 : BasePool := (.node gPool8p9_pool9Part0452
    gPool8p9_pool9Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0455 : BasePool := (.leaf ⟨((2985, 6930, 6570), (-3870,
    -5415,
    7470), (8730, -4770, 1065)), 0, 0,
    21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0456 : BasePool := (.leaf ⟨((2185, -1058, -9706), (2530,
    -9545, 1610), (-9430, -2806, -1817)), 2, 6, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0457 : BasePool := (.node gPool8p9_pool9Part0455
    gPool8p9_pool9Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0458 : BasePool := (.node gPool8p9_pool9Part0454
    gPool8p9_pool9Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0459 : BasePool := (.node gPool8p9_pool9Part0451
    gPool8p9_pool9Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0460 : BasePool := (.leaf ⟨((-9925, 620, 1100), (-1100,
    -8525,
    -5120), (620, -5200,
    8525)), 1, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0461 : BasePool := (.leaf ⟨((-235, 1280, 9920), (1280,
    9845,
    -1240), (-9920, 1240, -395)),
    1, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0462 : BasePool := (.node gPool8p9_pool9Part0460
    gPool8p9_pool9Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0463 : BasePool := (.leaf ⟨((-7445, 4480, 4960), (4480,
    -2165,
    8680), (4960, 8680, -395)),
    1, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0464 : BasePool := (.leaf ⟨((2765, -8320, 4820), (-3920,
    -5555, -7340), (8780, 140, -4795)), 1, 0,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0465 : BasePool := (.node gPool8p9_pool9Part0463
    gPool8p9_pool9Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0466 : BasePool := (.node gPool8p9_pool9Part0462
    gPool8p9_pool9Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0467 : BasePool := (.leaf ⟨((-3595, -6040, -7120), (7960,
    2005, -5720), (4880, -7720,
    4085)), 1, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0468 : BasePool := (.leaf ⟨((-1165, 1520, -9820), (-9920,
    -755, 1060), (-580, 9860,
    1595)), 1, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0469 : BasePool := (.node gPool8p9_pool9Part0467
    gPool8p9_pool9Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0470 : BasePool := (.leaf ⟨((-9965, -580, 680), (580, 1595,
    9860), (-680, 9860,
    -1555)), 4, 0, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0471 : BasePool := (.leaf ⟨((7885, -2380, -5680), (980,
    9595,
    -2660), (6080, 1540, 7795)),
    4, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0472 : BasePool := (.node gPool8p9_pool9Part0470
    gPool8p9_pool9Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0473 : BasePool := (.node gPool8p9_pool9Part0469
    gPool8p9_pool9Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0474 : BasePool := (.node gPool8p9_pool9Part0466
    gPool8p9_pool9Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0475 : BasePool := (.node gPool8p9_pool9Part0459
    gPool8p9_pool9Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0476 : BasePool := (.leaf ⟨((-4795, -4820, -7340), (-8780,
    2765,
    3920), (140, 8320, -5555)), 4, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0477 : BasePool := (.leaf ⟨((5125, -1900, -8380), (-3380,
    8525, -4000),
    (7900, 4880, 3725)), 4, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0478 : BasePool := (.node gPool8p9_pool9Part0476
    gPool8p9_pool9Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0479 : BasePool := (.leaf ⟨((-965, -8380, -5380), (-9020,
    -1555,
    4040), (-4220, 5240, -7405)), 4, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0480 : BasePool := (.leaf ⟨((955, -1660, -9820), (-6460,
    7405,
    -1880), (7580, 6520, -365)), 4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0481 : BasePool := (.node gPool8p9_pool9Part0479
    gPool8p9_pool9Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0482 : BasePool := (.node gPool8p9_pool9Part0478
    gPool8p9_pool9Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0483 : BasePool := (.leaf ⟨((-4551, -18, 8910),
    (-1782, -9801, -930), (8730, -2010, 4455)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0484 : BasePool := (.leaf ⟨((-3609, 3738, 8550),
    (-9138, 441, -4050), (-1890, -9270, 3255)), 0, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0485 : BasePool := (.node gPool8p9_pool9Part0483
    gPool8p9_pool9Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0486 : BasePool := (.leaf ⟨((-1305, -8490,
    -5130), (-174, 5193, -8550), (9918, -1026, -825)), 0, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0487 : BasePool := (.leaf ⟨((-8217, 2094, 5310),
    (-150, 9225, -3870), (-5706, -3258, -7545)), 0, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0488 : BasePool := (.node gPool8p9_pool9Part0486
    gPool8p9_pool9Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0489 : BasePool := (.node gPool8p9_pool9Part0485
    gPool8p9_pool9Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0490 : BasePool := (.node gPool8p9_pool9Part0482
    gPool8p9_pool9Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0491 : BasePool := (.leaf ⟨((-9225, 3870, 150), (-1098,
    -2985,
    9486), (3714, 8730, 3177)), 0, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0492 : BasePool := (.leaf ⟨((5655,
    -7830, -2610), (8082, 5895, -174), (1674, -2010, 9657)), 0, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0493 : BasePool := (.node gPool8p9_pool9Part0491
    gPool8p9_pool9Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0494 : BasePool := (.leaf ⟨((9705,
    1530, 1890), (-1998, 585, 9786), (1386, -9870, 873)), 0, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0495 : BasePool := (.leaf ⟨((2295, -4770,
    -8490), (-9738, -1065, -2034), (66, 8730, -4887)), 0, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0496 : BasePool := (.node gPool8p9_pool9Part0494
    gPool8p9_pool9Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0497 : BasePool := (.node gPool8p9_pool9Part0493
    gPool8p9_pool9Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0498 : BasePool := (.leaf ⟨((4887, 4050, -7734), (-6534,
    7575,
    -162), (5790, 5130, 6345)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0499 : BasePool := (.leaf ⟨((2871, 9570, -522), (-8250,
    2745,
    4950), (4878, -990, 8679)), 0, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0500 : BasePool := (.node gPool8p9_pool9Part0498
    gPool8p9_pool9Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0501 : BasePool := (.leaf ⟨((8439, 2610, -4698), (-1350,
    9495,
    2850), (5202, -1770, 8361)), 0, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0502 : BasePool := (.leaf ⟨((2727, 2010, -9414), (8814,
    -4455,
    1602), (-3870, -8730, -2985)), 0, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0503 : BasePool := (.node gPool8p9_pool9Part0501
    gPool8p9_pool9Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0504 : BasePool := (.node gPool8p9_pool9Part0500
    gPool8p9_pool9Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0505 : BasePool := (.node gPool8p9_pool9Part0497
    gPool8p9_pool9Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0506 : BasePool := (.node gPool8p9_pool9Part0490
    gPool8p9_pool9Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0507 : BasePool := (.node gPool8p9_pool9Part0475
    gPool8p9_pool9Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0508 : BasePool := (.node gPool8p9_pool9Part0444
    gPool8p9_pool9Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0509 : BasePool := (.node gPool8p9_pool9Part0381
    gPool8p9_pool9Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p9_pool9Part0510 : BasePool := (.node gPool8p9_pool9Part0254
    gPool8p9_pool9Part0509)

/-- Generated certificate root. -/
noncomputable def pool9 : BasePool := gPool8p9_pool9Part0510

theorem pool9_ok : poolValid 23 29 dirs23 dirs29 pool9 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
