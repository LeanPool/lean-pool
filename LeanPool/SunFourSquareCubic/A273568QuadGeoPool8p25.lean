/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p25 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool25` for the quad geo pool8p25 case. -/
noncomputable abbrev gPool8p25_pool25_part_0000 : BasePool := (.leaf ⟨((8491, -2312, -4760), (-4760,
    595, -8780), (2312, 9716, -595)), 1, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0001 : BasePool := (.leaf ⟨((493, -9860, 1624), (7300,
    -755,
    -6800), (6824, 1520, 7157)), 1, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0002 : BasePool := (.node gPool8p25_pool25_part_0000
    gPool8p25_pool25_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0003 : BasePool := (.leaf ⟨((2699, 200, 9632), (5368,
    8275,
    -1676), (-8000, 5620, 2125)), 1, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0004 : BasePool := (.leaf ⟨((-245, -9800, -2000), (-7880,
    -1043,
    6076), (-6160, 1724, -7693)), 1, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0005 : BasePool := (.node gPool8p25_pool25_part_0003
    gPool8p25_pool25_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0006 : BasePool := (.node gPool8p25_pool25_part_0002
    gPool8p25_pool25_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0007 : BasePool := (.leaf ⟨((-685, 8756, -4792),
    (-8180, -3245, -4760), (-5720, 3592, 7381)), 1, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0008 : BasePool := (.leaf ⟨((8315, 5156, -2092),
    (-4820, 4795, -7340), (-2780, 7108, 6469)), 1, 5, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0009 : BasePool := (.node gPool8p25_pool25_part_0007
    gPool8p25_pool25_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0010 : BasePool := (.leaf ⟨((-6805, -7120,
    1760), (7120, -5837, 3916), (-1760, 3916, 9037)), 1, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0011 : BasePool := (.leaf ⟨((755, 9860, 1520),
    (7300, 493, -6824), (-6800, 1624, -7157)), 1, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0012 : BasePool := (.node gPool8p25_pool25_part_0010
    gPool8p25_pool25_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0013 : BasePool := (.node gPool8p25_pool25_part_0009
    gPool8p25_pool25_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0014 : BasePool := (.node gPool8p25_pool25_part_0006
    gPool8p25_pool25_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0015 : BasePool := (.leaf ⟨((-7435, -5128, 4304), (-6280,
    7571, -1828), (-2320, -4060, -8845)), 1, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0016 : BasePool := (.leaf ⟨((8555, -5104, -928), (1520,
    755,
    9860), (-4960, -8572, 1421)), 1, 6, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0017 : BasePool := (.node gPool8p25_pool25_part_0015
    gPool8p25_pool25_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0018 : BasePool := (.leaf ⟨((-2995, 9440, 1420), (-1088,
    1141, -9880), (-9484, -3112, 685)), 2, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0019 : BasePool := (.leaf ⟨((-9211, -3748, -1100),
    (-3700,
    9275, -620), (1252, -164, -9925)), 2, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0020 : BasePool := (.node gPool8p25_pool25_part_0018
    gPool8p25_pool25_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0021 : BasePool := (.node gPool8p25_pool25_part_0017
    gPool8p25_pool25_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0022 : BasePool := (.leaf ⟨((2885, -9580, -20), (8516,
    2555,
    4588), (-4388, -1340, 8891)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0023 : BasePool := (.leaf ⟨((5971, 3880, 7028), (6328,
    3115,
    -7096), (-4940, 8680, -595)), 2, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0024 : BasePool := (.node gPool8p25_pool25_part_0022
    gPool8p25_pool25_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0025 : BasePool := (.leaf ⟨((-9083, -2660, -3244), (4180,
    -6395, -6460), (-356, -7220, 6917)), 2, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0026 : BasePool := (.leaf ⟨((365, -9820, -1880), (9764,
    755,
    -2048), (2152, -1760, 9611)), 2, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0027 : BasePool := (.node gPool8p25_pool25_part_0025
    gPool8p25_pool25_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0028 : BasePool := (.node gPool8p25_pool25_part_0024
    gPool8p25_pool25_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0029 : BasePool := (.node gPool8p25_pool25_part_0021
    gPool8p25_pool25_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0030 : BasePool := (.node gPool8p25_pool25_part_0014
    gPool8p25_pool25_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0031 : BasePool := (.leaf ⟨((-6989, -4640, -5452), (2048,
    6005, -7736), (6860, -6520,
    -3245)), 2, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0032 : BasePool := (.leaf ⟨((-1595, -6380, -7540), (9860,
    -1477, -836), (-580, -7564,
    6523)), 2, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0033 : BasePool := (.node gPool8p25_pool25_part_0031
    gPool8p25_pool25_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0034 : BasePool := (.leaf ⟨((-9019, -4292, -580), (-3980,
    7685, 5020), (-1708,
    4756, -8635)), 3, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0035 : BasePool := (.leaf ⟨((3461, -5852, 7340), (-5300,
    -7675, -3620), (7748, -2636,
    -5755)), 3, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0036 : BasePool := (.node gPool8p25_pool25_part_0034
    gPool8p25_pool25_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0037 : BasePool := (.node gPool8p25_pool25_part_0033
    gPool8p25_pool25_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0038 : BasePool := (.leaf ⟨((-4213, 8800, 2216), (1280,
    2995, -9460),
    (-8984, -3700, -2387)), 3, 2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0039 : BasePool := (.leaf ⟨((1285, -8980, -4220), (-7004,
    -3835, 6028),
    (-7028, 2180, -6779)), 3, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0040 : BasePool := (.node gPool8p25_pool25_part_0038
    gPool8p25_pool25_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0041 : BasePool := (.leaf ⟨((-83, -9460, 3256), (1100,
    -3245, -9400),
    (9944, 280, 1067)), 3, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0042 : BasePool := (.leaf ⟨((-3461, 5300, -7748), (5852,
    7675, 2636), (7340,
    -3620, -5755)), 3, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0043 : BasePool := (.node gPool8p25_pool25_part_0041
    gPool8p25_pool25_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0044 : BasePool := (.node gPool8p25_pool25_part_0040
    gPool8p25_pool25_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0045 : BasePool := (.node gPool8p25_pool25_part_0037
    gPool8p25_pool25_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0046 : BasePool := (.leaf ⟨((-3341, -8512, 4060), (-5600,
    -1675, -8120), (7588, -4984, -4205)), 3, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0047 : BasePool := (.leaf ⟨((9715, -2320, 580), (848,
    5611,
    8240), (-2236, -7952, 5645)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0048 : BasePool := (.node gPool8p25_pool25_part_0046
    gPool8p25_pool25_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0049 : BasePool := (.leaf ⟨((725, -1400, -9880), (-232,
    9901,
    -1420), (9976, 332, 685)), 3, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0050 : BasePool := (.leaf ⟨((-3781, 8908, 2540), (-9020,
    -4165, 1180),
    (2108, -1844, 9605)), 3, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0051 : BasePool := (.node gPool8p25_pool25_part_0049
    gPool8p25_pool25_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0052 : BasePool := (.node gPool8p25_pool25_part_0048
    gPool8p25_pool25_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0053 : BasePool := (.leaf ⟨((-2605, -6920, 6740), (4360,
    5387, 7216), (-8620, 4816, 1613)), 3, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0054 : BasePool := (.leaf ⟨((-3595, -5144, -7792), (8680,
    1235,
    -4820), (3440, -8492, 4019)), 3, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0055 : BasePool := (.node gPool8p25_pool25_part_0053
    gPool8p25_pool25_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0056 : BasePool := (.leaf ⟨((-3205, -9260, -2020), (6140,
    -3653, 7004), (-7220, 1004, 6853)), 3, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0057 : BasePool := (.leaf ⟨((2885, -20, 9580), (-4388,
    8891,
    1340), (-8516, -4588, 2555)), 4, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0058 : BasePool := (.node gPool8p25_pool25_part_0056
    gPool8p25_pool25_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0059 : BasePool := (.node gPool8p25_pool25_part_0055
    gPool8p25_pool25_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0060 : BasePool := (.node gPool8p25_pool25_part_0052
    gPool8p25_pool25_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0061 : BasePool := (.node gPool8p25_pool25_part_0045
    gPool8p25_pool25_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0062 : BasePool := (.node gPool8p25_pool25_part_0030
    gPool8p25_pool25_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0063 : BasePool := (.leaf ⟨((8659, 4088, 2900), (40,
    -5845,
    8120), (5012, -7016, -5075)), 4, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0064 : BasePool := (.leaf ⟨((955,
    6860, 7220), (-5468, -5701, 6140), (8324, -4532, 3205)), 4, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0065 : BasePool := (.node gPool8p25_pool25_part_0063
    gPool8p25_pool25_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0066 : BasePool := (.leaf ⟨((1675, 9800, -1120), (392,
    1069,
    9940), (9856, -1708, -205)), 4, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0067 : BasePool := (.leaf ⟨((-7637, -6184, 1880), (3784,
    -6637, -6460), (5240, -4220, 7405)), 4, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0068 : BasePool := (.node gPool8p25_pool25_part_0066
    gPool8p25_pool25_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0069 : BasePool := (.node gPool8p25_pool25_part_0065
    gPool8p25_pool25_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0070 : BasePool := (.leaf ⟨((-8525, -5104, 1172), (4880,
    -8555, -1760), (1900, -928, 9779)), 4, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0071 : BasePool := (.leaf ⟨((3335, -6670, -6670), (-1334,
    -7337, 6670), (-9338, -1334, -3335)), 1, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0072 : BasePool := (.node gPool8p25_pool25_part_0070
    gPool8p25_pool25_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0073 : BasePool := (.leaf ⟨((-4205, 8120, -4060), (8120,
    5365, 2320), (4060, -2320, -8845)), 4, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0074 : BasePool := (.leaf ⟨((7245, -6900, 0), (4140,
    4347,
    8004), (-5520, -5796, 6003)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0075 : BasePool := (.node gPool8p25_pool25_part_0073
    gPool8p25_pool25_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0076 : BasePool := (.node gPool8p25_pool25_part_0072
    gPool8p25_pool25_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0077 : BasePool := (.node gPool8p25_pool25_part_0069
    gPool8p25_pool25_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0078 : BasePool := (.leaf ⟨((-4025, 5750, 7130), (-8050,
    1495, -5750), (-4370, -8050, 4025)), 4, 0,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0079 : BasePool := (.leaf ⟨((-7015, 7130, 230), (-2530,
    -2185, -9430), (-6670, -6670, 3335)), 1, 0, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0080 : BasePool := (.node gPool8p25_pool25_part_0078
    gPool8p25_pool25_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0081 : BasePool := (.leaf ⟨((6873, -2610, -6786), (6786,
    5655, 4698), (2610, -7830, 5655)), 0, 2,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0082 : BasePool := (.leaf ⟨((9545, 1610, 2530), (-2530,
    8855, 3910), (-1610, -4370, 8855)), 2, 0, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0083 : BasePool := (.node gPool8p25_pool25_part_0081
    gPool8p25_pool25_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0084 : BasePool := (.node gPool8p25_pool25_part_0080
    gPool8p25_pool25_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0085 : BasePool := (.leaf ⟨((5655, -7830, 2610), (7830,
    4089, -4698), (2610, 4698, 8439)),
    0, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0086 : BasePool := (.leaf ⟨((5075, -7192, -4756), (-5800,
    -6931, 4292), (-6380, 580, -7685)), 1, 5,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0087 : BasePool := (.node gPool8p25_pool25_part_0085
    gPool8p25_pool25_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0088 : BasePool := (.leaf ⟨((-3335, 7682, -5474), (-6670,
    2185, 7130), (6670, 6026, 4393)), 3, 5,
    0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0089 : BasePool := (.leaf ⟨((8845, 580, -4640), (-4060,
    -3973, -8236), (-2320, 9164, -3277)), 1, 6, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0090 : BasePool := (.node gPool8p25_pool25_part_0088
    gPool8p25_pool25_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0091 : BasePool := (.node gPool8p25_pool25_part_0087
    gPool8p25_pool25_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0092 : BasePool := (.node gPool8p25_pool25_part_0084
    gPool8p25_pool25_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0093 : BasePool := (.node gPool8p25_pool25_part_0077
    gPool8p25_pool25_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0094 : BasePool := (.leaf ⟨((-725, -5800, -8120), (-232,
    8149, -5800), (9976,
    -232, -725)), 3, 1, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0095 : BasePool := (.leaf ⟨((8845, -580, -4640), (4060,
    -3973, 8236), (-2320, -9164,
    -3277)), 3, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0096 : BasePool := (.node gPool8p25_pool25_part_0094
    gPool8p25_pool25_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0097 : BasePool := (.leaf ⟨((-1495, 5750, 8050), (9430,
    3289, -598), (-2990, 7498,
    -5911)), 2, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0098 : BasePool := (.leaf ⟨((-1595, 6380, 7540), (8236,
    5075, -2552), (-5452, 5800,
    -6061)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0099 : BasePool := (.node gPool8p25_pool25_part_0097
    gPool8p25_pool25_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0100 : BasePool := (.node gPool8p25_pool25_part_0096
    gPool8p25_pool25_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0101 : BasePool := (.leaf ⟨((9545, -1978, -2254), (230,
    -7015, 7130),
    (-2990, -6854, -6647)), 1, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0102 : BasePool := (.leaf ⟨((-4147, 6380, -6496), (-7540,
    1595, 6380),
    (5104, 7540, 4147)), 1, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0103 : BasePool := (.node gPool8p25_pool25_part_0101
    gPool8p25_pool25_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0104 : BasePool := (.leaf ⟨((9019, 4292, 580), (-4060,
    8845,
    -2320),
    (-1508, 1856, 9715)), 3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0105 : BasePool := (.leaf ⟨((7545, -6570, 90), (6390,
    7305,
    -2430), (1530,
    1890, 9705)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0106 : BasePool := (.node gPool8p25_pool25_part_0104
    gPool8p25_pool25_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0107 : BasePool := (.node gPool8p25_pool25_part_0103
    gPool8p25_pool25_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0108 : BasePool := (.node gPool8p25_pool25_part_0100
    gPool8p25_pool25_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0109 : BasePool := (.leaf ⟨((-8855, 1610, -4370), (1610,
    -7751, -6118), (-4370, -6118, 6601)), 3, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0110 : BasePool := (.leaf ⟨((-1305, 9810, 1470), (9570,
    855,
    2790), (2610, 1770, -9495)), 0, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0111 : BasePool := (.node gPool8p25_pool25_part_0109
    gPool8p25_pool25_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0112 : BasePool := (.leaf ⟨((-1495, 9430, -2990), (-5750,
    -3289, -7498), (-8050, 598, 5911)), 4, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0113 : BasePool := (.leaf ⟨((-3245, 8840, -3380), (8840,
    1555,
    -4420), (-3380, -4420, -8315)), 3, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0114 : BasePool := (.node gPool8p25_pool25_part_0112
    gPool8p25_pool25_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0115 : BasePool := (.node gPool8p25_pool25_part_0111
    gPool8p25_pool25_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0116 : BasePool := (.leaf ⟨((-725, -5800, 8120),
    (-232, 8149, 5800), (-9976, 232, -725)), 4, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0117 : BasePool := (.leaf ⟨((855, -1770, 9810), (2790,
    9495, 1470), (-9570, 2610, 1305)), 0, 0, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0118 : BasePool := (.node gPool8p25_pool25_part_0116
    gPool8p25_pool25_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0119 : BasePool := (.leaf ⟨((2185, -9614, 1702), (2530,
    -1127, -9614), (9430, 2530, 2185)), 1, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0120 : BasePool := (.leaf ⟨((-5365, 7280, 4280), (2320,
    -3605,
    9040), (8120, 5840, 245)), 1, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0121 : BasePool := (.node gPool8p25_pool25_part_0119
    gPool8p25_pool25_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0122 : BasePool := (.node gPool8p25_pool25_part_0118
    gPool8p25_pool25_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0123 : BasePool := (.node gPool8p25_pool25_part_0115
    gPool8p25_pool25_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0124 : BasePool := (.node gPool8p25_pool25_part_0108
    gPool8p25_pool25_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0125 : BasePool := (.node gPool8p25_pool25_part_0093
    gPool8p25_pool25_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0126 : BasePool := (.node gPool8p25_pool25_part_0062
    gPool8p25_pool25_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0127 : BasePool := (.leaf ⟨((7685, -5020, -3980), (-580,
    5645, -8240), (6380, 6560, 4045)), 2, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0128 : BasePool := (.leaf ⟨((9595, -1540, -2380), (-2660,
    -7795, -5680), (-980, 6080, -7885)), 4, 0, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0129 : BasePool := (.node gPool8p25_pool25_part_0127
    gPool8p25_pool25_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0130 : BasePool := (.leaf ⟨((2295, -5790, 7830), (9654,
    297,
    -2610), (1278, 8154, 5655)), 0, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0131 : BasePool := (.leaf ⟨((-4455, -5778, -6846),
    (-6570,
    7305, -1890), (6090, 3654, -7047)), 0, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0132 : BasePool := (.node gPool8p25_pool25_part_0130
    gPool8p25_pool25_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0133 : BasePool := (.node gPool8p25_pool25_part_0129
    gPool8p25_pool25_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0134 : BasePool := (.leaf ⟨((1065, -8730, 4770), (-6570,
    2985, 6930), (-7470, -3870, -5415)), 0, 0, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0135 : BasePool := (.leaf ⟨((7335, 6630, 1530), (1530,
    585,
    -9870), (-6630, 7470, -585)), 0, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0136 : BasePool := (.node gPool8p25_pool25_part_0134
    gPool8p25_pool25_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0137 : BasePool := (.leaf ⟨((-3445, 8480, 4040), (-2080,
    -4885, 8480), (9160, 2080, 3445)), 1, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0138 : BasePool := (.leaf ⟨((-8075, 5800, 1120), (1880,
    725,
    9800), (5600, 8120, -1675)), 1, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0139 : BasePool := (.node gPool8p25_pool25_part_0137
    gPool8p25_pool25_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0140 : BasePool := (.node gPool8p25_pool25_part_0136
    gPool8p25_pool25_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0141 : BasePool := (.node gPool8p25_pool25_part_0133
    gPool8p25_pool25_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0142 : BasePool := (.leaf ⟨((-8645, -4820, -1460), (-980,
    -1235, 9880), (-4940, 8680, 595)), 1, 0,
    15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0143 : BasePool := (.leaf ⟨((1595, -580, 9860), (580,
    -9965,
    -680), (9860, 680, -1555)), 1, 0, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0144 : BasePool := (.node gPool8p25_pool25_part_0142
    gPool8p25_pool25_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0145 : BasePool := (.leaf ⟨((-205, 7280, -6860), (-1120,
    -6835, -7220), (-9940, 620, 955)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0146 : BasePool := (.leaf ⟨((-1595, -6380, -7540), (7220,
    -5965, 3520), (-6740, -4880, 5555)), 2, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0147 : BasePool := (.node gPool8p25_pool25_part_0145
    gPool8p25_pool25_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0148 : BasePool := (.node gPool8p25_pool25_part_0144
    gPool8p25_pool25_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0149 : BasePool := (.leaf ⟨((-1675, 8120, -5600), (9800,
    725, -1880), (-1120, -5800, -8075)), 2, 0,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0150 : BasePool := (.leaf ⟨((-9715, 1280, 2020), (2320,
    2995, 9260), (580, 9460, -3205)), 2, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0151 : BasePool := (.node gPool8p25_pool25_part_0149
    gPool8p25_pool25_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0152 : BasePool := (.leaf ⟨((3955, -6160, 6820), (-1760,
    -7795, -6020), (9020, 1180, -4165)), 3, 0, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0153 : BasePool := (.leaf ⟨((-9965, -580, -680), (580,
    1595,
    -9860), (680, -9860, -1555)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0154 : BasePool := (.node gPool8p25_pool25_part_0152
    gPool8p25_pool25_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0155 : BasePool := (.node gPool8p25_pool25_part_0151
    gPool8p25_pool25_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0156 : BasePool := (.node gPool8p25_pool25_part_0148
    gPool8p25_pool25_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0157 : BasePool := (.node gPool8p25_pool25_part_0141
    gPool8p25_pool25_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0158 : BasePool := (.leaf ⟨((-5165, 5720, 6380), (5720,
    -3245, 7540), (6380, 7540,
    -1595)), 4, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0159 : BasePool := (.leaf ⟨((-1915, 9820, -20), (-9220,
    -1805, -3440), (-3380, -640,
    9395)), 4, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0160 : BasePool := (.node gPool8p25_pool25_part_0158
    gPool8p25_pool25_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0161 : BasePool := (.leaf ⟨((8005, -4420, -4060), (5380,
    2285, 8120), (-2660,
    -8680, 4205)), 4, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0162 : BasePool := (.leaf ⟨((9485, 2320, -2180), (-1120,
    8845, 4540), (2980, -4060,
    8645)), 4, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0163 : BasePool := (.node gPool8p25_pool25_part_0161
    gPool8p25_pool25_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0164 : BasePool := (.node gPool8p25_pool25_part_0160
    gPool8p25_pool25_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0165 : BasePool := (.leaf ⟨((205, -1120, -9940), (-7280,
    -6835, 620),
    (-6860, 7220, -955)), 4, 0, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0166 : BasePool := (.leaf ⟨((-4617, 4794, 7470), (-2850,
    -8775, 3870),
    (8406, -342, 5415)), 0, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0167 : BasePool := (.node gPool8p25_pool25_part_0165
    gPool8p25_pool25_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0168 : BasePool := (.leaf ⟨((7641, -3762, -5250), (4662,
    8841, 450),
    (4470, -2790, 8505)), 0, 1, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0169 : BasePool := (.leaf ⟨((-3465, 8298, -4386), (-6930,
    -5415, -4770),
    (-6330, 1386, 7623)), 0, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0170 : BasePool := (.node gPool8p25_pool25_part_0168
    gPool8p25_pool25_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0171 : BasePool := (.node gPool8p25_pool25_part_0167
    gPool8p25_pool25_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0172 : BasePool := (.node gPool8p25_pool25_part_0164
    gPool8p25_pool25_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0173 : BasePool := (.leaf ⟨((-3225, -7182, 6174),
    (-630, -6345, -7710), (9450, -2874, 1593)), 0, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0174 : BasePool := (.leaf ⟨((2745, -4950, 8250),
    (-8910, 1929, 4122), (-3630, -8478, -3879)), 0, 5, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0175 : BasePool := (.node gPool8p25_pool25_part_0173
    gPool8p25_pool25_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0176 : BasePool := (.leaf ⟨((3255, -9450,
    -450), (6030, 2439, -7602), (7290, 2202, 6489)), 0, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0177 : BasePool := (.leaf ⟨((-1305, 5130, -8490),
    (2610, 8439, 4698), (9570, -1602, -2439)), 0, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0178 : BasePool := (.node gPool8p25_pool25_part_0176
    gPool8p25_pool25_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0179 : BasePool := (.node gPool8p25_pool25_part_0175
    gPool8p25_pool25_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0180 : BasePool := (.leaf ⟨((5625,
    -5454, 6222), (4950, 8247, 2754), (-6630, 1530, 7335)), 0, 6, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0181 : BasePool := (.leaf ⟨((-5075, 6508,
    5656), (-2900, -7469, 5992), (8120, 1400, 5675)), 1, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0182 : BasePool := (.node gPool8p25_pool25_part_0180
    gPool8p25_pool25_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0183 : BasePool := (.leaf ⟨((8555, 4880,
    1760), (2320, -563, -9716), (-4640, 8716, -1613)), 1, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0184 : BasePool := (.leaf ⟨((5365, 3256,
    -7792), (-8120, 4525, -3700), (2320, 8308, 5069)), 2, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0185 : BasePool := (.node gPool8p25_pool25_part_0183
    gPool8p25_pool25_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0186 : BasePool := (.node gPool8p25_pool25_part_0182
    gPool8p25_pool25_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0187 : BasePool := (.node gPool8p25_pool25_part_0179
    gPool8p25_pool25_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0188 : BasePool := (.node gPool8p25_pool25_part_0172
    gPool8p25_pool25_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0189 : BasePool := (.node gPool8p25_pool25_part_0157
    gPool8p25_pool25_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0190 : BasePool := (.leaf ⟨((-9605, -2108, 1844), (2540,
    -3781, 8908), (-1180, 9020, 4165)), 2, 6,
    20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0191 : BasePool := (.leaf ⟨((-3269, 6020, -7292), (-6508,
    4165, 6356), (6860, 6820, 2555)), 3, 2, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0192 : BasePool := (.node gPool8p25_pool25_part_0190
    gPool8p25_pool25_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0193 : BasePool := (.leaf ⟨((-8845, -4640, -580), (-1120,
    3307, -9376), (4540, -8224, -3443)), 3, 6,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0194 : BasePool := (.leaf ⟨((2629, -9628, -700), (7540,
    1595, 6380), (-6028, -2204, 7675)), 4, 1, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0195 : BasePool := (.node gPool8p25_pool25_part_0193
    gPool8p25_pool25_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0196 : BasePool := (.node gPool8p25_pool25_part_0192
    gPool8p25_pool25_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0197 : BasePool := (.leaf ⟨((187, 9716, -2380), (-9884,
    -187, -1540), (-1540, 2380, 9595)),
    4, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0198 : BasePool := (.leaf ⟨((2165, -4256, -8792), (4480,
    8435, -2980), (8680, -3292, 3731)), 4, 6,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0199 : BasePool := (.node gPool8p25_pool25_part_0197
    gPool8p25_pool25_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0200 : BasePool := (.leaf ⟨((-1555, -2108, -9656), (6460,
    7181, -2608), (7480, -6640, 245)), 4,
    6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0201 : BasePool := (.leaf ⟨((4025, 4370, 8050), (-7130,
    -4025, 5750), (5750, -8050, 1495)), 2, 0, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0202 : BasePool := (.node gPool8p25_pool25_part_0200
    gPool8p25_pool25_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0203 : BasePool := (.node gPool8p25_pool25_part_0199
    gPool8p25_pool25_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0204 : BasePool := (.node gPool8p25_pool25_part_0196
    gPool8p25_pool25_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0205 : BasePool := (.leaf ⟨((-1495, 9430, -2990), (9890,
    1495, -230), (230, -2990,
    -9545)), 4, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0206 : BasePool := (.leaf ⟨((-3795, 8280, 4140), (-1656,
    3795, -9108), (-9108, -4140,
    -69)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0207 : BasePool := (.node gPool8p25_pool25_part_0205
    gPool8p25_pool25_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0208 : BasePool := (.leaf ⟨((-6345, -7470, -2010),
    (-7710,
    5895, 2430), (-630, 3090,
    -9495)), 0, 0, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0209 : BasePool := (.leaf ⟨((493, 580, 9976), (9860,
    1595,
    -580), (-1624, 9860, -493)),
    1, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0210 : BasePool := (.node gPool8p25_pool25_part_0208
    gPool8p25_pool25_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0211 : BasePool := (.node gPool8p25_pool25_part_0207
    gPool8p25_pool25_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0212 : BasePool := (.leaf ⟨((-5543, -230, -8326), (-6026,
    7015, 3818), (5750, 7130,
    -4025)), 2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0213 : BasePool := (.leaf ⟨((4025, -5750, -7130), (-8326,
    -5543, -230), (-3818, 6026,
    -7015)), 4, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0214 : BasePool := (.node gPool8p25_pool25_part_0212
    gPool8p25_pool25_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0215 : BasePool := (.leaf ⟨((2185, -9430, -2530), (-1702,
    2185, -9614), (9614,
    2530, -1127)), 4, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0216 : BasePool := (.leaf ⟨((-9545, -230, -2990), (2990,
    -1495, -9430), (-230, -9890,
    1495)), 1, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0217 : BasePool := (.node gPool8p25_pool25_part_0215
    gPool8p25_pool25_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0218 : BasePool := (.node gPool8p25_pool25_part_0214
    gPool8p25_pool25_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0219 : BasePool := (.node gPool8p25_pool25_part_0211
    gPool8p25_pool25_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0220 : BasePool := (.node gPool8p25_pool25_part_0204
    gPool8p25_pool25_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0221 : BasePool := (.leaf ⟨((3451, 8932, -2900), (-4060,
    4205, 8120), (8468, -1624, 5075)), 1, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0222 : BasePool := (.leaf ⟨((4025, 7130, 5750), (3818,
    -7015,
    6026), (8326, -230, -5543)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0223 : BasePool := (.node gPool8p25_pool25_part_0221
    gPool8p25_pool25_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0224 : BasePool := (.leaf ⟨((-8119, -5750, -1058), (-230,
    -1495, 9890), (-5842, 8050, 1081)), 4, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0225 : BasePool := (.leaf ⟨((3451, -8932, -2900), (4060,
    4205,
    -8120), (8468, 1624, 5075)), 3, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0226 : BasePool := (.node gPool8p25_pool25_part_0224
    gPool8p25_pool25_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0227 : BasePool := (.node gPool8p25_pool25_part_0223
    gPool8p25_pool25_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0228 : BasePool := (.leaf ⟨((-7163, 4060, -5684),
    (-4060, 4205, 8120), (5684, 8120, -1363)), 1, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0229 : BasePool := (.leaf ⟨((5771, 4640, -6728), (928,
    -8555, -5104), (-8120, 2320, -5365)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0230 : BasePool := (.node gPool8p25_pool25_part_0228
    gPool8p25_pool25_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0231 : BasePool := (.leaf ⟨((9715, -580, 2320),
    (-1508, -9019, 4060), (1856, -4292, -8845)), 3, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0232 : BasePool := (.leaf ⟨((4439, -2530, -8602),
    (-2530, 8855, -3910), (8602, 3910, 3289)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0233 : BasePool := (.node gPool8p25_pool25_part_0231
    gPool8p25_pool25_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0234 : BasePool := (.node gPool8p25_pool25_part_0230
    gPool8p25_pool25_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0235 : BasePool := (.node gPool8p25_pool25_part_0227
    gPool8p25_pool25_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0236 : BasePool := (.leaf ⟨((5037, 8280, 2484), (-8280,
    3795, 4140), (2484, -4140, 8763)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0237 : BasePool := (.leaf ⟨((-5075,
    5800, 6380), (-2552, 6061, -7540), (-8236, -5452, -1595)), 2, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0238 : BasePool := (.node gPool8p25_pool25_part_0236
    gPool8p25_pool25_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0239 : BasePool := (.leaf ⟨((-8845, 580, -4640), (3364,
    7685, -5452), (3248, -6380, -6989)), 4, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0240 : BasePool := (.leaf ⟨((1127, 9614, -2530), (2530,
    2185, 9430), (9614, -1702, -2185)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0241 : BasePool := (.node gPool8p25_pool25_part_0239
    gPool8p25_pool25_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0242 : BasePool := (.node gPool8p25_pool25_part_0238
    gPool8p25_pool25_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0243 : BasePool := (.leaf ⟨((3335, -9430, -230), (-9338,
    -3335, 1334), (-1334, -230, -9913)), 2, 3, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0244 : BasePool := (.leaf ⟨((4025, -8878, 2254), (-4370,
    -4025, -8050), (8050, 2254, -5497)), 2, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0245 : BasePool := (.node gPool8p25_pool25_part_0243
    gPool8p25_pool25_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0246 : BasePool := (.leaf ⟨((-2745, -990, -9570), (-9570,
    1305, 2610), (990, 9870, -1305)), 0, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0247 : BasePool := (.leaf ⟨((7545, 2610, -6030), (-3870,
    -5655, -7290), (-5310, 7830, -3255)), 0, 0, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0248 : BasePool := (.node gPool8p25_pool25_part_0246
    gPool8p25_pool25_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0249 : BasePool := (.node gPool8p25_pool25_part_0245
    gPool8p25_pool25_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0250 : BasePool := (.node gPool8p25_pool25_part_0242
    gPool8p25_pool25_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0251 : BasePool := (.node gPool8p25_pool25_part_0235
    gPool8p25_pool25_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0252 : BasePool := (.node gPool8p25_pool25_part_0220
    gPool8p25_pool25_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0253 : BasePool := (.node gPool8p25_pool25_part_0189
    gPool8p25_pool25_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0254 : BasePool := (.node gPool8p25_pool25_part_0126
    gPool8p25_pool25_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0255 : BasePool := (.leaf ⟨((-3335, 6670, 6670),
    (7682, -2185, 6026), (5474, 7130, -4393)), 1, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0256 : BasePool := (.leaf ⟨((-8855, -4646, -322),
    (-1610, 3703, -9154), (4370, -8050, -4025)), 2, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0257 : BasePool := (.node gPool8p25_pool25_part_0255
    gPool8p25_pool25_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0258 : BasePool := (.leaf ⟨((9545, -2530,
    1610), (-2990, -8441, 4462), (230, -4738, -8809)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0259 : BasePool := (.leaf ⟨((-6233, 7406,
    -2530), (-6670, -3335, 6670), (4094, 5842, 7015)), 4, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0260 : BasePool := (.node gPool8p25_pool25_part_0258
    gPool8p25_pool25_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0261 : BasePool := (.node gPool8p25_pool25_part_0257
    gPool8p25_pool25_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0262 : BasePool := (.leaf ⟨((-1595, 7540, 6380), (5452,
    6061, -5800), (-8236, 2552, -5075)), 2, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0263 : BasePool := (.leaf ⟨((9225, -3630, 1350), (3870,
    8775, -2850), (-150, 3150, 9495)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0264 : BasePool := (.node gPool8p25_pool25_part_0262
    gPool8p25_pool25_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0265 : BasePool := (.leaf ⟨((1817, -2806, -9430), (-1610,
    -9545, 2530), (-9706, 1058, -2185)), 1, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0266 : BasePool := (.leaf ⟨((-4025, -7130, 5750), (-9062,
    2185, -3634), (1334, -6670, -7337)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0267 : BasePool := (.node gPool8p25_pool25_part_0265
    gPool8p25_pool25_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0268 : BasePool := (.node gPool8p25_pool25_part_0264
    gPool8p25_pool25_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0269 : BasePool := (.node gPool8p25_pool25_part_0261
    gPool8p25_pool25_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0270 : BasePool := (.leaf ⟨((-5645, 8260, -80), (-6940,
    -4795, -5380), (-4480, -2980, 8435)), 1, 0,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0271 : BasePool := (.leaf ⟨((-5625, -630, -8250), (-6630,
    -5625, 4950), (-4950, 8250, 2745)), 0, 0, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0272 : BasePool := (.node gPool8p25_pool25_part_0270
    gPool8p25_pool25_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0273 : BasePool := (.leaf ⟨((7305, 6570, -1890), (-6390,
    7545, 1530), (2430, 90, 9705)), 0, 0, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0274 : BasePool := (.leaf ⟨((6005, -4960, -6280), (-4640,
    -8555, 2320), (-6520, 1520, -7435)), 1, 0, 11,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0275 : BasePool := (.node gPool8p25_pool25_part_0273
    gPool8p25_pool25_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0276 : BasePool := (.node gPool8p25_pool25_part_0272
    gPool8p25_pool25_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0277 : BasePool := (.leaf ⟨((-4795, 8780, 140), (4820,
    2765,
    -8320), (-7340, -3920, -5555)),
    1, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0278 : BasePool := (.leaf ⟨((5645, -4480, 6940), (80,
    8435,
    5380), (-8260, -2980, 4795)), 2, 0,
    12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0279 : BasePool := (.node gPool8p25_pool25_part_0277
    gPool8p25_pool25_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0280 : BasePool := (.leaf ⟨((-1555, 4040, -9020), (5240,
    -7405, -4220), (-8380, -5380, -965)),
    2, 0, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0281 : BasePool := (.leaf ⟨((-9965, 680, 580), (-680,
    -1555,
    -9860), (-580, -9860, 1595)), 3, 0,
    3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0282 : BasePool := (.node gPool8p25_pool25_part_0280
    gPool8p25_pool25_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0283 : BasePool := (.node gPool8p25_pool25_part_0279
    gPool8p25_pool25_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0284 : BasePool := (.node gPool8p25_pool25_part_0276
    gPool8p25_pool25_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0285 : BasePool := (.node gPool8p25_pool25_part_0269
    gPool8p25_pool25_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0286 : BasePool := (.leaf ⟨((205, -9940, 1120), (-6860,
    -955, -7220),
    (7280, -620, -6835)), 3, 0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0287 : BasePool := (.leaf ⟨((-7305, -6570, -1890),
    (-1890,
    4599, -8682),
    (6570, -5982, -4599)), 0, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0288 : BasePool := (.node gPool8p25_pool25_part_0286
    gPool8p25_pool25_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0289 : BasePool := (.leaf ⟨((585, -1530, 9870), (-6630,
    7335, 1530),
    (-7470, -6630, -585)), 0, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0290 : BasePool := (.leaf ⟨((9495, 2430, 2010), (-3090,
    5895, 7470), (630,
    -7710, 6345)), 0, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0291 : BasePool := (.node gPool8p25_pool25_part_0289
    gPool8p25_pool25_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0292 : BasePool := (.node gPool8p25_pool25_part_0288
    gPool8p25_pool25_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0293 : BasePool := (.leaf ⟨((-755, -4700, 8800), (-7300,
    -5755,
    -3700), (6800, -6700, -2995)), 1, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0294 : BasePool := (.leaf ⟨((-6355, 4820, -6040), (6380,
    7685,
    -580), (4360, -4220, -7955)), 1, 0, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0295 : BasePool := (.node gPool8p25_pool25_part_0293
    gPool8p25_pool25_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0296 : BasePool := (.leaf ⟨((-7795, -3940, -4880),
    (-6140,
    3205, 7220), (-1280, 8620, -4915)), 2, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0297 : BasePool := (.leaf ⟨((3475, -9380, 200), (4700,
    1925,
    8620), (-8120, -2900, 5075)), 2, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0298 : BasePool := (.node gPool8p25_pool25_part_0296
    gPool8p25_pool25_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0299 : BasePool := (.node gPool8p25_pool25_part_0295
    gPool8p25_pool25_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0300 : BasePool := (.node gPool8p25_pool25_part_0292
    gPool8p25_pool25_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0301 : BasePool := (.leaf ⟨((-5075, 5800,
    6380), (-3880, 5075, -7700), (-7700, -6380, -325)), 2, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0302 : BasePool := (.leaf ⟨((7795, 1540, 6080),
    (-2660, 9595, 980), (-5680, -2380, 7885)), 2, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0303 : BasePool := (.node gPool8p25_pool25_part_0301
    gPool8p25_pool25_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0304 : BasePool := (.leaf ⟨((-3115, 7880,
    5320), (-6520, -5845, 4840), (6920, -1960, 6955)), 2, 0, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0305 : BasePool := (.leaf ⟨((9595, -1540,
    2380), (-2660, -7795, 5680), (980, -6080, -7885)), 3, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0306 : BasePool := (.node gPool8p25_pool25_part_0304
    gPool8p25_pool25_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0307 : BasePool := (.node gPool8p25_pool25_part_0303
    gPool8p25_pool25_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0308 : BasePool := (.leaf ⟨((3205, -2020, -9260), (580,
    -9715, 2320), (-9460, -1280, -2995)), 3, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0309 : BasePool := (.leaf ⟨((-6035, 2780, 7480), (2020,
    9605, -1940), (-7720, 340, -6355)), 3, 0, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0310 : BasePool := (.node gPool8p25_pool25_part_0308
    gPool8p25_pool25_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0311 : BasePool := (.leaf ⟨((9595, 2660, 980), (-1540,
    7795,
    -6080), (-2380, 5680, 7885)), 4, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0312 : BasePool := (.leaf ⟨((567, -7194, -6930), (-3630,
    -6615, 6570), (-9306, 2142, -2985)), 0, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0313 : BasePool := (.node gPool8p25_pool25_part_0311
    gPool8p25_pool25_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0314 : BasePool := (.node gPool8p25_pool25_part_0310
    gPool8p25_pool25_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0315 : BasePool := (.node gPool8p25_pool25_part_0307
    gPool8p25_pool25_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0316 : BasePool := (.node gPool8p25_pool25_part_0300
    gPool8p25_pool25_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0317 : BasePool := (.node gPool8p25_pool25_part_0285
    gPool8p25_pool25_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0318 : BasePool := (.leaf ⟨((-1719, 2358, 9570), (-8658,
    4281, -2610), (-4710, -8730,
    1305)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0319 : BasePool := (.leaf ⟨((2169, 9342, -2850), (9558,
    -2631, -1350), (-2010, -2430,
    -9495)), 0, 1, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0320 : BasePool := (.node gPool8p25_pool25_part_0318
    gPool8p25_pool25_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0321 : BasePool := (.leaf ⟨((-393, -6030, -7974), (1926,
    7785, -5982), (9810,
    -1770, 855)), 0, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0322 : BasePool := (.leaf ⟨((3417, 1350, -9306), (-3006,
    -9225, -2442), (-8910, 3630,
    -2745)), 0, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0323 : BasePool := (.node gPool8p25_pool25_part_0321
    gPool8p25_pool25_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0324 : BasePool := (.node gPool8p25_pool25_part_0320
    gPool8p25_pool25_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0325 : BasePool := (.leaf ⟨((2985, -6930, 6570), (4662,
    7065, 5334),
    (-8334, 1470, 5337)), 0, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0326 : BasePool := (.leaf ⟨((5895, 6570, -4710), (5058,
    -7545, -4194),
    (-6306, 90, -7767)), 0, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0327 : BasePool := (.node gPool8p25_pool25_part_0325
    gPool8p25_pool25_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0328 : BasePool := (.leaf ⟨((4455, 3630, -8190), (4602,
    -8775,
    -1386), (-7686, -3150, -5577)), 0, 3, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0329 : BasePool := (.leaf ⟨((4311, -8898, 1530), (-7302,
    -2439,
    6390), (-5310, -3870, -7545)), 0, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0330 : BasePool := (.node gPool8p25_pool25_part_0328
    gPool8p25_pool25_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0331 : BasePool := (.node gPool8p25_pool25_part_0327
    gPool8p25_pool25_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0332 : BasePool := (.node gPool8p25_pool25_part_0324
    gPool8p25_pool25_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0333 : BasePool := (.leaf ⟨((9495, 3090,
    630), (-3066, 9513, -450), (-738, 234, 9975)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0334 : BasePool := (.leaf ⟨((-8775, -3150, -3630),
    (1386, 5577, -8190), (4602, -7686, -4455)), 0, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0335 : BasePool := (.node gPool8p25_pool25_part_0333
    gPool8p25_pool25_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0336 : BasePool := (.leaf ⟨((9783, -2094, 90),
    (-2010, -9495, -2430), (594, 2358, -9705)), 0, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0337 : BasePool := (.leaf ⟨((-7335, -5202, -4386),
    (1530, -7545, 6390), (-6630, 4014, 6327)), 0, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0338 : BasePool := (.node gPool8p25_pool25_part_0336
    gPool8p25_pool25_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0339 : BasePool := (.node gPool8p25_pool25_part_0335
    gPool8p25_pool25_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0340 : BasePool := (.leaf ⟨((-1305,
    -2610, 9570), (8730, 4281, 2358), (-4710, 8658, 1719)), 0, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0341 : BasePool := (.leaf ⟨((5895, 8082,
    174), (-7830, 5655, 2610), (2010, -1674, 9657)), 0, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0342 : BasePool := (.node gPool8p25_pool25_part_0340
    gPool8p25_pool25_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0343 : BasePool := (.leaf ⟨((585, 1998,
    9786), (-1530, 9705, -1890), (-9870, -1386, 873)), 0, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0344 : BasePool := (.leaf ⟨((-9705, -90, -2430),
    (2430, -729, -9678), (-90, -9978, 729)), 0, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0345 : BasePool := (.node gPool8p25_pool25_part_0343
    gPool8p25_pool25_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0346 : BasePool := (.node gPool8p25_pool25_part_0342
    gPool8p25_pool25_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0347 : BasePool := (.node gPool8p25_pool25_part_0339
    gPool8p25_pool25_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0348 : BasePool := (.node gPool8p25_pool25_part_0332
    gPool8p25_pool25_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0349 : BasePool := (.leaf ⟨((-855, -6786, -7302), (2790,
    6873, -6714), (9570, -2610, 1305)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0350 : BasePool := (.leaf ⟨((9975, -774, -18), (450,
    5607,
    8274), (-630, -8250, 5625)), 0, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0351 : BasePool := (.node gPool8p25_pool25_part_0349
    gPool8p25_pool25_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0352 : BasePool := (.leaf ⟨((2985, -6930, -6570), (3870,
    -5415, 7470), (-8730, -4770, 1065)), 0, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0353 : BasePool := (.leaf ⟨((955, 1660, 9820), (6460,
    7405,
    -1880), (-7580, 6520, -365)), 1, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0354 : BasePool := (.node gPool8p25_pool25_part_0352
    gPool8p25_pool25_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0355 : BasePool := (.node gPool8p25_pool25_part_0351
    gPool8p25_pool25_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0356 : BasePool := (.leaf ⟨((-965, 8380, 5380), (9020,
    -1555, 4040), (4220, 5240, -7405)), 1, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0357 : BasePool := (.leaf ⟨((5125, 1900, 8380), (3380,
    8525,
    -4000), (-7900, 4880, 3725)), 1, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0358 : BasePool := (.node gPool8p25_pool25_part_0356
    gPool8p25_pool25_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0359 : BasePool := (.leaf ⟨((-9965, 580, -680), (-580,
    1595,
    9860), (680, 9860, -1555)), 1, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0360 : BasePool := (.leaf ⟨((-9925,
    -620, -1100), (1100, -8525, -5120), (-620, -5200, 8525)), 4, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0361 : BasePool := (.node gPool8p25_pool25_part_0359
    gPool8p25_pool25_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0362 : BasePool := (.node gPool8p25_pool25_part_0358
    gPool8p25_pool25_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0363 : BasePool := (.node gPool8p25_pool25_part_0355
    gPool8p25_pool25_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0364 : BasePool := (.leaf ⟨((-1165, -1520, 9820), (9920,
    -755, 1060), (580, 9860, 1595)), 4, 0, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0365 : BasePool := (.leaf ⟨((2765, 8320, -4820), (3920,
    -5555, -7340), (-8780, 140, -4795)), 4, 0, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0366 : BasePool := (.node gPool8p25_pool25_part_0364
    gPool8p25_pool25_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0367 : BasePool := (.leaf ⟨((-4521, -8478, 2790), (-522,
    -2871, -9570), (8910, -4470, 855)), 0, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0368 : BasePool := (.leaf ⟨((2631, 9558, -1350), (9342,
    -2169, 2850), (2430, -2010, -9495)), 0, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0369 : BasePool := (.node gPool8p25_pool25_part_0367
    gPool8p25_pool25_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0370 : BasePool := (.node gPool8p25_pool25_part_0366
    gPool8p25_pool25_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0371 : BasePool := (.leaf ⟨((4599, 8682, 1890), (5982,
    -4599, 6570), (6570, -1890, -7305)), 0, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0372 : BasePool := (.leaf ⟨((231, 8190, -5742), (6570,
    -4455, -6090), (-7542, -3630, -5481)), 0, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0373 : BasePool := (.node gPool8p25_pool25_part_0371
    gPool8p25_pool25_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0374 : BasePool := (.leaf ⟨((7929, 6090, -378), (-1470,
    1305, -9810), (-5922, 7830, 1929)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0375 : BasePool := (.leaf ⟨((2985, 6570, 6930), (2142,
    6615,
    -7194), (-9306, 3630, 567)), 0, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0376 : BasePool := (.node gPool8p25_pool25_part_0374
    gPool8p25_pool25_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0377 : BasePool := (.node gPool8p25_pool25_part_0373
    gPool8p25_pool25_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0378 : BasePool := (.node gPool8p25_pool25_part_0370
    gPool8p25_pool25_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0379 : BasePool := (.node gPool8p25_pool25_part_0363
    gPool8p25_pool25_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0380 : BasePool := (.node gPool8p25_pool25_part_0348
    gPool8p25_pool25_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0381 : BasePool := (.node gPool8p25_pool25_part_0317
    gPool8p25_pool25_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0382 : BasePool := (.leaf ⟨((-5415, -7470, -3870), (2682,
    -5895, 7626),
    (-7974, 3090, 5193)), 0, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0383 : BasePool := (.leaf ⟨((9495, 1770, 2610), (-498,
    -7335, 6786), (3114,
    -6570, -6873)), 0, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0384 : BasePool := (.node gPool8p25_pool25_part_0382
    gPool8p25_pool25_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0385 : BasePool := (.leaf ⟨((-7911, -5790, -1998), (3930,
    -2295, -8910),
    (4698, -7830, 4089)), 0, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0386 : BasePool := (.leaf ⟨((-5655, -7470, 3510), (-4698,
    -585, -8814),
    (6786, -6630, -3177)), 0, 2, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0387 : BasePool := (.node gPool8p25_pool25_part_0385
    gPool8p25_pool25_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0388 : BasePool := (.node gPool8p25_pool25_part_0384
    gPool8p25_pool25_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0389 : BasePool := (.leaf ⟨((9225, 3630, 1350), (2202,
    -7785, 5886), (3186, -5130, -7977)), 0, 2, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0390 : BasePool := (.leaf ⟨((-9225, -3870, -150), (1098,
    -2985, 9486), (-3714, 8730, 3177)), 0, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0391 : BasePool := (.node gPool8p25_pool25_part_0389
    gPool8p25_pool25_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0392 : BasePool := (.leaf ⟨((4887, -4050, 7734), (6534,
    7575, -162), (-5790, 5130, 6345)), 0, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0393 : BasePool := (.leaf ⟨((5655, 7830, 2610), (-8082,
    5895,
    -174), (-1674, -2010, 9657)), 0, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0394 : BasePool := (.node gPool8p25_pool25_part_0392
    gPool8p25_pool25_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0395 : BasePool := (.node gPool8p25_pool25_part_0391
    gPool8p25_pool25_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0396 : BasePool := (.node gPool8p25_pool25_part_0388
    gPool8p25_pool25_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0397 : BasePool := (.leaf ⟨((9705, -1530,
    -1890), (1998, 585, 9786), (-1386, -9870, 873)), 0, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0398 : BasePool := (.leaf ⟨((2295, 4770, 8490),
    (9738, -1065, -2034), (-66, 8730, -4887)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0399 : BasePool := (.node gPool8p25_pool25_part_0397
    gPool8p25_pool25_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0400 : BasePool := (.leaf ⟨((-9303, 990,
    -3546), (-3654, -1305, 9222), (450, 9870, 1575)), 0, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0401 : BasePool := (.leaf ⟨((-297, -2610,
    -9654), (-8154, 5655, -1278), (5790, 7830, -2295)), 0, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0402 : BasePool := (.node gPool8p25_pool25_part_0400
    gPool8p25_pool25_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0403 : BasePool := (.node gPool8p25_pool25_part_0399
    gPool8p25_pool25_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0404 : BasePool := (.leaf ⟨((4521, 8910, 522), (-2790,
    855,
    9570), (8478, -4470, 2871)), 0, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0405 : BasePool := (.leaf ⟨((2727,
    -2010, 9414), (-8814, -4455, 1602), (3870, -8730, -2985)), 0, 3, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0406 : BasePool := (.node gPool8p25_pool25_part_0404
    gPool8p25_pool25_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0407 : BasePool := (.leaf ⟨((-3609, -3738, -8550), (9138,
    441, -4050), (1890, -9270, 3255)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0408 : BasePool := (.leaf ⟨((-4551, 18, -8910), (1782,
    -9801, -930), (-8730, -2010, 4455)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0409 : BasePool := (.node gPool8p25_pool25_part_0407
    gPool8p25_pool25_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0410 : BasePool := (.node gPool8p25_pool25_part_0406
    gPool8p25_pool25_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0411 : BasePool := (.node gPool8p25_pool25_part_0403
    gPool8p25_pool25_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0412 : BasePool := (.node gPool8p25_pool25_part_0396
    gPool8p25_pool25_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0413 : BasePool := (.leaf ⟨((-8217, -2094, -5310), (150,
    9225, -3870), (5706, -3258,
    -7545)), 0, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0414 : BasePool := (.leaf ⟨((-1305, 8490, 5130), (174,
    5193,
    -8550), (-9918, -1026,
    -825)), 0, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0415 : BasePool := (.node gPool8p25_pool25_part_0413
    gPool8p25_pool25_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0416 : BasePool := (.leaf ⟨((-1305, 9570, 2610), (-4710,
    1719, -8658), (-8730,
    -2358, 4281)), 0, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0417 : BasePool := (.leaf ⟨((9975, -738, -234), (630,
    9495,
    -3090), (450, 3066,
    9513)), 0, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0418 : BasePool := (.node gPool8p25_pool25_part_0416
    gPool8p25_pool25_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0419 : BasePool := (.node gPool8p25_pool25_part_0415
    gPool8p25_pool25_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0420 : BasePool := (.leaf ⟨((-1065, -2034, 9738), (-8730,
    4887, 66),
    (-4770, -8490, -2295)), 0, 5, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0421 : BasePool := (.leaf ⟨((-1305, 174, 9918), (4710,
    -8793, 774), (8730,
    4770, 1065)), 0, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0422 : BasePool := (.node gPool8p25_pool25_part_0420
    gPool8p25_pool25_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0423 : BasePool := (.leaf ⟨((-8775, -4602, 1386), (-3630,
    4455, -8190),
    (3150, -7686, -5577)), 0, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0424 : BasePool := (.leaf ⟨((7675, 5620, 3100), (6076,
    -4805, -6332),
    (-2068, 6740, -7099)), 1, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0425 : BasePool := (.node gPool8p25_pool25_part_0423
    gPool8p25_pool25_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0426 : BasePool := (.node gPool8p25_pool25_part_0422
    gPool8p25_pool25_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0427 : BasePool := (.node gPool8p25_pool25_part_0419
    gPool8p25_pool25_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0428 : BasePool := (.leaf ⟨((-8645, -4820, -1460),
    (3364, -7685, 5452), (-3748, 4220, 8261)), 1, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0429 : BasePool := (.leaf ⟨((7819, 4000, 4792), (-3392,
    -3725, 8644), (5240, -8380, -1555)), 1, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0430 : BasePool := (.node gPool8p25_pool25_part_0428
    gPool8p25_pool25_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0431 : BasePool := (.leaf ⟨((-3595, -8680, 3440),
    (5144, 1235, 8492), (-7792, 4820, 4019)), 1, 2, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0432 : BasePool := (.leaf ⟨((9613, -560, 2716), (-560,
    9205, 3880), (-2716, -3880, 8813)), 1, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0433 : BasePool := (.node gPool8p25_pool25_part_0431
    gPool8p25_pool25_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0434 : BasePool := (.node gPool8p25_pool25_part_0430
    gPool8p25_pool25_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0435 : BasePool := (.leaf ⟨((-5485, 8120,
    -2020), (4376, 725, -8968), (-7132, -5800, -3949)), 1, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0436 : BasePool := (.leaf ⟨((-6587, -4940,
    -5684), (2980, -8645, 4060), (-6916, 980, 7163)), 1, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0437 : BasePool := (.node gPool8p25_pool25_part_0435
    gPool8p25_pool25_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0438 : BasePool := (.leaf ⟨((4211, 4880,
    7652), (8848, -4085, -2264), (2020, 7720, -6035)), 1, 3, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0439 : BasePool := (.leaf ⟨((-629, -8480, 5272),
    (-9472, -1165, -3004), (3160, -5180, -7955)), 1, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0440 : BasePool := (.node gPool8p25_pool25_part_0438
    gPool8p25_pool25_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0441 : BasePool := (.node gPool8p25_pool25_part_0437
    gPool8p25_pool25_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0442 : BasePool := (.node gPool8p25_pool25_part_0434
    gPool8p25_pool25_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0443 : BasePool := (.node gPool8p25_pool25_part_0427
    gPool8p25_pool25_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0444 : BasePool := (.node gPool8p25_pool25_part_0412
    gPool8p25_pool25_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0445 : BasePool := (.leaf ⟨((-2629, -7540, -6028), (9628,
    -1595, -2204), (700, -6380, 7675)), 1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0446 : BasePool := (.leaf ⟨((-1525, 4880, 8600), (7664,
    -4915, 4148), (6248, 7220, -2989)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0447 : BasePool := (.node gPool8p25_pool25_part_0445
    gPool8p25_pool25_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0448 : BasePool := (.leaf ⟨((-9395, -20, -3440), (1516,
    -9005, -4088), (-3088, -4360, 8459)), 1, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0449 : BasePool := (.leaf ⟨((2387, -3700, 8984), (-9460,
    -2995, 1280), (2216, -8800, -4213)), 1, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0450 : BasePool := (.node gPool8p25_pool25_part_0448
    gPool8p25_pool25_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0451 : BasePool := (.node gPool8p25_pool25_part_0447
    gPool8p25_pool25_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0452 : BasePool := (.leaf ⟨((-469, 200, 9992), (3608,
    -9325,
    356), (9320, 3620, 365)), 1, 3, 15,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0453 : BasePool := (.leaf ⟨((5971, 3880, -7028), (6328,
    3115, 7096), (4940, -8680, -595)), 1, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0454 : BasePool := (.node gPool8p25_pool25_part_0452
    gPool8p25_pool25_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0455 : BasePool := (.leaf ⟨((9523, 2380, 1936), (1100,
    3245,
    -9400), (-2864, 9160, 2827)), 1, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0456 : BasePool := (.leaf ⟨((-9605, -2780, 340), (-2764,
    9605, 452), (-452, 340, -9989)), 1, 3, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0457 : BasePool := (.node gPool8p25_pool25_part_0455
    gPool8p25_pool25_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0458 : BasePool := (.node gPool8p25_pool25_part_0454
    gPool8p25_pool25_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0459 : BasePool := (.node gPool8p25_pool25_part_0451
    gPool8p25_pool25_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0460 : BasePool := (.leaf ⟨((-3205, 6140, 7220), (-4532,
    5701, -6860), (-8324, -5468, 955)),
    1, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0461 : BasePool := (.leaf ⟨((-9605, 340, -2780), (-452,
    -9989, 340), (-2764, 452, 9605)), 1, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0462 : BasePool := (.node gPool8p25_pool25_part_0460
    gPool8p25_pool25_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0463 : BasePool := (.leaf ⟨((-1285, -1420, -9820), (2012,
    9659, -1660), (9716, -2188, -955)), 1, 4,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0464 : BasePool := (.leaf ⟨((-6035, -7388, 3016), (2780,
    -5491, -7888), (7480, -3920, 5365)), 1, 5, 4,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0465 : BasePool := (.node gPool8p25_pool25_part_0463
    gPool8p25_pool25_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0466 : BasePool := (.node gPool8p25_pool25_part_0462
    gPool8p25_pool25_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0467 : BasePool := (.leaf ⟨((-3595, 2456, 9008), (9320,
    365,
    3620), (560, 9692, -2419)), 1,
    5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0468 : BasePool := (.leaf ⟨((-9595, -2716, 812), (-2380,
    9275, 2900), (-1540, 2588, -9541)), 1, 5,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0469 : BasePool := (.node gPool8p25_pool25_part_0467
    gPool8p25_pool25_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0470 : BasePool := (.leaf ⟨((-755, 1060, -9920), (-4700,
    -8813, -584), (-8800, 4616, 1163)), 1,
    5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0471 : BasePool := (.leaf ⟨((-4595, 7396, -4928), (7580,
    365, -6520), (-4640, -6728, -5771)), 1, 6,
    22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0472 : BasePool := (.node gPool8p25_pool25_part_0470
    gPool8p25_pool25_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0473 : BasePool := (.node gPool8p25_pool25_part_0469
    gPool8p25_pool25_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0474 : BasePool := (.node gPool8p25_pool25_part_0466
    gPool8p25_pool25_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0475 : BasePool := (.node gPool8p25_pool25_part_0459
    gPool8p25_pool25_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0476 : BasePool := (.leaf ⟨((-205, -9940, 1120), (-1708,
    -1069, -9800),
    (9856, -392, -1675)), 2, 1, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0477 : BasePool := (.leaf ⟨((-5051, 6460, 5732), (532,
    -6395, 7676), (8620,
    4180, 2885)), 2, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0478 : BasePool := (.node gPool8p25_pool25_part_0476
    gPool8p25_pool25_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0479 : BasePool := (.leaf ⟨((595, -8780, 4760), (9716,
    -595,
    -2312), (2312,
    4760, 8491)), 2, 2, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0480 : BasePool := (.leaf ⟨((-3973, -4060, 8236), (5900,
    -8005, -1100), (7036, 4420,
    5573)), 2, 2, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0481 : BasePool := (.node gPool8p25_pool25_part_0479
    gPool8p25_pool25_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0482 : BasePool := (.node gPool8p25_pool25_part_0478
    gPool8p25_pool25_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0483 : BasePool := (.leaf ⟨((-3443, 4540, -8224), (580,
    8845, 4640),
    (9376, 1120, -3307)), 2, 2, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0484 : BasePool := (.leaf ⟨((-629, 5272, 8480), (3160,
    -7955, 5180), (9472,
    3004, -1165)), 2, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0485 : BasePool := (.node gPool8p25_pool25_part_0483
    gPool8p25_pool25_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0486 : BasePool := (.leaf ⟨((-3731, -8792, -2980), (8680,
    -2165, -4480),
    (3292, -4256, 8435)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0487 : BasePool := (.leaf ⟨((3629, 5228, 7720), (1900,
    -8525, 4880), (9128,
    -304, -4085)), 2, 4, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0488 : BasePool := (.node gPool8p25_pool25_part_0486
    gPool8p25_pool25_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0489 : BasePool := (.node gPool8p25_pool25_part_0485
    gPool8p25_pool25_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0490 : BasePool := (.node gPool8p25_pool25_part_0482
    gPool8p25_pool25_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0491 : BasePool := (.leaf ⟨((8635, -3668, 3476), (-2780,
    2299, 9332), (-4220, -9020, 965)), 2, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0492 : BasePool := (.leaf ⟨((-3245, -5720, -7540),
    (-2600,
    8203, -5104), (9100, 304, -4147)), 2, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0493 : BasePool := (.node gPool8p25_pool25_part_0491
    gPool8p25_pool25_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0494 : BasePool := (.leaf ⟨((-7955, -5180, -3160), (4220,
    -8467, 3256), (-4360, 1256, 8917)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0495 : BasePool := (.leaf ⟨((9995, -400, -200), (-80,
    2803,
    -9604), (440, 9596, 2797)), 2, 6, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0496 : BasePool := (.node gPool8p25_pool25_part_0494
    gPool8p25_pool25_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0497 : BasePool := (.node gPool8p25_pool25_part_0493
    gPool8p25_pool25_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0498 : BasePool := (.leaf ⟨((-6035, -7388, -3016),
    (2780, -5491, 7888), (-7480, 3920, 5365)), 2, 6, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0499 : BasePool := (.leaf ⟨((8555, -928, 5104), (4960,
    -1421, -8572), (1520, 9860, -755)), 2, 6, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0500 : BasePool := (.node gPool8p25_pool25_part_0498
    gPool8p25_pool25_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0501 : BasePool := (.leaf ⟨((-1331, 8492, -5120),
    (-4180, -5165, -7480), (-8992, 1144, 4235)), 3, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0502 : BasePool := (.leaf ⟨((5779, -1828, 7960),
    (-7900, -3725, 4880), (2072, -9104, -3595)), 3, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0503 : BasePool := (.node gPool8p25_pool25_part_0501
    gPool8p25_pool25_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0504 : BasePool := (.node gPool8p25_pool25_part_0500
    gPool8p25_pool25_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0505 : BasePool := (.node gPool8p25_pool25_part_0497
    gPool8p25_pool25_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0506 : BasePool := (.node gPool8p25_pool25_part_0490
    gPool8p25_pool25_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0507 : BasePool := (.node gPool8p25_pool25_part_0475
    gPool8p25_pool25_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0508 : BasePool := (.node gPool8p25_pool25_part_0444
    gPool8p25_pool25_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0509 : BasePool := (.node gPool8p25_pool25_part_0381
    gPool8p25_pool25_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p25_pool25_part_0510 : BasePool := (.node gPool8p25_pool25_part_0254
    gPool8p25_pool25_part_0509)

/-- Generated certificate root. -/
noncomputable def pool25 : BasePool := gPool8p25_pool25_part_0510

theorem pool25_ok : poolValid 23 29 dirs23 dirs29 pool25 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
