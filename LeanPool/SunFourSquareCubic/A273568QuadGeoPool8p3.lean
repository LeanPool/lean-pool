/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p3 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool3` for the quad geo pool8p3 case. -/
noncomputable abbrev gPool8p3_pool3_part_0000 : BasePool := (.leaf ⟨((-7545, -3870, -5310), (2610,
    5655, -7830), (6030, -7290, -3255)), 0, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0001 : BasePool := (.leaf ⟨((2295, -9330, -2790), (-8910,
    -855, -4470), (3930, 3510, -8505)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0002 : BasePool := (.node gPool8p3_pool3_part_0000
    gPool8p3_pool3_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0003 : BasePool := (.leaf ⟨((8775, 3870, -2850),
    (-3630, 9225, 1350), (3150, -150, 9495)), 0, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0004 : BasePool := (.leaf ⟨((2995, -9260, 2320), (-9460,
    -3205, -580), (1280, -2020, -9715)), 1, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0005 : BasePool := (.node gPool8p3_pool3_part_0003
    gPool8p3_pool3_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0006 : BasePool := (.node gPool8p3_pool3_part_0002
    gPool8p3_pool3_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0007 : BasePool := (.leaf ⟨((-5365, 8120,
    -2320), (-7480, -5845, -3160), (-3920, 40, 9205)), 1, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0008 : BasePool := (.leaf ⟨((-9925, 1100, 620),
    (620, 8525, -5200), (-1100, -5120, -8525)), 1, 0, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0009 : BasePool := (.node gPool8p3_pool3_part_0007
    gPool8p3_pool3_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0010 : BasePool := (.leaf ⟨((-7795, -3940,
    4880), (-6140, 3205, -7220), (1280, -8620, -4915)), 1, 0, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0011 : BasePool := (.leaf ⟨((4205, -8680,
    2660), (8120, 2285, -5380), (4060, 4420, 8005)), 1, 0, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0012 : BasePool := (.node gPool8p3_pool3_part_0010
    gPool8p3_pool3_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0013 : BasePool := (.node gPool8p3_pool3_part_0009
    gPool8p3_pool3_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0014 : BasePool := (.node gPool8p3_pool3_part_0006
    gPool8p3_pool3_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0015 : BasePool := (.leaf ⟨((-5485, 2020, 8120), (7780,
    4805,
    4060), (-3080, 8540, -4205)), 3, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0016 : BasePool := (.leaf ⟨((-1285, 9820, -1420), (-4220,
    755,
    9040), (8980, 1760, 4045)), 3, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0017 : BasePool := (.node gPool8p3_pool3_part_0015
    gPool8p3_pool3_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0018 : BasePool := (.leaf ⟨((-9715, 580, -2320), (1180,
    9605,
    -2540), (2080, -2740, -9395)), 3, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0019 : BasePool := (.leaf ⟨((7315, -6820, -280), (2020,
    2555,
    -9460), (6520, 6860, 3245)), 4, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0020 : BasePool := (.node gPool8p3_pool3_part_0018
    gPool8p3_pool3_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0021 : BasePool := (.node gPool8p3_pool3_part_0017
    gPool8p3_pool3_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0022 : BasePool := (.leaf ⟨((-4805, 6740, -5620), (8660,
    2605,
    -4280), (-1420, -6920, -7085)), 4, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0023 : BasePool := (.leaf ⟨((4045, 1760, -8980), (9040,
    755,
    4220), (1420, -9820, -1285)), 4, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0024 : BasePool := (.node gPool8p3_pool3_part_0022
    gPool8p3_pool3_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0025 : BasePool := (.leaf ⟨((-6835, 1120, -7220), (-7280,
    -205, 6860), (620, 9940, 955)), 4, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0026 : BasePool := (.leaf ⟨((-8525, 5120, 1100), (5200,
    8525,
    620), (-620, 1100, -9925)), 4, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0027 : BasePool := (.node gPool8p3_pool3_part_0025
    gPool8p3_pool3_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0028 : BasePool := (.node gPool8p3_pool3_part_0024
    gPool8p3_pool3_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0029 : BasePool := (.node gPool8p3_pool3_part_0021
    gPool8p3_pool3_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0030 : BasePool := (.node gPool8p3_pool3_part_0014
    gPool8p3_pool3_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0031 : BasePool := (.leaf ⟨((1595, 580, -9860), (9820,
    -1165,
    1520), (-1060, -9920, -755)),
    4, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0032 : BasePool := (.leaf ⟨((5125, -8380, -1900), (7900,
    3725,
    4880), (-3380, -4000, 8525)), 4, 0,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0033 : BasePool := (.node gPool8p3_pool3_part_0031
    gPool8p3_pool3_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0034 : BasePool := (.leaf ⟨((7685, 5020, -3980), (580,
    5645,
    8240), (6380, -6560, 4045)), 4, 0,
    19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0035 : BasePool := (.leaf ⟨((-4045, 1420, 9040), (-8980,
    1285,
    -4220), (-1760, -9820, 755)), 4, 0, 22,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0036 : BasePool := (.node gPool8p3_pool3_part_0034
    gPool8p3_pool3_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0037 : BasePool := (.node gPool8p3_pool3_part_0033
    gPool8p3_pool3_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0038 : BasePool := (.leaf ⟨((2605, -8660, -4280), (-6740,
    -4805, 5620), (-6920, 1420,
    -7085)), 1, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0039 : BasePool := (.leaf ⟨((-5365, -2320, 8120), (-7280,
    -3605, -5840), (4280, -9040,
    245)), 1, 0, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0040 : BasePool := (.node gPool8p3_pool3_part_0038
    gPool8p3_pool3_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0041 : BasePool := (.leaf ⟨((-4595, 8260, 3280), (2660,
    -2245,
    9380), (8480, 5180,
    -1165)), 1, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0042 : BasePool := (.leaf ⟨((-2885, 8620, 4180), (9580,
    2605,
    1240), (-20, 4360, -9005)),
    1, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0043 : BasePool := (.node gPool8p3_pool3_part_0041
    gPool8p3_pool3_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0044 : BasePool := (.node gPool8p3_pool3_part_0040
    gPool8p3_pool3_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0045 : BasePool := (.node gPool8p3_pool3_part_0037
    gPool8p3_pool3_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0046 : BasePool := (.leaf ⟨((5645, -4480, -6940), (80,
    8435,
    -5380), (8260,
    2980, 4795)), 1, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0047 : BasePool := (.leaf ⟨((-9355, 440, -3520), (-440,
    -9995,
    -80), (-3520, 80,
    9365)), 1, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0048 : BasePool := (.node gPool8p3_pool3_part_0046
    gPool8p3_pool3_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0049 : BasePool := (.leaf ⟨((1525, -8600, -4880), (-9880,
    -1525, -400), (-400,
    4880, -8725)), 1, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0050 : BasePool := (.leaf ⟨((-9715, -2320, -580), (-1280,
    2995, 9460), (-2020,
    9260, -3205)), 1, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0051 : BasePool := (.node gPool8p3_pool3_part_0049
    gPool8p3_pool3_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0052 : BasePool := (.node gPool8p3_pool3_part_0048
    gPool8p3_pool3_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0053 : BasePool := (.leaf ⟨((8525, -5200, 620), (-5120,
    -8525,
    -1100), (1100, 620, -9925)), 1, 0, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0054 : BasePool := (.leaf ⟨((-5965, 7220, -3520), (-6380,
    -1595,
    7540), (4880, 6740, 5555)), 1, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0055 : BasePool := (.node gPool8p3_pool3_part_0053
    gPool8p3_pool3_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0056 : BasePool := (.leaf ⟨((9205, -560, 3880), (-3440,
    3595,
    8680), (-1880, -9320, 3115)), 1, 0, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0057 : BasePool := (.leaf ⟨((2285, -5380, -8120), (4420,
    8005,
    -4060), (8680, -2660, 4205)), 2, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0058 : BasePool := (.node gPool8p3_pool3_part_0056
    gPool8p3_pool3_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0059 : BasePool := (.node gPool8p3_pool3_part_0055
    gPool8p3_pool3_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0060 : BasePool := (.node gPool8p3_pool3_part_0052
    gPool8p3_pool3_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0061 : BasePool := (.node gPool8p3_pool3_part_0045
    gPool8p3_pool3_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0062 : BasePool := (.node gPool8p3_pool3_part_0030
    gPool8p3_pool3_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0063 : BasePool := (.leaf ⟨((-755, 8800, 4700), (6800,
    -2995,
    6700), (7300, 3700, -5755)), 2, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0064 : BasePool := (.leaf ⟨((-9205, -3160, 2320), (-40,
    -5845,
    -8120), (3920, -7480, 5365)), 2, 0, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0065 : BasePool := (.node gPool8p3_pool3_part_0063
    gPool8p3_pool3_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0066 : BasePool := (.leaf ⟨((2995, -9260, -2320), (-9460,
    -3205, 580), (-1280, 2020, -9715)), 2, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0067 : BasePool := (.leaf ⟨((6005, -4960, 6280), (-4640,
    -8555, -2320), (6520, -1520, -7435)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0068 : BasePool := (.node gPool8p3_pool3_part_0066
    gPool8p3_pool3_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0069 : BasePool := (.node gPool8p3_pool3_part_0065
    gPool8p3_pool3_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0070 : BasePool := (.leaf ⟨((-5165, 7480, -4180), (7480,
    1555,
    -6460), (-4180, -6460, -6395)), 2, 0, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0071 : BasePool := (.leaf ⟨((9485, -1120, 2980), (2320,
    8845,
    -4060), (-2180, 4540, 8645)), 2, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0072 : BasePool := (.node gPool8p3_pool3_part_0070
    gPool8p3_pool3_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0073 : BasePool := (.leaf ⟨((-2605, 3560, 8980), (-9640,
    -1555, -2180), (620, -9220, 3835)), 2, 0, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0074 : BasePool := (.leaf ⟨((725, -5800, -8120), (-1880,
    -8075, 5600), (-9800, 1120, -1675)), 2, 0, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0075 : BasePool := (.node gPool8p3_pool3_part_0073
    gPool8p3_pool3_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0076 : BasePool := (.node gPool8p3_pool3_part_0072
    gPool8p3_pool3_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0077 : BasePool := (.node gPool8p3_pool3_part_0069
    gPool8p3_pool3_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0078 : BasePool := (.leaf ⟨((9485, 2180, 2320), (-2980,
    8645,
    4060), (-1120, -4540,
    8845)), 2, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0079 : BasePool := (.leaf ⟨((4805, 4060, -7780), (8540,
    -4205,
    3080), (-2020, -8120,
    -5485)), 3, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0080 : BasePool := (.node gPool8p3_pool3_part_0078
    gPool8p3_pool3_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0081 : BasePool := (.leaf ⟨((7885, -5680, 2380), (6080,
    7795,
    -1540), (-980, 2660,
    9595)), 3, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0082 : BasePool := (.leaf ⟨((8845, -4540, 1120), (4060,
    8645,
    2980), (-2320, -2180, 9485)),
    3, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0083 : BasePool := (.node gPool8p3_pool3_part_0081
    gPool8p3_pool3_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0084 : BasePool := (.node gPool8p3_pool3_part_0080
    gPool8p3_pool3_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0085 : BasePool := (.leaf ⟨((-5555, -3520, 7540), (-4880,
    -5965, -6380), (6740,
    -7220, 1595)), 3, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0086 : BasePool := (.leaf ⟨((6005, -8000, 200), (8000,
    5995,
    -400), (200, 400,
    9995)), 3, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0087 : BasePool := (.node gPool8p3_pool3_part_0085
    gPool8p3_pool3_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0088 : BasePool := (.leaf ⟨((8005, -4420, 4060), (5380,
    2285,
    -8120), (2660, 8680,
    4205)), 3, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0089 : BasePool := (.leaf ⟨((-8315, -5380, 1420), (-2780,
    1805, -9440), (4820, -8240,
    -2995)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0090 : BasePool := (.node gPool8p3_pool3_part_0088
    gPool8p3_pool3_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0091 : BasePool := (.node gPool8p3_pool3_part_0087
    gPool8p3_pool3_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0092 : BasePool := (.node gPool8p3_pool3_part_0084
    gPool8p3_pool3_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0093 : BasePool := (.node gPool8p3_pool3_part_0077
    gPool8p3_pool3_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0094 : BasePool := (.leaf ⟨((-7795, -1280, 6140), (-4880,
    -4915, -7220), (3940, -8620, 3205)), 3, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0095 : BasePool := (.leaf ⟨((-9325, -1880, -3100), (-200,
    -8275, 5620), (-3620, 5300, 7675)), 3, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0096 : BasePool := (.node gPool8p3_pool3_part_0094
    gPool8p3_pool3_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0097 : BasePool := (.leaf ⟨((-7405, -4220, 5240),
    (-5380, -965, -8380), (4040, -9020, -1555)), 3, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0098 : BasePool := (.leaf ⟨((-5645, 6560, 5020),
    (-8240, -4045, -3980), (-580, -6380, 7685)), 3, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0099 : BasePool := (.node gPool8p3_pool3_part_0097
    gPool8p3_pool3_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0100 : BasePool := (.node gPool8p3_pool3_part_0096
    gPool8p3_pool3_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0101 : BasePool := (.leaf ⟨((8845,
    -4060, 2320), (-4540, -8645, 2180), (1120, -2980, -9485)), 3, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0102 : BasePool := (.leaf ⟨((8635,
    2780, -4220), (580, -8845, -4640), (-5020, 3760, -7795)), 3, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0103 : BasePool := (.node gPool8p3_pool3_part_0101
    gPool8p3_pool3_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0104 : BasePool := (.leaf ⟨((-7675, 5380, -3500), (700,
    6125,
    7880), (6380, 5800, -5075)), 4, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0105 : BasePool := (.leaf ⟨((2995,
    -9460, 1280), (-9260, -3205, -2020), (2320, -580, -9715)), 4, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0106 : BasePool := (.node gPool8p3_pool3_part_0104
    gPool8p3_pool3_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0107 : BasePool := (.node gPool8p3_pool3_part_0103
    gPool8p3_pool3_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0108 : BasePool := (.node gPool8p3_pool3_part_0100
    gPool8p3_pool3_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0109 : BasePool := (.leaf ⟨((-3595, -4880, 7960), (-7120,
    -4085, -5720), (6040, -7720, -2005)), 4, 0, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0110 : BasePool := (.leaf ⟨((9275, 2380, -2900), (-3700,
    4525,
    -8120), (-620, 8600, 5075)), 4, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0111 : BasePool := (.node gPool8p3_pool3_part_0109
    gPool8p3_pool3_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0112 : BasePool := (.leaf ⟨((-5555, 6740, 4880), (-7540,
    -1595, -6380), (-3520, -7220, 5965)), 4, 0, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0113 : BasePool := (.leaf ⟨((-7795, -4880, 3940), (-1280,
    -4915, -8620), (6140, -7220, 3205)), 4, 0, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0114 : BasePool := (.node gPool8p3_pool3_part_0112
    gPool8p3_pool3_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0115 : BasePool := (.node gPool8p3_pool3_part_0111
    gPool8p3_pool3_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0116 : BasePool := (.leaf ⟨((7685, -6380, 580), (-4820,
    -6355,
    -6040), (4220, 4360, -7955)),
    4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0117 : BasePool := (.leaf ⟨((-2125, 7120, 6700), (8000,
    -2675,
    5380), (5620, 6500, -5125)), 4, 0,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0118 : BasePool := (.node gPool8p3_pool3_part_0116
    gPool8p3_pool3_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0119 : BasePool := (.leaf ⟨((-7445, 6560, 1280), (-6560,
    -6805, -3280), (-1280, -3280, 9365)),
    4, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0120 : BasePool := (.leaf ⟨((-6955, -5720, 4360), (-680,
    -5515, -8320), (7160, -6080, 3445)), 4, 0,
    14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0121 : BasePool := (.node gPool8p3_pool3_part_0119
    gPool8p3_pool3_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0122 : BasePool := (.node gPool8p3_pool3_part_0118
    gPool8p3_pool3_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0123 : BasePool := (.node gPool8p3_pool3_part_0115
    gPool8p3_pool3_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0124 : BasePool := (.node gPool8p3_pool3_part_0108
    gPool8p3_pool3_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0125 : BasePool := (.node gPool8p3_pool3_part_0093
    gPool8p3_pool3_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0126 : BasePool := (.node gPool8p3_pool3_part_0062
    gPool8p3_pool3_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0127 : BasePool := (.leaf ⟨((8645, 4060, 2980), (-4540,
    8845, 1120), (-2180, -2320, 9485)), 4, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0128 : BasePool := (.leaf ⟨((755, -9920, 1060), (1520,
    1165,
    9820), (-9860, -580, 1595)), 4, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0129 : BasePool := (.node gPool8p3_pool3_part_0127
    gPool8p3_pool3_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0130 : BasePool := (.leaf ⟨((8525, -3380, 4000), (-1900,
    5125, 8380), (-4880, -7900, 3725)), 4, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0131 : BasePool := (.leaf ⟨((9275, -2900, 2380), (-620,
    5075,
    8600), (-3700, -8120, 4525)), 4, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0132 : BasePool := (.node gPool8p3_pool3_part_0130
    gPool8p3_pool3_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0133 : BasePool := (.node gPool8p3_pool3_part_0129
    gPool8p3_pool3_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0134 : BasePool := (.leaf ⟨((-3595, 6040, 7120),
    (-7960, 2005, -5720), (-4880, -7720, 4085)), 4, 0, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0135 : BasePool := (.leaf ⟨((-3245, 7400, 5900),
    (9400, 3245, 1100), (-1100, 5900, -8005)), 4, 0, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0136 : BasePool := (.node gPool8p3_pool3_part_0134
    gPool8p3_pool3_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0137 : BasePool := (.leaf ⟨((-2605, 9320,
    2540), (6280, -365, 7780), (7340, 3620, -5755)), 1, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0138 : BasePool := (.leaf ⟨((8525, 620, -5200),
    (1100, -9925, 620), (-5120, -1100, -8525)), 1, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0139 : BasePool := (.node gPool8p3_pool3_part_0137
    gPool8p3_pool3_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0140 : BasePool := (.node gPool8p3_pool3_part_0136
    gPool8p3_pool3_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0141 : BasePool := (.node gPool8p3_pool3_part_0133
    gPool8p3_pool3_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0142 : BasePool := (.leaf ⟨((2765, 4820, -8320), (8780,
    -4795,
    140), (-3920, -7340, -5555)), 1, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0143 : BasePool := (.leaf ⟨((-6355, -6040, 4820), (4360,
    -7955, -4220), (6380, -580, 7685)), 1, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0144 : BasePool := (.node gPool8p3_pool3_part_0142
    gPool8p3_pool3_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0145 : BasePool := (.leaf ⟨((7795, 6160, 1180), (-1760,
    3955,
    -9020), (-6020, 6820, 4165)), 1, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0146 : BasePool := (.leaf ⟨((-395, 8680, 4960), (8680,
    -2165,
    4480), (4960, 4480, -7445)), 1, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0147 : BasePool := (.node gPool8p3_pool3_part_0145
    gPool8p3_pool3_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0148 : BasePool := (.node gPool8p3_pool3_part_0144
    gPool8p3_pool3_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0149 : BasePool := (.leaf ⟨((8435, -5380, 80), (2980, 4795,
    8260), (-4480, -6940, 5645)), 1, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0150 : BasePool := (.leaf ⟨((3115, -9320, -1880), (8680,
    3595,
    -3440), (3880, -560, 9205)), 1, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0151 : BasePool := (.node gPool8p3_pool3_part_0149
    gPool8p3_pool3_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0152 : BasePool := (.leaf ⟨((8845, 4540, 1120), (-4060,
    8645,
    -2980), (-2320, 2180, 9485)), 1, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0153 : BasePool := (.leaf ⟨((-5075, -200, 8620), (8120,
    -3475,
    4700), (2900, 9380, 1925)), 1, 0, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0154 : BasePool := (.node gPool8p3_pool3_part_0152
    gPool8p3_pool3_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0155 : BasePool := (.node gPool8p3_pool3_part_0151
    gPool8p3_pool3_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0156 : BasePool := (.node gPool8p3_pool3_part_0148
    gPool8p3_pool3_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0157 : BasePool := (.node gPool8p3_pool3_part_0141
    gPool8p3_pool3_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0158 : BasePool := (.leaf ⟨((685, -8180, -5720), (1420,
    5755,
    -8060), (9880, -260, 1555)),
    1, 0, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0159 : BasePool := (.leaf ⟨((-9005, -20, -4360), (4180,
    -2885,
    -8620), (-1240, -9580, 2605)), 2,
    0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0160 : BasePool := (.node gPool8p3_pool3_part_0158
    gPool8p3_pool3_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0161 : BasePool := (.leaf ⟨((8845, 2320, -4060), (4480,
    -1715,
    8780), (1340, -9580, -2555)),
    2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0162 : BasePool := (.leaf ⟨((8525, -5200, -620), (-5120,
    -8525, 1100), (-1100, -620, -9925)), 2, 0,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0163 : BasePool := (.node gPool8p3_pool3_part_0161
    gPool8p3_pool3_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0164 : BasePool := (.node gPool8p3_pool3_part_0160
    gPool8p3_pool3_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0165 : BasePool := (.leaf ⟨((-9715, -2020, -1280), (-580,
    -3205, 9460), (-2320, 9260,
    2995)), 2, 0, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0166 : BasePool := (.leaf ⟨((-5365, 8120, 2320), (-4280,
    -245,
    -9040), (-7280, -5840,
    3605)), 2, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0167 : BasePool := (.node gPool8p3_pool3_part_0165
    gPool8p3_pool3_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0168 : BasePool := (.leaf ⟨((8645, -4060, 2980), (4540,
    8845,
    -1120), (-2180,
    2320, 9485)), 2, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0169 : BasePool := (.leaf ⟨((2605, -620, -9640), (-8980,
    -3835, -2180), (-3560, 9220,
    -1555)), 2, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0170 : BasePool := (.node gPool8p3_pool3_part_0168
    gPool8p3_pool3_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0171 : BasePool := (.node gPool8p3_pool3_part_0167
    gPool8p3_pool3_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0172 : BasePool := (.node gPool8p3_pool3_part_0164
    gPool8p3_pool3_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0173 : BasePool := (.leaf ⟨((-7675, -3100, 5620), (-3620,
    9325,
    200), (-5300, -1880, -8275)), 2, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0174 : BasePool := (.leaf ⟨((2995, 3700, -8800), (-6700,
    -5755,
    -4700), (-6800, 7300, 755)), 2, 0, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0175 : BasePool := (.node gPool8p3_pool3_part_0173
    gPool8p3_pool3_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0176 : BasePool := (.leaf ⟨((3245, -9100, -2600), (9100,
    2245, 3500), (-2600, -3500, 9005)), 2, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0177 : BasePool := (.leaf ⟨((-9205, -2320, 3160), (-3920,
    5365, -7480), (40, -8120, -5845)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0178 : BasePool := (.node gPool8p3_pool3_part_0176
    gPool8p3_pool3_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0179 : BasePool := (.node gPool8p3_pool3_part_0175
    gPool8p3_pool3_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0180 : BasePool := (.leaf ⟨((-4805, 5620, 6740),
    (1420, -7085, 6920), (8660, 4280, 2605)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0181 : BasePool := (.leaf ⟨((-2245, 9380, -2660), (5180,
    -1165, -8480), (-8260, -3280, -4595)), 2, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0182 : BasePool := (.node gPool8p3_pool3_part_0180
    gPool8p3_pool3_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0183 : BasePool := (.leaf ⟨((-8075, -1880, 5600),
    (-5800, 725, -8120), (1120, -9800, -1675)), 2, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0184 : BasePool := (.leaf ⟨((-7675, -5380, -3500),
    (-700, 6125, -7880), (6380, -5800, -5075)), 2, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0185 : BasePool := (.node gPool8p3_pool3_part_0183
    gPool8p3_pool3_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0186 : BasePool := (.node gPool8p3_pool3_part_0182
    gPool8p3_pool3_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0187 : BasePool := (.node gPool8p3_pool3_part_0179
    gPool8p3_pool3_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0188 : BasePool := (.node gPool8p3_pool3_part_0172
    gPool8p3_pool3_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0189 : BasePool := (.node gPool8p3_pool3_part_0157
    gPool8p3_pool3_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0190 : BasePool := (.leaf ⟨((9205, -1880, 3440), (3880,
    3115,
    -8680), (560, 9320, 3595)), 2, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0191 : BasePool := (.leaf ⟨((5435, 3620, -7580), (-580,
    -8845,
    -4640), (-8380, 2960, -4595)), 2, 0, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0192 : BasePool := (.node gPool8p3_pool3_part_0190
    gPool8p3_pool3_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0193 : BasePool := (.leaf ⟨((-5555, 7540, -3520), (6740,
    1595,
    -7220), (-4880, -6380, -5965)), 2, 0, 23,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0194 : BasePool := (.leaf ⟨((-5165, -5720, 6380), (-5720,
    -3245, -7540), (6380, -7540, -1595)), 2, 0, 24,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0195 : BasePool := (.node gPool8p3_pool3_part_0193
    gPool8p3_pool3_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0196 : BasePool := (.node gPool8p3_pool3_part_0192
    gPool8p3_pool3_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0197 : BasePool := (.leaf ⟨((-6395, 6460, -4180), (6460,
    1555,
    -7480), (-4180, -7480,
    -5165)), 2, 0, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0198 : BasePool := (.leaf ⟨((-3835, 8980, 2180), (620,
    2605,
    -9640), (-9220, -3560,
    -1555)), 3, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0199 : BasePool := (.node gPool8p3_pool3_part_0197
    gPool8p3_pool3_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0200 : BasePool := (.leaf ⟨((-9355, -1760, 3080), (1760,
    -9845, -280), (3080, 280,
    9515)), 3, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0201 : BasePool := (.leaf ⟨((9605, 580, -2740), (1180,
    -9715,
    2080), (-2540, -2320, -9395)),
    3, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0202 : BasePool := (.node gPool8p3_pool3_part_0200
    gPool8p3_pool3_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0203 : BasePool := (.node gPool8p3_pool3_part_0199
    gPool8p3_pool3_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0204 : BasePool := (.node gPool8p3_pool3_part_0196
    gPool8p3_pool3_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0205 : BasePool := (.leaf ⟨((-1555, 9220, 3560), (-2180,
    -3835, 8980),
    (9640, 620, 2605)), 3, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0206 : BasePool := (.leaf ⟨((5995, -6160, -5120), (6640,
    245,
    7480), (-4480,
    -7880, 4235)), 3, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0207 : BasePool := (.node gPool8p3_pool3_part_0205
    gPool8p3_pool3_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0208 : BasePool := (.leaf ⟨((-6355, 7480, 1940), (7720,
    6035,
    2020), (340,
    2780, -9605)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0209 : BasePool := (.leaf ⟨((5125, -6700, 5380), (5620,
    -2125,
    -8000), (6500, 7120,
    2675)), 3, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0210 : BasePool := (.node gPool8p3_pool3_part_0208
    gPool8p3_pool3_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0211 : BasePool := (.node gPool8p3_pool3_part_0207
    gPool8p3_pool3_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0212 : BasePool := (.leaf ⟨((-7315, 6520, -2020), (280,
    3245,
    9460),
    (6820, 6860, -2555)), 3, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0213 : BasePool := (.leaf ⟨((4525, -3700, -8120), (2380,
    9275,
    -2900),
    (8600, -620, 5075)), 3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0214 : BasePool := (.node gPool8p3_pool3_part_0212
    gPool8p3_pool3_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0215 : BasePool := (.leaf ⟨((4205, -8120, -4060), (8680,
    2285,
    4420),
    (-2660, -5380, 8005)), 3, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0216 : BasePool := (.leaf ⟨((-1555, -3560, -9220), (-9640,
    2605, 620),
    (2180, 8980, -3835)), 3, 0, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0217 : BasePool := (.node gPool8p3_pool3_part_0215
    gPool8p3_pool3_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0218 : BasePool := (.node gPool8p3_pool3_part_0214
    gPool8p3_pool3_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0219 : BasePool := (.node gPool8p3_pool3_part_0211
    gPool8p3_pool3_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0220 : BasePool := (.node gPool8p3_pool3_part_0204
    gPool8p3_pool3_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0221 : BasePool := (.leaf ⟨((-6355, 4360,
    6380), (6040, 7955, 580), (-4820, 4220, -7685)), 3, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0222 : BasePool := (.leaf ⟨((-1555, 9640, 2180),
    (-3560, -2605, 8980), (9220, 620, 3835)), 3, 0, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0223 : BasePool := (.node gPool8p3_pool3_part_0221
    gPool8p3_pool3_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0224 : BasePool := (.leaf ⟨((-4045, 9040,
    -1420), (-1760, 755, 9820), (8980, 4220, 1285)), 3, 0, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0225 : BasePool := (.leaf ⟨((9515, -3080, 280),
    (-3080, -9355, 1760), (-280, -1760, -9845)), 4, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0226 : BasePool := (.node gPool8p3_pool3_part_0224
    gPool8p3_pool3_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0227 : BasePool := (.node gPool8p3_pool3_part_0223
    gPool8p3_pool3_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0228 : BasePool := (.leaf ⟨((-2675,
    8000, -5380), (7120, -2125, -6700), (-6500, -5620, -5125)), 4, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0229 : BasePool := (.leaf ⟨((-9715,
    580, 2320), (-2020, 3205, -9260), (-1280, -9460, -2995)), 4, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0230 : BasePool := (.node gPool8p3_pool3_part_0228
    gPool8p3_pool3_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0231 : BasePool := (.leaf ⟨((5435, -3620, -7580), (580,
    -8845,
    4640), (-8380, -2960, -4595)), 4, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0232 : BasePool := (.leaf ⟨((-6805, -6560, 3280), (6560,
    -7445, -1280), (3280, 1280, 9365)), 4, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0233 : BasePool := (.node gPool8p3_pool3_part_0231
    gPool8p3_pool3_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0234 : BasePool := (.node gPool8p3_pool3_part_0230
    gPool8p3_pool3_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0235 : BasePool := (.node gPool8p3_pool3_part_0227
    gPool8p3_pool3_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0236 : BasePool := (.leaf ⟨((-8725, 400, -4880), (4880,
    1525,
    -8600), (400, -9880, -1525)), 4, 0,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0237 : BasePool := (.leaf ⟨((5645, -8240, 580), (6560,
    4045,
    -6380), (5020, 3980, 7685)), 4, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0238 : BasePool := (.node gPool8p3_pool3_part_0236
    gPool8p3_pool3_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0239 : BasePool := (.leaf ⟨((-9845, 1760, -280), (-1760,
    -9355, 3080), (280, 3080, 9515)), 4, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0240 : BasePool := (.leaf ⟨((-4795, 5380, 6940), (2980,
    8435,
    -4480), (-8260, -80, -5645)), 4, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0241 : BasePool := (.node gPool8p3_pool3_part_0239
    gPool8p3_pool3_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0242 : BasePool := (.node gPool8p3_pool3_part_0238
    gPool8p3_pool3_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0243 : BasePool := (.leaf ⟨((7085, -4280, 5620), (6920,
    2605,
    -6740), (1420, 8660, 4805)), 4, 0,
    22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0244 : BasePool := (.leaf ⟨((-8845, -2780, 3760), (580,
    -8635,
    -5020), (4640, -4220, 7795)), 4, 0, 22,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0245 : BasePool := (.node gPool8p3_pool3_part_0243
    gPool8p3_pool3_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0246 : BasePool := (.leaf ⟨((-2005, 6040, 7720), (7960,
    -3595,
    4880), (5720, 7120, -4085)), 4, 0,
    23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0247 : BasePool := (.leaf ⟨((-2871, 9222, -2610), (-6222,
    279,
    7830), (7290, 3870, 5655)), 0, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0248 : BasePool := (.node gPool8p3_pool3_part_0246
    gPool8p3_pool3_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0249 : BasePool := (.node gPool8p3_pool3_part_0245
    gPool8p3_pool3_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0250 : BasePool := (.node gPool8p3_pool3_part_0242
    gPool8p3_pool3_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0251 : BasePool := (.node gPool8p3_pool3_part_0235
    gPool8p3_pool3_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0252 : BasePool := (.node gPool8p3_pool3_part_0220
    gPool8p3_pool3_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0253 : BasePool := (.node gPool8p3_pool3_part_0189
    gPool8p3_pool3_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0254 : BasePool := (.node gPool8p3_pool3_part_0126
    gPool8p3_pool3_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0255 : BasePool := (.leaf ⟨((5415, -6930, 4770),
    (-3654, -7047, -6090), (7578, 1554, -6345)), 0, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0256 : BasePool := (.leaf ⟨((-4089, 4698, 7830),
    (8802, 4311, 2010), (-2430, 7710, -5895)), 0, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0257 : BasePool := (.node gPool8p3_pool3_part_0255
    gPool8p3_pool3_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0258 : BasePool := (.leaf ⟨((-8841, 4662, 450),
    (-3762, -7641, 5250), (2790, 4470, 8505)), 0, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0259 : BasePool := (.leaf ⟨((8775, -2850, 3870), (4794,
    4617, -7470), (342, 8406, 5415)), 0, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0260 : BasePool := (.node gPool8p3_pool3_part_0258
    gPool8p3_pool3_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0261 : BasePool := (.node gPool8p3_pool3_part_0257
    gPool8p3_pool3_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0262 : BasePool := (.leaf ⟨((2871, -522, -9570),
    (-8478, 4521, -2790), (4470, 8910, 855)), 0, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0263 : BasePool := (.leaf ⟨((7335, -1770, 6570), (-6654,
    153, 7470), (-1422, -9846, -1065)), 0, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0264 : BasePool := (.node gPool8p3_pool3_part_0262
    gPool8p3_pool3_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0265 : BasePool := (.leaf ⟨((-2361, 9702, 630), (9198,
    2439, -3090), (-3150, -150, -9495)), 0, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0266 : BasePool := (.leaf ⟨((-7785, -1770, 6030), (-5982,
    -855, -7974), (1926, -9810, -393)), 0, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0267 : BasePool := (.node gPool8p3_pool3_part_0265
    gPool8p3_pool3_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0268 : BasePool := (.node gPool8p3_pool3_part_0264
    gPool8p3_pool3_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0269 : BasePool := (.node gPool8p3_pool3_part_0261
    gPool8p3_pool3_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0270 : BasePool := (.leaf ⟨((-6489,
    -7290, 2202), (-450, 3255, 9450), (-7602, 6030, -2439)), 0, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0271 : BasePool := (.leaf ⟨((-5481, 6090,
    -5742), (7710, 6345, -630), (3258, -4770, -8169)), 0, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0272 : BasePool := (.node gPool8p3_pool3_part_0270
    gPool8p3_pool3_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0273 : BasePool := (.leaf ⟨((-5463,
    -5250, 6534), (-8166, 1575, -5562), (1890, -8370, -5145)), 0, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0274 : BasePool := (.leaf ⟨((-9, 9870,
    -1638), (-6090, -1305, -7830), (-7938, 990, 6009)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0275 : BasePool := (.node gPool8p3_pool3_part_0273
    gPool8p3_pool3_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0276 : BasePool := (.node gPool8p3_pool3_part_0272
    gPool8p3_pool3_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0277 : BasePool := (.leaf ⟨((6327, -6390, -4386), (-4014,
    -7545, 5202), (-6630, -1530, -7335)), 0, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0278 : BasePool := (.leaf ⟨((-5145, 3510, 7830), (-7506,
    2583,
    -6090), (-4158, -9006, 1305)), 0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0279 : BasePool := (.node gPool8p3_pool3_part_0277
    gPool8p3_pool3_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0280 : BasePool := (.leaf ⟨((-1719, -2358, 9570), (8658,
    4281,
    2610), (-4710, 8730, 1305)), 0, 4, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0281 : BasePool := (.leaf ⟨((5481, -2958, 7830), (8358,
    1431,
    -5310), (450, 9450, 3255)), 0, 4, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0282 : BasePool := (.node gPool8p3_pool3_part_0280
    gPool8p3_pool3_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0283 : BasePool := (.node gPool8p3_pool3_part_0279
    gPool8p3_pool3_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0284 : BasePool := (.node gPool8p3_pool3_part_0276
    gPool8p3_pool3_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0285 : BasePool := (.node gPool8p3_pool3_part_0269
    gPool8p3_pool3_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0286 : BasePool := (.leaf ⟨((7641, 3762, -5250), (-4662,
    8841,
    -450), (4470, 2790, 8505)),
    0, 4, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0287 : BasePool := (.leaf ⟨((5577, -7686, 3150), (-8190,
    -4455, 3630), (-1386, -4602, -8775)), 0,
    4, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0288 : BasePool := (.node gPool8p3_pool3_part_0286
    gPool8p3_pool3_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0289 : BasePool := (.leaf ⟨((855, 8922, 4446), (-9330,
    -855,
    3510), (3510, -4446, 8247)), 0,
    5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0290 : BasePool := (.leaf ⟨((-9705, -90, 2430), (2430,
    -729,
    9678), (90, 9978, 729)), 0, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0291 : BasePool := (.node gPool8p3_pool3_part_0289
    gPool8p3_pool3_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0292 : BasePool := (.node gPool8p3_pool3_part_0288
    gPool8p3_pool3_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0293 : BasePool := (.leaf ⟨((-8775, 4806, -42), (3150,
    5817,
    7506), (3630, 6570, -6615)), 0, 5, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0294 : BasePool := (.leaf ⟨((5895, -2430, -7710), (-7830,
    -4089, -4698), (-2010, 8802, -4311)), 0, 6, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0295 : BasePool := (.node gPool8p3_pool3_part_0293
    gPool8p3_pool3_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0296 : BasePool := (.leaf ⟨((5415, 1386, -8298), (4770,
    7623,
    4386), (6930, -6330, 3465)), 0, 6, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0297 : BasePool := (.leaf ⟨((4045, -8240, -3980), (6560,
    5645,
    -5020), (6380, -580, 7685)), 1, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0298 : BasePool := (.node gPool8p3_pool3_part_0296
    gPool8p3_pool3_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0299 : BasePool := (.node gPool8p3_pool3_part_0295
    gPool8p3_pool3_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0300 : BasePool := (.node gPool8p3_pool3_part_0292
    gPool8p3_pool3_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0301 : BasePool := (.leaf ⟨((6085, -5180, -6020), (6020,
    7955,
    -760), (5180, -3160, 7955)),
    1, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0302 : BasePool := (.leaf ⟨((-7885, 6080, -980), (-5680,
    -7795, -2660), (-2380, -1540, 9595)), 2,
    0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0303 : BasePool := (.node gPool8p3_pool3_part_0301
    gPool8p3_pool3_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0304 : BasePool := (.leaf ⟨((3245, -6520, -6860), (280,
    7315,
    -6820), (9460, 2020, 2555)), 2,
    0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0305 : BasePool := (.leaf ⟨((-7795, 6020, -1760), (-1180,
    -4165, -9020), (-6160, -6820, 3955)), 2, 0,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0306 : BasePool := (.node gPool8p3_pool3_part_0304
    gPool8p3_pool3_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0307 : BasePool := (.node gPool8p3_pool3_part_0303
    gPool8p3_pool3_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0308 : BasePool := (.leaf ⟨((9275, -3700, -620), (2380,
    4525,
    8600), (-2900, -8120,
    5075)), 2, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0309 : BasePool := (.leaf ⟨((-1915, 20, 9820), (3380, 9395,
    640), (-9220, 3440, -1805)), 2,
    0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0310 : BasePool := (.node gPool8p3_pool3_part_0308
    gPool8p3_pool3_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0311 : BasePool := (.leaf ⟨((4795, 2980, -8260), (-5380,
    8435,
    -80), (6940, 4480, 5645)), 2,
    0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0312 : BasePool := (.leaf ⟨((725, -9880, -1400), (-5800,
    725,
    -8120), (8120, 1400, -5675)), 2, 0, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0313 : BasePool := (.node gPool8p3_pool3_part_0311
    gPool8p3_pool3_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0314 : BasePool := (.node gPool8p3_pool3_part_0310
    gPool8p3_pool3_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0315 : BasePool := (.node gPool8p3_pool3_part_0307
    gPool8p3_pool3_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0316 : BasePool := (.node gPool8p3_pool3_part_0300
    gPool8p3_pool3_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0317 : BasePool := (.node gPool8p3_pool3_part_0285
    gPool8p3_pool3_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0318 : BasePool := (.leaf ⟨((3725, -8380, 4000), (-7900,
    -5125,
    -3380), (4880, -1900, -8525)), 2, 0, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0319 : BasePool := (.leaf ⟨((-8845, -3620, 2960), (-580,
    -5435,
    -8380), (4640, -7580, 4595)), 3, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0320 : BasePool := (.node gPool8p3_pool3_part_0318
    gPool8p3_pool3_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0321 : BasePool := (.leaf ⟨((-8525, 5120, -1100), (5200,
    8525, -620), (620, -1100, -9925)), 3, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0322 : BasePool := (.leaf ⟨((-9205, 3160, -2320), (40,
    -5845,
    -8120), (-3920, -7480, 5365)), 3, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0323 : BasePool := (.node gPool8p3_pool3_part_0321
    gPool8p3_pool3_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0324 : BasePool := (.node gPool8p3_pool3_part_0320
    gPool8p3_pool3_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0325 : BasePool := (.leaf ⟨((755, -6800, -7300),
    (-8800, 2995, -3700), (4700, 6700, -5755)), 3, 0, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0326 : BasePool := (.leaf ⟨((9595, 2660, -980), (-1540,
    7795, 6080), (2380, -5680, 7885)), 3, 0, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0327 : BasePool := (.node gPool8p3_pool3_part_0325
    gPool8p3_pool3_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0328 : BasePool := (.leaf ⟨((2605, -8620, -4360),
    (-9580, -2885, -20), (-1240, 4180, -9005)), 4, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0329 : BasePool := (.leaf ⟨((-3205, 580, 9460), (2020,
    -9715, 1280), (9260, 2320, 2995)), 4, 0, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0330 : BasePool := (.node gPool8p3_pool3_part_0328
    gPool8p3_pool3_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0331 : BasePool := (.node gPool8p3_pool3_part_0327
    gPool8p3_pool3_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0332 : BasePool := (.node gPool8p3_pool3_part_0324
    gPool8p3_pool3_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0333 : BasePool := (.leaf ⟨((-9715,
    2320, 580), (2080, 9395, -2740), (-1180, -2540, -9605)), 4, 0, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0334 : BasePool := (.leaf ⟨((-1305, 4710,
    8730), (-174, 8793, -4770), (-9918, -774, -1065)), 0, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0335 : BasePool := (.node gPool8p3_pool3_part_0333
    gPool8p3_pool3_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0336 : BasePool := (.leaf ⟨((-4455,
    8910, -930), (-4374, -1257, 8910), (7818, 4374, 4455)), 0, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0337 : BasePool := (.leaf ⟨((-7305, -1890,
    6570), (-3654, -7047, -6090), (5778, -6846, 4455)), 0, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0338 : BasePool := (.node gPool8p3_pool3_part_0336
    gPool8p3_pool3_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0339 : BasePool := (.node gPool8p3_pool3_part_0335
    gPool8p3_pool3_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0340 : BasePool := (.leaf ⟨((9369, 42, 3510), (2958, -5481,
    -7830), (1890, 8370, -5145)), 0, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0341 : BasePool := (.leaf ⟨((7641,
    6138, -2010), (2862, -6009, -7470), (-5790, 5130, -6345)), 0, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0342 : BasePool := (.node gPool8p3_pool3_part_0340
    gPool8p3_pool3_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0343 : BasePool := (.leaf ⟨((9657, -174, -2610), (-2010,
    5895,
    -7830), (1674, 8082, 5655)), 0, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0344 : BasePool := (.leaf ⟨((-5481, 5742, 6090), (3258,
    8169,
    -4770), (-7710, -630, -6345)), 0, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0345 : BasePool := (.node gPool8p3_pool3_part_0343
    gPool8p3_pool3_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0346 : BasePool := (.node gPool8p3_pool3_part_0342
    gPool8p3_pool3_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0347 : BasePool := (.node gPool8p3_pool3_part_0339
    gPool8p3_pool3_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0348 : BasePool := (.node gPool8p3_pool3_part_0332
    gPool8p3_pool3_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0349 : BasePool := (.leaf ⟨((9351, 2418, 2610), (582, 6201,
    -7830), (-3510, 7470, 5655)), 0,
    1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0350 : BasePool := (.leaf ⟨((-9303, -3654, 450), (-990,
    1305,
    -9870), (3546, -9222, -1575)), 0, 1, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0351 : BasePool := (.node gPool8p3_pool3_part_0349
    gPool8p3_pool3_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0352 : BasePool := (.leaf ⟨((-5193, 7626, -3870), (-3090,
    -5895, -7470), (-7974, -2682, 5415)), 0, 1,
    22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0353 : BasePool := (.leaf ⟨((2295, -5790, -7830), (9654,
    297,
    2610), (-1278, -8154, 5655)), 0, 1, 23,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0354 : BasePool := (.node gPool8p3_pool3_part_0352
    gPool8p3_pool3_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0355 : BasePool := (.node gPool8p3_pool3_part_0351
    gPool8p3_pool3_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0356 : BasePool := (.leaf ⟨((-3879, -4122, 8250), (-8478,
    -1929, -4950), (3630, -8910,
    -2745)), 0, 1, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0357 : BasePool := (.leaf ⟨((-7929, 1470, -5922), (-6090,
    -1305, 7830), (378, 9810,
    1929)), 0, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0358 : BasePool := (.node gPool8p3_pool3_part_0356
    gPool8p3_pool3_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0359 : BasePool := (.leaf ⟨((3879, -3630, -8478), (-8250,
    2745, -4950), (4122, 8910,
    -1929)), 0, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0360 : BasePool := (.leaf ⟨((-279, -7830, -6222), (3870,
    5655,
    -7290), (9222, -2610,
    2871)), 0, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0361 : BasePool := (.node gPool8p3_pool3_part_0359
    gPool8p3_pool3_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0362 : BasePool := (.node gPool8p3_pool3_part_0358
    gPool8p3_pool3_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0363 : BasePool := (.node gPool8p3_pool3_part_0355
    gPool8p3_pool3_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0364 : BasePool := (.leaf ⟨((-2313, 9450, -2334), (-5166,
    -3225,
    -7938), (-8250, -630, 5625)), 0, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0365 : BasePool := (.leaf ⟨((-585, 1530, 9870), (-1998,
    -9705,
    1386), (9786, -1890, 873)), 0, 2, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0366 : BasePool := (.node gPool8p3_pool3_part_0364
    gPool8p3_pool3_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0367 : BasePool := (.leaf ⟨((-7143, 2790, -6426), (1026,
    9495,
    2982), (6930, 1470, -7065)), 0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0368 : BasePool := (.leaf ⟨((4599, -8370, -2982), (8550,
    3255,
    4050),
    (-2418, -4410, 8649)), 0, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0369 : BasePool := (.node gPool8p3_pool3_part_0367
    gPool8p3_pool3_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0370 : BasePool := (.node gPool8p3_pool3_part_0366
    gPool8p3_pool3_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0371 : BasePool := (.leaf ⟨((8439, 2610, 4698), (5130,
    -1305, -8490), (-1602, 9570, -2439)), 0, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0372 : BasePool := (.leaf ⟨((6615, -3630, -6570), (-42,
    -8775,
    4806), (-7506, -3150, -5817)), 0, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0373 : BasePool := (.node gPool8p3_pool3_part_0371
    gPool8p3_pool3_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0374 : BasePool := (.leaf ⟨((-9801, 2010, 18), (-930,
    -4455,
    -8910), (-1782, -8730, 4551)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0375 : BasePool := (.leaf ⟨((7785, 6030, 1770), (6282,
    -7545,
    -1926), (174, 2610, -9657)), 0, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0376 : BasePool := (.node gPool8p3_pool3_part_0374
    gPool8p3_pool3_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0377 : BasePool := (.node gPool8p3_pool3_part_0373
    gPool8p3_pool3_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0378 : BasePool := (.node gPool8p3_pool3_part_0370
    gPool8p3_pool3_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0379 : BasePool := (.node gPool8p3_pool3_part_0363
    gPool8p3_pool3_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0380 : BasePool := (.node gPool8p3_pool3_part_0348
    gPool8p3_pool3_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0381 : BasePool := (.node gPool8p3_pool3_part_0317
    gPool8p3_pool3_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0382 : BasePool := (.leaf ⟨((-3225, -630, 9450), (7182,
    6345,
    2874), (-6174, 7710, -1593)), 0, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0383 : BasePool := (.leaf ⟨((2439, 150, -9702), (3090,
    -9495,
    630), (-9198, -3150, -2361)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0384 : BasePool := (.node gPool8p3_pool3_part_0382
    gPool8p3_pool3_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0385 : BasePool := (.leaf ⟨((8841, -2790, 3762), (450,
    8505,
    5250), (-4662, -4470, 7641)), 0, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0386 : BasePool := (.leaf ⟨((5817, 3150, -7506), (4806,
    -8775,
    42), (-6570, -3630, -6615)), 0, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0387 : BasePool := (.node gPool8p3_pool3_part_0385
    gPool8p3_pool3_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0388 : BasePool := (.node gPool8p3_pool3_part_0384
    gPool8p3_pool3_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0389 : BasePool := (.leaf ⟨((-7065, 6930, 1470), (-4662,
    -2985, -8334), (-5334, -6570, 5337)), 0, 3, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0390 : BasePool := (.leaf ⟨((9495, -1470, 2790), (2982,
    7065,
    -6426), (-1026, 6930, 7143)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0391 : BasePool := (.node gPool8p3_pool3_part_0389
    gPool8p3_pool3_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0392 : BasePool := (.leaf ⟨((-7335, 1770, -6570), (498,
    -9495,
    -3114), (-6786, -2610, 6873)), 0, 3, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0393 : BasePool := (.leaf ⟨((6615, 6030, -4470), (3078,
    3255,
    8946), (6846, -7290, 297)), 0, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0394 : BasePool := (.node gPool8p3_pool3_part_0392
    gPool8p3_pool3_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0395 : BasePool := (.node gPool8p3_pool3_part_0391
    gPool8p3_pool3_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0396 : BasePool := (.node gPool8p3_pool3_part_0388
    gPool8p3_pool3_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0397 : BasePool := (.leaf ⟨((4617, -2850, -8406), (-4794,
    -8775, 342), (-7470, 3870,
    -5415)), 0, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0398 : BasePool := (.leaf ⟨((-8679, -2790, 4122), (4770,
    -2295, 8490), (-1422, 9330,
    3321)), 0, 3, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0399 : BasePool := (.node gPool8p3_pool3_part_0397
    gPool8p3_pool3_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0400 : BasePool := (.leaf ⟨((-9975, 630, -450), (-18, 5625,
    8274), (774, 8250,
    -5607)), 0, 3, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0401 : BasePool := (.leaf ⟨((1065, -8730, -4770), (-9918,
    -1305, 174), (-774, 4710,
    -8793)), 0, 3, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0402 : BasePool := (.node gPool8p3_pool3_part_0400
    gPool8p3_pool3_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0403 : BasePool := (.node gPool8p3_pool3_part_0399
    gPool8p3_pool3_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0404 : BasePool := (.leaf ⟨((-6345, 630, 7710), (7182,
    -3225,
    6174),
    (2874, 9450, 1593)), 0, 3, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0405 : BasePool := (.leaf ⟨((-5193, 7974, -3090), (3870,
    5415,
    7470), (7626,
    2682, -5895)), 0, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0406 : BasePool := (.node gPool8p3_pool3_part_0404
    gPool8p3_pool3_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0407 : BasePool := (.leaf ⟨((-7977, -4914, -3510), (3510,
    -8505, 3930),
    (-4914, 1902, 8505)), 0, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0408 : BasePool := (.leaf ⟨((-855, 2790, 9570), (-6786,
    6873,
    -2610), (-7302,
    -6714, 1305)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0409 : BasePool := (.node gPool8p3_pool3_part_0407
    gPool8p3_pool3_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0410 : BasePool := (.node gPool8p3_pool3_part_0406
    gPool8p3_pool3_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0411 : BasePool := (.node gPool8p3_pool3_part_0403
    gPool8p3_pool3_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0412 : BasePool := (.node gPool8p3_pool3_part_0396
    gPool8p3_pool3_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0413 : BasePool := (.leaf ⟨((5415, -7470, 3870),
    (-8406, -4617, 2850), (-342, -4794, -8775)), 0, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0414 : BasePool := (.leaf ⟨((-7335, 5130, -4470),
    (-4194, 1767, 8910), (5358, 8406, 855)), 0, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0415 : BasePool := (.node gPool8p3_pool3_part_0413
    gPool8p3_pool3_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0416 : BasePool := (.leaf ⟨((3255, -1890, -9270),
    (1494, 9783, -1470), (9342, -906, 3465)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0417 : BasePool := (.leaf ⟨((-5895, 2010, 7830), (174,
    -9657, 2610), (8082, 1674, 5655)), 0, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0418 : BasePool := (.node gPool8p3_pool3_part_0416
    gPool8p3_pool3_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0419 : BasePool := (.node gPool8p3_pool3_part_0415
    gPool8p3_pool3_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0420 : BasePool := (.leaf ⟨((7929, 378, -6090),
    (5922, 1929, 7830), (1470, -9810, 1305)), 0, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0421 : BasePool := (.leaf ⟨((-9225, -150, -3870), (-3714,
    3177, 8730), (1098, 9486, -2985)), 0, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0422 : BasePool := (.node gPool8p3_pool3_part_0420
    gPool8p3_pool3_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0423 : BasePool := (.leaf ⟨((-6873, -6786, 2610),
    (2790, 855, 9570), (-6714, 7302, 1305)), 0, 4, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0424 : BasePool := (.leaf ⟨((4311, -8898, -1530), (-7302,
    -2439, -6390), (5310, 3870, -7545)), 0, 4, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0425 : BasePool := (.node gPool8p3_pool3_part_0423
    gPool8p3_pool3_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0426 : BasePool := (.node gPool8p3_pool3_part_0422
    gPool8p3_pool3_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0427 : BasePool := (.node gPool8p3_pool3_part_0419
    gPool8p3_pool3_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0428 : BasePool := (.leaf ⟨((-1959,
    9162, 3510), (-162, -3609, 9330), (9810, 1770, 855)), 0, 4, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0429 : BasePool := (.leaf ⟨((6201, -2418,
    -7470), (582, -9351, 3510), (-7830, -2610, -5655)), 0, 4, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0430 : BasePool := (.node gPool8p3_pool3_part_0428
    gPool8p3_pool3_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0431 : BasePool := (.leaf ⟨((8361,
    5202, -1770), (4698, -8439, -2610), (-2850, 1350, -9495)), 0, 4, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0432 : BasePool := (.leaf ⟨((7335,
    -6630, 1530), (-4386, -6327, -6390), (5202, 4014, -7545)), 0, 4, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0433 : BasePool := (.node gPool8p3_pool3_part_0431
    gPool8p3_pool3_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0434 : BasePool := (.node gPool8p3_pool3_part_0430
    gPool8p3_pool3_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0435 : BasePool := (.leaf ⟨((-9705, -1998, 1386), (1530,
    -585,
    9870), (-1890, 9786, 873)), 0, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0436 : BasePool := (.leaf ⟨((5655, 3510, -7470), (-2610,
    9351,
    2418), (7830, 582, 6201)), 0, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0437 : BasePool := (.node gPool8p3_pool3_part_0435
    gPool8p3_pool3_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0438 : BasePool := (.leaf ⟨((1305, -4710, -8730), (9570,
    -1719, 2358), (-2610, -8658, 4281)), 0, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0439 : BasePool := (.leaf ⟨((7575, -6318, -1674), (5130,
    7335,
    -4470), (4050, 2526, 8793)), 0, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0440 : BasePool := (.node gPool8p3_pool3_part_0438
    gPool8p3_pool3_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0441 : BasePool := (.node gPool8p3_pool3_part_0437
    gPool8p3_pool3_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0442 : BasePool := (.node gPool8p3_pool3_part_0434
    gPool8p3_pool3_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0443 : BasePool := (.node gPool8p3_pool3_part_0427
    gPool8p3_pool3_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0444 : BasePool := (.node gPool8p3_pool3_part_0412
    gPool8p3_pool3_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0445 : BasePool := (.leaf ⟨((-5655, -3870, 7290), (7830,
    279,
    6222), (-2610, 9222,
    2871)), 0, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0446 : BasePool := (.leaf ⟨((6345, -2874, -7182), (7710,
    1593,
    6174), (-630, -9450, 3225)),
    0, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0447 : BasePool := (.node gPool8p3_pool3_part_0445
    gPool8p3_pool3_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0448 : BasePool := (.leaf ⟨((8505, -5250, 450), (-3930,
    -5751,
    7182), (-3510, -6282,
    -6951)), 0, 5, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0449 : BasePool := (.leaf ⟨((-9225, 2094, -3258), (-150,
    8217,
    5706), (3870, 5310,
    -7545)), 0, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0450 : BasePool := (.node gPool8p3_pool3_part_0448
    gPool8p3_pool3_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0451 : BasePool := (.node gPool8p3_pool3_part_0447
    gPool8p3_pool3_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0452 : BasePool := (.leaf ⟨((3465, 906, -9342), (-1470,
    -9783,
    -1494),
    (-9270, 1890, -3255)), 0, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0453 : BasePool := (.leaf ⟨((-9705, -1890, 1530), (-1530,
    9639, 2202),
    (-1890, 1902, -9639)), 0, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0454 : BasePool := (.node gPool8p3_pool3_part_0452
    gPool8p3_pool3_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0455 : BasePool := (.leaf ⟨((-9705, -594, 2358), (-90,
    9783,
    2094),
    (-2430, 2010, -9495)), 0, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0456 : BasePool := (.leaf ⟨((-1065, -774, 9918), (4770,
    -8793,
    -174),
    (8730, 4710, 1305)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0457 : BasePool := (.node gPool8p3_pool3_part_0455
    gPool8p3_pool3_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0458 : BasePool := (.node gPool8p3_pool3_part_0454
    gPool8p3_pool3_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0459 : BasePool := (.node gPool8p3_pool3_part_0451
    gPool8p3_pool3_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0460 : BasePool := (.leaf ⟨((-5655, 7830, -2610),
    (3870, -279, -9222), (-7290, -6222, -2871)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0461 : BasePool := (.leaf ⟨((-5655, 4698, -6786),
    (-7470, 585, 6630), (3510, 8814, 3177)), 0, 5, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0462 : BasePool := (.node gPool8p3_pool3_part_0460
    gPool8p3_pool3_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0463 : BasePool := (.leaf ⟨((8505, -1902, 4914),
    (3930, 8505, -3510), (-3510, 4914, 7977)), 0, 5, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0464 : BasePool := (.leaf ⟨((5625, -7938, -2334), (630,
    3225, -9450), (8250, 5166, 2313)), 0, 5, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0465 : BasePool := (.node gPool8p3_pool3_part_0463
    gPool8p3_pool3_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0466 : BasePool := (.node gPool8p3_pool3_part_0462
    gPool8p3_pool3_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0467 : BasePool := (.leaf ⟨((-8775, 42, 4806),
    (3630, 6615, 6570), (-3150, 7506, -5817)), 0, 5, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0468 : BasePool := (.leaf ⟨((-7305, 1890, 6570), (6570,
    4599, 5982), (-1890, 8682, -4599)), 0, 5, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0469 : BasePool := (.node gPool8p3_pool3_part_0467
    gPool8p3_pool3_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0470 : BasePool := (.leaf ⟨((-5655, 8082, -1674),
    (7830, 5895, 2010), (2610, -174, -9657)), 0, 5, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0471 : BasePool := (.leaf ⟨((-9495, -2610, -1770),
    (-1350, 8439, -5202), (2850, -4698, -8361)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0472 : BasePool := (.node gPool8p3_pool3_part_0470
    gPool8p3_pool3_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0473 : BasePool := (.node gPool8p3_pool3_part_0469
    gPool8p3_pool3_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0474 : BasePool := (.node gPool8p3_pool3_part_0466
    gPool8p3_pool3_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0475 : BasePool := (.node gPool8p3_pool3_part_0459
    gPool8p3_pool3_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0476 : BasePool := (.leaf ⟨((-7335, -2754, 6222), (1530,
    8247,
    5454), (-6630, 4950, -5625)), 0, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0477 : BasePool := (.leaf ⟨((-9495, 1770, -2610), (2850,
    8361,
    -4698), (1350, -5202, -8439)), 0, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0478 : BasePool := (.node gPool8p3_pool3_part_0476
    gPool8p3_pool3_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0479 : BasePool := (.leaf ⟨((2295, 1278, -9654), (7830,
    5655,
    2610), (5790, -8154, 297)), 0, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0480 : BasePool := (.leaf ⟨((-7335, -2526, 6318), (4470,
    -8793, 1674), (5130, 4050, 7575)), 0, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0481 : BasePool := (.node gPool8p3_pool3_part_0479
    gPool8p3_pool3_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0482 : BasePool := (.node gPool8p3_pool3_part_0478
    gPool8p3_pool3_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0483 : BasePool := (.leaf ⟨((-9705, -2358, 594), (-2430,
    9495,
    -2010), (-90, -2094, -9783)), 0, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0484 : BasePool := (.leaf ⟨((7065, -5334, 4662), (1470,
    -5337,
    -8334), (6930, 6570, -2985)), 0, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0485 : BasePool := (.node gPool8p3_pool3_part_0483
    gPool8p3_pool3_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0486 : BasePool := (.leaf ⟨((3465, -9342, 906), (9270,
    3255,
    -1890), (1470, 1494, 9783)), 0, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0487 : BasePool := (.leaf ⟨((-9705, 1530, -1890), (1890,
    9639,
    -1902), (1530, -2202, -9639)), 0, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0488 : BasePool := (.node gPool8p3_pool3_part_0486
    gPool8p3_pool3_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0489 : BasePool := (.node gPool8p3_pool3_part_0485
    gPool8p3_pool3_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0490 : BasePool := (.node gPool8p3_pool3_part_0482
    gPool8p3_pool3_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0491 : BasePool := (.leaf ⟨((-7785, -2202, 5886), (-3630,
    9225, -1350), (-5130, -3186,
    -7977)), 0, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0492 : BasePool := (.leaf ⟨((8505, 3930, 3510), (5250,
    -5751,
    -6282), (-450, 7182,
    -6951)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0493 : BasePool := (.node gPool8p3_pool3_part_0491
    gPool8p3_pool3_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0494 : BasePool := (.leaf ⟨((5655, -3510, -7470), (2610,
    9351,
    -2418), (7830,
    -582, 6201)), 0, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0495 : BasePool := (.leaf ⟨((4455, -8730, -2010), (-8910,
    -4551, 18), (-930, 1782,
    -9801)), 0, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0496 : BasePool := (.node gPool8p3_pool3_part_0494
    gPool8p3_pool3_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0497 : BasePool := (.node gPool8p3_pool3_part_0493
    gPool8p3_pool3_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0498 : BasePool := (.leaf ⟨((9495, -1026, -2982), (-2790,
    -7143, -6426),
    (-1470, 6930, -7065)), 0, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0499 : BasePool := (.leaf ⟨((3255, -7290, -6030), (-450,
    -6489, 7602),
    (-9450, -2202, -2439)), 0, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0500 : BasePool := (.node gPool8p3_pool3_part_0498
    gPool8p3_pool3_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0501 : BasePool := (.leaf ⟨((7575, 6318, -1674), (-5130,
    7335,
    4470), (4050, -2526, 8793)), 0, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0502 : BasePool := (.leaf ⟨((7785, 6282, 174), (6030,
    -7545,
    2610),
    (1770, -1926, -9657)), 0, 6, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0503 : BasePool := (.node gPool8p3_pool3_part_0501
    gPool8p3_pool3_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0504 : BasePool := (.node gPool8p3_pool3_part_0500
    gPool8p3_pool3_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0505 : BasePool := (.node gPool8p3_pool3_part_0497
    gPool8p3_pool3_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0506 : BasePool := (.node gPool8p3_pool3_part_0490
    gPool8p3_pool3_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0507 : BasePool := (.node gPool8p3_pool3_part_0475
    gPool8p3_pool3_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0508 : BasePool := (.node gPool8p3_pool3_part_0444
    gPool8p3_pool3_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0509 : BasePool := (.node gPool8p3_pool3_part_0381
    gPool8p3_pool3_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p3_pool3_part_0510 : BasePool := (.node gPool8p3_pool3_part_0254
    gPool8p3_pool3_part_0509)

/-- Generated certificate root. -/
noncomputable def pool3 : BasePool := gPool8p3_pool3_part_0510

theorem pool3_ok : poolValid 23 29 dirs23 dirs29 pool3 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
