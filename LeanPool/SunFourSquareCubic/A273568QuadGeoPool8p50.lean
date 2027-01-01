/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool8p50 case. -/
noncomputable abbrev gPool8p50_pool50_part_0000 : BasePool := (.leaf ⟨((2245, 812, 9716), (-2660,
    -9541, 1412), (9380, -2900, -1925)), 4, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0001 : BasePool := (.leaf ⟨((755, -1520, -9860), (6800,
    -7157,
    1624), (-7300, -6824, 493)), 4, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0002 : BasePool := (.node gPool8p50_pool50_part_0000
    gPool8p50_pool50_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0003 : BasePool := (.leaf ⟨((5125, 596, -8572), (5380,
    -8005,
    2660), (-6700, -5972, -4421)), 4, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0004 : BasePool := (.leaf ⟨((-5995, 400, -8000), (-6640,
    -5837,
    4684), (-4480, 8116, 3763)), 4, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0005 : BasePool := (.node gPool8p50_pool50_part_0003
    gPool8p50_pool50_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0006 : BasePool := (.node gPool8p50_pool50_part_0002
    gPool8p50_pool50_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0007 : BasePool := (.leaf ⟨((5435, -5492, -6356),
    (7580, 6469, 892), (3620, -5300, 7675)), 4, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0008 : BasePool := (.leaf ⟨((-8845, -1616, -4388),
    (-2320, -6635, 7120), (-4060, 7312, 5491)), 4, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0009 : BasePool := (.node gPool8p50_pool50_part_0007
    gPool8p50_pool50_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0010 : BasePool := (.leaf ⟨((6835, -5104,
    5228), (7280, 5365, -4280), (-620, 6728, 7379)), 4, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0011 : BasePool := (.leaf ⟨((-5125, -8324, -2132),
    (-5620, 5125, -6500), (6500, -2132, -7301)), 4, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0012 : BasePool := (.node gPool8p50_pool50_part_0010
    gPool8p50_pool50_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0013 : BasePool := (.node gPool8p50_pool50_part_0009
    gPool8p50_pool50_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0014 : BasePool := (.node gPool8p50_pool50_part_0006
    gPool8p50_pool50_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0015 : BasePool := (.leaf ⟨((-3725, 3392, -8644), (-4000,
    7819, 4792), (8380, 5240, -1555)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0016 : BasePool := (.leaf ⟨((-6955, -7160, -680), (1960,
    -2797, 9404), (-6920, 6404, 3347)), 4, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0017 : BasePool := (.node gPool8p50_pool50_part_0015
    gPool8p50_pool50_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0018 : BasePool := (.leaf ⟨((4885, -5536, 6752), (8480,
    1165, -5180), (2080, 8252, 5261)), 4, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0019 : BasePool := (.leaf ⟨((-6805, -2864, -6752), (5680,
    -7885, -2380), (-4640, -5452, 6989)), 4, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0020 : BasePool := (.node gPool8p50_pool50_part_0018
    gPool8p50_pool50_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0021 : BasePool := (.node gPool8p50_pool50_part_0017
    gPool8p50_pool50_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0022 : BasePool := (.leaf ⟨((1915, 5348, -8236), (-20,
    -8389, -5452), (-9820, 1060, -1595)), 4, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0023 : BasePool := (.leaf ⟨((4165, -8092, -4156), (2380,
    5381, -8092), (8780, 2380, 4165)), 4, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0024 : BasePool := (.node gPool8p50_pool50_part_0022
    gPool8p50_pool50_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0025 : BasePool := (.leaf ⟨((6955, -1960, 6920), (-7160,
    -2797, 6404), (680, -9404, -3347)), 4, 5, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0026 : BasePool := (.leaf ⟨((7435, 5624, 3632), (-6520,
    7315, 2020), (-1520, -3868, 9101)), 4, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0027 : BasePool := (.node gPool8p50_pool50_part_0025
    gPool8p50_pool50_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0028 : BasePool := (.node gPool8p50_pool50_part_0024
    gPool8p50_pool50_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0029 : BasePool := (.node gPool8p50_pool50_part_0021
    gPool8p50_pool50_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0030 : BasePool := (.node gPool8p50_pool50_part_0014
    gPool8p50_pool50_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0031 : BasePool := (.leaf ⟨((-3595, 6040, 7120), (8680,
    4973, 164), (-3440, 6236, -7027)),
    4, 5, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0032 : BasePool := (.leaf ⟨((9395, 2080, 2740), (-640,
    -6773, 7336), (3380, -7064, -6227)), 4, 5,
    24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0033 : BasePool := (.node gPool8p50_pool50_part_0031
    gPool8p50_pool50_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0034 : BasePool := (.leaf ⟨((-4595, 2660, 8480), (-7580,
    -6157, -2176), (4640, -7424, 4843)), 4,
    5, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0035 : BasePool := (.leaf ⟨((3245, -7400, -5900), (4760,
    6667, -5744), (8180, -944, 5683)), 4, 5, 24,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0036 : BasePool := (.node gPool8p50_pool50_part_0034
    gPool8p50_pool50_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0037 : BasePool := (.node gPool8p50_pool50_part_0033
    gPool8p50_pool50_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0038 : BasePool := (.leaf ⟨((8045, -2660, 5320), (-2660,
    -9613, -784), (5320, -784, -8437)),
    4, 5, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0039 : BasePool := (.leaf ⟨((4595, -4640, -7580), (8480,
    4843, 2176), (2660, -7424, 6157)), 4, 6,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0040 : BasePool := (.node gPool8p50_pool50_part_0038
    gPool8p50_pool50_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0041 : BasePool := (.leaf ⟨((8635, 3668, 3476), (2780,
    2299,
    -9332), (-4220, 9020, 965)), 4, 6, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0042 : BasePool := (.leaf ⟨((-3955, -4004, 8272), (6820,
    -7315, -280), (6160, 5528, 5621)), 4, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0043 : BasePool := (.node gPool8p50_pool50_part_0041
    gPool8p50_pool50_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0044 : BasePool := (.node gPool8p50_pool50_part_0040
    gPool8p50_pool50_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0045 : BasePool := (.node gPool8p50_pool50_part_0037
    gPool8p50_pool50_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0046 : BasePool := (.leaf ⟨((8075, 3352, 4864), (-5800,
    6061, 5452), (-1120, -7220, 6835)),
    4, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0047 : BasePool := (.leaf ⟨((3245, -2600, 9100), (-8840,
    2603, 3896), (-3380, -9304, -1453)), 4, 6,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0048 : BasePool := (.node gPool8p50_pool50_part_0046
    gPool8p50_pool50_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0049 : BasePool := (.leaf ⟨((9205, 1136, 3752), (-3920,
    2765, 8780), (-40, -9548, 2989)), 4, 6,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0050 : BasePool := (.leaf ⟨((5965, -2176, -7732), (3520,
    9365, 80), (7220, -2768, 6349)), 4, 6, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0051 : BasePool := (.node gPool8p50_pool50_part_0049
    gPool8p50_pool50_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0052 : BasePool := (.node gPool8p50_pool50_part_0048
    gPool8p50_pool50_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0053 : BasePool := (.leaf ⟨((8635, -2548, 4364), (-4220,
    -8389, 3452), (2780, -4820,
    -8315)), 4, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0054 : BasePool := (.leaf ⟨((-5675, 3752, -7336), (-1400,
    8339, 5348), (8120, 4060,
    -4205)), 4, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0055 : BasePool := (.node gPool8p50_pool50_part_0053
    gPool8p50_pool50_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0056 : BasePool := (.leaf ⟨((5365, 944, -8392), (2320,
    9395,
    2540), (8120, -3308,
    4819)), 4, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0057 : BasePool := (.leaf ⟨((5645, -6656, -4892), (-4480,
    -7445, 4960), (-6940, -608,
    -7181)), 4, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0058 : BasePool := (.node gPool8p50_pool50_part_0056
    gPool8p50_pool50_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0059 : BasePool := (.node gPool8p50_pool50_part_0055
    gPool8p50_pool50_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0060 : BasePool := (.node gPool8p50_pool50_part_0052
    gPool8p50_pool50_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0061 : BasePool := (.node gPool8p50_pool50_part_0045
    gPool8p50_pool50_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0062 : BasePool := (.node gPool8p50_pool50_part_0030
    gPool8p50_pool50_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0063 : BasePool := (.leaf ⟨((1525, -5608, 8144),
    (-8600, -4819, -1708), (4880, -6740, -5555)), 4, 6, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0064 : BasePool := (.leaf ⟨((5845, 4088, 7016), (40,
    -8659, 5012), (8120, -2900, -5075)), 4, 6, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0065 : BasePool := (.node gPool8p50_pool50_part_0063
    gPool8p50_pool50_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0066 : BasePool := (.leaf ⟨((-1805, -5884, -7888),
    (5380, 6125, -5800), (8240, -5288, 2059)), 4, 6, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0067 : BasePool := (.leaf ⟨((245, -8120, -5840), (9800,
    1363, -1484), (2000, -5684, 7987)), 4, 6, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0068 : BasePool := (.node gPool8p50_pool50_part_0066
    gPool8p50_pool50_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0069 : BasePool := (.node gPool8p50_pool50_part_0065
    gPool8p50_pool50_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0070 : BasePool := (.leaf ⟨((1305, 9570, 2610),
    (-9918, 1305, 174), (-174, -2610, 9657)), 0, 3, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0071 : BasePool := (.leaf ⟨((5365, 8120, 2320), (8120,
    -4205, -4060), (-2320, 4060, -8845)), 3, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0072 : BasePool := (.node gPool8p50_pool50_part_0070
    gPool8p50_pool50_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0073 : BasePool := (.leaf ⟨((-725, 5800, 8120),
    (-8120, -5075, 2900), (5800, -6380, 5075)), 2, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0074 : BasePool := (.leaf ⟨((-1495, -2990, -9430),
    (230, -9545, 2990), (-9890, 230, 1495)), 3, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0075 : BasePool := (.node gPool8p50_pool50_part_0073
    gPool8p50_pool50_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0076 : BasePool := (.node gPool8p50_pool50_part_0072
    gPool8p50_pool50_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0077 : BasePool := (.node gPool8p50_pool50_part_0069
    gPool8p50_pool50_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0078 : BasePool := (.leaf ⟨((8855,
    -1610, -4370), (2530, 9545, 1610), (3910, -2530, 8855)), 4, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0079 : BasePool := (.leaf ⟨((1363, -5684,
    -8120), (-5684, -7163, 4060), (-8120, 4060, -4205)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0080 : BasePool := (.node gPool8p50_pool50_part_0078
    gPool8p50_pool50_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0081 : BasePool := (.leaf ⟨((3451,
    2900, 8932), (-8468, 5075, 1624), (-4060, -8120, 4205)), 3, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0082 : BasePool := (.leaf ⟨((-5075, -5800,
    -6380), (-7192, 6931, -580), (4756, 4292, -7685)), 3, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0083 : BasePool := (.node gPool8p50_pool50_part_0081
    gPool8p50_pool50_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0084 : BasePool := (.node gPool8p50_pool50_part_0080
    gPool8p50_pool50_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0085 : BasePool := (.leaf ⟨((1495, 5750, -8050), (-230,
    -8119, -5842), (-9890, 1058, -1081)), 4, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0086 : BasePool := (.leaf ⟨((1595, 6380, 7540), (7540,
    4147,
    -5104), (-6380, 6496, -4147)), 2, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0087 : BasePool := (.node gPool8p50_pool50_part_0085
    gPool8p50_pool50_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0088 : BasePool := (.leaf ⟨((1495, 9338, -3266), (-230,
    3335, 9430), (9890, -1334, 713)), 3, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0089 : BasePool := (.leaf ⟨((-3335,
    9338, 1334), (230, 1495, -9890), (-9430, -3266, -713)), 4, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0090 : BasePool := (.node gPool8p50_pool50_part_0088
    gPool8p50_pool50_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0091 : BasePool := (.node gPool8p50_pool50_part_0087
    gPool8p50_pool50_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0092 : BasePool := (.node gPool8p50_pool50_part_0084
    gPool8p50_pool50_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0093 : BasePool := (.node gPool8p50_pool50_part_0077
    gPool8p50_pool50_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0094 : BasePool := (.leaf ⟨((-2185, -6026, -7682),
    (-7130,
    -4393, 5474), (-6670, 6670, -3335)), 4, 6, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0095 : BasePool := (.leaf ⟨((-1495, 2990, 9430), (-230,
    -9545, 2990), (9890, 230, 1495)), 2, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0096 : BasePool := (.node gPool8p50_pool50_part_0094
    gPool8p50_pool50_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0097 : BasePool := (.leaf ⟨((725, -232, -9976), (5800,
    8149,
    232), (8120, -5800, 725)), 1, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0098 : BasePool := (.leaf ⟨((-4025, 4370, -8050), (8878,
    4025, -2254), (2254, -8050, -5497)), 4, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0099 : BasePool := (.node gPool8p50_pool50_part_0097
    gPool8p50_pool50_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0100 : BasePool := (.node gPool8p50_pool50_part_0096
    gPool8p50_pool50_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0101 : BasePool := (.leaf ⟨((1495, -9338, 3266), (230,
    3335,
    9430), (-9890, -1334, 713)), 2, 5, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0102 : BasePool := (.leaf ⟨((7337, 6670, 1334), (5566,
    -7015, 4462), (3910, -2530, -8855)), 3, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0103 : BasePool := (.node gPool8p50_pool50_part_0101
    gPool8p50_pool50_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0104 : BasePool := (.leaf ⟨((-1495, -9890, 230), (-8050,
    1081, -5842), (5750, -1058, -8119)), 3, 5, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0105 : BasePool := (.leaf ⟨((-855, -3510, -9330), (4470,
    -8505, 2790), (-8910, -3930, 2295)), 0, 0, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0106 : BasePool := (.node gPool8p50_pool50_part_0104
    gPool8p50_pool50_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0107 : BasePool := (.node gPool8p50_pool50_part_0103
    gPool8p50_pool50_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0108 : BasePool := (.node gPool8p50_pool50_part_0100
    gPool8p50_pool50_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0109 : BasePool := (.leaf ⟨((-3255, -4410, 8370), (9270,
    -3255, 1890), (1890, 8370,
    5145)), 0, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0110 : BasePool := (.leaf ⟨((-6395, 4180, 6460), (4180,
    -5165, 7480), (6460, 7480, 1555)),
    1, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0111 : BasePool := (.node gPool8p50_pool50_part_0109
    gPool8p50_pool50_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0112 : BasePool := (.leaf ⟨((2555, 1340, -9580), (4060,
    8845, 2320), (8780, -4480, 1715)),
    1, 0, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0113 : BasePool := (.leaf ⟨((-3475, -4700, -8120),
    (-9380,
    1925, 2900), (200, 8620, -5075)), 4, 0,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0114 : BasePool := (.node gPool8p50_pool50_part_0112
    gPool8p50_pool50_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0115 : BasePool := (.node gPool8p50_pool50_part_0111
    gPool8p50_pool50_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0116 : BasePool := (.leaf ⟨((1305, -990, -9870), (-7830,
    6009, -1638), (6090, 7938, 9)),
    0, 5, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0117 : BasePool := (.leaf ⟨((-7545, -1530, -6390), (5310,
    4311, -7302), (3870, -8898, -2439)), 0,
    5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0118 : BasePool := (.node gPool8p50_pool50_part_0116
    gPool8p50_pool50_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0119 : BasePool := (.leaf ⟨((-855, 7974, 5982), (-9810,
    393,
    -1926), (-1770, -6030, 7785)),
    0, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0120 : BasePool := (.leaf ⟨((6615, 42, 7506), (3630,
    -8775,
    -3150), (6570, 4806, -5817)), 0, 5,
    24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0121 : BasePool := (.node gPool8p50_pool50_part_0119
    gPool8p50_pool50_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0122 : BasePool := (.node gPool8p50_pool50_part_0118
    gPool8p50_pool50_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0123 : BasePool := (.node gPool8p50_pool50_part_0115
    gPool8p50_pool50_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0124 : BasePool := (.node gPool8p50_pool50_part_0108
    gPool8p50_pool50_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0125 : BasePool := (.node gPool8p50_pool50_part_0093
    gPool8p50_pool50_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0126 : BasePool := (.node gPool8p50_pool50_part_0062
    gPool8p50_pool50_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0127 : BasePool := (.leaf ⟨((-1305, -5130, -8490), (6090,
    6345, -4770), (7830, -5790, 2295)), 0, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0128 : BasePool := (.leaf ⟨((-6615, -4470, -6030),
    (-6570,
    7335, 1770), (3630, 5130, -7785)), 0, 0, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0129 : BasePool := (.node gPool8p50_pool50_part_0127
    gPool8p50_pool50_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0130 : BasePool := (.leaf ⟨((2295, -5790, -7830),
    (-4770, 6345, -6090), (8490, 5130, -1305)), 0, 0, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0131 : BasePool := (.leaf ⟨((585, -1530, -9870),
    (-6630, 7335, -1530), (7470, 6630, -585)), 0, 0, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0132 : BasePool := (.node gPool8p50_pool50_part_0130
    gPool8p50_pool50_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0133 : BasePool := (.node gPool8p50_pool50_part_0129
    gPool8p50_pool50_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0134 : BasePool := (.leaf ⟨((2555,
    -2020, -9460), (6820, 7315, 280), (6860, -6520, 3245)), 1, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0135 : BasePool := (.leaf ⟨((3245, 4760,
    8180), (-9160, -595, 3980), (2380, -8780, 4165)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0136 : BasePool := (.node gPool8p50_pool50_part_0134
    gPool8p50_pool50_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0137 : BasePool := (.leaf ⟨((1675, 1120,
    -9800), (5600, 8075, 1880), (8120, -5800, 725)), 1, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0138 : BasePool := (.leaf ⟨((-8555, -4960, -1520),
    (-4640, 6005, 6520), (-2320, 6280, -7435)), 3, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0139 : BasePool := (.node gPool8p50_pool50_part_0137
    gPool8p50_pool50_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0140 : BasePool := (.node gPool8p50_pool50_part_0136
    gPool8p50_pool50_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0141 : BasePool := (.node gPool8p50_pool50_part_0133
    gPool8p50_pool50_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0142 : BasePool := (.leaf ⟨((9351, -2610, -2418), (3510,
    5655, 7470), (-582, -7830, 6201)), 0, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0143 : BasePool := (.leaf ⟨((-2439, -3090, -9198), (150,
    -9495, 3150), (-9702, 630, 2361)), 0, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0144 : BasePool := (.node gPool8p50_pool50_part_0142
    gPool8p50_pool50_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0145 : BasePool := (.leaf ⟨((4743, 4410, 7626), (7074,
    3255,
    -6282), (-5250, 8370, -1575)), 0, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0146 : BasePool := (.leaf ⟨((855,
    4470, 8910), (-5358, -7335, 4194), (8406, -5130, 1767)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0147 : BasePool := (.node gPool8p50_pool50_part_0145
    gPool8p50_pool50_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0148 : BasePool := (.node gPool8p50_pool50_part_0144
    gPool8p50_pool50_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0149 : BasePool := (.leaf ⟨((-3255, -8370, -4410), (6282,
    1575, -7626), (7074, -5250, 4743)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0150 : BasePool := (.leaf ⟨((-8169, 5742, -630), (-3258,
    -5481, -7710), (-4770, -6090, 6345)), 0, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0151 : BasePool := (.node gPool8p50_pool50_part_0149
    gPool8p50_pool50_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0152 : BasePool := (.leaf ⟨((6327, -4386, -6390), (-6630,
    -7335, -1530), (-4014, 5202, -7545)), 0, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0153 : BasePool := (.leaf ⟨((-7545, -2610, -6030),
    (-6570,
    2871, 6978), (-90, 9222, -3879)), 0, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0154 : BasePool := (.node gPool8p50_pool50_part_0152
    gPool8p50_pool50_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0155 : BasePool := (.node gPool8p50_pool50_part_0151
    gPool8p50_pool50_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0156 : BasePool := (.node gPool8p50_pool50_part_0148
    gPool8p50_pool50_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0157 : BasePool := (.node gPool8p50_pool50_part_0141
    gPool8p50_pool50_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0158 : BasePool := (.leaf ⟨((6615, -42, -7506), (-3630,
    -8775, -3150), (-6570, 4806,
    -5817)), 0, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0159 : BasePool := (.leaf ⟨((3255, 5310, 7830), (-9450,
    1431, 2958), (450, -8358, 5481)),
    0, 5, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0160 : BasePool := (.node gPool8p50_pool50_part_0158
    gPool8p50_pool50_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0161 : BasePool := (.leaf ⟨((3255, 9450, -450), (-6030,
    2439, 7602), (7290, -2202, 6489)),
    0, 5, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0162 : BasePool := (.leaf ⟨((-2295, 2202, 9486), (-9330,
    2295, -2790), (-2790, -9486, 1527)), 0,
    5, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0163 : BasePool := (.node gPool8p50_pool50_part_0161
    gPool8p50_pool50_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0164 : BasePool := (.node gPool8p50_pool50_part_0160
    gPool8p50_pool50_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0165 : BasePool := (.leaf ⟨((-9495, -2610, 1770), (-1350,
    8439, 5202), (-2850, 4698,
    -8361)), 0, 5, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0166 : BasePool := (.leaf ⟨((5895, -7470, -3090), (-6570,
    -2199, -7218), (4710, 6282,
    -6201)), 0, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0167 : BasePool := (.node gPool8p50_pool50_part_0165
    gPool8p50_pool50_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0168 : BasePool := (.leaf ⟨((-1305, 9222, 3654), (9870,
    1575, -450), (-990, 3546,
    -9303)), 0, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0169 : BasePool := (.leaf ⟨((-825, 9918, 1026), (-5130,
    -1305, 8490), (8550, 174, 5193)),
    0, 6, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0170 : BasePool := (.node gPool8p50_pool50_part_0168
    gPool8p50_pool50_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0171 : BasePool := (.node gPool8p50_pool50_part_0167
    gPool8p50_pool50_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0172 : BasePool := (.node gPool8p50_pool50_part_0164
    gPool8p50_pool50_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0173 : BasePool := (.leaf ⟨((5655, 7470, -3510), (7830,
    -6201, -582),
    (-2610, -2418, -9351)), 0, 6, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0174 : BasePool := (.leaf ⟨((-1305, 5130, 8490), (-6090,
    6345, -4770),
    (-7830, -5790, 2295)), 0, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0175 : BasePool := (.node gPool8p50_pool50_part_0173
    gPool8p50_pool50_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0176 : BasePool := (.leaf ⟨((-965, -4220, -9020), (5380,
    7405,
    -4040), (8380, -5240, 1555)), 1, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0177 : BasePool := (.leaf ⟨((755, -9040, 4220), (-1760,
    4045, 8980),
    (-9820, -1420, -1285)), 1, 0, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0178 : BasePool := (.node gPool8p50_pool50_part_0176
    gPool8p50_pool50_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0179 : BasePool := (.node gPool8p50_pool50_part_0175
    gPool8p50_pool50_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0180 : BasePool := (.leaf ⟨((-4795, 7340, 4820), (-140,
    -5555, 8320), (8780, 3920, 2765)), 1, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0181 : BasePool := (.leaf ⟨((-8075, -5600, -1880),
    (-1120,
    -1675, 9800), (-5800, 8120, 725)), 1, 0, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0182 : BasePool := (.node gPool8p50_pool50_part_0180
    gPool8p50_pool50_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0183 : BasePool := (.leaf ⟨((3595, 8680, 3440), (-9320,
    3115, 1880), (560, -3880, 9205)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0184 : BasePool := (.leaf ⟨((5435, 7580, -3620), (8380,
    -4595,
    2960), (580, -4640, -8845)), 2, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0185 : BasePool := (.node gPool8p50_pool50_part_0183
    gPool8p50_pool50_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0186 : BasePool := (.node gPool8p50_pool50_part_0182
    gPool8p50_pool50_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0187 : BasePool := (.node gPool8p50_pool50_part_0179
    gPool8p50_pool50_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0188 : BasePool := (.node gPool8p50_pool50_part_0172
    gPool8p50_pool50_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0189 : BasePool := (.node gPool8p50_pool50_part_0157
    gPool8p50_pool50_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0190 : BasePool := (.leaf ⟨((-3475, 4700, -8120), (9380,
    1925, -2900), (200, -8620, -5075)), 2, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0191 : BasePool := (.leaf ⟨((-2005, 200, -9800), (9800,
    245,
    -2000), (200, -10000, -245)), 2, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0192 : BasePool := (.node gPool8p50_pool50_part_0190
    gPool8p50_pool50_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0193 : BasePool := (.leaf ⟨((-5365, 8120, 2320), (-7480,
    -5845, 3160), (3920, -40, 9205)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0194 : BasePool := (.leaf ⟨((3725, -7900, -4880), (8380,
    5125, -1900), (4000, -3380, 8525)), 2, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0195 : BasePool := (.node gPool8p50_pool50_part_0193
    gPool8p50_pool50_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0196 : BasePool := (.node gPool8p50_pool50_part_0192
    gPool8p50_pool50_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0197 : BasePool := (.leaf ⟨((-4885, 8480, 2080), (2080,
    3445, -9160), (-8480, -4040, -3445)), 2, 0, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0198 : BasePool := (.leaf ⟨((-1805, -3440, -9220), (-640,
    9395, -3380), (9820, -20, -1915)), 2, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0199 : BasePool := (.node gPool8p50_pool50_part_0197
    gPool8p50_pool50_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0200 : BasePool := (.leaf ⟨((-955, 7580, 6460), (-9820,
    365,
    -1880), (-1660, -6520, 7405)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0201 : BasePool := (.leaf ⟨((3205, 8620, -3940), (7220,
    -4915, -4880), (-6140, -1280, -7795)), 2, 0, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0202 : BasePool := (.node gPool8p50_pool50_part_0200
    gPool8p50_pool50_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0203 : BasePool := (.node gPool8p50_pool50_part_0199
    gPool8p50_pool50_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0204 : BasePool := (.node gPool8p50_pool50_part_0196
    gPool8p50_pool50_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0205 : BasePool := (.leaf ⟨((1805, 640, -9820), (3440,
    -9395, 20), (-9220, -3380, -1915)),
    3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0206 : BasePool := (.leaf ⟨((-365, -6280, 7780), (-9320,
    -2605, -2540), (3620, -7340, -5755)), 3,
    0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0207 : BasePool := (.node gPool8p50_pool50_part_0205
    gPool8p50_pool50_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0208 : BasePool := (.leaf ⟨((5675, -1400, 8120), (-8120,
    725, 5800), (-1400, -9880, -725)), 3,
    0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0209 : BasePool := (.leaf ⟨((205, -9940, -1120), (-6860,
    -955, 7220), (-7280, 620, -6835)), 4, 0, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0210 : BasePool := (.node gPool8p50_pool50_part_0208
    gPool8p50_pool50_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0211 : BasePool := (.node gPool8p50_pool50_part_0207
    gPool8p50_pool50_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0212 : BasePool := (.leaf ⟨((3245, -4760, -8180), (9160,
    -595, 3980), (-2380, -8780, 4165)),
    4, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0213 : BasePool := (.leaf ⟨((5995, -400, 8000), (400,
    9995,
    200), (-8000, 200, 6005)), 4, 0, 13,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0214 : BasePool := (.node gPool8p50_pool50_part_0212
    gPool8p50_pool50_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0215 : BasePool := (.leaf ⟨((-8725, -4880, 400), (400,
    -1525, -9880), (4880, -8600, 1525)), 4, 0,
    14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0216 : BasePool := (.leaf ⟨((2555, -1340, 9580), (-4060,
    8845, 2320), (-8780, -4480, 1715)), 4, 0, 17,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0217 : BasePool := (.node gPool8p50_pool50_part_0215
    gPool8p50_pool50_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0218 : BasePool := (.node gPool8p50_pool50_part_0214
    gPool8p50_pool50_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0219 : BasePool := (.node gPool8p50_pool50_part_0211
    gPool8p50_pool50_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0220 : BasePool := (.node gPool8p50_pool50_part_0204
    gPool8p50_pool50_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0221 : BasePool := (.leaf ⟨((755, 9040, -4220), (1760,
    4045,
    8980), (9820,
    -1420, -1285)), 4, 0, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0222 : BasePool := (.leaf ⟨((5435, -7580, -3620), (-8380,
    -4595, -2960), (580,
    4640, -8845)), 4, 0, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0223 : BasePool := (.node gPool8p50_pool50_part_0221
    gPool8p50_pool50_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0224 : BasePool := (.leaf ⟨((-8679, 2790, 4122), (-4770,
    -2295, -8490),
    (-1422, -9330, 3321)), 0, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0225 : BasePool := (.leaf ⟨((1257, 8910, 4374), (-4374,
    4455, -7818),
    (-8910, -930, 4455)), 0, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0226 : BasePool := (.node gPool8p50_pool50_part_0224
    gPool8p50_pool50_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0227 : BasePool := (.node gPool8p50_pool50_part_0223
    gPool8p50_pool50_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0228 : BasePool := (.leaf ⟨((2985, 3870, -8730), (9414,
    -2727, 2010), (-1602, -8814, -4455)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0229 : BasePool := (.leaf ⟨((1065, -7470, -6570), (-9846,
    153,
    -1770), (1422, 6654, -7335)), 0, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0230 : BasePool := (.node gPool8p50_pool50_part_0228
    gPool8p50_pool50_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0231 : BasePool := (.leaf ⟨((-7623, 3714, 5310), (-6090,
    -1305, -7830), (-2214, -9198, 3255)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0232 : BasePool := (.leaf ⟨((4887, -66, 8730), (8490,
    -2295,
    -4770), (2034, 9738, -1065)), 0, 4, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0233 : BasePool := (.node gPool8p50_pool50_part_0231
    gPool8p50_pool50_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0234 : BasePool := (.node gPool8p50_pool50_part_0230
    gPool8p50_pool50_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0235 : BasePool := (.node gPool8p50_pool50_part_0227
    gPool8p50_pool50_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0236 : BasePool := (.leaf ⟨((-5625, -8250,
    630), (8274, -5607, 450), (-18, 774, 9975)), 0, 4, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0237 : BasePool := (.leaf ⟨((7785, 1926, -5982),
    (-6030, -393, -7974), (-1770, 9810, 855)), 0, 5, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0238 : BasePool := (.node gPool8p50_pool50_part_0236
    gPool8p50_pool50_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0239 : BasePool := (.leaf ⟨((-5655, -2610,
    -7830), (3510, -9351, 582), (-7470, -2418, 6201)), 0, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0240 : BasePool := (.leaf ⟨((-7545, 2610,
    6030), (6570, 2871, 6978), (90, 9222, -3879)), 0, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0241 : BasePool := (.node gPool8p50_pool50_part_0239
    gPool8p50_pool50_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0242 : BasePool := (.node gPool8p50_pool50_part_0238
    gPool8p50_pool50_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0243 : BasePool := (.leaf ⟨((-7305,
    -2430, -6390), (-6390, 5751, 5118), (2430, 7818, -5751)), 0, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0244 : BasePool := (.leaf ⟨((-1305,
    -174, 9918), (8490, -5193, 1026), (5130, 8550, 825)), 0, 5, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0245 : BasePool := (.node gPool8p50_pool50_part_0243
    gPool8p50_pool50_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0246 : BasePool := (.leaf ⟨((-7305,
    2430, 6390), (6390, 5751, 5118), (-2430, 7818, -5751)), 0, 5, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0247 : BasePool := (.leaf ⟨((-2985, -4662,
    -8334), (6930, -7065, 1470), (-6570, -5334, 5337)), 0, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0248 : BasePool := (.node gPool8p50_pool50_part_0246
    gPool8p50_pool50_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0249 : BasePool := (.node gPool8p50_pool50_part_0245
    gPool8p50_pool50_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0250 : BasePool := (.node gPool8p50_pool50_part_0242
    gPool8p50_pool50_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0251 : BasePool := (.node gPool8p50_pool50_part_0235
    gPool8p50_pool50_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0252 : BasePool := (.node gPool8p50_pool50_part_0220
    gPool8p50_pool50_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0253 : BasePool := (.node gPool8p50_pool50_part_0189
    gPool8p50_pool50_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0254 : BasePool := (.node gPool8p50_pool50_part_0126
    gPool8p50_pool50_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0255 : BasePool := (.leaf ⟨((-2985, 4662, 8334), (-6930,
    -7065, 1470), (6570, -5334,
    5337)), 0, 6, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0256 : BasePool := (.leaf ⟨((-5909, -8000, -1088), (1088,
    -2125, 9716), (-8000, 5620,
    2125)), 1, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0257 : BasePool := (.node gPool8p50_pool50_part_0255
    gPool8p50_pool50_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0258 : BasePool := (.leaf ⟨((-4843, 4640, 7424), (8480,
    4595, 2660), (-2176, 7580,
    -6157)), 1, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0259 : BasePool := (.leaf ⟨((4795, 5380, 6940), (8396,
    -5125, -1828), (2572, 6700,
    -6971)), 1, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0260 : BasePool := (.node gPool8p50_pool50_part_0258
    gPool8p50_pool50_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0261 : BasePool := (.node gPool8p50_pool50_part_0257
    gPool8p50_pool50_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0262 : BasePool := (.leaf ⟨((-4597, 7280, 5096), (-7280,
    205, -6860),
    (-5096, -6860, 5203)), 1, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0263 : BasePool := (.leaf ⟨((3373, -9320, -1364), (7960,
    3595, -4880),
    (5036, 560, 8627)), 1, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0264 : BasePool := (.node gPool8p50_pool50_part_0262
    gPool8p50_pool50_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0265 : BasePool := (.leaf ⟨((-4045, 6380, 6560), (-4204,
    5075, -7528),
    (-8128, -5800, 629)), 1, 3, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0266 : BasePool := (.leaf ⟨((5075, 2900, 8120), (6508,
    -7469, -1400), (5656,
    5992, -5675)), 1, 4, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0267 : BasePool := (.node gPool8p50_pool50_part_0265
    gPool8p50_pool50_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0268 : BasePool := (.node gPool8p50_pool50_part_0264
    gPool8p50_pool50_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0269 : BasePool := (.node gPool8p50_pool50_part_0261
    gPool8p50_pool50_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0270 : BasePool := (.leaf ⟨((-5683, 5744, 5900), (944,
    -6667, 7400), (8180, 4760, 3245)), 1, 4, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0271 : BasePool := (.leaf ⟨((-1555, 9860, 680), (-6460,
    -493,
    -7624), (-7480, -1624, 6443)), 1, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0272 : BasePool := (.node gPool8p50_pool50_part_0270
    gPool8p50_pool50_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0273 : BasePool := (.leaf ⟨((-6005, -7736, -2048), (6520,
    -3245, -6860), (4640, -5452, 6989)), 1, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0274 : BasePool := (.leaf ⟨((4915, -4148, -7664), (7220,
    -2989, 6248), (-4880, -8600, 1525)), 1, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0275 : BasePool := (.node gPool8p50_pool50_part_0273
    gPool8p50_pool50_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0276 : BasePool := (.node gPool8p50_pool50_part_0272
    gPool8p50_pool50_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0277 : BasePool := (.leaf ⟨((9395, -2080,
    -2740), (640, -6773, 7336), (-3380, -7064, -6227)), 1, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0278 : BasePool := (.leaf ⟨((-6005, -2432,
    7624), (-4960, -6349, -5932), (6280, -7340, 2605)), 1, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0279 : BasePool := (.node gPool8p50_pool50_part_0277
    gPool8p50_pool50_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0280 : BasePool := (.leaf ⟨((5845,
    -8120, 40), (-1960, -1363, 9716), (-7880, -5684, -2387)), 1, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0281 : BasePool := (.leaf ⟨((3475, 8632,
    3676), (200, 3851, -9232), (-9380, 3280, 1165)), 1, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0282 : BasePool := (.node gPool8p50_pool50_part_0280
    gPool8p50_pool50_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0283 : BasePool := (.node gPool8p50_pool50_part_0279
    gPool8p50_pool50_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0284 : BasePool := (.node gPool8p50_pool50_part_0276
    gPool8p50_pool50_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0285 : BasePool := (.node gPool8p50_pool50_part_0269
    gPool8p50_pool50_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0286 : BasePool := (.leaf ⟨((-7795, -6244, -592), (5020,
    -5645, -6560), (3760, -5408, 7531)), 1, 5, 20,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0287 : BasePool := (.leaf ⟨((-4045, -9076, -1168),
    (-3980,
    595, 9160), (-8240, 4168, -3851)), 1, 5, 24,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0288 : BasePool := (.node gPool8p50_pool50_part_0286
    gPool8p50_pool50_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0289 : BasePool := (.leaf ⟨((8635, -3668, -3476), (-2780,
    2299, -9332), (4220, 9020, 965)), 1, 6, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0290 : BasePool := (.leaf ⟨((8635, 2548, -4364), (4220,
    -8389, 3452), (-2780, -4820, -8315)), 1, 6, 9,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0291 : BasePool := (.node gPool8p50_pool50_part_0289
    gPool8p50_pool50_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0292 : BasePool := (.node gPool8p50_pool50_part_0288
    gPool8p50_pool50_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0293 : BasePool := (.leaf ⟨((5435, 6356, 5492), (-3620,
    7675, -5300), (-7580, 892, 6469)),
    1, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0294 : BasePool := (.leaf ⟨((5965, 2176, 7732), (-3520,
    9365, 80), (-7220, -2768, 6349)), 1, 6, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0295 : BasePool := (.node gPool8p50_pool50_part_0293
    gPool8p50_pool50_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0296 : BasePool := (.leaf ⟨((9205, -1136, -3752), (3920,
    2765, 8780), (40, -9548, 2989)), 1, 6, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0297 : BasePool := (.leaf ⟨((-3245, 9100, -2600), (-7540,
    -4147, -5104), (-5720, 304, 8203)), 1, 6, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0298 : BasePool := (.node gPool8p50_pool50_part_0296
    gPool8p50_pool50_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0299 : BasePool := (.node gPool8p50_pool50_part_0295
    gPool8p50_pool50_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0300 : BasePool := (.node gPool8p50_pool50_part_0292
    gPool8p50_pool50_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0301 : BasePool := (.leaf ⟨((-3245, -7400, -5900), (6520,
    2773, -7064), (6860,
    -6136, 3923)), 1, 6, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0302 : BasePool := (.leaf ⟨((-7685, 5452, 3364), (-5020,
    -1861, -8452), (-3980,
    -8180, 4165)), 1, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0303 : BasePool := (.node gPool8p50_pool50_part_0301
    gPool8p50_pool50_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0304 : BasePool := (.leaf ⟨((6395, 2660, 7220), (-4180,
    9083, 356), (-6460,
    -3244, 6917)), 1, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0305 : BasePool := (.leaf ⟨((3205, -7220, -6140), (2020,
    6853, -7004), (9260, 1004,
    3653)), 1, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0306 : BasePool := (.node gPool8p50_pool50_part_0304
    gPool8p50_pool50_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0307 : BasePool := (.node gPool8p50_pool50_part_0303
    gPool8p50_pool50_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0308 : BasePool := (.leaf ⟨((-4595, -836, 8848), (-8380,
    3725, -4000),
    (-2960, -9248, -2411)), 1, 6, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0309 : BasePool := (.leaf ⟨((6317, -7756, -200), (4556,
    3917, -8000),
    (6280, 4960, 6005)), 2, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0310 : BasePool := (.node gPool8p50_pool50_part_0308
    gPool8p50_pool50_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0311 : BasePool := (.leaf ⟨((757, 4624, 8840), (-4624,
    -7693, 4420),
    (8840, -4420, 1555)), 2, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0312 : BasePool := (.leaf ⟨((1477, 7564, 6380), (836,
    -6523,
    7540), (9860,
    -580, -1595)), 2, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0313 : BasePool := (.node gPool8p50_pool50_part_0311
    gPool8p50_pool50_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0314 : BasePool := (.node gPool8p50_pool50_part_0310
    gPool8p50_pool50_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0315 : BasePool := (.node gPool8p50_pool50_part_0307
    gPool8p50_pool50_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0316 : BasePool := (.node gPool8p50_pool50_part_0300
    gPool8p50_pool50_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0317 : BasePool := (.node gPool8p50_pool50_part_0285
    gPool8p50_pool50_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0318 : BasePool := (.leaf ⟨((2771, 9272,
    -2540), (1880, -3115, -9320), (-9428, 2104, -2605)), 2, 4, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0319 : BasePool := (.leaf ⟨((1595, -1060,
    9820), (-5452, -8389, -20), (8236, -5348, -1915)), 2, 4, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0320 : BasePool := (.node gPool8p50_pool50_part_0318
    gPool8p50_pool50_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0321 : BasePool := (.leaf ⟨((-8243,
    -3476, -4480), (-5524, 6707, 4960), (1280, 6560, -7445)), 2, 4, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0322 : BasePool := (.leaf ⟨((-6443,
    1624, -7480), (-7624, -493, 6460), (680, 9860, 1555)), 2, 4, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0323 : BasePool := (.node gPool8p50_pool50_part_0321
    gPool8p50_pool50_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0324 : BasePool := (.node gPool8p50_pool50_part_0320
    gPool8p50_pool50_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0325 : BasePool := (.leaf ⟨((5995, 400, 8000), (6160,
    6157,
    -4924), (-5120, 7876, 3443)), 2, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0326 : BasePool := (.leaf ⟨((8315,
    5564, 52), (3380, -5125, 7900), (4420, -6548, -6139)), 2, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0327 : BasePool := (.node gPool8p50_pool50_part_0325
    gPool8p50_pool50_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0328 : BasePool := (.leaf ⟨((5845,
    6520, -4840), (3160, 3667, 8756), (7480, -6644, 83)), 2, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0329 : BasePool := (.leaf ⟨((8725, 4144,
    -2608), (4880, -7795, 3940), (-400, -4708, -8819)), 2, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0330 : BasePool := (.node gPool8p50_pool50_part_0328
    gPool8p50_pool50_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0331 : BasePool := (.node gPool8p50_pool50_part_0327
    gPool8p50_pool50_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0332 : BasePool := (.node gPool8p50_pool50_part_0324
    gPool8p50_pool50_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0333 : BasePool := (.leaf ⟨((8845, -3248, -3364), (-2960,
    -9461, 1352), (-3620, -200, -9325)), 2, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0334 : BasePool := (.leaf ⟨((-8525, -4532, 2624), (-1100,
    6451, 7568), (-5120, 6160, -5995)), 2, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0335 : BasePool := (.node gPool8p50_pool50_part_0333
    gPool8p50_pool50_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0336 : BasePool := (.leaf ⟨((-5683, -8180, 944), (5900,
    -3245, 7400), (-5744, 4760, 6667)), 3, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0337 : BasePool := (.leaf ⟨((6707, -20, 7424), (-2540,
    9395,
    2320), (-6976, -3440, 6293)), 3, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0338 : BasePool := (.node gPool8p50_pool50_part_0336
    gPool8p50_pool50_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0339 : BasePool := (.node gPool8p50_pool50_part_0335
    gPool8p50_pool50_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0340 : BasePool := (.leaf ⟨((8939, 4480, -352), (-4352,
    8435, -3164), (-1120, 2980, 9485)), 3, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0341 : BasePool := (.leaf ⟨((7163, -5684, -4060), (6916,
    6587, 2980), (980, -4940, 8645)), 3, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0342 : BasePool := (.node gPool8p50_pool50_part_0340
    gPool8p50_pool50_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0343 : BasePool := (.leaf ⟨((-7685, -5020, -3980), (5452,
    -1861, -8180), (3364, -8452, 4165)), 3, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0344 : BasePool := (.leaf ⟨((-1453, 9304, 3380), (3896,
    -2603, 8840), (9100, 2600, -3245)), 3, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0345 : BasePool := (.node gPool8p50_pool50_part_0343
    gPool8p50_pool50_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0346 : BasePool := (.node gPool8p50_pool50_part_0342
    gPool8p50_pool50_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0347 : BasePool := (.node gPool8p50_pool50_part_0339
    gPool8p50_pool50_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0348 : BasePool := (.node gPool8p50_pool50_part_0332
    gPool8p50_pool50_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0349 : BasePool := (.leaf ⟨((7163, 6916, 980), (5684,
    -6587,
    4940), (4060, -2980,
    -8645)), 3, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0350 : BasePool := (.leaf ⟨((-7675, -5300, 3620), (-5852,
    3461, -7340), (2636, -7748,
    -5755)), 3, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0351 : BasePool := (.node gPool8p50_pool50_part_0349
    gPool8p50_pool50_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0352 : BasePool := (.leaf ⟨((2995, -9460, -1280), (-7412,
    -1459, -6560), (6016,
    2912, -7445)), 3, 4, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0353 : BasePool := (.leaf ⟨((8555, -4640, -2320), (-4192,
    -8819, 2180), (-3056,
    -892, -9485)), 3, 4, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0354 : BasePool := (.node gPool8p50_pool50_part_0352
    gPool8p50_pool50_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0355 : BasePool := (.node gPool8p50_pool50_part_0351
    gPool8p50_pool50_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0356 : BasePool := (.leaf ⟨((-3373, -5036, -7960),
    (-1364,
    8627,
    -4880), (9320, -560, -3595)), 3, 4, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0357 : BasePool := (.leaf ⟨((-2605, -3560, -8980),
    (-5288,
    8309,
    -1760), (8084, 4288, -4045)), 3, 4, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0358 : BasePool := (.node gPool8p50_pool50_part_0356
    gPool8p50_pool50_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0359 : BasePool := (.leaf ⟨((3475, 1112, 9316), (-200,
    9941,
    -1112), (-9380, 200, 3475)), 3, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0360 : BasePool := (.leaf ⟨((5075, -8468, -1624), (-7700,
    -5299,
    3568), (-3880, -560, -9205)), 3, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0361 : BasePool := (.node gPool8p50_pool50_part_0359
    gPool8p50_pool50_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0362 : BasePool := (.node gPool8p50_pool50_part_0358
    gPool8p50_pool50_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0363 : BasePool := (.node gPool8p50_pool50_part_0355
    gPool8p50_pool50_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0364 : BasePool := (.leaf ⟨((-3955, -1760,
    9020), (1760, 9493, 2624), (-9020, 2624, -3443)), 3, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0365 : BasePool := (.leaf ⟨((5165, 1144, 8492),
    (7480, 4235, -5120), (-4180, 8992, 1331)), 3, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0366 : BasePool := (.node gPool8p50_pool50_part_0364
    gPool8p50_pool50_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0367 : BasePool := (.leaf ⟨((9395, 2740, -2080),
    (3380, -6227, 7064), (640, -7336, -6773)), 3, 5, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0368 : BasePool := (.leaf ⟨((4795, -2980, 8260), (8780,
    1477, -4564), (140, 9436, 3323)), 3, 5, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0369 : BasePool := (.node gPool8p50_pool50_part_0367
    gPool8p50_pool50_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0370 : BasePool := (.node gPool8p50_pool50_part_0366
    gPool8p50_pool50_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0371 : BasePool := (.leaf ⟨((245, 7480, 6640),
    (-9656, -1555, 2108), (2608, -6460, 7181)), 4, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0372 : BasePool := (.leaf ⟨((-2411, 2960, 9248),
    (-8848, -4595, -836), (4000, -8380, 3725)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0373 : BasePool := (.node gPool8p50_pool50_part_0371
    gPool8p50_pool50_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0374 : BasePool := (.leaf ⟨((4235, 4480,
    -7880), (9056, -1715, 3892), (392, -8780, -4781)), 4, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0375 : BasePool := (.leaf ⟨((-8173, 1240,
    -5636), (-280, -9845, -1760), (-5764, -1280, 8077)), 4, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0376 : BasePool := (.node gPool8p50_pool50_part_0374
    gPool8p50_pool50_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0377 : BasePool := (.node gPool8p50_pool50_part_0373
    gPool8p50_pool50_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0378 : BasePool := (.node gPool8p50_pool50_part_0370
    gPool8p50_pool50_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0379 : BasePool := (.node gPool8p50_pool50_part_0363
    gPool8p50_pool50_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0380 : BasePool := (.node gPool8p50_pool50_part_0348
    gPool8p50_pool50_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0381 : BasePool := (.node gPool8p50_pool50_part_0317
    gPool8p50_pool50_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0382 : BasePool := (.leaf ⟨((-5555, 3920, 7340), (-5104,
    5365, -6728), (-6572, -7480,
    -979)), 4, 3, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0383 : BasePool := (.leaf ⟨((-955, -7220, -6860), (-7580,
    4997, -4204), (6460, 4796,
    -5947)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0384 : BasePool := (.node gPool8p50_pool50_part_0382
    gPool8p50_pool50_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0385 : BasePool := (.leaf ⟨((2995, -4528, -8404), (-8240,
    3221, -4672), (4820,
    8320, -2765)), 4, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0386 : BasePool := (.leaf ⟨((8005, 1100, 5900), (4420,
    5573,
    -7036), (-4060, 8236,
    3973)), 4, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0387 : BasePool := (.node gPool8p50_pool50_part_0385
    gPool8p50_pool50_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0388 : BasePool := (.node gPool8p50_pool50_part_0384
    gPool8p50_pool50_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0389 : BasePool := (.leaf ⟨((-2765, 1136, 9548), (-3920,
    -9205, -40),
    (8780, -3752, 2989)), 4, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0390 : BasePool := (.leaf ⟨((-1285, -2012, -9716),
    (-1420,
    -9659, 2188),
    (-9820, 1660, 955)), 4, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0391 : BasePool := (.node gPool8p50_pool50_part_0389
    gPool8p50_pool50_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0392 : BasePool := (.leaf ⟨((3475, -8632, -3676), (-200,
    3851,
    -9232), (9380, 3280, 1165)), 4, 5, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0393 : BasePool := (.leaf ⟨((-6005, 2432, -7624), (4960,
    -6349,
    -5932), (-6280, -7340, 2605)), 4, 5, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0394 : BasePool := (.node gPool8p50_pool50_part_0392
    gPool8p50_pool50_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0395 : BasePool := (.node gPool8p50_pool50_part_0391
    gPool8p50_pool50_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0396 : BasePool := (.node gPool8p50_pool50_part_0388
    gPool8p50_pool50_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0397 : BasePool := (.leaf ⟨((-2005, 9352,
    -2936), (-6040, -3539, -7148), (-7720, 340, 6355)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0398 : BasePool := (.leaf ⟨((-5995, 6640,
    4480), (-400, -5837, 8116), (8000, 4684, 3763)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0399 : BasePool := (.node gPool8p50_pool50_part_0397
    gPool8p50_pool50_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0400 : BasePool := (.leaf ⟨((-725, -6712,
    -7384), (5800, 5741, -5788), (8120, -4700, 3475)), 4, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0401 : BasePool := (.leaf ⟨((5485, -7708,
    -3256), (-7780, -6131, 1408), (-3080, 1760, -9355)), 4, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0402 : BasePool := (.node gPool8p50_pool50_part_0400
    gPool8p50_pool50_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0403 : BasePool := (.node gPool8p50_pool50_part_0399
    gPool8p50_pool50_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0404 : BasePool := (.leaf ⟨((-1595, -8236, -5452), (580,
    5435, -8380), (9860, -1652, -389)), 4, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0405 : BasePool := (.leaf ⟨((3205, 7220, 6140), (-2020,
    6853, -7004), (-9260, 1004, 3653)), 4, 6, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0406 : BasePool := (.node gPool8p50_pool50_part_0404
    gPool8p50_pool50_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0407 : BasePool := (.leaf ⟨((6395, -2660, -7220), (4180,
    9083, 356), (6460, -3244, 6917)), 4, 6, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0408 : BasePool := (.leaf ⟨((7245, 0, -6900), (-5520,
    -6003,
    -5796), (-4140, 8004, -4347)), 0, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0409 : BasePool := (.node gPool8p50_pool50_part_0407
    gPool8p50_pool50_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0410 : BasePool := (.node gPool8p50_pool50_part_0406
    gPool8p50_pool50_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0411 : BasePool := (.node gPool8p50_pool50_part_0403
    gPool8p50_pool50_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0412 : BasePool := (.node gPool8p50_pool50_part_0396
    gPool8p50_pool50_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0413 : BasePool := (.leaf ⟨((7685, 4756, -4292), (6380,
    -5075, 5800), (580, -7192, -6931)),
    4, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0414 : BasePool := (.leaf ⟨((-725, -5800, -8120), (8120,
    -5075, 2900), (-5800, -6380, 5075)), 3, 0,
    23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0415 : BasePool := (.node gPool8p50_pool50_part_0413
    gPool8p50_pool50_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0416 : BasePool := (.leaf ⟨((7685, -4756, 4292), (-6380,
    -5075, 5800), (-580, -7192, -6931)), 1,
    5, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0417 : BasePool := (.leaf ⟨((7335, 1530, 6630), (-6630,
    -585, 7470), (1530, -9870, 585)), 0, 0, 21,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0418 : BasePool := (.node gPool8p50_pool50_part_0416
    gPool8p50_pool50_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0419 : BasePool := (.node gPool8p50_pool50_part_0415
    gPool8p50_pool50_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0420 : BasePool := (.leaf ⟨((7335, -1530, -6630), (6630,
    -585, 7470), (-1530, -9870, 585)),
    0, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0421 : BasePool := (.leaf ⟨((1555, -260, 9880), (-8060,
    5755, 1420), (-5720, -8180, 685)), 1, 0,
    9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0422 : BasePool := (.node gPool8p50_pool50_part_0420
    gPool8p50_pool50_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0423 : BasePool := (.leaf ⟨((7545, 6282, 1926), (6030,
    -7785, 1770), (2610, -174, -9657)), 0, 5,
    24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0424 : BasePool := (.leaf ⟨((1305, 7830, -6090), (-8490,
    -2295, -4770), (-5130, 5790, 6345)), 0, 0, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0425 : BasePool := (.node gPool8p50_pool50_part_0423
    gPool8p50_pool50_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0426 : BasePool := (.node gPool8p50_pool50_part_0422
    gPool8p50_pool50_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0427 : BasePool := (.node gPool8p50_pool50_part_0419
    gPool8p50_pool50_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0428 : BasePool := (.leaf ⟨((755, -1520, -9860), (9920,
    1165, 580), (1060, -9820,
    1595)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0429 : BasePool := (.leaf ⟨((8555, -4880, -1760), (2320,
    6635, -7120), (4640, 5680, 6805)),
    4, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0430 : BasePool := (.node gPool8p50_pool50_part_0428
    gPool8p50_pool50_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0431 : BasePool := (.leaf ⟨((1575, 6282, 7626), (-8370,
    -3255, 4410), (5250, -7074,
    4743)), 0, 5, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0432 : BasePool := (.leaf ⟨((5655, -7470, 3510), (-7830,
    -6201, -582), (2610, -2418,
    -9351)), 0, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0433 : BasePool := (.node gPool8p50_pool50_part_0431
    gPool8p50_pool50_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0434 : BasePool := (.node gPool8p50_pool50_part_0430
    gPool8p50_pool50_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0435 : BasePool := (.leaf ⟨((855, -8406, 5358), (8910,
    -1767, -4194),
    (4470, 5130, 7335)), 0, 6, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0436 : BasePool := (.leaf ⟨((-3245, -8840, -3380),
    (-2600,
    -2603, 9304),
    (-9100, 3896, -1453)), 1, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0437 : BasePool := (.node gPool8p50_pool50_part_0435
    gPool8p50_pool50_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0438 : BasePool := (.leaf ⟨((1165, 7108, 6944), (580,
    6931,
    -7192),
    (-9920, 1240, 395)), 2, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0439 : BasePool := (.leaf ⟨((2125, -9296, -3028), (7120,
    3595, -6040), (6700,
    -872, 7379)), 2, 5, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0440 : BasePool := (.node gPool8p50_pool50_part_0438
    gPool8p50_pool50_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0441 : BasePool := (.node gPool8p50_pool50_part_0437
    gPool8p50_pool50_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0442 : BasePool := (.node gPool8p50_pool50_part_0434
    gPool8p50_pool50_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0443 : BasePool := (.node gPool8p50_pool50_part_0427
    gPool8p50_pool50_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0444 : BasePool := (.node gPool8p50_pool50_part_0412
    gPool8p50_pool50_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0445 : BasePool := (.leaf ⟨((9395, -2740,
    2080), (-3380, -6227, 7064), (-640, -7336, -6773)), 2, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0446 : BasePool := (.leaf ⟨((-365, -7396,
    -6728), (7580, -4595, 4640), (-6520, -4928, 5771)), 3, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0447 : BasePool := (.node gPool8p50_pool50_part_0445
    gPool8p50_pool50_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0448 : BasePool := (.leaf ⟨((2125, 9296,
    3028), (-7120, 3595, -6040), (-6700, -872, 7379)), 3, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0449 : BasePool := (.leaf ⟨((-4165, 3364,
    8452), (3980, -7685, 5020), (8180, 5452, 1861)), 4, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0450 : BasePool := (.node gPool8p50_pool50_part_0448
    gPool8p50_pool50_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0451 : BasePool := (.node gPool8p50_pool50_part_0447
    gPool8p50_pool50_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0452 : BasePool := (.leaf ⟨((3445,
    -9208, 1856), (9160, 3731, 1508), (-2080, 1180, 9715)), 4, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0453 : BasePool := (.leaf ⟨((-2185, -7130,
    6670), (2530, -7015, -6670), (9430, 230, 3335)), 4, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0454 : BasePool := (.node gPool8p50_pool50_part_0452
    gPool8p50_pool50_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0455 : BasePool := (.leaf ⟨((5075, 5800,
    6380), (8120, -725, -5800), (-2900, 8120, -5075)), 3, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0456 : BasePool := (.leaf ⟨((5365, -8120, -2320),
    (-8120, -4205, -4060), (2320, 4060, -8845)), 2, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0457 : BasePool := (.node gPool8p50_pool50_part_0455
    gPool8p50_pool50_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0458 : BasePool := (.node gPool8p50_pool50_part_0454
    gPool8p50_pool50_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0459 : BasePool := (.node gPool8p50_pool50_part_0451
    gPool8p50_pool50_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0460 : BasePool := (.leaf ⟨((2185, -9706, -1058), (-9430,
    -1817, -2806), (2530, 1610, -9545)), 3, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0461 : BasePool := (.leaf ⟨((-1065, 9054, 4122), (-6570,
    -3753, 6546), (7470, -2010, 6345)), 0, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0462 : BasePool := (.node gPool8p50_pool50_part_0460
    gPool8p50_pool50_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0463 : BasePool := (.leaf ⟨((6615, -7506, 42), (6570,
    5817,
    4806), (-3630, -3150, 8775)), 0, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0464 : BasePool := (.leaf ⟨((4885,
    5536, -6752), (-8480, 1165, -5180), (-2080, 8252, 5261)), 1, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0465 : BasePool := (.node gPool8p50_pool50_part_0463
    gPool8p50_pool50_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0466 : BasePool := (.node gPool8p50_pool50_part_0462
    gPool8p50_pool50_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0467 : BasePool := (.leaf ⟨((7675, -2204, 6028), (6380,
    1595, -7540), (700, 9628, 2629)), 1, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0468 : BasePool := (.leaf ⟨((8555, -4640, -2320), (-1760,
    1613, -9716), (4880, 8716, 563)), 3, 5, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0469 : BasePool := (.node gPool8p50_pool50_part_0467
    gPool8p50_pool50_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0470 : BasePool := (.leaf ⟨((-5755, 3700, 7300), (-260,
    8837, -4684), (-8180, -2884, -4987)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0471 : BasePool := (.leaf ⟨((-8645, 1460, 4820), (2180,
    -7547, 6196), (4540, 6404, 6203)), 4, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0472 : BasePool := (.node gPool8p50_pool50_part_0470
    gPool8p50_pool50_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0473 : BasePool := (.node gPool8p50_pool50_part_0469
    gPool8p50_pool50_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0474 : BasePool := (.node gPool8p50_pool50_part_0466
    gPool8p50_pool50_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0475 : BasePool := (.node gPool8p50_pool50_part_0459
    gPool8p50_pool50_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0476 : BasePool := (.leaf ⟨((1305, -3654, -9222), (6090,
    -7047, 3654), (-7830, -6090,
    1305)), 0, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0477 : BasePool := (.leaf ⟨((1305, 3654, 9222), (-6090,
    -7047, 3654), (7830, -6090, 1305)),
    0, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0478 : BasePool := (.node gPool8p50_pool50_part_0476
    gPool8p50_pool50_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0479 : BasePool := (.leaf ⟨((-4147, -5104, 7540), (-6496,
    -4147, -6380), (6380, -7540,
    -1595)), 2, 4, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0480 : BasePool := (.leaf ⟨((-1495, 9890, -230), (8050,
    1081, -5842), (-5750, -1058,
    -8119)), 2, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0481 : BasePool := (.node gPool8p50_pool50_part_0479
    gPool8p50_pool50_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0482 : BasePool := (.node gPool8p50_pool50_part_0478
    gPool8p50_pool50_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0483 : BasePool := (.leaf ⟨((-4025, -3818, -8326), (7130,
    -7015, -230),
    (-5750, -6026, 5543)), 2, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0484 : BasePool := (.leaf ⟨((7751, 1610, -6118), (1610,
    8855, 4370), (6118,
    -4370, 6601)), 1, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0485 : BasePool := (.node gPool8p50_pool50_part_0483
    gPool8p50_pool50_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0486 : BasePool := (.leaf ⟨((-1495, 6118, 7774), (-9430,
    1495, -2990),
    (-2990, -7774, 5543)), 4, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0487 : BasePool := (.leaf ⟨((3255, -7290, -6030), (7830,
    5655, -2610),
    (5310, -3870, 7545)), 0, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0488 : BasePool := (.node gPool8p50_pool50_part_0486
    gPool8p50_pool50_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0489 : BasePool := (.node gPool8p50_pool50_part_0485
    gPool8p50_pool50_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0490 : BasePool := (.node gPool8p50_pool50_part_0482
    gPool8p50_pool50_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0491 : BasePool := (.leaf ⟨((-2185, 7130, 6670),
    (-6026, 4393, -6670), (-7682, -5474, 3335)), 2, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0492 : BasePool := (.leaf ⟨((4025, -8050, -4370),
    (9154, 3703, 1610), (322, -4646, 8855)), 2, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0493 : BasePool := (.node gPool8p50_pool50_part_0491
    gPool8p50_pool50_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0494 : BasePool := (.leaf ⟨((-7785, 5886, 2202),
    (5130, 7977, -3186), (-3630, -1350, -9225)), 0, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0495 : BasePool := (.leaf ⟨((-7785, 5130, 3630),
    (1770, 7335, -6570), (-6030, -4470, -6615)), 0, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0496 : BasePool := (.node gPool8p50_pool50_part_0494
    gPool8p50_pool50_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0497 : BasePool := (.node gPool8p50_pool50_part_0493
    gPool8p50_pool50_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0498 : BasePool := (.leaf ⟨((3255,
    7290, 6030), (-7830, 5655, -2610), (-5310, -3870, 7545)), 0, 0, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0499 : BasePool := (.leaf ⟨((-4595, 3280,
    8260), (8480, -1165, 5180), (2660, 9380, -2245)), 1, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0500 : BasePool := (.node gPool8p50_pool50_part_0498
    gPool8p50_pool50_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0501 : BasePool := (.leaf ⟨((2605,
    -4280, -8660), (-6920, -7085, 1420), (-6740, 5620, -4805)), 1, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0502 : BasePool := (.leaf ⟨((-7675,
    700, 6380), (-5380, -6125, -5800), (3500, -7880, 5075)), 3, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0503 : BasePool := (.node gPool8p50_pool50_part_0501
    gPool8p50_pool50_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0504 : BasePool := (.node gPool8p50_pool50_part_0500
    gPool8p50_pool50_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0505 : BasePool := (.node gPool8p50_pool50_part_0497
    gPool8p50_pool50_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0506 : BasePool := (.node gPool8p50_pool50_part_0490
    gPool8p50_pool50_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0507 : BasePool := (.node gPool8p50_pool50_part_0475
    gPool8p50_pool50_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0508 : BasePool := (.node gPool8p50_pool50_part_0444
    gPool8p50_pool50_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0509 : BasePool := (.node gPool8p50_pool50_part_0381
    gPool8p50_pool50_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p50_pool50_part_0510 : BasePool := (.node gPool8p50_pool50_part_0254
    gPool8p50_pool50_part_0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool8p50_pool50_part_0510

theorem pool50_ok : poolValid 23 29 dirs23 dirs29 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
