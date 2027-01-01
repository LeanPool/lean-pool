/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p12 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool12` for the quad geo pool8p12 case. -/
noncomputable abbrev gPool8p12_pool12_part_0000 : BasePool := (.leaf ⟨((-4885, -2080, -8480), (8480,
    -3445, -4040), (-2080, -9160, 3445)), 2, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0001 : BasePool := (.leaf ⟨((2005, 7960, 5720), (-6040,
    -3595, 7120), (7720, -4880, 4085)), 2, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0002 : BasePool := (.node gPool8p12_pool12_part_0000
    gPool8p12_pool12_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0003 : BasePool := (.leaf ⟨((6615, 4470, 6030),
    (-1038, 8505, -5166), (-7434, 2790, 6087)), 0, 3, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0004 : BasePool := (.leaf ⟨((-3335, 6670, 6670),
    (6670, -3335, 6670), (6670, 6670, -3335)), 1, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0005 : BasePool := (.node gPool8p12_pool12_part_0003
    gPool8p12_pool12_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0006 : BasePool := (.node gPool8p12_pool12_part_0002
    gPool8p12_pool12_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0007 : BasePool := (.leaf ⟨((1495, 9890,
    -230), (9430, -1495, -2990), (-2990, 230, -9545)), 3, 0, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0008 : BasePool := (.leaf ⟨((1305, 7830, 6090),
    (-6090, 5481, -5742), (-7830, -2958, 5481)), 0, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0009 : BasePool := (.node gPool8p12_pool12_part_0007
    gPool8p12_pool12_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0010 : BasePool := (.leaf ⟨((-8763, 4140,
    2484), (4140, 3795, 8280), (2484, 8280, -5037)), 0, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0011 : BasePool := (.leaf ⟨((-7659, -3312, 5520),
    (-5520, -1035, -8280), (3312, -9384, -1035)), 0, 1, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0012 : BasePool := (.node gPool8p12_pool12_part_0010
    gPool8p12_pool12_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0013 : BasePool := (.node gPool8p12_pool12_part_0009
    gPool8p12_pool12_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0014 : BasePool := (.node gPool8p12_pool12_part_0006
    gPool8p12_pool12_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0015 : BasePool := (.leaf ⟨((69, 4140, 9108), (-9108,
    3795,
    -1656), (-4140, -8280, 3795)), 0, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0016 : BasePool := (.leaf ⟨((-1035, 9936, -552), (-5520,
    -1035, -8280), (-8280, -552, 5589)), 0, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0017 : BasePool := (.node gPool8p12_pool12_part_0015
    gPool8p12_pool12_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0018 : BasePool := (.leaf ⟨((3795, 9108, -1656), (-4140,
    69,
    -9108), (-8280, 4140, 3795)), 0, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0019 : BasePool := (.leaf ⟨((4205, 8932, 1624), (-4060,
    3451, -8468), (-8120, 2900, 5075)), 4, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0020 : BasePool := (.node gPool8p12_pool12_part_0018
    gPool8p12_pool12_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0021 : BasePool := (.node gPool8p12_pool12_part_0017
    gPool8p12_pool12_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0022 : BasePool := (.leaf ⟨((1595, 9860, 580), (-9628,
    1421,
    2320), (2204, -928, 9715)), 2, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0023 : BasePool := (.leaf ⟨((4843, -7424, 4640), (7424,
    6293, 2320), (-4640, 2320, 8555)), 2, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0024 : BasePool := (.node gPool8p12_pool12_part_0022
    gPool8p12_pool12_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0025 : BasePool := (.leaf ⟨((1595, 5452, 8236), (-7540,
    6061, -2552), (-6380, -5800, 5075)), 4, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0026 : BasePool := (.leaf ⟨((-2185, 6026, -7682), (7130,
    -4393, -5474), (-6670, -6670, -3335)), 2, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0027 : BasePool := (.node gPool8p12_pool12_part_0025
    gPool8p12_pool12_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0028 : BasePool := (.node gPool8p12_pool12_part_0024
    gPool8p12_pool12_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0029 : BasePool := (.node gPool8p12_pool12_part_0021
    gPool8p12_pool12_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0030 : BasePool := (.node gPool8p12_pool12_part_0014
    gPool8p12_pool12_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0031 : BasePool := (.leaf ⟨((-9545, -1058, -2806), (2530,
    2185, -9430), (1610, -9706,
    -1817)), 2, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0032 : BasePool := (.leaf ⟨((-8845, 4640, 580), (3248,
    6989,
    -6380), (-3364, -5452,
    -7685)), 2, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0033 : BasePool := (.node gPool8p12_pool12_part_0031
    gPool8p12_pool12_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0034 : BasePool := (.leaf ⟨((4205, -8120, -4060), (-8120,
    -1363, -5684), (4060,
    5684, -7163)), 3, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0035 : BasePool := (.leaf ⟨((-7015, 6670, -2530), (5842,
    3335, -7406), (-4094,
    -6670, -6233)), 3, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0036 : BasePool := (.node gPool8p12_pool12_part_0034
    gPool8p12_pool12_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0037 : BasePool := (.node gPool8p12_pool12_part_0033
    gPool8p12_pool12_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0038 : BasePool := (.leaf ⟨((9545, -1610, -2530), (-230,
    -8809,
    4738), (-2990, -4462, -8441)), 3, 5, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0039 : BasePool := (.leaf ⟨((5497, -2254, -8050), (-8050,
    -4025,
    -4370), (-2254, 8878, -4025)), 4, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0040 : BasePool := (.node gPool8p12_pool12_part_0038
    gPool8p12_pool12_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0041 : BasePool := (.leaf ⟨((5365, -2320, 8120), (2320,
    -8845, -4060), (8120, 4060, -4205)), 4, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0042 : BasePool := (.leaf ⟨((-3289, 598, 9430), (7498,
    -5911,
    2990), (5750, 8050, 1495)), 4, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0043 : BasePool := (.node gPool8p12_pool12_part_0041
    gPool8p12_pool12_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0044 : BasePool := (.node gPool8p12_pool12_part_0040
    gPool8p12_pool12_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0045 : BasePool := (.node gPool8p12_pool12_part_0037
    gPool8p12_pool12_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0046 : BasePool := (.leaf ⟨((2185, 1058, 9706),
    (-2530, -9545, 1610), (9430, -2806, -1817)), 3, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0047 : BasePool := (.leaf ⟨((7015, -1978, 6854), (230,
    -9545, -2990), (7130, 2254, -6647)), 4, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0048 : BasePool := (.node gPool8p12_pool12_part_0046
    gPool8p12_pool12_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0049 : BasePool := (.leaf ⟨((2745, -8250, 4950),
    (-4950, -5625, -6630), (8250, -630, -5625)), 0, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0050 : BasePool := (.leaf ⟨((-3255, 7830, -5310),
    (-7290, -5655, -3870), (-6030, 2610, 7545)), 0, 0, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0051 : BasePool := (.node gPool8p12_pool12_part_0049
    gPool8p12_pool12_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0052 : BasePool := (.node gPool8p12_pool12_part_0048
    gPool8p12_pool12_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0053 : BasePool := (.leaf ⟨((-9495,
    -2790, -1470), (1770, -855, -9810), (2610, -9570, 1305)), 0, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0054 : BasePool := (.leaf ⟨((3225, 9450,
    -630), (9450, -3255, -450), (-630, -450, -9975)), 0, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0055 : BasePool := (.node gPool8p12_pool12_part_0053
    gPool8p12_pool12_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0056 : BasePool := (.leaf ⟨((9495,
    -1350, 2850), (150, 9225, 3870), (-3150, -3630, 8775)), 0, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0057 : BasePool := (.leaf ⟨((7545, -6570,
    -90), (6390, 7305, 2430), (-1530, -1890, 9705)), 0, 0, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0058 : BasePool := (.node gPool8p12_pool12_part_0056
    gPool8p12_pool12_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0059 : BasePool := (.node gPool8p12_pool12_part_0055
    gPool8p12_pool12_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0060 : BasePool := (.node gPool8p12_pool12_part_0052
    gPool8p12_pool12_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0061 : BasePool := (.node gPool8p12_pool12_part_0045
    gPool8p12_pool12_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0062 : BasePool := (.node gPool8p12_pool12_part_0030
    gPool8p12_pool12_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0063 : BasePool := (.leaf ⟨((3289, -8602, 3910), (8602,
    4439, 2530), (-3910, 2530, 8855)), 3, 4, 0,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0064 : BasePool := (.leaf ⟨((4165, -6020, -6820), (1180,
    7795, -6160), (9020, 1760, 3955)), 2, 0, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0065 : BasePool := (.node gPool8p12_pool12_part_0063
    gPool8p12_pool12_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0066 : BasePool := (.leaf ⟨((-1235, -8680, 4820), (9880,
    -595, 1460), (-980, 4940, 8645)), 4, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0067 : BasePool := (.leaf ⟨((2295, 9330, -2790), (8910,
    -855, 4470), (3930, -3510, -8505)), 0, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0068 : BasePool := (.node gPool8p12_pool12_part_0066
    gPool8p12_pool12_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0069 : BasePool := (.node gPool8p12_pool12_part_0065
    gPool8p12_pool12_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0070 : BasePool := (.leaf ⟨((8435, -2980, 4480), (-5380,
    -4795, 6940), (80, -8260, -5645)), 2, 0,
    6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0071 : BasePool := (.leaf ⟨((-365, -9320, 3620), (-6280,
    -2605, -7340), (7780, -2540, -5755)), 2, 0, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0072 : BasePool := (.node gPool8p12_pool12_part_0070
    gPool8p12_pool12_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0073 : BasePool := (.leaf ⟨((2605, 8620, -4360), (9580,
    -2885, 20), (-1240, -4180, -9005)), 2, 0,
    24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0074 : BasePool := (.leaf ⟨((3245, -1100, 9400), (-5900,
    -8005, 1100), (7400, -5900, -3245)), 4, 0, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0075 : BasePool := (.node gPool8p12_pool12_part_0073
    gPool8p12_pool12_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0076 : BasePool := (.node gPool8p12_pool12_part_0072
    gPool8p12_pool12_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0077 : BasePool := (.node gPool8p12_pool12_part_0069
    gPool8p12_pool12_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0078 : BasePool := (.leaf ⟨((-3605, -9040, -2320),
    (-5840,
    245, 8120), (-7280, 4280,
    -5365)), 4, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0079 : BasePool := (.leaf ⟨((-4085, 5720, -7120), (7720,
    -2005, -6040), (-4880, -7960,
    -3595)), 4, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0080 : BasePool := (.node gPool8p12_pool12_part_0078
    gPool8p12_pool12_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0081 : BasePool := (.leaf ⟨((-3177, 8730, -3714), (-9486,
    -2985, 1098), (-150,
    3870, 9225)), 0, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0082 : BasePool := (.leaf ⟨((8505, -5250, -450), (-3930,
    -5751, -7182), (3510, 6282,
    -6951)), 0, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0083 : BasePool := (.node gPool8p12_pool12_part_0081
    gPool8p12_pool12_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0084 : BasePool := (.node gPool8p12_pool12_part_0080
    gPool8p12_pool12_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0085 : BasePool := (.leaf ⟨((855, 9810, -1770), (-9570,
    1305, 2610),
    (2790, 1470, 9495)), 0, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0086 : BasePool := (.leaf ⟨((7785, -1770, 6030), (5130,
    7335, -4470), (-3630,
    6570, 6615)), 0, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0087 : BasePool := (.node gPool8p12_pool12_part_0085
    gPool8p12_pool12_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0088 : BasePool := (.leaf ⟨((3255, -7290, 6030), (7830,
    5655, 2610), (-5310,
    3870, 7545)), 0, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0089 : BasePool := (.leaf ⟨((2295, -8910, 3930), (-9330,
    -855, 3510), (-2790, -4470,
    -8505)), 0, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0090 : BasePool := (.node gPool8p12_pool12_part_0088
    gPool8p12_pool12_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0091 : BasePool := (.node gPool8p12_pool12_part_0087
    gPool8p12_pool12_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0092 : BasePool := (.node gPool8p12_pool12_part_0084
    gPool8p12_pool12_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0093 : BasePool := (.node gPool8p12_pool12_part_0077
    gPool8p12_pool12_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0094 : BasePool := (.leaf ⟨((5895, 3090, -7470), (-2430,
    9495, 2010), (7710, 630, 6345)), 0, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0095 : BasePool := (.leaf ⟨((2295, -2790, -9330), (3930,
    -8505,
    3510), (-8910, -4470, -855)), 0, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0096 : BasePool := (.node gPool8p12_pool12_part_0094
    gPool8p12_pool12_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0097 : BasePool := (.leaf ⟨((1305, -7830, 6090), (-4710,
    -5895, -6570), (8730, -2010, -4455)), 0, 0, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0098 : BasePool := (.leaf ⟨((-3255, -9450, 450), (-9450,
    3225, -630), (450, -630, -9975)), 0, 0, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0099 : BasePool := (.node gPool8p12_pool12_part_0097
    gPool8p12_pool12_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0100 : BasePool := (.node gPool8p12_pool12_part_0096
    gPool8p12_pool12_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0101 : BasePool := (.leaf ⟨((-7545, 5310, 3870),
    (-6030, -3255, -7290), (-2610, -7830, 5655)), 0, 0, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0102 : BasePool := (.leaf ⟨((4045, -6380, 6560),
    (3980, 7685, 5020), (-8240, 580, 5645)), 2, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0103 : BasePool := (.node gPool8p12_pool12_part_0101
    gPool8p12_pool12_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0104 : BasePool := (.leaf ⟨((-5485, 8120, 2020),
    (-3080, -4205, 8540), (7780, 4060, 4805)), 2, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0105 : BasePool := (.leaf ⟨((-9715, -580, 2320), (-1180,
    9605, -2540), (-2080, -2740, -9395)), 2, 0, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0106 : BasePool := (.node gPool8p12_pool12_part_0104
    gPool8p12_pool12_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0107 : BasePool := (.node gPool8p12_pool12_part_0103
    gPool8p12_pool12_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0108 : BasePool := (.node gPool8p12_pool12_part_0100
    gPool8p12_pool12_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0109 : BasePool := (.leaf ⟨((1555,
    -6460, 7480), (-6460, -6395, -4180), (7480, -4180, -5165)), 3, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0110 : BasePool := (.leaf ⟨((-7685,
    4220, -4820), (580, 7955, 6040), (6380, 4360, -6355)), 3, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0111 : BasePool := (.node gPool8p12_pool12_part_0109
    gPool8p12_pool12_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0112 : BasePool := (.leaf ⟨((8435,
    5380, 80), (-2980, 4795, -8260), (-4480, 6940, 5645)), 3, 0, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0113 : BasePool := (.leaf ⟨((-9395, 20,
    3440), (-3380, -1915, -9220), (640, -9820, 1805)), 4, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0114 : BasePool := (.node gPool8p12_pool12_part_0112
    gPool8p12_pool12_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0115 : BasePool := (.node gPool8p12_pool12_part_0111
    gPool8p12_pool12_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0116 : BasePool := (.leaf ⟨((1555, -9880, 260), (5720,
    685,
    -8180), (8060, 1420, 5755)), 4, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0117 : BasePool := (.leaf ⟨((9275,
    3700, -620), (-2380, 4525, -8600), (-2900, 8120, 5075)), 4, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0118 : BasePool := (.node gPool8p12_pool12_part_0116
    gPool8p12_pool12_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0119 : BasePool := (.leaf ⟨((3835,
    -9220, 620), (-2180, -1555, -9640), (8980, 3560, -2605)), 4, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0120 : BasePool := (.leaf ⟨((297, 4470,
    8946), (6846, -6615, 3078), (7290, 6030, -3255)), 0, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0121 : BasePool := (.node gPool8p12_pool12_part_0119
    gPool8p12_pool12_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0122 : BasePool := (.node gPool8p12_pool12_part_0118
    gPool8p12_pool12_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0123 : BasePool := (.node gPool8p12_pool12_part_0115
    gPool8p12_pool12_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0124 : BasePool := (.node gPool8p12_pool12_part_0108
    gPool8p12_pool12_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0125 : BasePool := (.node gPool8p12_pool12_part_0093
    gPool8p12_pool12_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0126 : BasePool := (.node gPool8p12_pool12_part_0062
    gPool8p12_pool12_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0127 : BasePool := (.leaf ⟨((-6489, 450, 7602), (7290,
    3255,
    6030), (-2202, 9450, -2439)),
    0, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0128 : BasePool := (.leaf ⟨((-4953, 4950, -7146), (-4446,
    5625, 6978), (7470, 6630, -585)), 0, 3,
    23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0129 : BasePool := (.node gPool8p12_pool12_part_0127
    gPool8p12_pool12_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0130 : BasePool := (.leaf ⟨((297, -8946, 4470), (-7290,
    -3255, -6030), (6846, -3078, -6615)), 0,
    4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0131 : BasePool := (.leaf ⟨((-441, 3738, -9270), (-9138,
    3609, 1890), (4050, 8550, 3255)), 0, 4, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0132 : BasePool := (.node gPool8p12_pool12_part_0130
    gPool8p12_pool12_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0133 : BasePool := (.node gPool8p12_pool12_part_0129
    gPool8p12_pool12_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0134 : BasePool := (.leaf ⟨((-8793, -2526, 4050), (4470,
    -7335, 5130), (1674, 6318, 7575)),
    0, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0135 : BasePool := (.leaf ⟨((2985, -8730, 3870), (-9486,
    -3177, 150), (1098, -3714, -9225)), 0, 4,
    22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0136 : BasePool := (.node gPool8p12_pool12_part_0134
    gPool8p12_pool12_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0137 : BasePool := (.leaf ⟨((9639, -2202, -1530), (-1902,
    -9639, 1890), (-1890, -1530, -9705)),
    0, 4, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0138 : BasePool := (.leaf ⟨((-7545, 3258, -5706), (-3870,
    -9225, -150), (-5310, 2094, 8217)), 0,
    5, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0139 : BasePool := (.node gPool8p12_pool12_part_0137
    gPool8p12_pool12_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0140 : BasePool := (.node gPool8p12_pool12_part_0136
    gPool8p12_pool12_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0141 : BasePool := (.node gPool8p12_pool12_part_0133
    gPool8p12_pool12_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0142 : BasePool := (.leaf ⟨((1305, -4158, 9006), (7830,
    -5145, -3510), (6090,
    7506, 2583)), 0, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0143 : BasePool := (.leaf ⟨((-7545, 6030, 2610), (-90,
    3879,
    -9222), (-6570, -6978,
    -2871)), 0, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0144 : BasePool := (.node gPool8p12_pool12_part_0142
    gPool8p12_pool12_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0145 : BasePool := (.leaf ⟨((-2745, 990, -9570), (-4950,
    -8679, 522), (-8250,
    4878, 2871)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0146 : BasePool := (.leaf ⟨((3465, -9222, 1746), (-1470,
    1305, 9810), (-9270, -3654,
    -903)), 0, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0147 : BasePool := (.node gPool8p12_pool12_part_0145
    gPool8p12_pool12_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0148 : BasePool := (.node gPool8p12_pool12_part_0144
    gPool8p12_pool12_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0149 : BasePool := (.leaf ⟨((-855, 8910, 4470), (2790,
    4521,
    -8478),
    (-9570, 522, -2871)), 0, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0150 : BasePool := (.leaf ⟨((-1305, -9570, 2610), (4710,
    1719, 8658), (-8730,
    2358, 4281)), 0, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0151 : BasePool := (.node gPool8p12_pool12_part_0149
    gPool8p12_pool12_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0152 : BasePool := (.leaf ⟨((-2985, -9486, 1098), (8730,
    -3177, -3714),
    (3870, -150, 9225)), 0, 6, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0153 : BasePool := (.leaf ⟨((9605, -1180, -2540), (-580,
    -9715, 2320),
    (-2740, -2080, -9395)), 2, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0154 : BasePool := (.node gPool8p12_pool12_part_0152
    gPool8p12_pool12_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0155 : BasePool := (.node gPool8p12_pool12_part_0151
    gPool8p12_pool12_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0156 : BasePool := (.node gPool8p12_pool12_part_0148
    gPool8p12_pool12_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0157 : BasePool := (.node gPool8p12_pool12_part_0141
    gPool8p12_pool12_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0158 : BasePool := (.leaf ⟨((-395, 1240,
    9920), (-1240, 9845, -1280), (-9920, -1280, -235)), 2, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0159 : BasePool := (.leaf ⟨((9395, -640,
    -3380), (-3440, -1805, -9220), (-20, 9820, -1915)), 2, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0160 : BasePool := (.node gPool8p12_pool12_part_0158
    gPool8p12_pool12_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0161 : BasePool := (.leaf ⟨((6035,
    -2020, 7720), (-2780, -9605, -340), (7480, -1940, -6355)), 2, 0, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0162 : BasePool := (.leaf ⟨((-1925,
    4700, 8620), (-9380, -3475, -200), (2900, -8120, 5075)), 3, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0163 : BasePool := (.node gPool8p12_pool12_part_0161
    gPool8p12_pool12_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0164 : BasePool := (.node gPool8p12_pool12_part_0160
    gPool8p12_pool12_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0165 : BasePool := (.leaf ⟨((-1165, -9380, -3280),
    (-5180,
    -2245, 8260), (-8480, 2660, -4595)), 3, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0166 : BasePool := (.leaf ⟨((-2125, 6700, -7120), (5620,
    -5125, -6500), (-8000, -5380, -2675)), 3, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0167 : BasePool := (.node gPool8p12_pool12_part_0165
    gPool8p12_pool12_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0168 : BasePool := (.leaf ⟨((4205, -8120, -4060), (3080,
    5485, -7780), (8540, 2020, 4805)), 3, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0169 : BasePool := (.leaf ⟨((7795, -6160, 1180), (1760,
    3955, 9020), (-6020, -6820, 4165)), 3, 0, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0170 : BasePool := (.node gPool8p12_pool12_part_0168
    gPool8p12_pool12_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0171 : BasePool := (.node gPool8p12_pool12_part_0167
    gPool8p12_pool12_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0172 : BasePool := (.node gPool8p12_pool12_part_0164
    gPool8p12_pool12_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0173 : BasePool := (.leaf ⟨((725, -9800, -1880), (-8120,
    -1675, 5600), (-5800, 1120, -8075)), 4, 0,
    10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0174 : BasePool := (.leaf ⟨((-8525, -1900, 4880), (-3380,
    -5125, -7900), (4000, -8380, 3725)), 4, 0, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0175 : BasePool := (.node gPool8p12_pool12_part_0173
    gPool8p12_pool12_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0176 : BasePool := (.leaf ⟨((9605, 1180, -2540), (580,
    -9715, -2320), (-2740, 2080, -9395)), 4, 0,
    14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0177 : BasePool := (.leaf ⟨((-755, -8800, 4700), (-6800,
    -2995, -6700), (7300, -3700, -5755)), 4, 0, 23,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0178 : BasePool := (.node gPool8p12_pool12_part_0176
    gPool8p12_pool12_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0179 : BasePool := (.node gPool8p12_pool12_part_0175
    gPool8p12_pool12_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0180 : BasePool := (.leaf ⟨((4743, -7626, 4410), (5250,
    -1575, -8370), (7074, 6282, 3255)),
    0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0181 : BasePool := (.leaf ⟨((-8679, -4122, 2790), (1422,
    3321, 9330), (-4770, 8490, -2295)), 0, 1,
    8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0182 : BasePool := (.node gPool8p12_pool12_part_0180
    gPool8p12_pool12_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0183 : BasePool := (.leaf ⟨((-1287, 9234, -3630), (8550,
    -825, -5130), (-5034, -3762, -7785)), 0,
    1, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0184 : BasePool := (.leaf ⟨((-7305, -1890, -6570),
    (-3654,
    -7047, 6090), (-5778, 6846, 4455)), 0, 1,
    17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0185 : BasePool := (.node gPool8p12_pool12_part_0183
    gPool8p12_pool12_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0186 : BasePool := (.node gPool8p12_pool12_part_0182
    gPool8p12_pool12_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0187 : BasePool := (.node gPool8p12_pool12_part_0179
    gPool8p12_pool12_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0188 : BasePool := (.node gPool8p12_pool12_part_0172
    gPool8p12_pool12_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0189 : BasePool := (.node gPool8p12_pool12_part_0157
    gPool8p12_pool12_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0190 : BasePool := (.leaf ⟨((-8169, 3258, 4770), (5742,
    5481,
    6090), (-630, 7710, -6345)), 0, 1, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0191 : BasePool := (.leaf ⟨((9705, 90, -2430), (-594,
    9783,
    -2010),
    (2358, 2094, 9495)), 0, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0192 : BasePool := (.node gPool8p12_pool12_part_0190
    gPool8p12_pool12_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0193 : BasePool := (.leaf ⟨((2727, -2010, -9414), (-8814,
    -4455,
    -1602), (-3870, 8730, -2985)), 0, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0194 : BasePool := (.leaf ⟨((-8793, -4770, -174), (774,
    -1065,
    -9918), (4710, -8730, 1305)), 0, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0195 : BasePool := (.node gPool8p12_pool12_part_0193
    gPool8p12_pool12_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0196 : BasePool := (.node gPool8p12_pool12_part_0192
    gPool8p12_pool12_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0197 : BasePool := (.leaf ⟨((1305, 7830, 6090), (9198,
    -3255, 2214), (3714, 5310, -7623)), 0, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0198 : BasePool := (.leaf ⟨((1431, -9450, 2958), (5310,
    3255,
    7830), (-8358, 450, 5481)), 0, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0199 : BasePool := (.node gPool8p12_pool12_part_0197
    gPool8p12_pool12_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0200 : BasePool := (.leaf ⟨((-2295, 3930, -8910), (9138,
    -2295,
    -3366), (-3366, -8910, -3063)), 0, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0201 : BasePool := (.leaf ⟨((-3177, 8730, 3714), (-9486,
    -2985,
    -1098), (150, -3870, 9225)), 0, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0202 : BasePool := (.node gPool8p12_pool12_part_0200
    gPool8p12_pool12_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0203 : BasePool := (.node gPool8p12_pool12_part_0199
    gPool8p12_pool12_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0204 : BasePool := (.node gPool8p12_pool12_part_0196
    gPool8p12_pool12_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0205 : BasePool := (.leaf ⟨((-9303, -450,
    -3654), (-3546, -1575, 9222), (-990, 9870, 1305)), 0, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0206 : BasePool := (.leaf ⟨((-5193, 3090,
    -7974), (-7626, -5895, 2682), (-3870, 7470, 5415)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0207 : BasePool := (.node gPool8p12_pool12_part_0205
    gPool8p12_pool12_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0208 : BasePool := (.leaf ⟨((7767, 90,
    6306), (4194, -7545, -5058), (4710, 6570, -5895)), 0, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0209 : BasePool := (.leaf ⟨((-6873, 2610,
    6786), (3114, 9495, -498), (-6570, 1770, -7335)), 0, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0210 : BasePool := (.node gPool8p12_pool12_part_0208
    gPool8p12_pool12_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0211 : BasePool := (.node gPool8p12_pool12_part_0207
    gPool8p12_pool12_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0212 : BasePool := (.leaf ⟨((3255, -6030, 7290), (3078,
    -6615, -6846), (8946, 4470, -297)), 0, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0213 : BasePool := (.leaf ⟨((8247, -1530, -5454), (2754,
    -7335, 6222), (-4950, -6630, -5625)), 0, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0214 : BasePool := (.node gPool8p12_pool12_part_0212
    gPool8p12_pool12_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0215 : BasePool := (.leaf ⟨((9495, 2430, 2010), (2358,
    -9705, 594), (2094, -90, -9783)), 0, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0216 : BasePool := (.leaf ⟨((5145, -8370, -1890), (5562,
    1575, 8166), (-6534, -5250, 5463)), 0, 2, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0217 : BasePool := (.node gPool8p12_pool12_part_0215
    gPool8p12_pool12_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0218 : BasePool := (.node gPool8p12_pool12_part_0214
    gPool8p12_pool12_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0219 : BasePool := (.node gPool8p12_pool12_part_0211
    gPool8p12_pool12_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0220 : BasePool := (.node gPool8p12_pool12_part_0204
    gPool8p12_pool12_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0221 : BasePool := (.leaf ⟨((-5481, -450, 8358), (7830,
    3255, 5310), (-2958, 9450, -1431)),
    0, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0222 : BasePool := (.leaf ⟨((2439, -6390, -7302), (-3870,
    -7545, 5310), (-8898, 1530, -4311)), 0,
    3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0223 : BasePool := (.node gPool8p12_pool12_part_0221
    gPool8p12_pool12_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0224 : BasePool := (.leaf ⟨((2871, -9570, 522), (8250,
    2745,
    4950), (-4878, -990, 8679)), 0,
    3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0225 : BasePool := (.leaf ⟨((2169, -2010, 9558), (2850,
    9495, 1350), (-9342, 2430, 2631)), 0, 3, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0226 : BasePool := (.node gPool8p12_pool12_part_0224
    gPool8p12_pool12_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0227 : BasePool := (.node gPool8p12_pool12_part_0223
    gPool8p12_pool12_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0228 : BasePool := (.leaf ⟨((-855, 9330, -3510), (-8922,
    855, 4446), (4446, 3510, 8247)), 0,
    3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0229 : BasePool := (.leaf ⟨((-5337, -1470, -8334), (5334,
    7065, -4662), (6570, -6930, -2985)), 0, 3,
    22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0230 : BasePool := (.node gPool8p12_pool12_part_0228
    gPool8p12_pool12_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0231 : BasePool := (.leaf ⟨((825, 8550, -5130), (1026,
    -5193, -8490), (-9918, 174, -1305)), 0,
    4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0232 : BasePool := (.leaf ⟨((-279, 6222, 7830), (-9222,
    2871, -2610), (-3870, -7290, 5655)), 0, 4, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0233 : BasePool := (.node gPool8p12_pool12_part_0231
    gPool8p12_pool12_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0234 : BasePool := (.node gPool8p12_pool12_part_0230
    gPool8p12_pool12_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0235 : BasePool := (.node gPool8p12_pool12_part_0227
    gPool8p12_pool12_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0236 : BasePool := (.leaf ⟨((4599, -5982, -6570), (-8682,
    -4599, -1890), (-1890,
    6570, -7305)), 0, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0237 : BasePool := (.leaf ⟨((-4455, 8190, -3630), (-6570,
    -231, 7542), (6090, 5742,
    5481)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0238 : BasePool := (.node gPool8p12_pool12_part_0236
    gPool8p12_pool12_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0239 : BasePool := (.leaf ⟨((1575, -5562, -8166), (8370,
    5145, -1890), (5250,
    -6534, 5463)), 0, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0240 : BasePool := (.leaf ⟨((8505, 1038, -5166), (-4470,
    6615, -6030), (2790, 7434,
    6087)), 0, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0241 : BasePool := (.node gPool8p12_pool12_part_0239
    gPool8p12_pool12_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0242 : BasePool := (.node gPool8p12_pool12_part_0238
    gPool8p12_pool12_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0243 : BasePool := (.leaf ⟨((-3225, 5166, 7938), (-9450,
    -2313, -2334),
    (630, -8250, 5625)), 0, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0244 : BasePool := (.leaf ⟨((1305, -9006, -4158), (6090,
    -2583, 7506),
    (-7830, -3510, 5145)), 0, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0245 : BasePool := (.node gPool8p12_pool12_part_0243
    gPool8p12_pool12_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0246 : BasePool := (.leaf ⟨((4455, -7818, 4374), (930,
    -4455,
    -8910), (8910, 4374, -1257)), 0, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0247 : BasePool := (.leaf ⟨((-9495, 3090, 630), (150,
    2439,
    -9702),
    (-3150, -9198, -2361)), 0, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0248 : BasePool := (.node gPool8p12_pool12_part_0246
    gPool8p12_pool12_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0249 : BasePool := (.node gPool8p12_pool12_part_0245
    gPool8p12_pool12_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0250 : BasePool := (.node gPool8p12_pool12_part_0242
    gPool8p12_pool12_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0251 : BasePool := (.node gPool8p12_pool12_part_0235
    gPool8p12_pool12_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0252 : BasePool := (.node gPool8p12_pool12_part_0220
    gPool8p12_pool12_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0253 : BasePool := (.node gPool8p12_pool12_part_0189
    gPool8p12_pool12_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0254 : BasePool := (.node gPool8p12_pool12_part_0126
    gPool8p12_pool12_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0255 : BasePool := (.leaf ⟨((3255, -1890, 9270), (8550,
    -3609, -3738), (4050, 9138, 441)), 0, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0256 : BasePool := (.leaf ⟨((-2295, 8490, -4770), (-9330,
    -3321, -1422), (-2790, 4122, 8679)), 0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0257 : BasePool := (.node gPool8p12_pool12_part_0255
    gPool8p12_pool12_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0258 : BasePool := (.leaf ⟨((-585, -7146, 6978), (-7470,
    4953, 4446), (-6630, -4950, -5625)), 0, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0259 : BasePool := (.leaf ⟨((-7545, -5310, -3870), (1530,
    4311, -8898), (6390, -7302, -2439)), 0, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0260 : BasePool := (.node gPool8p12_pool12_part_0258
    gPool8p12_pool12_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0261 : BasePool := (.node gPool8p12_pool12_part_0257
    gPool8p12_pool12_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0262 : BasePool := (.leaf ⟨((-3149, -9332, 1760), (-9460,
    3245, 280), (-832, -1576, -9845)), 2, 1,
    2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0263 : BasePool := (.leaf ⟨((4997, -4204, -7580), (-4796,
    5947, -6460), (7220, 6860, 955)), 2, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0264 : BasePool := (.node gPool8p12_pool12_part_0262
    gPool8p12_pool12_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0265 : BasePool := (.leaf ⟨((3443, -7876, -5120), (-4924,
    -6157, 6160), (-8000, 400, -5995)), 2, 1, 23,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0266 : BasePool := (.leaf ⟨((6587, 4700, 5884), (-7340,
    5755, 3620), (-1684, -6700, 7237)), 2, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0267 : BasePool := (.node gPool8p12_pool12_part_0265
    gPool8p12_pool12_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0268 : BasePool := (.node gPool8p12_pool12_part_0264
    gPool8p12_pool12_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0269 : BasePool := (.node gPool8p12_pool12_part_0261
    gPool8p12_pool12_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0270 : BasePool := (.leaf ⟨((-3781, 2540, 8908), (-2108,
    -9605, 1844), (9020, -1180, 4165)),
    2, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0271 : BasePool := (.leaf ⟨((-3115, 9320, -1880), (2104,
    2605, 9428), (9272, 2540, -2771)), 2, 3,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0272 : BasePool := (.node gPool8p12_pool12_part_0270
    gPool8p12_pool12_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0273 : BasePool := (.leaf ⟨((-9605, 2020, 1940), (-1396,
    2555, -9572), (-2428, -9460, -2171)),
    2, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0274 : BasePool := (.leaf ⟨((8525, 620, 5200), (3436,
    6835,
    -6448), (-3952, 7280, 5611)), 2, 3,
    24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0275 : BasePool := (.node gPool8p12_pool12_part_0273
    gPool8p12_pool12_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0276 : BasePool := (.node gPool8p12_pool12_part_0272
    gPool8p12_pool12_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0277 : BasePool := (.leaf ⟨((-3973, -8236, 4060), (7036,
    -5573, -4420), (5900, 1100,
    8005)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0278 : BasePool := (.leaf ⟨((-7283, -4256, -5380),
    (-6656,
    6283, 4040), (1660, 6520,
    -7405)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0279 : BasePool := (.node gPool8p12_pool12_part_0277
    gPool8p12_pool12_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0280 : BasePool := (.leaf ⟨((-9365, -80, -3520), (-2768,
    6349, 7220), (2176,
    7732, -5965)), 2, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0281 : BasePool := (.leaf ⟨((781, 9892, 1280), (-9380,
    1165,
    -3280), (-3392, -944,
    9365)), 2, 4, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0282 : BasePool := (.node gPool8p12_pool12_part_0280
    gPool8p12_pool12_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0283 : BasePool := (.node gPool8p12_pool12_part_0279
    gPool8p12_pool12_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0284 : BasePool := (.node gPool8p12_pool12_part_0276
    gPool8p12_pool12_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0285 : BasePool := (.node gPool8p12_pool12_part_0269
    gPool8p12_pool12_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0286 : BasePool := (.leaf ⟨((3605, -304, 9328), (2320,
    9715, -580), (-9040, 2372, 3571)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0287 : BasePool := (.leaf ⟨((-1285, 9716, -2012), (9820,
    955,
    -1660), (-1420, -2188, -9659)), 2, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0288 : BasePool := (.node gPool8p12_pool12_part_0286
    gPool8p12_pool12_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0289 : BasePool := (.leaf ⟨((-3205, -9244, 2092), (8620,
    -1925, 4700), (-3940, 3308, 8581)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0290 : BasePool := (.leaf ⟨((-1805, 9220, 3440), (-5380,
    -3853,
    7504), (8240, -496, 5653)), 2, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0291 : BasePool := (.node gPool8p12_pool12_part_0289
    gPool8p12_pool12_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0292 : BasePool := (.node gPool8p12_pool12_part_0288
    gPool8p12_pool12_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0293 : BasePool := (.leaf ⟨((-3835, 5036, -7748),
    (-2180, -8645, -4540), (-8980, -52, 4411)), 2, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0294 : BasePool := (.leaf ⟨((-5645, 4480, -6940),
    (6560, -2677, -7064), (-5020, -8536, -1427)), 2, 6, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0295 : BasePool := (.node gPool8p12_pool12_part_0293
    gPool8p12_pool12_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0296 : BasePool := (.leaf ⟨((1555, -5240,
    -8380), (-9640, 1067, -2456), (2180, 8456, -4883)), 2, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0297 : BasePool := (.leaf ⟨((2995, 9484, 1088),
    (-1420, -685, 9880), (9440, -3112, 1141)), 2, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0298 : BasePool := (.node gPool8p12_pool12_part_0296
    gPool8p12_pool12_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0299 : BasePool := (.node gPool8p12_pool12_part_0295
    gPool8p12_pool12_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0300 : BasePool := (.node gPool8p12_pool12_part_0292
    gPool8p12_pool12_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0301 : BasePool := (.leaf ⟨((3605, -9328, 304), (9040,
    3571,
    2372), (-2320, -580, 9715)), 2, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0302 : BasePool := (.leaf ⟨((-9325,
    -3016, -2012), (-1880, -725, 9800), (-3100, 9512, 109)), 2, 6, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0303 : BasePool := (.node gPool8p12_pool12_part_0301
    gPool8p12_pool12_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0304 : BasePool := (.leaf ⟨((3653,
    -9260, 1004), (6140, 3205, 7220), (-7004, -2020, 6853)), 3, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0305 : BasePool := (.leaf ⟨((5261, 8260,
    2048), (7748, -5645, 2864), (3520, 80, -9365)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0306 : BasePool := (.node gPool8p12_pool12_part_0304
    gPool8p12_pool12_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0307 : BasePool := (.node gPool8p12_pool12_part_0303
    gPool8p12_pool12_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0308 : BasePool := (.leaf ⟨((8173,
    -280, 5764), (1240, 9845, -1280), (-5636, 1760, 8077)), 3, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0309 : BasePool := (.leaf ⟨((-1925, -8620,
    -4700), (9244, -3205, 2092), (-3308, -3940, 8581)), 3, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0310 : BasePool := (.node gPool8p12_pool12_part_0308
    gPool8p12_pool12_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0311 : BasePool := (.leaf ⟨((-3205,
    8620, -3940), (-9244, -1925, 3308), (2092, 4700, 8581)), 3, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0312 : BasePool := (.leaf ⟨((6643, -3280,
    6724), (-3280, 6805, 6560), (-6724, -6560, 3443)), 3, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0313 : BasePool := (.node gPool8p12_pool12_part_0311
    gPool8p12_pool12_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0314 : BasePool := (.node gPool8p12_pool12_part_0310
    gPool8p12_pool12_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0315 : BasePool := (.node gPool8p12_pool12_part_0307
    gPool8p12_pool12_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0316 : BasePool := (.node gPool8p12_pool12_part_0300
    gPool8p12_pool12_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0317 : BasePool := (.node gPool8p12_pool12_part_0285
    gPool8p12_pool12_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0318 : BasePool := (.leaf ⟨((-3595, -9320, 560), (2456,
    -365, 9692), (-9008, 3620, 2419)), 3, 3,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0319 : BasePool := (.leaf ⟨((7979, -5720, 1928), (1672,
    5165, 8404), (-5800, -6380, 5075)), 3, 3, 23,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0320 : BasePool := (.node gPool8p12_pool12_part_0318
    gPool8p12_pool12_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0321 : BasePool := (.leaf ⟨((-2261, 6248, 7480), (-7480,
    -6035, 2780), (6248, -4964, 6035)), 3, 4,
    9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0322 : BasePool := (.leaf ⟨((-4595, 836, 8848), (8380,
    3725,
    4000), (-2960, 9248, -2411)), 3, 5, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0323 : BasePool := (.node gPool8p12_pool12_part_0321
    gPool8p12_pool12_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0324 : BasePool := (.node gPool8p12_pool12_part_0320
    gPool8p12_pool12_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0325 : BasePool := (.leaf ⟨((8845, -196, 4672), (580,
    9965,
    -680), (-4640, 872, 8821)), 3,
    5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0326 : BasePool := (.leaf ⟨((3605, -8624, -3568), (7280,
    205, 6860), (-5840, -5068, 6349)), 3, 6, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0327 : BasePool := (.node gPool8p12_pool12_part_0325
    gPool8p12_pool12_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0328 : BasePool := (.leaf ⟨((-3541, 1912, 9160), (-8600,
    -4525, -2380), (3688, -8716, 3245)), 4, 1,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0329 : BasePool := (.leaf ⟨((-6061, 5452, 5800), (-7220,
    -6835, -1120), (3352, -4864, 8075)), 4, 1, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0330 : BasePool := (.node gPool8p12_pool12_part_0328
    gPool8p12_pool12_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0331 : BasePool := (.node gPool8p12_pool12_part_0327
    gPool8p12_pool12_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0332 : BasePool := (.node gPool8p12_pool12_part_0324
    gPool8p12_pool12_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0333 : BasePool := (.leaf ⟨((4147, -5104, -7540), (304,
    -8203, 5720), (-9100, -2600,
    -3245)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0334 : BasePool := (.leaf ⟨((-6061, 52, 7960), (7540,
    3245,
    5720), (-2552, 9464, -2005)),
    4, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0335 : BasePool := (.node gPool8p12_pool12_part_0333
    gPool8p12_pool12_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0336 : BasePool := (.leaf ⟨((8491, -3112, 4280), (-200,
    -8275, -5620), (5288, 4684,
    -7085)), 4, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0337 : BasePool := (.leaf ⟨((-2285, -8680, -4420), (568,
    -4651, 8840), (-9724, 1768,
    1555)), 4, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0338 : BasePool := (.node gPool8p12_pool12_part_0336
    gPool8p12_pool12_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0339 : BasePool := (.node gPool8p12_pool12_part_0335
    gPool8p12_pool12_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0340 : BasePool := (.leaf ⟨((365, 6520, -7580), (6728,
    -5771, -4640),
    (-7396, -4928, -4595)), 4, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0341 : BasePool := (.leaf ⟨((-7381, 3592, -5720), (4760,
    -3245, -8180),
    (-4792, -8756, 685)), 4, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0342 : BasePool := (.node gPool8p12_pool12_part_0340
    gPool8p12_pool12_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0343 : BasePool := (.leaf ⟨((6637, -6184, 4220), (3784,
    7637, 5240),
    (-6460, -1880, 7405)), 4, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0344 : BasePool := (.leaf ⟨((6443, -3560, -6776), (-6280,
    2605, -7340),
    (4376, 8980, -557)), 4, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0345 : BasePool := (.node gPool8p12_pool12_part_0343
    gPool8p12_pool12_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0346 : BasePool := (.node gPool8p12_pool12_part_0342
    gPool8p12_pool12_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0347 : BasePool := (.node gPool8p12_pool12_part_0339
    gPool8p12_pool12_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0348 : BasePool := (.node gPool8p12_pool12_part_0332
    gPool8p12_pool12_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0349 : BasePool := (.leaf ⟨((8525, -620,
    5200), (4756, 5075, -7192), (-2192, 8600, 4619)), 4, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0350 : BasePool := (.leaf ⟨((-7675, 5620, 3100),
    (284, 5125, -8588), (-6412, -6500, -4091)), 4, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0351 : BasePool := (.node gPool8p12_pool12_part_0349
    gPool8p12_pool12_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0352 : BasePool := (.leaf ⟨((-1613, 1760,
    9716), (4640, -8555, 2320), (8716, 4880, 563)), 4, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0353 : BasePool := (.leaf ⟨((9325, 1880, -3100),
    (-2776, 9205, -2768), (2332, 3440, 9101)), 4, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0354 : BasePool := (.node gPool8p12_pool12_part_0352
    gPool8p12_pool12_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0355 : BasePool := (.node gPool8p12_pool12_part_0351
    gPool8p12_pool12_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0356 : BasePool := (.leaf ⟨((1141,
    -9880, 1088), (-3112, 685, 9484), (-9440, -1420, -2995)), 4, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0357 : BasePool := (.leaf ⟨((403, -9160,
    4004), (4360, -3445, -8320), (8996, 2080, 3853)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0358 : BasePool := (.node gPool8p12_pool12_part_0356
    gPool8p12_pool12_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0359 : BasePool := (.leaf ⟨((-8645, 980,
    4940), (1724, -8645, 4732), (4732, 4940, 7301)), 4, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0360 : BasePool := (.leaf ⟨((5995, -4480, -6640),
    (1856, 8845, -4292), (7792, 1340, 6131)), 4, 2, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0361 : BasePool := (.node gPool8p12_pool12_part_0359
    gPool8p12_pool12_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0362 : BasePool := (.node gPool8p12_pool12_part_0358
    gPool8p12_pool12_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0363 : BasePool := (.node gPool8p12_pool12_part_0355
    gPool8p12_pool12_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0364 : BasePool := (.leaf ⟨((8261, -4220, 3748), (5452,
    7685, -3364), (-1460, 4820, 8645)), 4, 2, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0365 : BasePool := (.leaf ⟨((325, 6380, 7700), (-9724,
    -1595, 1732), (2332, -7540, 6149)), 4, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0366 : BasePool := (.node gPool8p12_pool12_part_0364
    gPool8p12_pool12_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0367 : BasePool := (.leaf ⟨((725, 9880, -1400), (9976,
    -685,
    332), (232, -1420, -9901)), 4, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0368 : BasePool := (.leaf ⟨((-5845,
    7480, 3160), (4904, 6355, -5972), (-6472, -1940, -7379)), 4, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0369 : BasePool := (.node gPool8p12_pool12_part_0367
    gPool8p12_pool12_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0370 : BasePool := (.node gPool8p12_pool12_part_0366
    gPool8p12_pool12_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0371 : BasePool := (.leaf ⟨((-4205, 8120, -4060), (4984,
    -1675, -8512), (-7588, -5600, -3341)), 4, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0372 : BasePool := (.leaf ⟨((8525, -620, 5200), (-3436,
    6835, 6448), (-3952, -7280, 5611)), 4, 3, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0373 : BasePool := (.node gPool8p12_pool12_part_0371
    gPool8p12_pool12_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0374 : BasePool := (.leaf ⟨((3539, -9260, -1352), (4652,
    2995, -8336), (8120, 2320, 5365)), 4, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0375 : BasePool := (.leaf ⟨((-595, 8680, -4940), (7096,
    -3115, -6328), (-7028, -3880, -5971)), 4, 3, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0376 : BasePool := (.node gPool8p12_pool12_part_0374
    gPool8p12_pool12_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0377 : BasePool := (.node gPool8p12_pool12_part_0373
    gPool8p12_pool12_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0378 : BasePool := (.node gPool8p12_pool12_part_0370
    gPool8p12_pool12_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0379 : BasePool := (.node gPool8p12_pool12_part_0363
    gPool8p12_pool12_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0380 : BasePool := (.node gPool8p12_pool12_part_0348
    gPool8p12_pool12_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0381 : BasePool := (.node gPool8p12_pool12_part_0317
    gPool8p12_pool12_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0382 : BasePool := (.leaf ⟨((2699, 3520, 8968), (-8032,
    5965, 76),
    (-5320, -7220, 4435)), 4, 3, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0383 : BasePool := (.leaf ⟨((4235, -7880, 4480), (-392,
    4781, 8780),
    (-9056, -3892, 1715)), 4, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0384 : BasePool := (.node gPool8p12_pool12_part_0382
    gPool8p12_pool12_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0385 : BasePool := (.leaf ⟨((1805, -3440, 9220), (-7472,
    5621, 3560),
    (-6404, -7528, -1555)), 4, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0386 : BasePool := (.leaf ⟨((365, -9320, -3620), (-9992,
    -469, 200), (-356,
    3608, -9325)), 4, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0387 : BasePool := (.node gPool8p12_pool12_part_0385
    gPool8p12_pool12_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0388 : BasePool := (.node gPool8p12_pool12_part_0384
    gPool8p12_pool12_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0389 : BasePool := (.leaf ⟨((-205, 9940, 1120), (1708,
    -1069, 9800),
    (9856, 392, -1675)), 4, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0390 : BasePool := (.leaf ⟨((-9989, 452, -340), (-340,
    -9605, -2780), (-452,
    -2764, 9605)), 4, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0391 : BasePool := (.node gPool8p12_pool12_part_0389
    gPool8p12_pool12_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0392 : BasePool := (.leaf ⟨((-2387, 9716, -40), (-5684,
    -1363, 8120), (7880,
    1960, 5845)), 4, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0393 : BasePool := (.leaf ⟨((-187, -9884, 1540), (9716,
    187,
    2380), (-2380, 1540,
    9595)), 4, 4, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0394 : BasePool := (.node gPool8p12_pool12_part_0392
    gPool8p12_pool12_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0395 : BasePool := (.node gPool8p12_pool12_part_0391
    gPool8p12_pool12_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0396 : BasePool := (.node gPool8p12_pool12_part_0388
    gPool8p12_pool12_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0397 : BasePool := (.leaf ⟨((5435, -7580, -3620), (-5492,
    -6469,
    5300), (-6356, -892, -7675)), 4, 4, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0398 : BasePool := (.leaf ⟨((8341, 5312, 1520), (640,
    1805,
    -9820),
    (-5488, 8284, 1165)), 4, 4, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0399 : BasePool := (.node gPool8p12_pool12_part_0397
    gPool8p12_pool12_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0400 : BasePool := (.leaf ⟨((3277, 9164, -2320), (-9164,
    2477,
    -3160), (-2320, 3160, 9205)), 4, 4, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0401 : BasePool := (.leaf ⟨((2245, -7756, -5908), (5180,
    6085,
    -6020), (8260, -1708, 5381)), 4, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0402 : BasePool := (.node gPool8p12_pool12_part_0400
    gPool8p12_pool12_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0403 : BasePool := (.node gPool8p12_pool12_part_0399
    gPool8p12_pool12_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0404 : BasePool := (.leaf ⟨((2885, -5732, -7676),
    (8620, 5051, -532), (4180, -6460, 6395)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0405 : BasePool := (.leaf ⟨((965, -9932, 724), (4220,
    -251, -9068), (9020, 1180, 4165)), 4, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0406 : BasePool := (.node gPool8p12_pool12_part_0404
    gPool8p12_pool12_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0407 : BasePool := (.leaf ⟨((7405, -6520, -1660),
    (4040, 6283, -6656), (5380, 4256, 7283)), 4, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0408 : BasePool := (.leaf ⟨((9325, 356, 3608), (-3620,
    365, 9320), (200, -9992, 469)), 4, 5, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0409 : BasePool := (.node gPool8p12_pool12_part_0407
    gPool8p12_pool12_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0410 : BasePool := (.node gPool8p12_pool12_part_0406
    gPool8p12_pool12_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0411 : BasePool := (.node gPool8p12_pool12_part_0403
    gPool8p12_pool12_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0412 : BasePool := (.node gPool8p12_pool12_part_0396
    gPool8p12_pool12_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0413 : BasePool := (.leaf ⟨((-9485,
    3056, -892), (2320, 8555, 4640), (2180, 4192, -8819)), 4, 5, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0414 : BasePool := (.leaf ⟨((1675, -9856,
    392), (1120, -205, -9940), (9800, 1708, 1069)), 4, 5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0415 : BasePool := (.node gPool8p12_pool12_part_0413
    gPool8p12_pool12_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0416 : BasePool := (.leaf ⟨((365, 5284,
    8488), (-7780, 5485, -3080), (-6280, -6488, 4309)), 4, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0417 : BasePool := (.leaf ⟨((3335, -6670,
    6670), (9338, 3335, -1334), (-1334, 6670, 7337)), 2, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0418 : BasePool := (.node gPool8p12_pool12_part_0416
    gPool8p12_pool12_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0419 : BasePool := (.node gPool8p12_pool12_part_0415
    gPool8p12_pool12_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0420 : BasePool := (.leaf ⟨((-1305, -9570, -2610),
    (-6090,
    -1305, 7830), (-7830, 2610, -5655)), 0, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0421 : BasePool := (.leaf ⟨((-725, 8120, -5800), (5800,
    5075, 6380), (8120, -2900, -5075)), 4, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0422 : BasePool := (.node gPool8p12_pool12_part_0420
    gPool8p12_pool12_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0423 : BasePool := (.leaf ⟨((1305, 9222, 3654), (-7830,
    -1305, 6090), (6090, -3654, 7047)), 0, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0424 : BasePool := (.leaf ⟨((-713, -9430, 3266), (-1334,
    3335, 9338), (-9890, 230, -1495)), 4, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0425 : BasePool := (.node gPool8p12_pool12_part_0423
    gPool8p12_pool12_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0426 : BasePool := (.node gPool8p12_pool12_part_0422
    gPool8p12_pool12_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0427 : BasePool := (.node gPool8p12_pool12_part_0419
    gPool8p12_pool12_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0428 : BasePool := (.leaf ⟨((-1305, 6090, -7830), (-3654,
    7047, 6090), (9222, 3654, 1305)), 0, 4,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0429 : BasePool := (.leaf ⟨((-8555, 4640, -2320), (-928,
    -5771, -8120), (-5104, -6728, 5365)), 4, 4, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0430 : BasePool := (.node gPool8p12_pool12_part_0428
    gPool8p12_pool12_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0431 : BasePool := (.leaf ⟨((8855, -3910, 2530), (1334,
    7337, 6670), (-4462, -5566, 7015)), 2, 1, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0432 : BasePool := (.leaf ⟨((-1081, 8050, 5842), (9890,
    1495, -230), (-1058, 5750, -8119)), 4, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0433 : BasePool := (.node gPool8p12_pool12_part_0431
    gPool8p12_pool12_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0434 : BasePool := (.node gPool8p12_pool12_part_0430
    gPool8p12_pool12_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0435 : BasePool := (.leaf ⟨((5771, -6728, -4640), (8120,
    5365, 2320), (928, -5104, 8555)), 4, 4, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0436 : BasePool := (.leaf ⟨((4025, 8050, 4370), (5750,
    1495,
    -8050), (-7130, 5750, -4025)), 3, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0437 : BasePool := (.node gPool8p12_pool12_part_0435
    gPool8p12_pool12_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0438 : BasePool := (.leaf ⟨((4439, 8602, 2530), (-8602,
    3289, 3910), (2530, -3910, 8855)), 4, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0439 : BasePool := (.leaf ⟨((3289, -7498, 5750), (-598,
    5911, 8050), (-9430, -2990, 1495)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0440 : BasePool := (.node gPool8p12_pool12_part_0438
    gPool8p12_pool12_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0441 : BasePool := (.node gPool8p12_pool12_part_0437
    gPool8p12_pool12_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0442 : BasePool := (.node gPool8p12_pool12_part_0434
    gPool8p12_pool12_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0443 : BasePool := (.node gPool8p12_pool12_part_0427
    gPool8p12_pool12_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0444 : BasePool := (.node gPool8p12_pool12_part_0412
    gPool8p12_pool12_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0445 : BasePool := (.leaf ⟨((4843, 7424, 4640), (-7424,
    6293, -2320), (-4640,
    -2320, 8555)), 4, 1, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0446 : BasePool := (.leaf ⟨((-2675, -5380, 8000), (-6500,
    -5125, -5620), (7120,
    -6700, -2125)), 4, 0, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0447 : BasePool := (.node gPool8p12_pool12_part_0445
    gPool8p12_pool12_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0448 : BasePool := (.leaf ⟨((4205, 8120, 4060), (8120,
    -1363, -5684),
    (-4060, 5684, -7163)), 2, 5, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0449 : BasePool := (.leaf ⟨((6989, -6380, -3248), (-5452,
    -7685, 3364),
    (-4640, -580, -8845)), 4, 2, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0450 : BasePool := (.node gPool8p12_pool12_part_0448
    gPool8p12_pool12_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0451 : BasePool := (.node gPool8p12_pool12_part_0447
    gPool8p12_pool12_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0452 : BasePool := (.leaf ⟨((2985, 8730, 3870), (6570,
    1065,
    -7470), (-6930, 4770, -5415)), 0, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0453 : BasePool := (.leaf ⟨((-2185, 7682, -6026), (6670,
    -3335,
    -6670), (-7130, -5474, -4393)), 2, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0454 : BasePool := (.node gPool8p12_pool12_part_0452
    gPool8p12_pool12_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0455 : BasePool := (.leaf ⟨((-3245, 3380, -8840), (3380,
    -8315, -4420), (-8840, -4420, 1555)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0456 : BasePool := (.leaf ⟨((1305, 7830, 6090), (-8490,
    -2295, 4770), (5130, -5790, 6345)), 0, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0457 : BasePool := (.node gPool8p12_pool12_part_0455
    gPool8p12_pool12_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0458 : BasePool := (.node gPool8p12_pool12_part_0454
    gPool8p12_pool12_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0459 : BasePool := (.node gPool8p12_pool12_part_0451
    gPool8p12_pool12_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0460 : BasePool := (.leaf ⟨((-2295,
    -8490, -4770), (7830, 1305, -6090), (5790, -5130, 6345)), 0, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0461 : BasePool := (.leaf ⟨((-8505,
    3930, 3510), (-2790, 2295, -9330), (-4470, -8910, -855)), 0, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0462 : BasePool := (.node gPool8p12_pool12_part_0460
    gPool8p12_pool12_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0463 : BasePool := (.leaf ⟨((-3255, 9270, -1890), (-4410,
    -3255, -8370), (-8370, -1890, 5145)), 0, 0, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0464 : BasePool := (.leaf ⟨((-7015, -7130, -230), (-6854,
    6647, 2990), (-1978, 2254, -9545)), 4, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0465 : BasePool := (.node gPool8p12_pool12_part_0463
    gPool8p12_pool12_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0466 : BasePool := (.node gPool8p12_pool12_part_0462
    gPool8p12_pool12_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0467 : BasePool := (.leaf ⟨((-4805, -6740, -5620),
    (-8660,
    2605, 4280), (-1420, 6920, -7085)), 2, 0, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0468 : BasePool := (.leaf ⟨((1555, 9880, 260), (-5720,
    685,
    8180), (8060, -1420, 5755)), 2, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0469 : BasePool := (.node gPool8p12_pool12_part_0467
    gPool8p12_pool12_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0470 : BasePool := (.leaf ⟨((9485, -2980, 1120), (2180,
    8645, 4540), (-2320, -4060, 8845)), 2, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0471 : BasePool := (.leaf ⟨((1675, 9800, 1120), (-8120,
    725,
    5800), (5600, -1880, 8075)), 3, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0472 : BasePool := (.node gPool8p12_pool12_part_0470
    gPool8p12_pool12_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0473 : BasePool := (.node gPool8p12_pool12_part_0469
    gPool8p12_pool12_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0474 : BasePool := (.node gPool8p12_pool12_part_0466
    gPool8p12_pool12_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0475 : BasePool := (.node gPool8p12_pool12_part_0459
    gPool8p12_pool12_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0476 : BasePool := (.leaf ⟨((725, -1880, 9800), (-5800,
    -8075, -1120), (8120, -5600,
    -1675)), 3, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0477 : BasePool := (.leaf ⟨((-2005, -200, -9800), (-9800,
    245, 2000), (200, 10000,
    -245)), 4, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0478 : BasePool := (.node gPool8p12_pool12_part_0476
    gPool8p12_pool12_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0479 : BasePool := (.leaf ⟨((-9, 1638, -9870), (7938,
    6009,
    990), (6090, -7830,
    -1305)), 0, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0480 : BasePool := (.leaf ⟨((-5193, -7974, -3090),
    (-3870,
    5415, -7470), (7626, -2682,
    -5895)), 0, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0481 : BasePool := (.node gPool8p12_pool12_part_0479
    gPool8p12_pool12_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0482 : BasePool := (.node gPool8p12_pool12_part_0478
    gPool8p12_pool12_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0483 : BasePool := (.leaf ⟨((6009, 7830, -1638), (990,
    1305,
    9870), (7938,
    -6090, 9)), 0, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0484 : BasePool := (.leaf ⟨((-2199, -7470, -6282), (6570,
    -5895, 4710), (-7218, -3090,
    6201)), 0, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0485 : BasePool := (.node gPool8p12_pool12_part_0483
    gPool8p12_pool12_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0486 : BasePool := (.leaf ⟨((8361, -2850, 4698), (-1770,
    -9495, -2610), (5202, 1350,
    -8439)), 0, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0487 : BasePool := (.leaf ⟨((3255, -9270, -1890), (9342,
    3465, -906), (1494, -1470,
    9783)), 0, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0488 : BasePool := (.node gPool8p12_pool12_part_0486
    gPool8p12_pool12_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0489 : BasePool := (.node gPool8p12_pool12_part_0485
    gPool8p12_pool12_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0490 : BasePool := (.node gPool8p12_pool12_part_0482
    gPool8p12_pool12_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0491 : BasePool := (.leaf ⟨((5655, -7830, 2610), (-1278,
    2295,
    9654), (-8154, -5790, 297)), 0, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0492 : BasePool := (.leaf ⟨((7767, -90, -6306), (-4194,
    -7545,
    -5058), (-4710, 6570, -5895)), 0, 3, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0493 : BasePool := (.node gPool8p12_pool12_part_0491
    gPool8p12_pool12_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0494 : BasePool := (.leaf ⟨((855, 8910, 4470), (8406,
    1767,
    -5130), (-5358, 4194, -7335)), 0, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0495 : BasePool := (.leaf ⟨((-2631, -9342, -2430), (9558,
    -2169,
    -2010), (1350, -2850, 9495)), 0, 4, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0496 : BasePool := (.node gPool8p12_pool12_part_0494
    gPool8p12_pool12_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0497 : BasePool := (.node gPool8p12_pool12_part_0493
    gPool8p12_pool12_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0498 : BasePool := (.leaf ⟨((-5895, 4122, 6954),
    (-2430, 7305, -6390), (-7710, -5454, -3303)), 0, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0499 : BasePool := (.leaf ⟨((-4091, 6412, 6500),
    (-3100, -7675, 5620), (8588, 284, 5125)), 2, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0500 : BasePool := (.node gPool8p12_pool12_part_0498
    gPool8p12_pool12_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0501 : BasePool := (.leaf ⟨((-7885, 5312, -3116),
    (6080, 5909, -5312), (-980, -6080, -7885)), 2, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0502 : BasePool := (.leaf ⟨((-5845, 7480, -3160),
    (4904, 6355, 5972), (6472, 1940, -7379)), 3, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0503 : BasePool := (.node gPool8p12_pool12_part_0501
    gPool8p12_pool12_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0504 : BasePool := (.node gPool8p12_pool12_part_0500
    gPool8p12_pool12_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0505 : BasePool := (.node gPool8p12_pool12_part_0497
    gPool8p12_pool12_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0506 : BasePool := (.node gPool8p12_pool12_part_0490
    gPool8p12_pool12_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0507 : BasePool := (.node gPool8p12_pool12_part_0475
    gPool8p12_pool12_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0508 : BasePool := (.node gPool8p12_pool12_part_0444
    gPool8p12_pool12_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0509 : BasePool := (.node gPool8p12_pool12_part_0381
    gPool8p12_pool12_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p12_pool12_part_0510 : BasePool := (.node gPool8p12_pool12_part_0254
    gPool8p12_pool12_part_0509)

/-- Generated certificate root. -/
noncomputable def pool12 : BasePool := gPool8p12_pool12_part_0510

theorem pool12_ok : poolValid 23 29 dirs23 dirs29 pool12 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
