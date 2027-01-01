/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p13 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool13` for the quad geo pool8p13 case. -/
noncomputable abbrev gPool8p13_pool13_part_0000 : BasePool := (.leaf ⟨((1555, 9020, -4040), (9220,
    -2797, -2696), (-3560, -3304, -8747)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0001 : BasePool := (.leaf ⟨((-7085, 7064, 52), (-6920,
    -6955, 1960), (1420, 1352, 9811)), 3, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0002 : BasePool := (.node gPool8p13_pool13_part_0000
    gPool8p13_pool13_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0003 : BasePool := (.leaf ⟨((5459, -3788, 7480), (-1100,
    8525, 5120), (-8312, -3616, 4235)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0004 : BasePool := (.leaf ⟨((571, -7372, 6740), (-2660,
    6395,
    7220), (-9628, -2204, -1595)), 4, 1, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0005 : BasePool := (.node gPool8p13_pool13_part_0003
    gPool8p13_pool13_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0006 : BasePool := (.node gPool8p13_pool13_part_0002
    gPool8p13_pool13_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0007 : BasePool := (.leaf ⟨((5755, 3620, 7340),
    (-2636, -7675, 5852), (7748, -5300, -3461)), 4, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0008 : BasePool := (.leaf ⟨((-3083, -6160, 7256),
    (3760, -7795, -5020), (8744, 1180, 4717)), 4, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0009 : BasePool := (.node gPool8p13_pool13_part_0007
    gPool8p13_pool13_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0010 : BasePool := (.leaf ⟨((8315, -3452,
    -4364), (4820, 8389, 2548), (2780, -4220, 8635)), 4, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0011 : BasePool := (.leaf ⟨((-3955, 6160, 6820),
    (6160, -3733, 6944), (6820, 6944, -2317)), 4, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0012 : BasePool := (.node gPool8p13_pool13_part_0010
    gPool8p13_pool13_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0013 : BasePool := (.node gPool8p13_pool13_part_0009
    gPool8p13_pool13_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0014 : BasePool := (.node gPool8p13_pool13_part_0006
    gPool8p13_pool13_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0015 : BasePool := (.leaf ⟨((-7337, -6670, 1334), (1334,
    -3335, -9338), (6670, -6670, 3335)), 4, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0016 : BasePool := (.leaf ⟨((-7015, -2530, -6670), (7130,
    -2185, -6670), (230, -9430, 3335)), 1, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0017 : BasePool := (.node gPool8p13_pool13_part_0015
    gPool8p13_pool13_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0018 : BasePool := (.leaf ⟨((5481, 6090, -5742), (-7830,
    1305, -6090), (-2958, 7830, 5481)), 0, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0019 : BasePool := (.leaf ⟨((-1305, 7830, -6090), (-9222,
    1305, 3654), (3654, 6090, 7047)), 0, 2, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0020 : BasePool := (.node gPool8p13_pool13_part_0018
    gPool8p13_pool13_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0021 : BasePool := (.node gPool8p13_pool13_part_0017
    gPool8p13_pool13_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0022 : BasePool := (.leaf ⟨((-5589, -8280, -552), (552,
    -1035, 9936), (-8280, 5520, 1035)), 0, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0023 : BasePool := (.leaf ⟨((6061, 5800, -5452), (-2552,
    -5075, -8236), (-7540, 6380, -1595)), 2, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0024 : BasePool := (.node gPool8p13_pool13_part_0022
    gPool8p13_pool13_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0025 : BasePool := (.leaf ⟨((-5771, -8120, -928), (-6728,
    5365, -5104), (4640, -2320, -8555)), 2, 2, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0026 : BasePool := (.leaf ⟨((6989, 4640, 5452), (-3248,
    8845, -3364), (-6380, 580, 7685)), 2, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0027 : BasePool := (.node gPool8p13_pool13_part_0025
    gPool8p13_pool13_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0028 : BasePool := (.node gPool8p13_pool13_part_0024
    gPool8p13_pool13_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0029 : BasePool := (.node gPool8p13_pool13_part_0021
    gPool8p13_pool13_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0030 : BasePool := (.node gPool8p13_pool13_part_0014
    gPool8p13_pool13_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0031 : BasePool := (.leaf ⟨((3973, 4060, -8236), (-580,
    -8845, -4640), (-9164, 2320,
    -3277)), 2, 2, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0032 : BasePool := (.leaf ⟨((6989, -5452, -4640), (6380,
    7685, 580), (3248, -3364, 8845)),
    2, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0033 : BasePool := (.node gPool8p13_pool13_part_0031
    gPool8p13_pool13_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0034 : BasePool := (.leaf ⟨((8845, -2320, 4060), (-1856,
    -9715, -1508), (4292, 580, -9019)),
    3, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0035 : BasePool := (.leaf ⟨((-8845, 3364, -3248), (580,
    7685, 6380), (4640, 5452, -6989)), 4, 5, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0036 : BasePool := (.node gPool8p13_pool13_part_0034
    gPool8p13_pool13_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0037 : BasePool := (.node gPool8p13_pool13_part_0033
    gPool8p13_pool13_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0038 : BasePool := (.leaf ⟨((5075, 8236, -2552), (6380,
    -1595, 7540), (5800, -5452, -6061)),
    4, 5, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0039 : BasePool := (.leaf ⟨((-9715, 928, -2204), (-2320,
    -1421, 9628), (580, 9860, 1595)), 4, 6,
    21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0040 : BasePool := (.node gPool8p13_pool13_part_0038
    gPool8p13_pool13_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0041 : BasePool := (.leaf ⟨((-1595, -6380, 7540), (-8236,
    5075, 2552), (-5452, -5800, -6061)), 1,
    2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0042 : BasePool := (.leaf ⟨((4205, 4060, -8120), (-8932,
    3451, -2900), (1624, 8468, 5075)), 4, 4, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0043 : BasePool := (.node gPool8p13_pool13_part_0041
    gPool8p13_pool13_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0044 : BasePool := (.node gPool8p13_pool13_part_0040
    gPool8p13_pool13_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0045 : BasePool := (.node gPool8p13_pool13_part_0037
    gPool8p13_pool13_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0046 : BasePool := (.leaf ⟨((7685, 6380, -580), (4756,
    -5075, 7192), (4292, -5800,
    -6931)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0047 : BasePool := (.leaf ⟨((-3451, -4060, 8468), (8932,
    -4205, 1624), (2900, 8120, 5075)),
    1, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0048 : BasePool := (.node gPool8p13_pool13_part_0046
    gPool8p13_pool13_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0049 : BasePool := (.leaf ⟨((-8855, 2530, -3910), (2530,
    -4439, -8602), (-3910, -8602,
    3289)), 2, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0050 : BasePool := (.leaf ⟨((-8855, 322, 4646), (-4370,
    -4025, -8050), (1610, -9154, 3703)),
    2, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0051 : BasePool := (.node gPool8p13_pool13_part_0049
    gPool8p13_pool13_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0052 : BasePool := (.node gPool8p13_pool13_part_0048
    gPool8p13_pool13_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0053 : BasePool := (.leaf ⟨((-7015, -6670, -2530),
    (-5842,
    3335, 7406), (-4094,
    6670, -6233)), 1, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0054 : BasePool := (.leaf ⟨((-1081, -5842, 8050), (1058,
    -8119, -5750), (9890, 230,
    1495)), 2, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0055 : BasePool := (.node gPool8p13_pool13_part_0053
    gPool8p13_pool13_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0056 : BasePool := (.leaf ⟨((6601, -6118, -4370), (6118,
    7751, -1610), (4370,
    -1610, 8855)), 3, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0057 : BasePool := (.leaf ⟨((1305, 9570, -2610), (-9810,
    855, -1770), (-1470, 2790,
    9495)), 0, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0058 : BasePool := (.node gPool8p13_pool13_part_0056
    gPool8p13_pool13_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0059 : BasePool := (.node gPool8p13_pool13_part_0055
    gPool8p13_pool13_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0060 : BasePool := (.node gPool8p13_pool13_part_0052
    gPool8p13_pool13_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0061 : BasePool := (.node gPool8p13_pool13_part_0045
    gPool8p13_pool13_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0062 : BasePool := (.node gPool8p13_pool13_part_0030
    gPool8p13_pool13_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0063 : BasePool := (.leaf ⟨((7015, -6670, -2530),
    (5566, 7337, -3910), (4462, 1334, 8855)), 4, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0064 : BasePool := (.leaf ⟨((-7575, -4050, 5130), (-4050,
    -3255, -8550), (5130, -8550, 825)), 0, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0065 : BasePool := (.node gPool8p13_pool13_part_0063
    gPool8p13_pool13_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0066 : BasePool := (.leaf ⟨((9495, 2850, 1350), (-3150,
    8775, 3630), (-150, -3870, 9225)), 0, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0067 : BasePool := (.leaf ⟨((-9545, 2990, 230), (-2530,
    -8441,
    4738), (1610, 4462, 8809)), 4, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0068 : BasePool := (.node gPool8p13_pool13_part_0066
    gPool8p13_pool13_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0069 : BasePool := (.node gPool8p13_pool13_part_0065
    gPool8p13_pool13_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0070 : BasePool := (.leaf ⟨((-2745, -9570, 990), (990,
    -1305, -9870), (9570, -2610, 1305)), 0, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0071 : BasePool := (.leaf ⟨((6345, 7710, 630), (-7470,
    5895,
    3090), (2010, -2430, 9495)), 0, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0072 : BasePool := (.node gPool8p13_pool13_part_0070
    gPool8p13_pool13_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0073 : BasePool := (.leaf ⟨((-8119, -230, 5842), (5750,
    1495,
    8050), (-1058, 9890, -1081)), 4, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0074 : BasePool := (.leaf ⟨((7545, 6030, 2610), (5310,
    -3255, -7830),
    (-3870, 7290, -5655)), 0, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0075 : BasePool := (.node gPool8p13_pool13_part_0073
    gPool8p13_pool13_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0076 : BasePool := (.node gPool8p13_pool13_part_0072
    gPool8p13_pool13_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0077 : BasePool := (.node gPool8p13_pool13_part_0069
    gPool8p13_pool13_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0078 : BasePool := (.leaf ⟨((-1575, -9870, -450),
    (-8370, 1575, -5250), (5250, -450, -8505)), 0, 0, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0079 : BasePool := (.leaf ⟨((9225, 3870, -150),
    (-3630, 8775, 3150), (1350, -2850, 9495)), 0, 0, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0080 : BasePool := (.node gPool8p13_pool13_part_0078
    gPool8p13_pool13_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0081 : BasePool := (.leaf ⟨((-1495, 8050,
    -5750), (-2990, -5911, -7498), (-9430, 598, 3289)), 4, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0082 : BasePool := (.leaf ⟨((-6345, 5130, 5790),
    (-6090, 1305, -7830), (-4770, -8490, 2295)), 0, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0083 : BasePool := (.node gPool8p13_pool13_part_0081
    gPool8p13_pool13_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0084 : BasePool := (.node gPool8p13_pool13_part_0080
    gPool8p13_pool13_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0085 : BasePool := (.leaf ⟨((4455,
    8730, -2010), (-6090, 1305, -7830), (-6570, 4710, 5895)), 0, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0086 : BasePool := (.leaf ⟨((2745, -4950,
    -8250), (-8250, -5625, 630), (-4950, 6630, -5625)), 0, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0087 : BasePool := (.node gPool8p13_pool13_part_0085
    gPool8p13_pool13_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0088 : BasePool := (.leaf ⟨((-2745,
    -3630, 8910), (-8910, 4455, -930), (-3630, -8190, -4455)), 0, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0089 : BasePool := (.leaf ⟨((-6647,
    7130, 2254), (6854, 7015, -1978), (-2990, 230, -9545)), 3, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0090 : BasePool := (.node gPool8p13_pool13_part_0088
    gPool8p13_pool13_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0091 : BasePool := (.node gPool8p13_pool13_part_0087
    gPool8p13_pool13_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0092 : BasePool := (.node gPool8p13_pool13_part_0084
    gPool8p13_pool13_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0093 : BasePool := (.node gPool8p13_pool13_part_0077
    gPool8p13_pool13_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0094 : BasePool := (.leaf ⟨((-855, 4470, -8910), (-3510,
    -8505, -3930), (-9330, 2790, 2295)), 0, 0, 22,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0095 : BasePool := (.leaf ⟨((3255, 6030, -7290), (-5310,
    7545, 3870), (7830, 2610, 5655)), 0, 0, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0096 : BasePool := (.node gPool8p13_pool13_part_0094
    gPool8p13_pool13_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0097 : BasePool := (.leaf ⟨((9225, 3870, 150), (-3630,
    8775,
    -3150), (-1350, 2850, 9495)), 0, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0098 : BasePool := (.leaf ⟨((7545, 6030, -2610), (5310,
    -3255, 7830), (3870, -7290, -5655)), 0, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0099 : BasePool := (.node gPool8p13_pool13_part_0097
    gPool8p13_pool13_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0100 : BasePool := (.node gPool8p13_pool13_part_0096
    gPool8p13_pool13_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0101 : BasePool := (.leaf ⟨((-5755, -3700, -7300),
    (-6700,
    -2995, 6800), (-4700, 8800, -755)), 1,
    0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0102 : BasePool := (.leaf ⟨((-3245, -8840, -3380),
    (-8840,
    1555, 4420), (-3380, 4420, -8315)), 1, 0,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0103 : BasePool := (.node gPool8p13_pool13_part_0101
    gPool8p13_pool13_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0104 : BasePool := (.leaf ⟨((325, -6380, 7700), (-7700,
    -5075, -3880), (6380, -5800, -5075)), 2,
    0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0105 : BasePool := (.leaf ⟨((-4045, -9040, 1420), (1760,
    755, 9820), (-8980, 4220, 1285)), 2, 0, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0106 : BasePool := (.node gPool8p13_pool13_part_0104
    gPool8p13_pool13_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0107 : BasePool := (.node gPool8p13_pool13_part_0103
    gPool8p13_pool13_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0108 : BasePool := (.node gPool8p13_pool13_part_0100
    gPool8p13_pool13_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0109 : BasePool := (.leaf ⟨((9845, 1240, 1280), (-1240,
    -395, 9920), (1280, -9920,
    -235)), 3, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0110 : BasePool := (.leaf ⟨((9605, 2020, 1940), (2780,
    -6035, -7480), (-340, 7720, -6355)),
    3, 0, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0111 : BasePool := (.node gPool8p13_pool13_part_0109
    gPool8p13_pool13_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0112 : BasePool := (.leaf ⟨((2005, 7960, -5720), (-6040,
    -3595, -7120), (-7720, 4880,
    4085)), 1, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0113 : BasePool := (.leaf ⟨((3445, -6080, -7160), (-8320,
    -5515, 680), (-4360, 5720,
    -6955)), 1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0114 : BasePool := (.node gPool8p13_pool13_part_0112
    gPool8p13_pool13_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0115 : BasePool := (.node gPool8p13_pool13_part_0111
    gPool8p13_pool13_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0116 : BasePool := (.leaf ⟨((9365, -3520, 80), (-3520,
    -9355, 440), (-80,
    -440, -9995)), 1, 0, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0117 : BasePool := (.leaf ⟨((6955, 1960, -6920), (-4840,
    -5845, -6520), (-5320,
    7880, -3115)), 1, 0, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0118 : BasePool := (.node gPool8p13_pool13_part_0116
    gPool8p13_pool13_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0119 : BasePool := (.leaf ⟨((4805, 8660, 1420), (-6740,
    2605, 6920), (5620,
    -4280, 7085)), 2, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0120 : BasePool := (.leaf ⟨((7795, -6080, -1540), (5680,
    7885, -2380), (2660, 980,
    9595)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0121 : BasePool := (.node gPool8p13_pool13_part_0119
    gPool8p13_pool13_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0122 : BasePool := (.node gPool8p13_pool13_part_0118
    gPool8p13_pool13_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0123 : BasePool := (.node gPool8p13_pool13_part_0115
    gPool8p13_pool13_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0124 : BasePool := (.node gPool8p13_pool13_part_0108
    gPool8p13_pool13_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0125 : BasePool := (.node gPool8p13_pool13_part_0093
    gPool8p13_pool13_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0126 : BasePool := (.node gPool8p13_pool13_part_0062
    gPool8p13_pool13_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0127 : BasePool := (.leaf ⟨((-9005, 1240,
    -4180), (4360, 2605, -8620), (20, -9580, -2885)), 2, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0128 : BasePool := (.leaf ⟨((9605, 2540, 1180),
    (2740, -9395, -2080), (580, 2320, -9715)), 2, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0129 : BasePool := (.node gPool8p13_pool13_part_0127
    gPool8p13_pool13_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0130 : BasePool := (.leaf ⟨((5675, 8120,
    -1400), (-1400, -725, -9880), (-8120, 5800, 725)), 2, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0131 : BasePool := (.leaf ⟨((1595, 7220, -6740),
    (6380, -5965, -4880), (-7540, -3520, -5555)), 2, 0, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0132 : BasePool := (.node gPool8p13_pool13_part_0130
    gPool8p13_pool13_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0133 : BasePool := (.node gPool8p13_pool13_part_0129
    gPool8p13_pool13_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0134 : BasePool := (.leaf ⟨((3445,
    9160, -2080), (4040, -3445, -8480), (-8480, 2080, -4885)), 2, 0, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0135 : BasePool := (.leaf ⟨((-5755,
    6700, 4700), (-3700, 2995, -8800), (-7300, -6800, 755)), 3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0136 : BasePool := (.node gPool8p13_pool13_part_0134
    gPool8p13_pool13_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0137 : BasePool := (.leaf ⟨((-9995, 440, -80), (-440,
    -9355,
    3520), (80, 3520, 9365)), 3, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0138 : BasePool := (.leaf ⟨((-965,
    -5380, 8380), (-4220, -7405, -5240), (9020, -4040, -1555)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0139 : BasePool := (.node gPool8p13_pool13_part_0137
    gPool8p13_pool13_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0140 : BasePool := (.node gPool8p13_pool13_part_0136
    gPool8p13_pool13_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0141 : BasePool := (.node gPool8p13_pool13_part_0133
    gPool8p13_pool13_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0142 : BasePool := (.leaf ⟨((3955, 9020, -1760), (-6820,
    4165, 6020), (6160, -1180, 7795)), 3, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0143 : BasePool := (.leaf ⟨((-8005, -1100, 5900), (5900,
    -3245, 7400), (1100, 9400, 3245)), 3, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0144 : BasePool := (.node gPool8p13_pool13_part_0142
    gPool8p13_pool13_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0145 : BasePool := (.leaf ⟨((9365, 3280, 1280), (3280,
    -6805, -6560), (-1280, 6560, -7445)), 3, 0, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0146 : BasePool := (.leaf ⟨((245, -5840, 8120), (-9040,
    -3605, -2320), (4280, -7280, -5365)), 3, 0, 21,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0147 : BasePool := (.node gPool8p13_pool13_part_0145
    gPool8p13_pool13_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0148 : BasePool := (.node gPool8p13_pool13_part_0144
    gPool8p13_pool13_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0149 : BasePool := (.leaf ⟨((3475, 200, -9380), (-8120,
    5075, -2900), (4700, 8620, 1925)), 3,
    0, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0150 : BasePool := (.leaf ⟨((4595, -4640, -7580), (-2960,
    -8845, 3620), (-8380, 580, -5435)), 4, 0,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0151 : BasePool := (.node gPool8p13_pool13_part_0149
    gPool8p13_pool13_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0152 : BasePool := (.leaf ⟨((7955, 6040, 580), (4360,
    -6355,
    6380), (4220, -4820, -7685)), 4, 0,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0153 : BasePool := (.leaf ⟨((-8845, -2960, -3620),
    (-4640,
    4595, 7580), (-580, 8380, -5435)), 4, 0, 2,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0154 : BasePool := (.node gPool8p13_pool13_part_0152
    gPool8p13_pool13_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0155 : BasePool := (.node gPool8p13_pool13_part_0151
    gPool8p13_pool13_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0156 : BasePool := (.node gPool8p13_pool13_part_0148
    gPool8p13_pool13_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0157 : BasePool := (.node gPool8p13_pool13_part_0141
    gPool8p13_pool13_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0158 : BasePool := (.leaf ⟨((-9715, -1280, 2020), (-2320,
    2995, -9260),
    (580, -9460, -3205)), 4, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0159 : BasePool := (.leaf ⟨((-4805, -5620, 6740), (-1420,
    -7085, -6920),
    (8660, -4280, 2605)), 4, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0160 : BasePool := (.node gPool8p13_pool13_part_0158
    gPool8p13_pool13_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0161 : BasePool := (.leaf ⟨((3835, 620, -9220), (8980,
    -2605, 3560),
    (-2180, -9640, -1555)), 4, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0162 : BasePool := (.leaf ⟨((-8005, 5380, -2660), (-4420,
    -2285, 8680),
    (4060, 8120, 4205)), 4, 0, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0163 : BasePool := (.node gPool8p13_pool13_part_0161
    gPool8p13_pool13_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0164 : BasePool := (.node gPool8p13_pool13_part_0160
    gPool8p13_pool13_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0165 : BasePool := (.leaf ⟨((7795, -5020, -3760), (-4220,
    -8635, 2780), (-4640, -580, -8845)), 4, 0, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0166 : BasePool := (.leaf ⟨((2985, 3870, -8730), (1098,
    -9225,
    -3714), (-9486, 150, -3177)), 0, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0167 : BasePool := (.node gPool8p13_pool13_part_0165
    gPool8p13_pool13_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0168 : BasePool := (.leaf ⟨((-6087, -2790, -7434),
    (-5166,
    8505, 1038), (6030, 4470, -6615)), 0, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0169 : BasePool := (.leaf ⟨((-1305, -5130, 8490), (9918,
    -825,
    1026), (174, 8550, 5193)), 0, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0170 : BasePool := (.node gPool8p13_pool13_part_0168
    gPool8p13_pool13_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0171 : BasePool := (.node gPool8p13_pool13_part_0167
    gPool8p13_pool13_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0172 : BasePool := (.node gPool8p13_pool13_part_0164
    gPool8p13_pool13_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0173 : BasePool := (.leaf ⟨((-5193, -7626,
    -3870), (3090, -5895, 7470), (-7974, 2682, 5415)), 0, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0174 : BasePool := (.leaf ⟨((-8775, 342, -4794),
    (-3870, 5415, 7470), (2850, 8406, -4617)), 0, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0175 : BasePool := (.node gPool8p13_pool13_part_0173
    gPool8p13_pool13_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0176 : BasePool := (.leaf ⟨((-1305, -9222,
    3654), (-9870, 1575, 450), (-990, -3546, -9303)), 0, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0177 : BasePool := (.leaf ⟨((-9495, 630, -3090),
    (3150, 2361, -9198), (150, -9702, -2439)), 0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0178 : BasePool := (.node gPool8p13_pool13_part_0176
    gPool8p13_pool13_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0179 : BasePool := (.node gPool8p13_pool13_part_0175
    gPool8p13_pool13_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0180 : BasePool := (.leaf ⟨((7575, -162,
    -6534), (-5130, -6345, -5790), (-4050, 7734, -4887)), 0, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0181 : BasePool := (.leaf ⟨((-7305, 3654,
    5778), (-1890, 7047, -6846), (-6570, -6090, -4455)), 0, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0182 : BasePool := (.node gPool8p13_pool13_part_0180
    gPool8p13_pool13_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0183 : BasePool := (.leaf ⟨((-6955,
    -4360, 5720), (-7160, 3445, -6080), (680, -8320, -5515)), 1, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0184 : BasePool := (.leaf ⟨((-7795,
    1280, 6140), (4880, -4915, 7220), (3940, 8620, 3205)), 1, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0185 : BasePool := (.node gPool8p13_pool13_part_0183
    gPool8p13_pool13_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0186 : BasePool := (.node gPool8p13_pool13_part_0182
    gPool8p13_pool13_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0187 : BasePool := (.node gPool8p13_pool13_part_0179
    gPool8p13_pool13_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0188 : BasePool := (.node gPool8p13_pool13_part_0172
    gPool8p13_pool13_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0189 : BasePool := (.node gPool8p13_pool13_part_0157
    gPool8p13_pool13_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0190 : BasePool := (.leaf ⟨((-9715, -2080, -1180), (2320,
    -9395, -2540), (-580, -2740,
    9605)), 1, 0, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0191 : BasePool := (.leaf ⟨((-6125, 5380, 5800), (-700,
    -7675, 6380), (7880, 3500, 5075)),
    1, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0192 : BasePool := (.node gPool8p13_pool13_part_0190
    gPool8p13_pool13_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0193 : BasePool := (.leaf ⟨((245, 2000, -9800), (10000,
    -245, 200), (-200, -9800, -2005)),
    2, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0194 : BasePool := (.leaf ⟨((-8845, -580, -4640), (3620,
    5435, -7580), (2960, -8380, -4595)), 2, 0,
    9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0195 : BasePool := (.node gPool8p13_pool13_part_0193
    gPool8p13_pool13_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0196 : BasePool := (.node gPool8p13_pool13_part_0192
    gPool8p13_pool13_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0197 : BasePool := (.leaf ⟨((7955, -6040, 580), (-4360,
    -6355, -6380), (4220, 4820,
    -7685)), 2, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0198 : BasePool := (.leaf ⟨((5845, 7880, 1960), (-6520,
    3115, 6920), (4840, -5320, 6955)),
    3, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0199 : BasePool := (.node gPool8p13_pool13_part_0197
    gPool8p13_pool13_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0200 : BasePool := (.leaf ⟨((9395, 640, -3380), (3440,
    -1805, 9220), (-20, -9820, -1915)),
    4, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0201 : BasePool := (.leaf ⟨((-2605, -3560, 8980), (9640,
    -1555, 2180), (620, 9220, 3835)), 4, 0, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0202 : BasePool := (.node gPool8p13_pool13_part_0200
    gPool8p13_pool13_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0203 : BasePool := (.node gPool8p13_pool13_part_0199
    gPool8p13_pool13_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0204 : BasePool := (.node gPool8p13_pool13_part_0196
    gPool8p13_pool13_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0205 : BasePool := (.leaf ⟨((7795, -3760, -5020), (-4640,
    -8845, -580), (-4220,
    2780, -8635)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0206 : BasePool := (.leaf ⟨((-5965, -6380, -4880),
    (-7220,
    1595, 6740), (-3520, 7540,
    -5555)), 4, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0207 : BasePool := (.node gPool8p13_pool13_part_0205
    gPool8p13_pool13_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0208 : BasePool := (.leaf ⟨((-5555, 4880, 6740), (-3520,
    5965, -7220), (-7540,
    -6380, -1595)), 4, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0209 : BasePool := (.leaf ⟨((9605, 580, 2740), (1180,
    -9715,
    -2080), (2540, 2320,
    -9395)), 4, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0210 : BasePool := (.node gPool8p13_pool13_part_0208
    gPool8p13_pool13_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0211 : BasePool := (.node gPool8p13_pool13_part_0207
    gPool8p13_pool13_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0212 : BasePool := (.leaf ⟨((-9395, 3440, 20), (640,
    1805,
    -9820), (-3380,
    -9220, -1915)), 4, 0, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0213 : BasePool := (.leaf ⟨((9369, -3510, 42), (-1890,
    -5145, -8370), (2958, 7830,
    -5481)), 0, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0214 : BasePool := (.node gPool8p13_pool13_part_0212
    gPool8p13_pool13_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0215 : BasePool := (.leaf ⟨((-3879, -6030, 6978), (-90,
    -7545, -6570), (9222,
    -2610, 2871)), 0, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0216 : BasePool := (.leaf ⟨((-3255, -7830, 5310), (-9198,
    1305, -3714), (2214,
    -6090, -7623)), 0, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0217 : BasePool := (.node gPool8p13_pool13_part_0215
    gPool8p13_pool13_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0218 : BasePool := (.node gPool8p13_pool13_part_0214
    gPool8p13_pool13_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0219 : BasePool := (.node gPool8p13_pool13_part_0211
    gPool8p13_pool13_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0220 : BasePool := (.node gPool8p13_pool13_part_0204
    gPool8p13_pool13_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0221 : BasePool := (.leaf ⟨((7929, -6090, -378),
    (1470, 1305, 9810), (-5922, -7830, 1929)), 0, 2, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0222 : BasePool := (.leaf ⟨((-7575, -5130, 4050), (162,
    -6345, -7734), (6534, -5790, 4887)), 0, 2, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0223 : BasePool := (.node gPool8p13_pool13_part_0221
    gPool8p13_pool13_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0224 : BasePool := (.leaf ⟨((-6327, -6630, 4014),
    (4386, -7335, -5202), (6390, -1530, 7545)), 0, 2, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0225 : BasePool := (.leaf ⟨((5481, 7830, -2958),
    (-8370, 5145, -1890), (42, 3510, 9369)), 0, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0226 : BasePool := (.node gPool8p13_pool13_part_0224
    gPool8p13_pool13_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0227 : BasePool := (.node gPool8p13_pool13_part_0223
    gPool8p13_pool13_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0228 : BasePool := (.leaf ⟨((567, -6930,
    7194), (-9306, -2985, -2142), (3630, -6570, -6615)), 0, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0229 : BasePool := (.leaf ⟨((-6873, -2790,
    6714), (6786, 855, 7302), (-2610, 9570, 1305)), 0, 3, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0230 : BasePool := (.node gPool8p13_pool13_part_0228
    gPool8p13_pool13_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0231 : BasePool := (.leaf ⟨((3177, 150,
    -9486), (3714, -9225, 1098), (-8730, -3870, -2985)), 0, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0232 : BasePool := (.leaf ⟨((9657, -1770,
    -1926), (174, 7785, -6282), (2610, 6030, 7545)), 0, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0233 : BasePool := (.node gPool8p13_pool13_part_0231
    gPool8p13_pool13_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0234 : BasePool := (.node gPool8p13_pool13_part_0230
    gPool8p13_pool13_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0235 : BasePool := (.node gPool8p13_pool13_part_0227
    gPool8p13_pool13_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0236 : BasePool := (.leaf ⟨((-9351, -3510, -582), (2610,
    -5655, -7830), (2418, -7470, 6201)), 0, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0237 : BasePool := (.leaf ⟨((-1767, -5130, 8406), (-4194,
    -7335, -5358), (8910, -4470, -855)), 0, 3, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0238 : BasePool := (.node gPool8p13_pool13_part_0236
    gPool8p13_pool13_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0239 : BasePool := (.leaf ⟨((-9975, -450, 630), (774,
    -5607,
    8250), (-18, 8274, 5625)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0240 : BasePool := (.leaf ⟨((-7641, -4662, 4470), (3762,
    -8841, -2790), (5250, -450, 8505)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0241 : BasePool := (.node gPool8p13_pool13_part_0239
    gPool8p13_pool13_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0242 : BasePool := (.node gPool8p13_pool13_part_0238
    gPool8p13_pool13_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0243 : BasePool := (.leaf ⟨((-1305, -2610, 9570), (6714,
    6873, 2790), (-7302, 6786, 855)), 0, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0244 : BasePool := (.leaf ⟨((7305, -6390, -2430), (-5454,
    -3303, -7710), (4122, 6954, -5895)), 0, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0245 : BasePool := (.node gPool8p13_pool13_part_0243
    gPool8p13_pool13_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0246 : BasePool := (.leaf ⟨((4521, 522, -8910), (8478,
    2871,
    4470), (2790, -9570, 855)), 0, 4, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0247 : BasePool := (.leaf ⟨((-8247, 4446, -3510), (-3510,
    855, 9330), (4446, 8922, 855)), 0, 4, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0248 : BasePool := (.node gPool8p13_pool13_part_0246
    gPool8p13_pool13_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0249 : BasePool := (.node gPool8p13_pool13_part_0245
    gPool8p13_pool13_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0250 : BasePool := (.node gPool8p13_pool13_part_0242
    gPool8p13_pool13_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0251 : BasePool := (.node gPool8p13_pool13_part_0235
    gPool8p13_pool13_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0252 : BasePool := (.node gPool8p13_pool13_part_0220
    gPool8p13_pool13_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0253 : BasePool := (.node gPool8p13_pool13_part_0189
    gPool8p13_pool13_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0254 : BasePool := (.node gPool8p13_pool13_part_0126
    gPool8p13_pool13_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0255 : BasePool := (.leaf ⟨((8505, 5250, -450), (3930,
    -5751,
    7182), (3510, -6282, -6951)), 0, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0256 : BasePool := (.leaf ⟨((-9225, 1098, 3714), (3870,
    2985, 8730),
    (-150, 9486, -3177)), 0, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0257 : BasePool := (.node gPool8p13_pool13_part_0255
    gPool8p13_pool13_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0258 : BasePool := (.leaf ⟨((7785, 6282, -174), (6030,
    -7545, -2610),
    (-1770, 1926, -9657)), 0, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0259 : BasePool := (.leaf ⟨((-7305, -5778, -3654),
    (-6570,
    4455, 6090),
    (-1890, 6846, -7047)), 0, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0260 : BasePool := (.node gPool8p13_pool13_part_0258
    gPool8p13_pool13_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0261 : BasePool := (.node gPool8p13_pool13_part_0257
    gPool8p13_pool13_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0262 : BasePool := (.leaf ⟨((-5145, -7830, 3510), (8370,
    -5481, 42), (1890, 2958, 9369)), 0, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0263 : BasePool := (.leaf ⟨((-7305, 3654, -5778), (-1890,
    7047,
    6846), (6570, 6090, -4455)), 0, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0264 : BasePool := (.node gPool8p13_pool13_part_0262
    gPool8p13_pool13_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0265 : BasePool := (.leaf ⟨((8505, -3930, 3510), (-5250,
    -5751,
    6282), (-450, -7182, -6951)), 0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0266 : BasePool := (.leaf ⟨((-8775, -1386, 4602), (3150,
    5577,
    7686), (-3630, 8190, -4455)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0267 : BasePool := (.node gPool8p13_pool13_part_0265
    gPool8p13_pool13_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0268 : BasePool := (.node gPool8p13_pool13_part_0264
    gPool8p13_pool13_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0269 : BasePool := (.node gPool8p13_pool13_part_0261
    gPool8p13_pool13_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0270 : BasePool := (.leaf ⟨((8505, 450,
    -5250), (-2790, 8841, -3762), (4470, 4662, 7641)), 0, 5, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0271 : BasePool := (.leaf ⟨((-4455, -8910,
    -930), (8730, -4551, 1782), (-2010, -18, 9801)), 0, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0272 : BasePool := (.node gPool8p13_pool13_part_0270
    gPool8p13_pool13_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0273 : BasePool := (.leaf ⟨((-855, 6786,
    -7302), (-2790, 6873, 6714), (9570, 2610, 1305)), 0, 5, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0274 : BasePool := (.leaf ⟨((-6345, -7470,
    -2010), (-5130, 6009, -6138), (5790, -2862, -7641)), 0, 5, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0275 : BasePool := (.node gPool8p13_pool13_part_0273
    gPool8p13_pool13_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0276 : BasePool := (.node gPool8p13_pool13_part_0272
    gPool8p13_pool13_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0277 : BasePool := (.leaf ⟨((6615, 7506, 42), (-6570,
    5817,
    -4806), (-3630, 3150, 8775)), 0, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0278 : BasePool := (.leaf ⟨((3255,
    1494, -9342), (-1890, 9783, 906), (9270, 1470, 3465)), 0, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0279 : BasePool := (.node gPool8p13_pool13_part_0277
    gPool8p13_pool13_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0280 : BasePool := (.leaf ⟨((9495,
    498, -3114), (1770, 7335, 6570), (2610, -6786, 6873)), 0, 6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0281 : BasePool := (.leaf ⟨((1305, 990,
    -9870), (7830, 6009, 1638), (6090, -7938, 9)), 0, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0282 : BasePool := (.node gPool8p13_pool13_part_0280
    gPool8p13_pool13_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0283 : BasePool := (.node gPool8p13_pool13_part_0279
    gPool8p13_pool13_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0284 : BasePool := (.node gPool8p13_pool13_part_0276
    gPool8p13_pool13_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0285 : BasePool := (.node gPool8p13_pool13_part_0269
    gPool8p13_pool13_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0286 : BasePool := (.leaf ⟨((-3255, 450, 9450), (-7830,
    5481, -2958), (-5310, -8358, -1431)), 0, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0287 : BasePool := (.leaf ⟨((6345, -7182, -2874), (630,
    -3225, 9450), (-7710, -6174, -1593)), 0, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0288 : BasePool := (.node gPool8p13_pool13_part_0286
    gPool8p13_pool13_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0289 : BasePool := (.leaf ⟨((2605, 9580, 1240), (8620,
    -2885, 4180), (4360, -20, -9005)), 1, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0290 : BasePool := (.leaf ⟨((-7675, 6380, 700), (3500,
    5075,
    -7880), (-5380, -5800, -6125)), 2, 0, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0291 : BasePool := (.node gPool8p13_pool13_part_0289
    gPool8p13_pool13_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0292 : BasePool := (.node gPool8p13_pool13_part_0288
    gPool8p13_pool13_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0293 : BasePool := (.leaf ⟨((-2005, -7720, 6040), (-5720,
    -4085, -7120), (7960, -4880, -3595)), 2,
    0, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0294 : BasePool := (.leaf ⟨((7405, -6460, -1880), (-1660,
    955, -9820), (6520, 7580, -365)), 3, 0, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0295 : BasePool := (.node gPool8p13_pool13_part_0293
    gPool8p13_pool13_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0296 : BasePool := (.leaf ⟨((-9325, 3100, 1880), (3620,
    7675, 5300), (200, 5620, -8275)), 3, 0, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0297 : BasePool := (.leaf ⟨((-3605, -9040, 2320), (-5840,
    245, -8120), (7280, -4280, -5365)), 3, 0, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0298 : BasePool := (.node gPool8p13_pool13_part_0296
    gPool8p13_pool13_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0299 : BasePool := (.node gPool8p13_pool13_part_0295
    gPool8p13_pool13_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0300 : BasePool := (.node gPool8p13_pool13_part_0292
    gPool8p13_pool13_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0301 : BasePool := (.leaf ⟨((-9995, 80, 440), (-80, 9365,
    -3520), (-440, -3520,
    -9355)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0302 : BasePool := (.leaf ⟨((1165, 9920, -580), (-1520,
    755,
    9860), (9820, -1060, 1595)),
    4, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0303 : BasePool := (.node gPool8p13_pool13_part_0301
    gPool8p13_pool13_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0304 : BasePool := (.leaf ⟨((9495, -1770, 2610), (498,
    -7335, -6786), (3114, 6570, -6873)),
    0, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0305 : BasePool := (.leaf ⟨((-4089, -7830, 4698), (-8910,
    2295, -3930), (1998, -5790, -7911)), 0, 2,
    4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0306 : BasePool := (.node gPool8p13_pool13_part_0304
    gPool8p13_pool13_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0307 : BasePool := (.node gPool8p13_pool13_part_0303
    gPool8p13_pool13_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0308 : BasePool := (.leaf ⟨((9225, -3630, 1350), (-2202,
    -7785, -5886), (3186, 5130,
    -7977)), 0, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0309 : BasePool := (.leaf ⟨((8217, 150, 5706), (-2094,
    -9225, 3258), (5310, -3870, -7545)),
    0, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0310 : BasePool := (.node gPool8p13_pool13_part_0308
    gPool8p13_pool13_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0311 : BasePool := (.leaf ⟨((-8679, -4950, -522), (990,
    -2745, 9570), (-4878, 8250, 2871)),
    0, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0312 : BasePool := (.leaf ⟨((-9513, 450, 3066), (234,
    9975,
    -738), (-3090, -630, -9495)), 0, 2, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0313 : BasePool := (.node gPool8p13_pool13_part_0311
    gPool8p13_pool13_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0314 : BasePool := (.node gPool8p13_pool13_part_0310
    gPool8p13_pool13_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0315 : BasePool := (.node gPool8p13_pool13_part_0307
    gPool8p13_pool13_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0316 : BasePool := (.node gPool8p13_pool13_part_0300
    gPool8p13_pool13_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0317 : BasePool := (.node gPool8p13_pool13_part_0285
    gPool8p13_pool13_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0318 : BasePool := (.leaf ⟨((5655, 7830, -2610), (-8082,
    5895, 174),
    (1674, 2010, 9657)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0319 : BasePool := (.leaf ⟨((5655, 7830, -2610), (1278,
    2295, 9654), (8154,
    -5790, 297)), 0, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0320 : BasePool := (.node gPool8p13_pool13_part_0318
    gPool8p13_pool13_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0321 : BasePool := (.leaf ⟨((7047, -6090, -3654), (1554,
    6345, -7578),
    (6930, 4770, 5415)), 0, 2, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0322 : BasePool := (.leaf ⟨((7641, 5250, 3762), (-4470,
    8505, -2790), (-4662,
    450, 8841)), 0, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0323 : BasePool := (.node gPool8p13_pool13_part_0321
    gPool8p13_pool13_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0324 : BasePool := (.node gPool8p13_pool13_part_0320
    gPool8p13_pool13_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0325 : BasePool := (.leaf ⟨((4599, 6570, -5982), (1890,
    -7305,
    -6570), (-8682, 1890, -4599)), 0, 3, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0326 : BasePool := (.leaf ⟨((-8247, 4446, 3510), (-3510,
    855,
    -9330), (-4446, -8922, 855)), 0, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0327 : BasePool := (.node gPool8p13_pool13_part_0325
    gPool8p13_pool13_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0328 : BasePool := (.leaf ⟨((-5751, -7182, -3930), (6282,
    -6951, 3510), (-5250, -450, 8505)), 0, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0329 : BasePool := (.leaf ⟨((7977, -5886, 1350), (-5130,
    -7785,
    -3630), (3186, 2202, -9225)), 0, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0330 : BasePool := (.node gPool8p13_pool13_part_0328
    gPool8p13_pool13_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0331 : BasePool := (.node gPool8p13_pool13_part_0327
    gPool8p13_pool13_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0332 : BasePool := (.node gPool8p13_pool13_part_0324
    gPool8p13_pool13_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0333 : BasePool := (.leaf ⟨((2727, 8814,
    -3870), (2010, -4455, -8730), (-9414, 1602, -2985)), 0, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0334 : BasePool := (.leaf ⟨((7065, 6930,
    -1470), (-6426, 7143, 2790), (2982, -1026, 9495)), 0, 4, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0335 : BasePool := (.node gPool8p13_pool13_part_0333
    gPool8p13_pool13_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0336 : BasePool := (.leaf ⟨((9783, 906,
    -1890), (1470, 3465, 9270), (1494, -9342, 3255)), 0, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0337 : BasePool := (.leaf ⟨((-5415, 3870, 7470),
    (7974, 5193, 3090), (-2682, 7626, -5895)), 0, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0338 : BasePool := (.node gPool8p13_pool13_part_0336
    gPool8p13_pool13_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0339 : BasePool := (.node gPool8p13_pool13_part_0335
    gPool8p13_pool13_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0340 : BasePool := (.leaf ⟨((5751,
    -5118, -6390), (-7818, -5751, -2430), (-2430, 6390, -7305)), 0, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0341 : BasePool := (.leaf ⟨((-8793,
    774, 4710), (4770, 1065, 8730), (174, 9918, -1305)), 0, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0342 : BasePool := (.node gPool8p13_pool13_part_0340
    gPool8p13_pool13_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0343 : BasePool := (.leaf ⟨((8439,
    4698, 2610), (5202, -8361, -1770), (1350, 2850, -9495)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0344 : BasePool := (.leaf ⟨((2985, 6570,
    -6930), (-8334, 5337, 1470), (4662, 5334, 7065)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0345 : BasePool := (.node gPool8p13_pool13_part_0343
    gPool8p13_pool13_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0346 : BasePool := (.node gPool8p13_pool13_part_0342
    gPool8p13_pool13_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0347 : BasePool := (.node gPool8p13_pool13_part_0339
    gPool8p13_pool13_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0348 : BasePool := (.node gPool8p13_pool13_part_0332
    gPool8p13_pool13_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0349 : BasePool := (.leaf ⟨((-7929, 5922, -1470), (-378,
    1929, 9810), (6090, 7830, -1305)), 0, 4, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0350 : BasePool := (.leaf ⟨((7545, -5310, -3870), (-5706,
    -8217, 150), (-3258, 2094, -9225)), 0, 4, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0351 : BasePool := (.node gPool8p13_pool13_part_0349
    gPool8p13_pool13_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0352 : BasePool := (.leaf ⟨((-4455, -8190, 3630), (6570,
    -231, 7542), (-6090, 5742, 5481)), 0, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0353 : BasePool := (.leaf ⟨((3255, 7290, -6030), (450,
    -6489, -7602), (-9450, 2202, -2439)), 0, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0354 : BasePool := (.node gPool8p13_pool13_part_0352
    gPool8p13_pool13_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0355 : BasePool := (.node gPool8p13_pool13_part_0351
    gPool8p13_pool13_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0356 : BasePool := (.leaf ⟨((-9495, 3066, 738), (3090,
    9513,
    234), (-630, 450, -9975)), 0, 5, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0357 : BasePool := (.leaf ⟨((-7335, 5358, 4194), (-4470,
    855, -8910), (-5130, -8406, 1767)), 0, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0358 : BasePool := (.node gPool8p13_pool13_part_0356
    gPool8p13_pool13_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0359 : BasePool := (.leaf ⟨((3255, 9270, -1890), (-4050,
    -441, -9138), (-8550, 3738, 3609)), 0, 5, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0360 : BasePool := (.leaf ⟨((-6615, 6846, 3078), (4470,
    297,
    8946), (6030, 7290, -3255)), 0, 5, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0361 : BasePool := (.node gPool8p13_pool13_part_0359
    gPool8p13_pool13_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0362 : BasePool := (.node gPool8p13_pool13_part_0358
    gPool8p13_pool13_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0363 : BasePool := (.node gPool8p13_pool13_part_0355
    gPool8p13_pool13_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0364 : BasePool := (.leaf ⟨((-1305, -9918, -174), (-8730,
    1065, 4770), (-4710, 774, -8793)),
    0, 5, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0365 : BasePool := (.leaf ⟨((-4455, 930, 8910), (-2010,
    -9801, 18), (8730, -1782, 4551)), 0, 6, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0366 : BasePool := (.node gPool8p13_pool13_part_0364
    gPool8p13_pool13_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0367 : BasePool := (.leaf ⟨((-4455, -6570, -6090),
    (-8190,
    231, 5742), (-3630, 7542, -5481)), 0, 6,
    15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0368 : BasePool := (.leaf ⟨((-8775, -4794, 342), (-2850,
    4617, -8406), (3870, -7470, -5415)), 0, 6, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0369 : BasePool := (.node gPool8p13_pool13_part_0367
    gPool8p13_pool13_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0370 : BasePool := (.node gPool8p13_pool13_part_0366
    gPool8p13_pool13_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0371 : BasePool := (.leaf ⟨((-7335, 4386, 5202), (-6630,
    -6327, -4014), (1530, -6390,
    7545)), 0, 6, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0372 : BasePool := (.leaf ⟨((-3205, -9460, 580), (-9260,
    2995, -2320), (2020, -1280,
    -9715)), 2, 0, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0373 : BasePool := (.node gPool8p13_pool13_part_0371
    gPool8p13_pool13_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0374 : BasePool := (.leaf ⟨((8435, 2980, 4480), (5380,
    -4795, -6940), (80, 8260,
    -5645)), 4, 0, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0375 : BasePool := (.leaf ⟨((-1305, -8730, 4710), (9918,
    -1065, 774), (-174, 4770,
    8793)), 0, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0376 : BasePool := (.node gPool8p13_pool13_part_0374
    gPool8p13_pool13_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0377 : BasePool := (.node gPool8p13_pool13_part_0373
    gPool8p13_pool13_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0378 : BasePool := (.node gPool8p13_pool13_part_0370
    gPool8p13_pool13_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0379 : BasePool := (.node gPool8p13_pool13_part_0363
    gPool8p13_pool13_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0380 : BasePool := (.node gPool8p13_pool13_part_0348
    gPool8p13_pool13_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0381 : BasePool := (.node gPool8p13_pool13_part_0317
    gPool8p13_pool13_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0382 : BasePool := (.leaf ⟨((7641, 5250,
    -3762), (-4470, 8505, 2790), (4662, -450, 8841)), 0, 2, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0383 : BasePool := (.leaf ⟨((-1593, -9450,
    -2874), (6174, -3225, 7182), (-7710, -630, 6345)), 0, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0384 : BasePool := (.node gPool8p13_pool13_part_0382
    gPool8p13_pool13_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0385 : BasePool := (.leaf ⟨((-9225,
    3870, -150), (-3258, -7545, 5706), (2094, 5310, 8217)), 0, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0386 : BasePool := (.leaf ⟨((8631, 150,
    5058), (-1470, -9495, 2790), (4842, -3150, -8169)), 0, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0387 : BasePool := (.node gPool8p13_pool13_part_0385
    gPool8p13_pool13_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0388 : BasePool := (.node gPool8p13_pool13_part_0384
    gPool8p13_pool13_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0389 : BasePool := (.leaf ⟨((-4521, 2790, 8478), (8910,
    855,
    4470), (522, 9570, -2871)), 0, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0390 : BasePool := (.leaf ⟨((-6489,
    -450, 7602), (-7290, 3255, -6030), (-2202, -9450, -2439)), 0, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0391 : BasePool := (.node gPool8p13_pool13_part_0389
    gPool8p13_pool13_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0392 : BasePool := (.leaf ⟨((-2583, -7506, 6090), (3510,
    5145, 7830), (-9006, 4158, 1305)), 0, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0393 : BasePool := (.leaf ⟨((6009, 1638, -7830), (-7938,
    9,
    -6090), (-990, 9870, 1305)), 0, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0394 : BasePool := (.node gPool8p13_pool13_part_0392
    gPool8p13_pool13_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0395 : BasePool := (.node gPool8p13_pool13_part_0391
    gPool8p13_pool13_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0396 : BasePool := (.node gPool8p13_pool13_part_0388
    gPool8p13_pool13_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0397 : BasePool := (.leaf ⟨((-4953, -7146, -4950), (7470,
    -585, -6630), (4446, -6978, 5625)), 0, 4, 19,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0398 : BasePool := (.leaf ⟨((-4455, -6570, 6090), (-8190,
    231, -5742), (3630, -7542, -5481)), 0, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0399 : BasePool := (.node gPool8p13_pool13_part_0397
    gPool8p13_pool13_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0400 : BasePool := (.leaf ⟨((-7545, -5202, 4014), (-1530,
    7335, 6630), (-6390, 4386, -6327)), 0, 5, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0401 : BasePool := (.leaf ⟨((8505, 5166, -1038), (2790,
    -6087, -7434), (-4470, 6030, -6615)), 0, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0402 : BasePool := (.node gPool8p13_pool13_part_0400
    gPool8p13_pool13_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0403 : BasePool := (.node gPool8p13_pool13_part_0399
    gPool8p13_pool13_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0404 : BasePool := (.leaf ⟨((5755, 1420, -8060), (5116,
    -8315, 2188), (-6388, -5380, -5509)), 1, 2,
    1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0405 : BasePool := (.leaf ⟨((371, -5680, 8228), (-6128,
    -6635, -4304), (7900, -4880, -3725)), 1, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0406 : BasePool := (.node gPool8p13_pool13_part_0404
    gPool8p13_pool13_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0407 : BasePool := (.leaf ⟨((6203, 4820, -6196), (4540,
    -8645, -2180), (-6404, -1460, -7547)), 1, 2,
    1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0408 : BasePool := (.leaf ⟨((8917, 3160, 3256), (4360,
    -7955, -4220), (1256, 5180, -8467)), 1, 2, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0409 : BasePool := (.node gPool8p13_pool13_part_0407
    gPool8p13_pool13_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0410 : BasePool := (.node gPool8p13_pool13_part_0406
    gPool8p13_pool13_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0411 : BasePool := (.node gPool8p13_pool13_part_0403
    gPool8p13_pool13_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0412 : BasePool := (.node gPool8p13_pool13_part_0396
    gPool8p13_pool13_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0413 : BasePool := (.leaf ⟨((6139, 7900, 52), (6548,
    -5125,
    5564), (4420,
    -3380, -8315)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0414 : BasePool := (.leaf ⟨((3277, 2320, -9164), (2320,
    9205, 3160), (9164, -3160,
    2477)), 1, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0415 : BasePool := (.node gPool8p13_pool13_part_0413
    gPool8p13_pool13_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0416 : BasePool := (.leaf ⟨((-6637, -7480, -316), (-200,
    -245, 10000), (-7484,
    6640, 13)), 1, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0417 : BasePool := (.leaf ⟨((3643, 6700, -6476), (-8060,
    5755, 1420), (4676, 4700,
    7493)), 1, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0418 : BasePool := (.node gPool8p13_pool13_part_0416
    gPool8p13_pool13_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0419 : BasePool := (.node gPool8p13_pool13_part_0415
    gPool8p13_pool13_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0420 : BasePool := (.leaf ⟨((8659, -2900, -4088), (5012,
    5075, 7016), (40,
    -8120, 5845)), 1, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0421 : BasePool := (.leaf ⟨((-3835, -9220, 620), (-5876,
    1915, -7868), (7132, -3380,
    -6149)), 1, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0422 : BasePool := (.node gPool8p13_pool13_part_0420
    gPool8p13_pool13_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0423 : BasePool := (.leaf ⟨((5491, 6460, -5312), (6212,
    -7405, -2584), (-5600,
    -1880, -8075)), 1, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0424 : BasePool := (.leaf ⟨((77, -9940, 1136), (9940,
    205,
    1120), (-1136, 1120,
    9877)), 1, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0425 : BasePool := (.node gPool8p13_pool13_part_0423
    gPool8p13_pool13_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0426 : BasePool := (.node gPool8p13_pool13_part_0422
    gPool8p13_pool13_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0427 : BasePool := (.node gPool8p13_pool13_part_0419
    gPool8p13_pool13_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0428 : BasePool := (.leaf ⟨((8627, 4640, 2036), (4960,
    -8555,
    -1520), (1036, 2320, -9677)), 1, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0429 : BasePool := (.leaf ⟨((8555, -2320, 4640), (-4336,
    1715, 8852),
    (-2848, -9580, 461)), 1, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0430 : BasePool := (.node gPool8p13_pool13_part_0428
    gPool8p13_pool13_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0431 : BasePool := (.leaf ⟨((-4597, -8680, 1904), (-4760,
    595,
    -8780), (7504, -4940, -4403)), 1, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0432 : BasePool := (.leaf ⟨((-5365, 4280, 7280), (-3016,
    7085,
    -6388), (-7888, -5620, -2509)), 1, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0433 : BasePool := (.node gPool8p13_pool13_part_0431
    gPool8p13_pool13_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0434 : BasePool := (.node gPool8p13_pool13_part_0430
    gPool8p13_pool13_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0435 : BasePool := (.leaf ⟨((-1421, 7780, -6128),
    (-9628, 365, 2696), (2320, 6280, 7435)), 1, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0436 : BasePool := (.leaf ⟨((-7675, 3620, 5300), (-2636,
    5755, -7748), (-5852, -7340, -3461)), 1, 2, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0437 : BasePool := (.node gPool8p13_pool13_part_0435
    gPool8p13_pool13_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0438 : BasePool := (.leaf ⟨((6317, 200, -7756),
    (-6280, 6005, -4960), (4556, 8000, 3917)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0439 : BasePool := (.leaf ⟨((7301, -2740, -6268),
    (-2468, -9605, 1324), (-6380, 580, -7685)), 1, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0440 : BasePool := (.node gPool8p13_pool13_part_0438
    gPool8p13_pool13_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0441 : BasePool := (.node gPool8p13_pool13_part_0437
    gPool8p13_pool13_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0442 : BasePool := (.node gPool8p13_pool13_part_0434
    gPool8p13_pool13_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0443 : BasePool := (.node gPool8p13_pool13_part_0427
    gPool8p13_pool13_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0444 : BasePool := (.node gPool8p13_pool13_part_0412
    gPool8p13_pool13_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0445 : BasePool := (.leaf ⟨((9467, 2660, 1844), (-1100,
    8005, -5900), (-3044, 5380, 7867)), 1, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0446 : BasePool := (.leaf ⟨((-4235, -7880, 4480), (8584,
    -5075, -812), (2912, 3500, 8909)), 1, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0447 : BasePool := (.node gPool8p13_pool13_part_0445
    gPool8p13_pool13_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0448 : BasePool := (.leaf ⟨((-9485, 1120, 2980), (-3136,
    -1675, -9352), (-548, -9800, 1939)), 1, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0449 : BasePool := (.leaf ⟨((-5485, -7780, 3080), (5284,
    -365, 8488), (-6488, 6280, 4309)), 1, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0450 : BasePool := (.node gPool8p13_pool13_part_0448
    gPool8p13_pool13_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0451 : BasePool := (.node gPool8p13_pool13_part_0447
    gPool8p13_pool13_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0452 : BasePool := (.leaf ⟨((-9877, -1120, 1136), (-1120,
    -205, -9940), (1136, -9940, 77)), 1, 3,
    17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0453 : BasePool := (.leaf ⟨((8075, -1120, -5800), (-1856,
    8845, -4292), (5608, 4540, 6931)), 1, 3, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0454 : BasePool := (.node gPool8p13_pool13_part_0452
    gPool8p13_pool13_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0455 : BasePool := (.leaf ⟨((-5701, 6140, 5468), (-4532,
    3205, -8324), (-6860, -7220, 955)), 1, 3,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0456 : BasePool := (.leaf ⟨((4595, 7580, 4640), (-7396,
    365,
    6728), (4928, -6520, 5771)), 1, 3, 19,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0457 : BasePool := (.node gPool8p13_pool13_part_0455
    gPool8p13_pool13_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0458 : BasePool := (.node gPool8p13_pool13_part_0454
    gPool8p13_pool13_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0459 : BasePool := (.node gPool8p13_pool13_part_0451
    gPool8p13_pool13_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0460 : BasePool := (.leaf ⟨((8053, -4640, -3704), (-4480,
    -8845, 1340), (-3896, 580,
    -9197)), 1, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0461 : BasePool := (.leaf ⟨((-365, -1880, 9820), (-9976,
    725, -232), (-668, -9800,
    -1901)), 1, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0462 : BasePool := (.node gPool8p13_pool13_part_0460
    gPool8p13_pool13_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0463 : BasePool := (.leaf ⟨((5677, 6520, -5036), (-200,
    -6005, -8000), (-8236,
    4640, -3277)), 1, 3, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0464 : BasePool := (.leaf ⟨((-7675, 5300, 3620), (892,
    6469,
    -7580), (-6356, -5492,
    -5435)), 1, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0465 : BasePool := (.node gPool8p13_pool13_part_0463
    gPool8p13_pool13_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0466 : BasePool := (.node gPool8p13_pool13_part_0462
    gPool8p13_pool13_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0467 : BasePool := (.leaf ⟨((-3763, -8116, -4480), (4684,
    -5837, 6640),
    (-8000, 400, 5995)), 1, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0468 : BasePool := (.leaf ⟨((-7531, 5408, -3760), (-6560,
    -5645, 5020), (592,
    6244, 7795)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0469 : BasePool := (.node gPool8p13_pool13_part_0467
    gPool8p13_pool13_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0470 : BasePool := (.leaf ⟨((-7819, 3392, 5240), (-4000,
    3725, -8380), (-4792,
    -8644, -1555)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0471 : BasePool := (.leaf ⟨((3661, 7252, -5840), (-2900,
    -5075, -8120), (-8848,
    4664, 245)), 1, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0472 : BasePool := (.node gPool8p13_pool13_part_0470
    gPool8p13_pool13_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0473 : BasePool := (.node gPool8p13_pool13_part_0469
    gPool8p13_pool13_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0474 : BasePool := (.node gPool8p13_pool13_part_0466
    gPool8p13_pool13_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0475 : BasePool := (.node gPool8p13_pool13_part_0459
    gPool8p13_pool13_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0476 : BasePool := (.leaf ⟨((8491, -5288, -200),
    (-4280, -7085, 5620), (-3112, -4684, -8275)), 1, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0477 : BasePool := (.leaf ⟨((-9355, 440, -3520),
    (2552, -6061, -7540), (-2464, -7948, 5555)), 1, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0478 : BasePool := (.node gPool8p13_pool13_part_0476
    gPool8p13_pool13_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0479 : BasePool := (.leaf ⟨((-6061, -3352,
    7220), (-5800, 8075, -1120), (-5452, -4864, -6835)), 1, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0480 : BasePool := (.leaf ⟨((-9043, -76,
    4280), (-4276, -307, -9040), (200, -10000, 245)), 1, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0481 : BasePool := (.node gPool8p13_pool13_part_0479
    gPool8p13_pool13_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0482 : BasePool := (.node gPool8p13_pool13_part_0478
    gPool8p13_pool13_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0483 : BasePool := (.leaf ⟨((-4819, -5608, 6740), (-8600,
    1525, -4880), (1708, -8144, -5555)), 1, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0484 : BasePool := (.leaf ⟨((1805, -640, -9820), (-5312,
    8341, -1520), (8284, 5488, 1165)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0485 : BasePool := (.node gPool8p13_pool13_part_0483
    gPool8p13_pool13_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0486 : BasePool := (.leaf ⟨((4805, 8660, -1420), (-452,
    1861, 9820), (8764, -4652, 1285)), 1, 4, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0487 : BasePool := (.leaf ⟨((7699, 6268, 1240), (-6140,
    7795, -1280), (-1768, 224, 9845)), 1, 4, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0488 : BasePool := (.node gPool8p13_pool13_part_0486
    gPool8p13_pool13_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0489 : BasePool := (.node gPool8p13_pool13_part_0485
    gPool8p13_pool13_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0490 : BasePool := (.node gPool8p13_pool13_part_0482
    gPool8p13_pool13_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0491 : BasePool := (.leaf ⟨((8555, -928, -5104), (4960,
    -1421, 8572), (-1520, -9860, -755)), 1, 5,
    1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0492 : BasePool := (.leaf ⟨((9715, -848, 2236), (-2320,
    -5611, 7952), (580, -8240, -5645)), 1, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0493 : BasePool := (.node gPool8p13_pool13_part_0491
    gPool8p13_pool13_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0494 : BasePool := (.leaf ⟨((5995, -7568, -2624), (6160,
    6451, -4532), (5120, 1100, 8525)), 1, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0495 : BasePool := (.leaf ⟨((-8435, -5072, -1796), (80,
    3221, -9472), (5380, -8000, -2675)), 1, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0496 : BasePool := (.node gPool8p13_pool13_part_0494
    gPool8p13_pool13_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0497 : BasePool := (.node gPool8p13_pool13_part_0493
    gPool8p13_pool13_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0498 : BasePool := (.leaf ⟨((-3245, -1100, 9400), (9460,
    -83, 3256), (-280, 9944, 1067)), 1, 5, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0499 : BasePool := (.leaf ⟨((7675, -428, -6404), (700,
    9979,
    172), (6380, -580, 7685)), 1, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0500 : BasePool := (.node gPool8p13_pool13_part_0498
    gPool8p13_pool13_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0501 : BasePool := (.leaf ⟨((5515, 8224, 1432), (-8320,
    5555, 140), (-680, -1268, 9901)), 1, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0502 : BasePool := (.leaf ⟨((5075, 5012, 7016), (-2900,
    8659, -4088), (-8120, 40, 5845)), 1, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0503 : BasePool := (.node gPool8p13_pool13_part_0501
    gPool8p13_pool13_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0504 : BasePool := (.node gPool8p13_pool13_part_0500
    gPool8p13_pool13_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0505 : BasePool := (.node gPool8p13_pool13_part_0497
    gPool8p13_pool13_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0506 : BasePool := (.node gPool8p13_pool13_part_0490
    gPool8p13_pool13_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0507 : BasePool := (.node gPool8p13_pool13_part_0475
    gPool8p13_pool13_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0508 : BasePool := (.node gPool8p13_pool13_part_0444
    gPool8p13_pool13_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0509 : BasePool := (.node gPool8p13_pool13_part_0381
    gPool8p13_pool13_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p13_pool13_part_0510 : BasePool := (.node gPool8p13_pool13_part_0254
    gPool8p13_pool13_part_0509)

/-- Generated certificate root. -/
noncomputable def pool13 : BasePool := gPool8p13_pool13_part_0510

theorem pool13_ok : poolValid 23 29 dirs23 dirs29 pool13 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
