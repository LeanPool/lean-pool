/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p17 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool17` for the quad geo pool8p17 case. -/
noncomputable abbrev gPool8p17_pool17_part_0000 : BasePool := (.leaf ⟨((-5655, 7830, 2610), (2610,
    -1305, 9570), (7830, 6090, -1305)), 0, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0001 : BasePool := (.leaf ⟨((-7245, -5520, 4140), (-5520,
    1035,
    -8280), (4140, -8280, -3795)), 0, 0, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0002 : BasePool := (.node gPool8p17_pool17_part_0000
    gPool8p17_pool17_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0003 : BasePool := (.leaf ⟨((-725, 8120, 5800), (5800,
    5075,
    -6380), (-8120, 2900, -5075)), 3, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0004 : BasePool := (.leaf ⟨((-8845, 2320, -4060), (-2320,
    5365,
    8120), (4060, 8120, -4205)), 3, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0005 : BasePool := (.node gPool8p17_pool17_part_0003
    gPool8p17_pool17_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0006 : BasePool := (.node gPool8p17_pool17_part_0002
    gPool8p17_pool17_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0007 : BasePool := (.leaf ⟨((8845, 4640, -580), (-4640,
    8555, -2320), (-580, 2320, 9715)), 4, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0008 : BasePool := (.leaf ⟨((-1595, -580, 9860), (6380,
    -7685,
    580), (7540, 6380, 1595)), 4, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0009 : BasePool := (.node gPool8p17_pool17_part_0007
    gPool8p17_pool17_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0010 : BasePool := (.leaf ⟨((-9545, -2990, 230), (-230,
    1495,
    9890), (-2990, 9430, -1495)), 2, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0011 : BasePool := (.leaf ⟨((2871, -9222, -2610), (522,
    2871, -9570),
    (9570, 2610, 1305)), 0, 1, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0012 : BasePool := (.node gPool8p17_pool17_part_0010
    gPool8p17_pool17_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0013 : BasePool := (.node gPool8p17_pool17_part_0009
    gPool8p17_pool17_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0014 : BasePool := (.node gPool8p17_pool17_part_0006
    gPool8p17_pool17_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0015 : BasePool := (.leaf ⟨((4089, -7830, -4698),
    (7830, 5655, -2610), (4698, -2610, 8439)), 0, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0016 : BasePool := (.leaf ⟨((-8439, -2610, 4698), (2610,
    5655, 7830), (-4698, 7830, -4089)), 0, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0017 : BasePool := (.node gPool8p17_pool17_part_0015
    gPool8p17_pool17_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0018 : BasePool := (.leaf ⟨((-9657, -2610, -174),
    (-174, 1305, -9918), (2610, -9570, -1305)), 0, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0019 : BasePool := (.leaf ⟨((-1495, 9430, 2990), (9890,
    1495, 230), (-230, 2990, -9545)), 3, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0020 : BasePool := (.node gPool8p17_pool17_part_0018
    gPool8p17_pool17_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0021 : BasePool := (.node gPool8p17_pool17_part_0017
    gPool8p17_pool17_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0022 : BasePool := (.leaf ⟨((2185, -9430, -2530),
    (6670, 3335, -6670), (7130, -230, 7015)), 4, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0023 : BasePool := (.leaf ⟨((-4025, 7130, 5750), (-4370,
    4025, -8050), (-8050, -5750, 1495)), 4, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0024 : BasePool := (.node gPool8p17_pool17_part_0022
    gPool8p17_pool17_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0025 : BasePool := (.leaf ⟨((-1035, 3312, 9384),
    (5520, -7659, 3312), (8280, 5520, -1035)), 0, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0026 : BasePool := (.leaf ⟨((-7245, 5520, 4140), (0,
    -6003, 8004), (6900, 5796, 4347)), 0, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0027 : BasePool := (.node gPool8p17_pool17_part_0025
    gPool8p17_pool17_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0028 : BasePool := (.node gPool8p17_pool17_part_0024
    gPool8p17_pool17_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0029 : BasePool := (.node gPool8p17_pool17_part_0021
    gPool8p17_pool17_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0030 : BasePool := (.node gPool8p17_pool17_part_0014
    gPool8p17_pool17_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0031 : BasePool := (.leaf ⟨((-6003, 0, 8004), (5520,
    -7245,
    4140), (5796, 6900, 4347)), 0, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0032 : BasePool := (.leaf ⟨((4347,
    -8004, 4140), (5796, 6003, 5520), (-6900, 0, 7245)), 0, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0033 : BasePool := (.node gPool8p17_pool17_part_0031
    gPool8p17_pool17_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0034 : BasePool := (.leaf ⟨((7245,
    -4140, -5520), (1932, 8901, -4140), (6624, 1932, 7245)), 0, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0035 : BasePool := (.leaf ⟨((9867, 0,
    1656), (0, 10005, 0), (-1656, 0, 9867)), 0, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0036 : BasePool := (.node gPool8p17_pool17_part_0034
    gPool8p17_pool17_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0037 : BasePool := (.node gPool8p17_pool17_part_0033
    gPool8p17_pool17_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0038 : BasePool := (.leaf ⟨((-8901, -4140,
    1932), (-1932, 7245, 6624), (-4140, 5520, -7245)), 0, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0039 : BasePool := (.leaf ⟨((-7047, 6090,
    -3654), (-3654, 1305, 9222), (6090, 7830, 1305)), 0, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0040 : BasePool := (.node gPool8p17_pool17_part_0038
    gPool8p17_pool17_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0041 : BasePool := (.leaf ⟨((-2871, 522,
    9570), (-9222, -2871, -2610), (2610, -9570, 1305)), 0, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0042 : BasePool := (.leaf ⟨((-7245, 4140,
    -5520), (-6900, -4347, 5796), (0, 8004, 6003)), 0, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0043 : BasePool := (.node gPool8p17_pool17_part_0041
    gPool8p17_pool17_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0044 : BasePool := (.node gPool8p17_pool17_part_0040
    gPool8p17_pool17_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0045 : BasePool := (.node gPool8p17_pool17_part_0037
    gPool8p17_pool17_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0046 : BasePool := (.leaf ⟨((6989, 6380, -3248), (5452,
    -7685, -3364), (-4640, 580, -8845)), 2, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0047 : BasePool := (.leaf ⟨((9019, 580, 4292), (-1508,
    9715,
    1856), (-4060, -2320, 8845)), 2, 2, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0048 : BasePool := (.node gPool8p17_pool17_part_0046
    gPool8p17_pool17_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0049 : BasePool := (.leaf ⟨((6061, -7540, 2552), (5452,
    1595, -8236), (5800, 6380, 5075)), 4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0050 : BasePool := (.leaf ⟨((5075,
    -8120, -2900), (1624, 4205, -8932), (8468, 4060, 3451)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0051 : BasePool := (.node gPool8p17_pool17_part_0049
    gPool8p17_pool17_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0052 : BasePool := (.node gPool8p17_pool17_part_0048
    gPool8p17_pool17_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0053 : BasePool := (.leaf ⟨((7685, -3364, 5452), (-580,
    -8845, -4640), (6380, 3248, -6989)), 2, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0054 : BasePool := (.leaf ⟨((-9715, 2204, 928), (-580,
    1595,
    -9860), (-2320, -9628, -1421)), 2, 6, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0055 : BasePool := (.node gPool8p17_pool17_part_0053
    gPool8p17_pool17_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0056 : BasePool := (.leaf ⟨((-8555, -2320, -4640), (5104,
    -5365, -6728), (-928, -8120, 5771)), 3, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0057 : BasePool := (.leaf ⟨((-5075, 6380, 5800), (4756,
    7685, -4292), (-7192, 580, -6931)), 3, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0058 : BasePool := (.node gPool8p17_pool17_part_0056
    gPool8p17_pool17_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0059 : BasePool := (.node gPool8p17_pool17_part_0055
    gPool8p17_pool17_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0060 : BasePool := (.node gPool8p17_pool17_part_0052
    gPool8p17_pool17_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0061 : BasePool := (.node gPool8p17_pool17_part_0045
    gPool8p17_pool17_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0062 : BasePool := (.node gPool8p17_pool17_part_0030
    gPool8p17_pool17_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0063 : BasePool := (.leaf ⟨((4205, 1624, -8932), (-8120,
    5075, -2900), (4060,
    8468, 3451)), 3, 6, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0064 : BasePool := (.leaf ⟨((-3277, 9164, 2320), (8236,
    3973, -4060), (-4640, 580,
    -8845)), 2, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0065 : BasePool := (.node gPool8p17_pool17_part_0063
    gPool8p17_pool17_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0066 : BasePool := (.leaf ⟨((8149, 232, -5800), (5800,
    -725,
    8120), (-232, -9976,
    -725)), 2, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0067 : BasePool := (.leaf ⟨((-9715, -1508, -1856), (580,
    -9019, 4292), (-2320, 4060,
    8845)), 4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0068 : BasePool := (.node gPool8p17_pool17_part_0066
    gPool8p17_pool17_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0069 : BasePool := (.node gPool8p17_pool17_part_0065
    gPool8p17_pool17_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0070 : BasePool := (.leaf ⟨((7245, -6624, 1932), (5520,
    7245, 4140),
    (-4140, -1932, 8901)), 0, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0071 : BasePool := (.leaf ⟨((-4025, 9062, 1334), (-7130,
    -2185, -6670),
    (-5750, -3634, 7337)), 4, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0072 : BasePool := (.node gPool8p17_pool17_part_0070
    gPool8p17_pool17_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0073 : BasePool := (.leaf ⟨((9545, -1610, 2530), (-230,
    -8809,
    -4738), (2990, 4462, -8441)), 4, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0074 : BasePool := (.leaf ⟨((3703, -1610, -9154), (-4646,
    -8855,
    -322), (-8050, 4370, -4025)), 2, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0075 : BasePool := (.node gPool8p17_pool17_part_0073
    gPool8p17_pool17_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0076 : BasePool := (.node gPool8p17_pool17_part_0072
    gPool8p17_pool17_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0077 : BasePool := (.node gPool8p17_pool17_part_0069
    gPool8p17_pool17_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0078 : BasePool := (.leaf ⟨((-9913, -230,
    -1334), (-1334, 3335, 9338), (230, 9430, -3335)), 4, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0079 : BasePool := (.leaf ⟨((8441, 2530, 4738),
    (-2990, 9545, 230), (-4462, -1610, 8809)), 4, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0080 : BasePool := (.node gPool8p17_pool17_part_0078
    gPool8p17_pool17_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0081 : BasePool := (.leaf ⟨((4393, -6026,
    -6670), (7130, -2185, 6670), (-5474, -7682, 3335)), 2, 1, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0082 : BasePool := (.leaf ⟨((2185, -7130,
    -6670), (9062, 4025, -1334), (3634, -5750, 7337)), 2, 2, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0083 : BasePool := (.node gPool8p17_pool17_part_0081
    gPool8p17_pool17_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0084 : BasePool := (.node gPool8p17_pool17_part_0080
    gPool8p17_pool17_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0085 : BasePool := (.leaf ⟨((8809, -230, -4738), (-1610,
    -9545, -2530), (-4462, 2990, -8441)), 2, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0086 : BasePool := (.leaf ⟨((3289, -5750, -7498), (9430,
    1495, 2990), (-598, -8050, 5911)), 2, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0087 : BasePool := (.node gPool8p17_pool17_part_0085
    gPool8p17_pool17_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0088 : BasePool := (.leaf ⟨((3289, -7498, -5750), (-598,
    5911, -8050), (9430, 2990, 1495)), 3, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0089 : BasePool := (.leaf ⟨((2185, -2530, -9430), (1058,
    -9545, 2806), (-9706, -1610, -1817)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0090 : BasePool := (.node gPool8p17_pool17_part_0088
    gPool8p17_pool17_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0091 : BasePool := (.node gPool8p17_pool17_part_0087
    gPool8p17_pool17_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0092 : BasePool := (.node gPool8p17_pool17_part_0084
    gPool8p17_pool17_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0093 : BasePool := (.node gPool8p17_pool17_part_0077
    gPool8p17_pool17_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0094 : BasePool := (.leaf ⟨((-5911, -2990, 7498), (8050,
    -1495, 5750), (-598, 9430, 3289)),
    4, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0095 : BasePool := (.leaf ⟨((-6647, 7130, -2254), (6854,
    7015, 1978), (2990, -230, -9545)), 4, 3,
    0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0096 : BasePool := (.node gPool8p17_pool17_part_0094
    gPool8p17_pool17_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0097 : BasePool := (.leaf ⟨((-9545, -2530, 1610), (1058,
    2185, 9706), (-2806, 9430, -1817)), 4,
    3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0098 : BasePool := (.leaf ⟨((1495, -9430, 2990), (6118,
    -1495, -7774), (7774, 2990, 5543)), 4, 3, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0099 : BasePool := (.node gPool8p17_pool17_part_0097
    gPool8p17_pool17_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0100 : BasePool := (.node gPool8p17_pool17_part_0096
    gPool8p17_pool17_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0101 : BasePool := (.leaf ⟨((-8441, 2990, -4462), (2530,
    9545, 1610), (4738, 230, -8809)),
    4, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0102 : BasePool := (.leaf ⟨((-4025, 4370, 8050), (8878,
    4025, 2254), (-2254, 8050, -5497)), 3, 2,
    0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0103 : BasePool := (.node gPool8p17_pool17_part_0101
    gPool8p17_pool17_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0104 : BasePool := (.leaf ⟨((7335, 1770, 6570), (5130,
    -7785, -3630), (4470, 6030, -6615)), 0, 0,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0105 : BasePool := (.leaf ⟨((-5895, -6570, 4710), (-2010,
    -4455, -8730), (7830, -6090, 1305)), 0, 0, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0106 : BasePool := (.node gPool8p17_pool17_part_0104
    gPool8p17_pool17_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0107 : BasePool := (.node gPool8p17_pool17_part_0103
    gPool8p17_pool17_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0108 : BasePool := (.node gPool8p17_pool17_part_0100
    gPool8p17_pool17_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0109 : BasePool := (.leaf ⟨((-1305, 8490, 5130), (-7830,
    2295, -5790), (-6090,
    -4770, 6345)), 0, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0110 : BasePool := (.leaf ⟨((-5895, 6570, 4710), (2010,
    -4455, 8730), (7830, 6090,
    1305)), 0, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0111 : BasePool := (.node gPool8p17_pool17_part_0109
    gPool8p17_pool17_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0112 : BasePool := (.leaf ⟨((9705, 1890, 1530), (-2430,
    7305, 6390), (90, -6570,
    7545)), 0, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0113 : BasePool := (.leaf ⟨((-9975, -450, 630), (-450,
    -3255, -9450), (630, -9450, 3225)),
    0, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0114 : BasePool := (.node gPool8p17_pool17_part_0112
    gPool8p17_pool17_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0115 : BasePool := (.node gPool8p17_pool17_part_0111
    gPool8p17_pool17_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0116 : BasePool := (.leaf ⟨((6345, 4770, -6090), (5790,
    2295, 7830), (5130, -8490,
    -1305)), 0, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0117 : BasePool := (.leaf ⟨((5655, -3510, -7470), (7830,
    5145, 3510), (2610, -7830,
    5655)), 0, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0118 : BasePool := (.node gPool8p17_pool17_part_0116
    gPool8p17_pool17_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0119 : BasePool := (.leaf ⟨((-9495, -3090, 630), (-2430,
    5895, -7710), (2010,
    -7470, -6345)), 0, 0, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0120 : BasePool := (.leaf ⟨((1305, -6090, -7830), (5130,
    -6345, 5790), (-8490,
    -4770, 2295)), 0, 0, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0121 : BasePool := (.node gPool8p17_pool17_part_0119
    gPool8p17_pool17_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0122 : BasePool := (.node gPool8p17_pool17_part_0118
    gPool8p17_pool17_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0123 : BasePool := (.node gPool8p17_pool17_part_0115
    gPool8p17_pool17_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0124 : BasePool := (.node gPool8p17_pool17_part_0108
    gPool8p17_pool17_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0125 : BasePool := (.node gPool8p17_pool17_part_0093
    gPool8p17_pool17_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0126 : BasePool := (.node gPool8p17_pool17_part_0062
    gPool8p17_pool17_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0127 : BasePool := (.leaf ⟨((2985,
    -6570, -6930), (-8730, 1065, -4770), (3870, 7470, -5415)), 0, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0128 : BasePool := (.leaf ⟨((6345, 6090,
    -4770), (-5130, -1305, -8490), (-5790, 7830, 2295)), 0, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0129 : BasePool := (.node gPool8p17_pool17_part_0127
    gPool8p17_pool17_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0130 : BasePool := (.leaf ⟨((7305,
    -6570, -1890), (6390, 7545, -1530), (2430, -90, 9705)), 0, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0131 : BasePool := (.leaf ⟨((-9495, -2790,
    1470), (1770, -855, 9810), (-2610, 9570, 1305)), 0, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0132 : BasePool := (.node gPool8p17_pool17_part_0130
    gPool8p17_pool17_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0133 : BasePool := (.node gPool8p17_pool17_part_0129
    gPool8p17_pool17_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0134 : BasePool := (.leaf ⟨((-6345, -2010, 7470), (-630,
    -9495, -3090), (7710, -2430, 5895)), 0, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0135 : BasePool := (.leaf ⟨((-1305, 8730, 4710), (6090,
    4455, -6570), (-7830, 2010, -5895)), 0, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0136 : BasePool := (.node gPool8p17_pool17_part_0134
    gPool8p17_pool17_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0137 : BasePool := (.leaf ⟨((1305, -9570, -2610), (-990,
    -2745, 9570), (-9870, -990, -1305)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0138 : BasePool := (.leaf ⟨((-855, 9330, 3510), (8910,
    2295,
    -3930), (-4470, 2790, -8505)), 0, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0139 : BasePool := (.node gPool8p17_pool17_part_0137
    gPool8p17_pool17_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0140 : BasePool := (.node gPool8p17_pool17_part_0136
    gPool8p17_pool17_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0141 : BasePool := (.node gPool8p17_pool17_part_0133
    gPool8p17_pool17_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0142 : BasePool := (.leaf ⟨((8775, 3630, -3150), (-3870,
    9225, -150), (2850, 1350, 9495)), 0, 0, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0143 : BasePool := (.leaf ⟨((7335, 4470, -5130), (-6570,
    6615, -3630), (1770, 6030, 7785)), 0, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0144 : BasePool := (.node gPool8p17_pool17_part_0142
    gPool8p17_pool17_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0145 : BasePool := (.leaf ⟨((9705, -1530, -1890), (-90,
    7545, -6570), (2430, 6390, 7305)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0146 : BasePool := (.leaf ⟨((9495, 2850, -1350), (-3150,
    8775, -3630), (150, 3870, 9225)), 0, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0147 : BasePool := (.node gPool8p17_pool17_part_0145
    gPool8p17_pool17_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0148 : BasePool := (.node gPool8p17_pool17_part_0144
    gPool8p17_pool17_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0149 : BasePool := (.leaf ⟨((-9495, -1770, -2610),
    (-2790,
    855, 9570), (-1470, 9810, -1305)), 0, 0,
    20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0150 : BasePool := (.leaf ⟨((5895, 7470, -3090), (-7710,
    6345, 630), (2430, 2010, 9495)), 0, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0151 : BasePool := (.node gPool8p17_pool17_part_0149
    gPool8p17_pool17_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0152 : BasePool := (.leaf ⟨((9705, 2430, -90), (-1890,
    7305,
    -6570), (-1530, 6390, 7545)), 0, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0153 : BasePool := (.leaf ⟨((9495, -2430, 2010), (3090,
    5895, -7470), (630, 7710, 6345)), 0, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0154 : BasePool := (.node gPool8p17_pool17_part_0152
    gPool8p17_pool17_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0155 : BasePool := (.node gPool8p17_pool17_part_0151
    gPool8p17_pool17_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0156 : BasePool := (.node gPool8p17_pool17_part_0148
    gPool8p17_pool17_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0157 : BasePool := (.node gPool8p17_pool17_part_0141
    gPool8p17_pool17_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0158 : BasePool := (.leaf ⟨((-7785, -5130, 3630), (-1770,
    7335, 6570), (-6030, 4470,
    -6615)), 0, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0159 : BasePool := (.leaf ⟨((2295, -7830, -5790), (8490,
    -1305, 5130), (-4770, -6090,
    6345)), 0, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0160 : BasePool := (.node gPool8p17_pool17_part_0158
    gPool8p17_pool17_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0161 : BasePool := (.leaf ⟨((5895, -7710, 2430), (-7470,
    -6345, -2010), (3090, -630,
    -9495)), 0, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0162 : BasePool := (.leaf ⟨((5655, 2610, -7830), (-7470,
    5655, -3510), (3510, 7830,
    5145)), 0, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0163 : BasePool := (.node gPool8p17_pool17_part_0161
    gPool8p17_pool17_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0164 : BasePool := (.node gPool8p17_pool17_part_0160
    gPool8p17_pool17_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0165 : BasePool := (.leaf ⟨((2985, -3870, -8730), (6930,
    -5415, 4770),
    (-6570, -7470, 1065)), 0, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0166 : BasePool := (.leaf ⟨((8775, 3630, 3150), (-3870,
    9225, 150), (-2850,
    -1350, 9495)), 0, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0167 : BasePool := (.node gPool8p17_pool17_part_0165
    gPool8p17_pool17_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0168 : BasePool := (.leaf ⟨((6345, -6090, -4770), (5130,
    -1305, 8490),
    (-5790, -7830, 2295)), 0, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0169 : BasePool := (.leaf ⟨((-5415, 4770, -6930), (-7470,
    1065, 6570),
    (3870, 8730, 2985)), 0, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0170 : BasePool := (.node gPool8p17_pool17_part_0168
    gPool8p17_pool17_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0171 : BasePool := (.node gPool8p17_pool17_part_0167
    gPool8p17_pool17_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0172 : BasePool := (.node gPool8p17_pool17_part_0164
    gPool8p17_pool17_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0173 : BasePool := (.leaf ⟨((-7785, -3630, 5130),
    (6030, -6615, 4470), (1770, 6570, 7335)), 0, 0, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0174 : BasePool := (.leaf ⟨((-5625, 6630, 4950), (630,
    -5625, 8250), (8250, 4950, 2745)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0175 : BasePool := (.node gPool8p17_pool17_part_0173
    gPool8p17_pool17_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0176 : BasePool := (.leaf ⟨((9495, 3150, -150), (-2850,
    8775, 3870), (1350, -3630, 9225)), 0, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0177 : BasePool := (.leaf ⟨((-7065, 6930, 1470), (1470,
    3465,
    -9270), (-6930, -6330, -3465)), 0, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0178 : BasePool := (.node gPool8p17_pool17_part_0176
    gPool8p17_pool17_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0179 : BasePool := (.node gPool8p17_pool17_part_0175
    gPool8p17_pool17_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0180 : BasePool := (.leaf ⟨((-9925, 1100, -620),
    (620, 8525, 5200), (1100, 5120, -8525)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0181 : BasePool := (.leaf ⟨((9595, -980, 2660), (2380,
    7885, -5680), (-1540, 6080, 7795)), 2, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0182 : BasePool := (.node gPool8p17_pool17_part_0180
    gPool8p17_pool17_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0183 : BasePool := (.leaf ⟨((1595, -580, -9860), (580,
    -9965, 680), (-9860, -680, -1555)), 2, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0184 : BasePool := (.leaf ⟨((-4915, 7220, -4880), (8620,
    3205,
    -3940), (-1280, -6140, -7795)), 2, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0185 : BasePool := (.node gPool8p17_pool17_part_0183
    gPool8p17_pool17_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0186 : BasePool := (.node gPool8p17_pool17_part_0182
    gPool8p17_pool17_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0187 : BasePool := (.node gPool8p17_pool17_part_0179
    gPool8p17_pool17_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0188 : BasePool := (.node gPool8p17_pool17_part_0172
    gPool8p17_pool17_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0189 : BasePool := (.node gPool8p17_pool17_part_0157
    gPool8p17_pool17_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0190 : BasePool := (.leaf ⟨((-1805, 9220, 3440), (-9820,
    -1915, -20), (640, -3380, 9395)), 2, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0191 : BasePool := (.leaf ⟨((2765,
    -8320, -4820), (-3920, -5555, 7340), (-8780, -140, -4795)), 2, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0192 : BasePool := (.node gPool8p17_pool17_part_0190
    gPool8p17_pool17_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0193 : BasePool := (.leaf ⟨((-365, 6520, 7580), (-1880,
    7405, -6460), (-9820, -1660, 955)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0194 : BasePool := (.leaf ⟨((8555, 4880, -1760), (-2320,
    6635, 7120), (4640, -5680, 6805)), 2, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0195 : BasePool := (.node gPool8p17_pool17_part_0193
    gPool8p17_pool17_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0196 : BasePool := (.node gPool8p17_pool17_part_0192
    gPool8p17_pool17_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0197 : BasePool := (.leaf ⟨((-9715, -2080, 1180), (2320,
    -9395, 2540), (580, 2740, 9605)), 2, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0198 : BasePool := (.leaf ⟨((6955, 5320, -4840), (-6920,
    3115, -6520), (-1960, 7880, 5845)), 2, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0199 : BasePool := (.node gPool8p17_pool17_part_0197
    gPool8p17_pool17_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0200 : BasePool := (.leaf ⟨((8555, 1760, -4880), (-4640,
    6805, -5680), (2320, 7120, 6635)), 2, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0201 : BasePool := (.leaf ⟨((-1925, 8620, 4700), (2900,
    5075, -8120), (-9380, -200, -3475)), 2, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0202 : BasePool := (.node gPool8p17_pool17_part_0200
    gPool8p17_pool17_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0203 : BasePool := (.node gPool8p17_pool17_part_0199
    gPool8p17_pool17_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0204 : BasePool := (.node gPool8p17_pool17_part_0196
    gPool8p17_pool17_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0205 : BasePool := (.leaf ⟨((4165, -6820, -6020), (9020,
    3955, 1760), (1180, -6160, 7795)),
    3, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0206 : BasePool := (.leaf ⟨((-6805, 3280, 6560), (3280,
    9365, -1280), (-6560, 1280, -7445)), 3, 0,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0207 : BasePool := (.node gPool8p17_pool17_part_0205
    gPool8p17_pool17_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0208 : BasePool := (.leaf ⟨((2765, -8780, 3920), (-4820,
    -4795, -7340), (8320, 140, -5555)), 3,
    0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0209 : BasePool := (.leaf ⟨((8645, 2980, -4060), (-2180,
    9485, 2320), (4540, -1120, 8845)), 3, 0, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0210 : BasePool := (.node gPool8p17_pool17_part_0208
    gPool8p17_pool17_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0211 : BasePool := (.node gPool8p17_pool17_part_0207
    gPool8p17_pool17_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0212 : BasePool := (.leaf ⟨((-8845, -4640, -580), (-3760,
    7795, -5020), (2780, -4220,
    -8635)), 3, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0213 : BasePool := (.leaf ⟨((9325, 200, -3620), (-1880,
    -8275, -5300), (-3100, 5620,
    -7675)), 3, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0214 : BasePool := (.node gPool8p17_pool17_part_0212
    gPool8p17_pool17_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0215 : BasePool := (.leaf ⟨((8845, -1120, 4540), (2320,
    9485, -2180), (-4060,
    2980, 8645)), 3, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0216 : BasePool := (.leaf ⟨((5365, 3920, -7480), (2320,
    -9205, -3160), (-8120, -40,
    -5845)), 4, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0217 : BasePool := (.node gPool8p17_pool17_part_0215
    gPool8p17_pool17_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0218 : BasePool := (.node gPool8p17_pool17_part_0214
    gPool8p17_pool17_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0219 : BasePool := (.node gPool8p17_pool17_part_0211
    gPool8p17_pool17_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0220 : BasePool := (.node gPool8p17_pool17_part_0204
    gPool8p17_pool17_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0221 : BasePool := (.leaf ⟨((6805, -5680, 4640), (7120,
    6635, -2320), (-1760, 4880, 8555)), 4, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0222 : BasePool := (.leaf ⟨((9365, 3280, -1280), (3280,
    -6805,
    6560), (1280, -6560, -7445)), 4, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0223 : BasePool := (.node gPool8p17_pool17_part_0221
    gPool8p17_pool17_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0224 : BasePool := (.leaf ⟨((-4205, 8540, 3080), (4060,
    4805,
    -7780), (-8120, -2020, -5485)), 4, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0225 : BasePool := (.leaf ⟨((6635, -4880, 5680), (-2320,
    -8555,
    -4640), (7120, 1760, -6805)), 4, 0, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0226 : BasePool := (.node gPool8p17_pool17_part_0224
    gPool8p17_pool17_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0227 : BasePool := (.node gPool8p17_pool17_part_0223
    gPool8p17_pool17_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0228 : BasePool := (.leaf ⟨((-8555, -2320, 4640),
    (1520, 7435, 6520), (-4960, 6280, -6005)), 4, 0, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0229 : BasePool := (.leaf ⟨((9705, -90, -2430), (-1530,
    7545, -6390), (1890, 6570, 7305)), 0, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0230 : BasePool := (.node gPool8p17_pool17_part_0228
    gPool8p17_pool17_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0231 : BasePool := (.leaf ⟨((6635, -7120, 2320), (5680,
    6805, 4640), (-4880, -1760, 8555)), 2, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0232 : BasePool := (.leaf ⟨((4085, -7720, -4880), (-5720,
    2005,
    -7960), (7120, 6040, -3595)), 2, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0233 : BasePool := (.node gPool8p17_pool17_part_0231
    gPool8p17_pool17_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0234 : BasePool := (.node gPool8p17_pool17_part_0230
    gPool8p17_pool17_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0235 : BasePool := (.node gPool8p17_pool17_part_0227
    gPool8p17_pool17_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0236 : BasePool := (.leaf ⟨((9365, 1280,
    3280), (-1280, -7445, 6560), (3280, -6560, -6805)), 2, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0237 : BasePool := (.leaf ⟨((725, 8120, 5800),
    (1400, 5675, -8120), (-9880, 1400, -725)), 2, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0238 : BasePool := (.node gPool8p17_pool17_part_0236
    gPool8p17_pool17_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0239 : BasePool := (.leaf ⟨((-5125, 6500, 5620),
    (5380, -2675, 8000), (6700, 7120, -2125)), 2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0240 : BasePool := (.leaf ⟨((4045, -1760, -8980), (-9040,
    755, -4220), (1420, 9820, -1285)), 2, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0241 : BasePool := (.node gPool8p17_pool17_part_0239
    gPool8p17_pool17_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0242 : BasePool := (.node gPool8p17_pool17_part_0238
    gPool8p17_pool17_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0243 : BasePool := (.leaf ⟨((-5755, 7340,
    -3620), (2540, -2605, -9320), (-7780, -6280, -365)), 2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0244 : BasePool := (.leaf ⟨((7405, 6520,
    -1660), (1880, 365, 9820), (6460, -7580, -955)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0245 : BasePool := (.node gPool8p17_pool17_part_0243
    gPool8p17_pool17_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0246 : BasePool := (.leaf ⟨((8005, 4060,
    -4420), (2660, 4205, 8680), (5380, -8120, 2285)), 2, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0247 : BasePool := (.leaf ⟨((-8635, -5020, 580),
    (-4220, 7795, 4640), (-2780, 3760, -8845)), 2, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0248 : BasePool := (.node gPool8p17_pool17_part_0246
    gPool8p17_pool17_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0249 : BasePool := (.node gPool8p17_pool17_part_0245
    gPool8p17_pool17_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0250 : BasePool := (.node gPool8p17_pool17_part_0242
    gPool8p17_pool17_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0251 : BasePool := (.node gPool8p17_pool17_part_0235
    gPool8p17_pool17_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0252 : BasePool := (.node gPool8p17_pool17_part_0220
    gPool8p17_pool17_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0253 : BasePool := (.node gPool8p17_pool17_part_0189
    gPool8p17_pool17_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0254 : BasePool := (.node gPool8p17_pool17_part_0126
    gPool8p17_pool17_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0255 : BasePool := (.leaf ⟨((-9355, -3520, -440), (-3520,
    9365, -80), (440, 80, -9995)), 2,
    0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0256 : BasePool := (.leaf ⟨((-4525, 8600, 2380), (8120,
    5075, -2900), (-3700, 620, -9275)), 2, 0, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0257 : BasePool := (.node gPool8p17_pool17_part_0255
    gPool8p17_pool17_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0258 : BasePool := (.leaf ⟨((-9395, -20, 3440), (3380,
    -1915, 9220), (640, 9820, 1805)), 2, 0, 20,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0259 : BasePool := (.leaf ⟨((-8315, -3380, -4420),
    (-3380,
    -3245, 8840), (-4420, 8840, 1555)), 2, 0, 22,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0260 : BasePool := (.node gPool8p17_pool17_part_0258
    gPool8p17_pool17_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0261 : BasePool := (.node gPool8p17_pool17_part_0257
    gPool8p17_pool17_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0262 : BasePool := (.leaf ⟨((-5365, 7280, -4280), (2320,
    -3605, -9040), (-8120, -5840,
    245)), 2, 0, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0263 : BasePool := (.leaf ⟨((-8005, 2660, 5380), (-4060,
    4205, -8120), (-4420, -8680,
    -2285)), 2, 0, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0264 : BasePool := (.node gPool8p17_pool17_part_0262
    gPool8p17_pool17_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0265 : BasePool := (.leaf ⟨((-3835, 2180, 8980), (-9220,
    -1555, -3560), (620,
    -9640, 2605)), 2, 0, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0266 : BasePool := (.leaf ⟨((-8555, -2320, -4640), (1520,
    7435, -6520), (4960,
    -6280, -6005)), 3, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0267 : BasePool := (.node gPool8p17_pool17_part_0265
    gPool8p17_pool17_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0268 : BasePool := (.node gPool8p17_pool17_part_0264
    gPool8p17_pool17_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0269 : BasePool := (.node gPool8p17_pool17_part_0261
    gPool8p17_pool17_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0270 : BasePool := (.leaf ⟨((2245, -9100, -3500), (9100,
    3245, -2600), (3500, -2600, 9005)), 3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0271 : BasePool := (.leaf ⟨((-7445, 6560, -1280), (-6560,
    -6805,
    3280), (1280, 3280, 9365)), 3, 0, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0272 : BasePool := (.node gPool8p17_pool17_part_0270
    gPool8p17_pool17_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0273 : BasePool := (.leaf ⟨((-7445, 1280, -6560), (-1280,
    9365,
    3280), (6560, 3280, -6805)), 3, 0, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0274 : BasePool := (.leaf ⟨((-1805, 8240, 5380), (-9440,
    -2995, 1420),
    (2780, -4820, 8315)), 3, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0275 : BasePool := (.node gPool8p17_pool17_part_0273
    gPool8p17_pool17_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0276 : BasePool := (.node gPool8p17_pool17_part_0272
    gPool8p17_pool17_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0277 : BasePool := (.leaf ⟨((-5845, 7480, -3160), (-8120,
    -5365, 2320), (40, 3920, 9205)), 3, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0278 : BasePool := (.leaf ⟨((-2995, 6700, 6800), (3700,
    -5755,
    7300), (8800, 4700, -755)), 3, 0, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0279 : BasePool := (.node gPool8p17_pool17_part_0277
    gPool8p17_pool17_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0280 : BasePool := (.leaf ⟨((7795, 4640, -4220), (3760,
    -8845,
    -2780), (-5020, 580, -8635)), 3, 0, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0281 : BasePool := (.leaf ⟨((9595, -2380, 1540), (-980,
    -7885,
    -6080), (2660, 5680, -7795)), 3, 0, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0282 : BasePool := (.node gPool8p17_pool17_part_0280
    gPool8p17_pool17_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0283 : BasePool := (.node gPool8p17_pool17_part_0279
    gPool8p17_pool17_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0284 : BasePool := (.node gPool8p17_pool17_part_0276
    gPool8p17_pool17_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0285 : BasePool := (.node gPool8p17_pool17_part_0269
    gPool8p17_pool17_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0286 : BasePool := (.leaf ⟨((5075,
    -8120, 2900), (-8600, -4525, 2380), (-620, -3700, -9275)), 3, 0, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0287 : BasePool := (.leaf ⟨((5075,
    -8120, -2900), (200, 3475, -9380), (8620, 4700, 1925)), 4, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0288 : BasePool := (.node gPool8p17_pool17_part_0286
    gPool8p17_pool17_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0289 : BasePool := (.leaf ⟨((-7085,
    -1420, 6920), (-5620, -4805, -6740), (4280, -8660, 2605)), 4, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0290 : BasePool := (.leaf ⟨((-8275,
    -5300, -1880), (5620, -7675, -3100), (200, -3620, 9325)), 4, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0291 : BasePool := (.node gPool8p17_pool17_part_0289
    gPool8p17_pool17_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0292 : BasePool := (.node gPool8p17_pool17_part_0288
    gPool8p17_pool17_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0293 : BasePool := (.leaf ⟨((2765, -3920, -8780), (-8320,
    -5555, -140), (-4820, 7340, -4795)), 4, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0294 : BasePool := (.leaf ⟨((7955, -6020, 760), (5180,
    6085,
    -6020), (3160, 5180, 7955)), 4, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0295 : BasePool := (.node gPool8p17_pool17_part_0293
    gPool8p17_pool17_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0296 : BasePool := (.leaf ⟨((7435, -6520, 1520), (-6280,
    -6005, 4960), (-2320, -4640, -8555)), 4, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0297 : BasePool := (.leaf ⟨((3445, -9160, -2080), (-4040,
    -3445, 8480), (-8480, -2080, -4885)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0298 : BasePool := (.node gPool8p17_pool17_part_0296
    gPool8p17_pool17_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0299 : BasePool := (.node gPool8p17_pool17_part_0295
    gPool8p17_pool17_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0300 : BasePool := (.node gPool8p17_pool17_part_0292
    gPool8p17_pool17_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0301 : BasePool := (.leaf ⟨((9275, -620, 3700), (-2900,
    5075, 8120), (-2380, -8600, 4525)), 4, 0,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0302 : BasePool := (.leaf ⟨((-5075, -5800, 6380), (3880,
    5075, 7700), (-7700, 6380, -325)), 4, 0, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0303 : BasePool := (.node gPool8p17_pool17_part_0301
    gPool8p17_pool17_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0304 : BasePool := (.leaf ⟨((-9005, -1240, -4180),
    (-4360,
    2605, 8620), (20, 9580, -2885)), 4, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0305 : BasePool := (.leaf ⟨((1925, -2900, -9380), (-8620,
    -5075, -200), (-4700, 8120, -3475)), 4, 0, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0306 : BasePool := (.node gPool8p17_pool17_part_0304
    gPool8p17_pool17_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0307 : BasePool := (.node gPool8p17_pool17_part_0303
    gPool8p17_pool17_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0308 : BasePool := (.leaf ⟨((3115, -8680, -3880), (9320,
    3595, -560), (1880, -3440, 9205)),
    4, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0309 : BasePool := (.leaf ⟨((-9355, -1760, -3080), (1760,
    -9845, 280), (-3080, -280, 9515)), 4, 0,
    22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0310 : BasePool := (.node gPool8p17_pool17_part_0308
    gPool8p17_pool17_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0311 : BasePool := (.leaf ⟨((-9995, 440, 80), (-440,
    -9355,
    -3520), (-80, -3520, 9365)), 4, 0,
    22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0312 : BasePool := (.leaf ⟨((-5995, 4480, 6640), (5120,
    -4235, 7480), (6160, 7880, 245)), 4, 0, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0313 : BasePool := (.node gPool8p17_pool17_part_0311
    gPool8p17_pool17_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0314 : BasePool := (.node gPool8p17_pool17_part_0310
    gPool8p17_pool17_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0315 : BasePool := (.node gPool8p17_pool17_part_0307
    gPool8p17_pool17_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0316 : BasePool := (.node gPool8p17_pool17_part_0300
    gPool8p17_pool17_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0317 : BasePool := (.node gPool8p17_pool17_part_0285
    gPool8p17_pool17_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0318 : BasePool := (.leaf ⟨((6005, -4640, 6520), (-4960,
    -8555,
    -1520), (6280, -2320, -7435)), 4, 0, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0319 : BasePool := (.leaf ⟨((-9303, 3546, -990), (-450,
    1575, 9870),
    (3654, 9222, -1305)), 0, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0320 : BasePool := (.node gPool8p17_pool17_part_0318
    gPool8p17_pool17_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0321 : BasePool := (.leaf ⟨((9495, 2610, 1770), (3114,
    -6873, -6570),
    (-498, 6786, -7335)), 0, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0322 : BasePool := (.leaf ⟨((8169, 4842, -3150), (5058,
    -8631, -150), (-2790,
    -1470, -9495)), 0, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0323 : BasePool := (.node gPool8p17_pool17_part_0321
    gPool8p17_pool17_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0324 : BasePool := (.node gPool8p17_pool17_part_0320
    gPool8p17_pool17_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0325 : BasePool := (.leaf ⟨((1719, -8658, -4710), (-2358,
    4281,
    -8730), (9570, 2610, -1305)), 0, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0326 : BasePool := (.leaf ⟨((8631, 5058, 150), (4842,
    -8169,
    -3150),
    (-1470, 2790, -9495)), 0, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0327 : BasePool := (.node gPool8p17_pool17_part_0325
    gPool8p17_pool17_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0328 : BasePool := (.leaf ⟨((-5463, -6534, 5250), (-1890,
    -5145,
    -8370), (8166, -5562, 1575)), 0, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0329 : BasePool := (.leaf ⟨((7335, -4470, 5130), (2526,
    8793, 4050),
    (-6318, -1674, 7575)), 0, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0330 : BasePool := (.node gPool8p17_pool17_part_0328
    gPool8p17_pool17_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0331 : BasePool := (.node gPool8p17_pool17_part_0327
    gPool8p17_pool17_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0332 : BasePool := (.node gPool8p17_pool17_part_0324
    gPool8p17_pool17_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0333 : BasePool := (.leaf ⟨((-8439, -1602, -5130),
    (4698, 2439, -8490), (2610, -9570, -1305)), 0, 1, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0334 : BasePool := (.leaf ⟨((9657, -174, -2610),
    (-1770, -7785, -6030), (-1926, 6282, -7545)), 0, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0335 : BasePool := (.node gPool8p17_pool17_part_0333
    gPool8p17_pool17_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0336 : BasePool := (.leaf ⟨((-6345, -7710,
    630), (-2874, 1593, -9450), (7182, -6174, -3225)), 0, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0337 : BasePool := (.leaf ⟨((-3753, 6546,
    6570), (-2010, 6345, -7470), (-9054, -4122, -1065)), 0, 1, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0338 : BasePool := (.node gPool8p17_pool17_part_0336
    gPool8p17_pool17_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0339 : BasePool := (.node gPool8p17_pool17_part_0335
    gPool8p17_pool17_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0340 : BasePool := (.leaf ⟨((6327, 4386, -6390), (6630,
    -7335, 1530), (-4014, -5202, -7545)), 0, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0341 : BasePool := (.leaf ⟨((-7911, -1998, 5790), (4698,
    4089, 7830), (-3930, 8910, -2295)), 0, 1, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0342 : BasePool := (.node gPool8p17_pool17_part_0340
    gPool8p17_pool17_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0343 : BasePool := (.leaf ⟨((-2361, 630, 9702), (-3150,
    -9495, -150), (9198, -3090, 2439)), 0, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0344 : BasePool := (.leaf ⟨((6951, 3510, -6282), (450,
    8505,
    5250), (7182, -3930, 5751)), 0, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0345 : BasePool := (.node gPool8p17_pool17_part_0343
    gPool8p17_pool17_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0346 : BasePool := (.node gPool8p17_pool17_part_0342
    gPool8p17_pool17_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0347 : BasePool := (.node gPool8p17_pool17_part_0339
    gPool8p17_pool17_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0348 : BasePool := (.node gPool8p17_pool17_part_0332
    gPool8p17_pool17_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0349 : BasePool := (.leaf ⟨((-8775, -3870, -2850), (4698,
    -5655, -6786), (1014, -7290,
    6777)), 0, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0350 : BasePool := (.leaf ⟨((7047, -6930, -1554), (3654,
    5415, -7578), (6090, 4770,
    6345)), 0, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0351 : BasePool := (.node gPool8p17_pool17_part_0349
    gPool8p17_pool17_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0352 : BasePool := (.leaf ⟨((-7575, 5130, -4050), (-6318,
    -7335, 2526), (-1674,
    4470, 8793)), 0, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0353 : BasePool := (.leaf ⟨((7047, 1890, 6846), (-3654,
    -7305, 5778), (6090, -6570,
    -4455)), 0, 2, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0354 : BasePool := (.node gPool8p17_pool17_part_0352
    gPool8p17_pool17_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0355 : BasePool := (.node gPool8p17_pool17_part_0351
    gPool8p17_pool17_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0356 : BasePool := (.leaf ⟨((4521, -8910, 522), (2790,
    855,
    -9570),
    (8478, 4470, 2871)), 0, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0357 : BasePool := (.leaf ⟨((-7977, 3510, -4914), (4914,
    8505, -1902), (3510,
    -3930, -8505)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0358 : BasePool := (.node gPool8p17_pool17_part_0356
    gPool8p17_pool17_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0359 : BasePool := (.leaf ⟨((9783, 1890, 906), (-1494,
    3255,
    9342), (1470,
    -9270, 3465)), 0, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0360 : BasePool := (.leaf ⟨((-9369, -1890, -2958), (3510,
    -5145, -7830), (-42,
    -8370, 5481)), 0, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0361 : BasePool := (.node gPool8p17_pool17_part_0359
    gPool8p17_pool17_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0362 : BasePool := (.node gPool8p17_pool17_part_0358
    gPool8p17_pool17_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0363 : BasePool := (.node gPool8p17_pool17_part_0355
    gPool8p17_pool17_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0364 : BasePool := (.leaf ⟨((8247, -4950, 2754), (5454,
    5625, -6222), (1530, 6630, 7335)), 0, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0365 : BasePool := (.leaf ⟨((-441, 4050, 9138), (-9270,
    3255,
    -1890), (-3738, -8550, 3609)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0366 : BasePool := (.node gPool8p17_pool17_part_0364
    gPool8p17_pool17_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0367 : BasePool := (.leaf ⟨((-5193, 8490, -1026), (-174,
    -1305, -9918), (-8550, -5130, 825)), 0, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0368 : BasePool := (.leaf ⟨((8217, 150, -5706), (-2094,
    -9225, -3258), (-5310, 3870, -7545)), 0, 3, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0369 : BasePool := (.node gPool8p17_pool17_part_0367
    gPool8p17_pool17_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0370 : BasePool := (.node gPool8p17_pool17_part_0366
    gPool8p17_pool17_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0371 : BasePool := (.leaf ⟨((7623, 4770,
    4386), (1386, 5415, -8298), (-6330, 6930, 3465)), 0, 3, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0372 : BasePool := (.leaf ⟨((9495, -3114, -498),
    (-2610, -6873, -6786), (1770, 6570, -7335)), 0, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0373 : BasePool := (.node gPool8p17_pool17_part_0371
    gPool8p17_pool17_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0374 : BasePool := (.leaf ⟨((6615, -42, 7506),
    (-3630, -8775, 3150), (6570, -4806, -5817)), 0, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0375 : BasePool := (.leaf ⟨((-7305, 6390, 2430), (2430,
    5751, -7818), (-6390, -5118, -5751)), 0, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0376 : BasePool := (.node gPool8p17_pool17_part_0374
    gPool8p17_pool17_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0377 : BasePool := (.node gPool8p17_pool17_part_0373
    gPool8p17_pool17_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0378 : BasePool := (.node gPool8p17_pool17_part_0370
    gPool8p17_pool17_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0379 : BasePool := (.node gPool8p17_pool17_part_0363
    gPool8p17_pool17_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0380 : BasePool := (.node gPool8p17_pool17_part_0348
    gPool8p17_pool17_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0381 : BasePool := (.node gPool8p17_pool17_part_0317
    gPool8p17_pool17_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0382 : BasePool := (.leaf ⟨((5895, 174, -8082), (-2010,
    -9657, -1674), (-7830, 2610, -5655)), 0, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0383 : BasePool := (.leaf ⟨((-3255, 2214, 9198), (-5310,
    7623, -3714), (-7830, -6090, -1305)), 0, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0384 : BasePool := (.node gPool8p17_pool17_part_0382
    gPool8p17_pool17_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0385 : BasePool := (.leaf ⟨((6615, -7194, 2142), (-3630,
    -567, 9306), (-6570, -6930, -2985)), 0, 6, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0386 : BasePool := (.leaf ⟨((-2295, 2790, 9330), (4770,
    8679, -1422), (-8490, 4122, -3321)), 0, 6, 20,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0387 : BasePool := (.node gPool8p17_pool17_part_0385
    gPool8p17_pool17_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0388 : BasePool := (.node gPool8p17_pool17_part_0384
    gPool8p17_pool17_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0389 : BasePool := (.leaf ⟨((-3255, 9270, 1890), (-4410,
    -3255, 8370), (8370, 1890, 5145)),
    0, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0390 : BasePool := (.leaf ⟨((-855, 8910, 4470), (9330,
    2295,
    -2790), (-3510, 3930, -8505)), 0, 0,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0391 : BasePool := (.node gPool8p17_pool17_part_0389
    gPool8p17_pool17_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0392 : BasePool := (.leaf ⟨((4205, -4060, -8120), (-8540,
    -4805, -2020), (-3080, 7780, -5485)),
    2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0393 : BasePool := (.leaf ⟨((6805, -4640, -5680), (1760,
    8555, -4880), (7120, 2320, 6635)), 2, 0,
    4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0394 : BasePool := (.node gPool8p17_pool17_part_0392
    gPool8p17_pool17_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0395 : BasePool := (.node gPool8p17_pool17_part_0391
    gPool8p17_pool17_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0396 : BasePool := (.node gPool8p17_pool17_part_0388
    gPool8p17_pool17_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0397 : BasePool := (.leaf ⟨((8845, 2320, -4060), (-1120,
    9485, 2980), (4540,
    -2180, 8645)), 2, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0398 : BasePool := (.leaf ⟨((-3245, 9160, -2380), (4760,
    -595, -8780), (-8180,
    -3980, -4165)), 2, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0399 : BasePool := (.node gPool8p17_pool17_part_0397
    gPool8p17_pool17_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0400 : BasePool := (.leaf ⟨((9365, 80, 3520), (-80,
    -9995,
    440), (3520,
    -440, -9355)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0401 : BasePool := (.leaf ⟨((725, -5800, -8120), (-9880,
    725, -1400), (1400, 8120,
    -5675)), 2, 0, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0402 : BasePool := (.node gPool8p17_pool17_part_0400
    gPool8p17_pool17_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0403 : BasePool := (.node gPool8p17_pool17_part_0399
    gPool8p17_pool17_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0404 : BasePool := (.leaf ⟨((-9605, 340, 2780), (1940,
    -6355, 7480),
    (2020, 7720, 6035)), 2, 0, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0405 : BasePool := (.leaf ⟨((7795, 3760, -5020), (4640,
    -8845, 580), (-4220,
    -2780, -8635)), 2, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0406 : BasePool := (.node gPool8p17_pool17_part_0404
    gPool8p17_pool17_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0407 : BasePool := (.leaf ⟨((-5555, -7340, 3920), (140,
    -4795, -8780),
    (8320, -4820, 2765)), 2, 0, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0408 : BasePool := (.leaf ⟨((9005, -3500, 2600), (3500,
    2245, -9100), (2600,
    9100, 3245)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0409 : BasePool := (.node gPool8p17_pool17_part_0407
    gPool8p17_pool17_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0410 : BasePool := (.node gPool8p17_pool17_part_0406
    gPool8p17_pool17_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0411 : BasePool := (.node gPool8p17_pool17_part_0403
    gPool8p17_pool17_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0412 : BasePool := (.node gPool8p17_pool17_part_0396
    gPool8p17_pool17_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0413 : BasePool := (.leaf ⟨((-395, 9920, 1240),
    (-9920, -235, -1280), (-1240, -1280, 9845)), 3, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0414 : BasePool := (.leaf ⟨((-8075, -5800, 1120),
    (-1880, 725, -9800), (5600, -8120, -1675)), 3, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0415 : BasePool := (.node gPool8p17_pool17_part_0413
    gPool8p17_pool17_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0416 : BasePool := (.leaf ⟨((-5125, 5620,
    6500), (6700, -2125, 7120), (5380, 8000, -2675)), 3, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0417 : BasePool := (.leaf ⟨((7795, 4640, 4220),
    (3760, -8845, 2780), (5020, -580, -8635)), 4, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0418 : BasePool := (.node gPool8p17_pool17_part_0416
    gPool8p17_pool17_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0419 : BasePool := (.node gPool8p17_pool17_part_0415
    gPool8p17_pool17_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0420 : BasePool := (.leaf ⟨((-8045,
    -5320, 2660), (-5320, 4435, -7220), (2660, -7220, -6395)), 4, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0421 : BasePool := (.leaf ⟨((6005, -200,
    -8000), (-200, 9995, -400), (8000, 400, 5995)), 4, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0422 : BasePool := (.node gPool8p17_pool17_part_0420
    gPool8p17_pool17_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0423 : BasePool := (.leaf ⟨((-9325, 3100,
    -1880), (3620, 7675, -5300), (-200, -5620, -8275)), 4, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0424 : BasePool := (.leaf ⟨((9995, -200, 400),
    (-200, 6005, 8000), (-400, -8000, 5995)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0425 : BasePool := (.node gPool8p17_pool17_part_0423
    gPool8p17_pool17_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0426 : BasePool := (.node gPool8p17_pool17_part_0422
    gPool8p17_pool17_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0427 : BasePool := (.node gPool8p17_pool17_part_0419
    gPool8p17_pool17_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0428 : BasePool := (.leaf ⟨((-8275, 5620, -200), (5300,
    7675, -3620), (-1880, -3100, -9325)), 4, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0429 : BasePool := (.leaf ⟨((4795, -8260, -2980), (6940,
    5645, -4480), (5380, 80, 8435)), 4, 0, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0430 : BasePool := (.node gPool8p17_pool17_part_0428
    gPool8p17_pool17_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0431 : BasePool := (.leaf ⟨((7685, 580, -6380), (-5020,
    -5645, -6560), (-3980, 8240, -4045)), 4, 0, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0432 : BasePool := (.leaf ⟨((9325, 3620, 200), (3100,
    -7675,
    -5620), (-1880, 5300, -8275)), 4, 0, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0433 : BasePool := (.node gPool8p17_pool17_part_0431
    gPool8p17_pool17_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0434 : BasePool := (.node gPool8p17_pool17_part_0430
    gPool8p17_pool17_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0435 : BasePool := (.leaf ⟨((8435, -80, 5380), (4480,
    5645,
    -6940), (-2980, 8260, 4795)), 4, 0, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0436 : BasePool := (.leaf ⟨((6615, 4470, -6030), (-6846,
    297, -7290), (-3078, 8946, 3255)), 0, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0437 : BasePool := (.node gPool8p17_pool17_part_0435
    gPool8p17_pool17_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0438 : BasePool := (.leaf ⟨((-7335, -1530, 6630), (-2754,
    -8247, -4950), (6222, -5454, 5625)), 0, 1, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0439 : BasePool := (.leaf ⟨((-8631, 4842, -1470), (-5058,
    -8169, 2790), (150, 3150, 9495)), 0, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0440 : BasePool := (.node gPool8p17_pool17_part_0438
    gPool8p17_pool17_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0441 : BasePool := (.node gPool8p17_pool17_part_0437
    gPool8p17_pool17_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0442 : BasePool := (.node gPool8p17_pool17_part_0434
    gPool8p17_pool17_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0443 : BasePool := (.node gPool8p17_pool17_part_0427
    gPool8p17_pool17_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0444 : BasePool := (.node gPool8p17_pool17_part_0412
    gPool8p17_pool17_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0445 : BasePool := (.leaf ⟨((-8775, -3150, -3630), (4806,
    -5817, -6570), (-42,
    -7506, 6615)), 0, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0446 : BasePool := (.leaf ⟨((6615, -3630, -6570), (-7194,
    -567, -6930), (2142, 9306,
    -2985)), 0, 1, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0447 : BasePool := (.node gPool8p17_pool17_part_0445
    gPool8p17_pool17_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0448 : BasePool := (.leaf ⟨((9639, 2202, -1530), (1902,
    -9639, -1890), (-1890,
    1530, -9705)), 0, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0449 : BasePool := (.leaf ⟨((7623, 2214, -6090), (5310,
    3255, 7830), (3714, -9198,
    1305)), 0, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0450 : BasePool := (.node gPool8p17_pool17_part_0448
    gPool8p17_pool17_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0451 : BasePool := (.node gPool8p17_pool17_part_0447
    gPool8p17_pool17_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0452 : BasePool := (.leaf ⟨((9495, -2790, 1470), (1026,
    7143, 6930),
    (-2982, -6426, 7065)), 0, 1, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0453 : BasePool := (.leaf ⟨((8247, -2754, 4950), (-1530,
    7335, 6630),
    (-5454, -6222, 5625)), 0, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0454 : BasePool := (.node gPool8p17_pool17_part_0452
    gPool8p17_pool17_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0455 : BasePool := (.leaf ⟨((-2439, -1602, 9570), (-4698,
    -8439,
    -2610), (8490, -5130, 1305)), 0, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0456 : BasePool := (.leaf ⟨((3303, 5454, -7710), (6390,
    -7305,
    -2430), (-6954, -4122, -5895)), 0, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0457 : BasePool := (.node gPool8p17_pool17_part_0455
    gPool8p17_pool17_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0458 : BasePool := (.node gPool8p17_pool17_part_0454
    gPool8p17_pool17_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0459 : BasePool := (.node gPool8p17_pool17_part_0451
    gPool8p17_pool17_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0460 : BasePool := (.leaf ⟨((3177, -8814,
    -3510), (-6630, 585, -7470), (6786, 4698, -5655)), 0, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0461 : BasePool := (.leaf ⟨((-1305, 9570,
    2610), (7062, 2745, -6534), (-6966, 990, -7113)), 0, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0462 : BasePool := (.node gPool8p17_pool17_part_0460
    gPool8p17_pool17_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0463 : BasePool := (.leaf ⟨((-9351,
    -3510, 582), (2610, -5655, 7830), (-2418, 7470, 6201)), 0, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0464 : BasePool := (.leaf ⟨((-2871, 7290,
    6222), (2610, -5655, 7830), (9222, 3870, -279)), 0, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0465 : BasePool := (.node gPool8p17_pool17_part_0463
    gPool8p17_pool17_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0466 : BasePool := (.node gPool8p17_pool17_part_0462
    gPool8p17_pool17_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0467 : BasePool := (.leaf ⟨((-5337, -1470, 8334), (5334,
    7065, 4662), (-6570, 6930, -2985)), 0, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0468 : BasePool := (.leaf ⟨((6327, -6390, 4386), (-4014,
    -7545, -5202), (6630, 1530, -7335)), 0, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0469 : BasePool := (.node gPool8p17_pool17_part_0467
    gPool8p17_pool17_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0470 : BasePool := (.leaf ⟨((8679, -990, -4878), (-4950,
    -2745, -8250), (-522, 9570, -2871)), 0, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0471 : BasePool := (.leaf ⟨((-873, 1890, 9786), (1386,
    -9705, 1998), (9870, 1530, 585)), 0, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0472 : BasePool := (.node gPool8p17_pool17_part_0470
    gPool8p17_pool17_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0473 : BasePool := (.node gPool8p17_pool17_part_0469
    gPool8p17_pool17_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0474 : BasePool := (.node gPool8p17_pool17_part_0466
    gPool8p17_pool17_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0475 : BasePool := (.node gPool8p17_pool17_part_0459
    gPool8p17_pool17_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0476 : BasePool := (.leaf ⟨((-4887, -5790, 6534), (7734,
    -6345, 162), (4050, 5130, 7575)),
    0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0477 : BasePool := (.leaf ⟨((6087, -6030, 5166), (-7434,
    -6615, 1038), (2790, -4470, -8505)), 0,
    2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0478 : BasePool := (.node gPool8p17_pool17_part_0476
    gPool8p17_pool17_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0479 : BasePool := (.leaf ⟨((7335, -6570, -1770), (1422,
    -1065, 9846), (-6654, -7470, 153)),
    0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0480 : BasePool := (.leaf ⟨((7785, -3630, 5130), (-2202,
    -9225, -3186), (5886, 1350, -7977)), 0, 2,
    18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0481 : BasePool := (.node gPool8p17_pool17_part_0479
    gPool8p17_pool17_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0482 : BasePool := (.node gPool8p17_pool17_part_0478
    gPool8p17_pool17_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0483 : BasePool := (.leaf ⟨((8439, 1350, 5202), (2610,
    -9495, -1770), (4698, 2850,
    -8361)), 0, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0484 : BasePool := (.leaf ⟨((2745, -9570, -990), (7062,
    1305, 6966), (-6534, -2610,
    7113)), 0, 2, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0485 : BasePool := (.node gPool8p17_pool17_part_0483
    gPool8p17_pool17_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0486 : BasePool := (.leaf ⟨((6777, -2850, 6786), (1014,
    -8775, -4698), (7290, 3870,
    -5655)), 0, 2, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0487 : BasePool := (.leaf ⟨((-5625, 630, 8250), (-18,
    9975,
    -774), (-8274, -450, -5607)),
    0, 2, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0488 : BasePool := (.node gPool8p17_pool17_part_0486
    gPool8p17_pool17_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0489 : BasePool := (.node gPool8p17_pool17_part_0485
    gPool8p17_pool17_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0490 : BasePool := (.node gPool8p17_pool17_part_0482
    gPool8p17_pool17_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0491 : BasePool := (.leaf ⟨((1287, -8550, -5034), (9234,
    -825, 3762),
    (-3630, -5130, 7785)), 0, 2, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0492 : BasePool := (.leaf ⟨((7545, -3870, 5310), (-3258,
    -9225, -2094),
    (5706, -150, -8217)), 0, 2, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0493 : BasePool := (.node gPool8p17_pool17_part_0491
    gPool8p17_pool17_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0494 : BasePool := (.leaf ⟨((9639, -1890, 1902), (-1530,
    -9705,
    -1890), (2202, 1530, -9639)), 0, 2, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0495 : BasePool := (.leaf ⟨((4599, -8370, 2982), (8550,
    3255,
    -4050), (2418, 4410, 8649)), 0, 2, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0496 : BasePool := (.node gPool8p17_pool17_part_0494
    gPool8p17_pool17_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0497 : BasePool := (.node gPool8p17_pool17_part_0493
    gPool8p17_pool17_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0498 : BasePool := (.leaf ⟨((-8169, -4770, 3258),
    (630, -6345, -7710), (5742, -6090, 5481)), 0, 2, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0499 : BasePool := (.leaf ⟨((231, -6570, -7542), (8190,
    4455, -3630), (5742, -6090, 5481)), 0, 2, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0500 : BasePool := (.node gPool8p17_pool17_part_0498
    gPool8p17_pool17_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0501 : BasePool := (.leaf ⟨((8679, 990, -4878), (4950,
    -2745, 8250), (-522, -9570, -2871)), 0, 2, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0502 : BasePool := (.leaf ⟨((-7335, 6630, -1530), (6222,
    5625,
    -5454), (-2754, -4950, -8247)), 0, 2, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0503 : BasePool := (.node gPool8p17_pool17_part_0501
    gPool8p17_pool17_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0504 : BasePool := (.node gPool8p17_pool17_part_0500
    gPool8p17_pool17_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0505 : BasePool := (.node gPool8p17_pool17_part_0497
    gPool8p17_pool17_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0506 : BasePool := (.node gPool8p17_pool17_part_0490
    gPool8p17_pool17_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0507 : BasePool := (.node gPool8p17_pool17_part_0475
    gPool8p17_pool17_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0508 : BasePool := (.node gPool8p17_pool17_part_0444
    gPool8p17_pool17_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0509 : BasePool := (.node gPool8p17_pool17_part_0381
    gPool8p17_pool17_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p17_pool17_part_0510 : BasePool := (.node gPool8p17_pool17_part_0254
    gPool8p17_pool17_part_0509)

/-- Generated certificate root. -/
noncomputable def pool17 : BasePool := gPool8p17_pool17_part_0510

theorem pool17_ok : poolValid 23 29 dirs23 dirs29 pool17 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
