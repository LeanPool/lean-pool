/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p21 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool21` for the quad geo pool2p21 case. -/
noncomputable abbrev gPool2p21_pool21_part_0000 : BasePool := (.leaf ⟨((-3315, -4302, 2214), (4590,
    -3645, -210), (1530, 1614, 5427)), 0, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0001 : BasePool := (.leaf ⟨((-5085, 1710, -2370), (2490,
    45,
    -5310), (-1530, -5610, -765)), 0, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0002 : BasePool := (.node gPool2p21_pool21_part_0000
    gPool2p21_pool21_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0003 : BasePool := (.leaf ⟨((1965, -5490, 630), (-4410,
    -1155, 3690), (-3330, -1710, -4515)), 0, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0004 : BasePool := (.leaf ⟨((1965, 5490, -630), (4410,
    -1155,
    3690), (3330, -1710, -4515)), 0, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0005 : BasePool := (.node gPool2p21_pool21_part_0003
    gPool2p21_pool21_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0006 : BasePool := (.node gPool2p21_pool21_part_0002
    gPool2p21_pool21_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0007 : BasePool := (.leaf ⟨((-5805, -210, 810),
    (-318, 5805, -774), (-774, -810, -5757)), 0, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0008 : BasePool := (.leaf ⟨((765, 3570, 4590), (2370,
    -4419, 3042), (5310, 1458, -2019)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0009 : BasePool := (.node gPool2p21_pool21_part_0007
    gPool2p21_pool21_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0010 : BasePool := (.leaf ⟨((-675, -4854, 3222), (4650,
    -2403, -2646), (3510, 2250, 4125)), 0, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0011 : BasePool := (.leaf ⟨((3105, -4140, -2760), (4692,
    3519,
    0), (1656, -2208, 5175)), 0, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0012 : BasePool := (.node gPool2p21_pool21_part_0010
    gPool2p21_pool21_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0013 : BasePool := (.node gPool2p21_pool21_part_0009
    gPool2p21_pool21_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0014 : BasePool := (.node gPool2p21_pool21_part_0006
    gPool2p21_pool21_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0015 : BasePool := (.leaf ⟨((765, -5610, -1530),
    (1530, 1683, -5406), (5610, 306, 1683)), 0, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0016 : BasePool := (.leaf ⟨((765, 5730, 990), (-1530,
    -765,
    5610), (5610, -990, 1395)), 0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0017 : BasePool := (.node gPool2p21_pool21_part_0015
    gPool2p21_pool21_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0018 : BasePool := (.leaf ⟨((-2355, -5310, -810), (-2790,
    1965, -4770), (4590, -1530, -3315)), 0, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0019 : BasePool := (.leaf ⟨((-2355, 5310, 810), (2790,
    1965,
    -4770), (-4590, -1530, -3315)), 0, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0020 : BasePool := (.node gPool2p21_pool21_part_0018
    gPool2p21_pool21_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0021 : BasePool := (.node gPool2p21_pool21_part_0017
    gPool2p21_pool21_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0022 : BasePool := (.leaf ⟨((5185, 2720, -340),
    (1360, -1921, 5372), (2380, -4828, -2329)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0023 : BasePool := (.leaf ⟨((5185, 2380, 1360), (-2516,
    5287, 340), (-1088, -884, 5695)), 1, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0024 : BasePool := (.node gPool2p21_pool21_part_0022
    gPool2p21_pool21_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0025 : BasePool := (.leaf ⟨((799, -4760, -3332), (-4760,
    -2465, 2380), (-3332, 2380, -4199)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0026 : BasePool := (.leaf ⟨((-65, -5680, 1460), (5360,
    535,
    2320), (-2380, 1360, 5185)), 4, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0027 : BasePool := (.node gPool2p21_pool21_part_0025
    gPool2p21_pool21_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0028 : BasePool := (.node gPool2p21_pool21_part_0024
    gPool2p21_pool21_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0029 : BasePool := (.node gPool2p21_pool21_part_0021
    gPool2p21_pool21_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0030 : BasePool := (.node gPool2p21_pool21_part_0014
    gPool2p21_pool21_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0031 : BasePool := (.leaf ⟨((-665,
    5620, 1540), (4060, -665, 4180), (4180, 1540, -3815)), 1, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0032 : BasePool := (.leaf ⟨((65, 5420,
    2240), (2860, -1985, 4720), (5120, 1040, -2665)), 1, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0033 : BasePool := (.node gPool2p21_pool21_part_0031
    gPool2p21_pool21_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0034 : BasePool := (.leaf ⟨((745, 3040,
    4960), (4960, -2945, 1060), (3040, 4060, -2945)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0035 : BasePool := (.leaf ⟨((1535, 4480, 3460),
    (1760, -3785, 4120), (5380, -40, -2335)), 4, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0036 : BasePool := (.node gPool2p21_pool21_part_0034
    gPool2p21_pool21_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0037 : BasePool := (.node gPool2p21_pool21_part_0033
    gPool2p21_pool21_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0038 : BasePool := (.leaf ⟨((3315, -3330,
    -3510), (1530, -3315, 4590), (-4590, -3510, -1005)), 0, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0039 : BasePool := (.leaf ⟨((2335, -5240,
    -1220), (4280, 2615, -3040), (3260, 320, 4865)), 1, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0040 : BasePool := (.node gPool2p21_pool21_part_0038
    gPool2p21_pool21_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0041 : BasePool := (.leaf ⟨((385, -5840,
    -380), (4720, 535, -3440), (3460, -80, 4735)), 1, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0042 : BasePool := (.leaf ⟨((2585, -5260, -220),
    (5180, 2585, -940), (940, 220, 5785)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0043 : BasePool := (.node gPool2p21_pool21_part_0041
    gPool2p21_pool21_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0044 : BasePool := (.node gPool2p21_pool21_part_0040
    gPool2p21_pool21_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0045 : BasePool := (.node gPool2p21_pool21_part_0037
    gPool2p21_pool21_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0046 : BasePool := (.leaf ⟨((-5215,
    -2680, 140), (-1240, 2135, -5320), (2380, -4760, -2465)), 1, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0047 : BasePool := (.leaf ⟨((935, 4420,
    -3740), (-4940, 2585, 1820), (3020, 2860, 4135)), 4, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0048 : BasePool := (.node gPool2p21_pool21_part_0046
    gPool2p21_pool21_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0049 : BasePool := (.leaf ⟨((535, 5360,
    -2320), (-5680, -65, -1460), (-1360, 2380, 5185)), 4, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0050 : BasePool := (.leaf ⟨((935, -4940,
    -3020), (-4420, -2585, 2860), (-3740, 1820, -4135)), 4, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0051 : BasePool := (.node gPool2p21_pool21_part_0049
    gPool2p21_pool21_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0052 : BasePool := (.node gPool2p21_pool21_part_0048
    gPool2p21_pool21_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0053 : BasePool := (.leaf ⟨((-2835, -5130, 210), (-5070,
    2835, 810), (-810, 210, -5805)), 0, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0054 : BasePool := (.leaf ⟨((3315,
    3330, 3510), (-1530, -3315, 4590), (4590, -3510, -1005)), 0, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0055 : BasePool := (.node gPool2p21_pool21_part_0053
    gPool2p21_pool21_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0056 : BasePool := (.leaf ⟨((3425, 4760, -100), (-760,
    425,
    -5800), (-4700, 3400, 865)), 1, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0057 : BasePool := (.leaf ⟨((-4735,
    -2720, 2140), (1760, -5015, -2480), (2980, -1360, 4865)), 4, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0058 : BasePool := (.node gPool2p21_pool21_part_0056
    gPool2p21_pool21_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0059 : BasePool := (.node gPool2p21_pool21_part_0055
    gPool2p21_pool21_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0060 : BasePool := (.node gPool2p21_pool21_part_0052
    gPool2p21_pool21_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0061 : BasePool := (.node gPool2p21_pool21_part_0045
    gPool2p21_pool21_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0062 : BasePool := (.node gPool2p21_pool21_part_0030
    gPool2p21_pool21_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0063 : BasePool := (.leaf ⟨((4505, -3140, -2060), (340,
    3545, -4660), (3740, 3460, 2905)),
    4, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0064 : BasePool := (.leaf ⟨((-3213, -1734, 4590), (4650,
    675, 3510), (-1566, 5562, 1005)), 0, 1,
    16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0065 : BasePool := (.node gPool2p21_pool21_part_0063
    gPool2p21_pool21_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0066 : BasePool := (.leaf ⟨((1251, -5730, -18), (3570,
    765,
    4590), (-4482, -990, 3651)), 0, 3,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0067 : BasePool := (.leaf ⟨((675, 5490, -1950), (-5598,
    1155, 1314), (1614, 1710, 5373)), 0, 3, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0068 : BasePool := (.node gPool2p21_pool21_part_0066
    gPool2p21_pool21_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0069 : BasePool := (.node gPool2p21_pool21_part_0065
    gPool2p21_pool21_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0070 : BasePool := (.leaf ⟨((-675, 5598, 1614), (-5490,
    -1155, 1710), (1950, -1314, 5373)),
    0, 5, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0071 : BasePool := (.leaf ⟨((-2925, 3150, -3990), (-126,
    4557, 3690), (5082, 1926, -2205)), 0, 1,
    5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0072 : BasePool := (.node gPool2p21_pool21_part_0070
    gPool2p21_pool21_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0073 : BasePool := (.leaf ⟨((-2733, 3006, 4230), (990,
    4995,
    -2910), (-5094, -642, -2835)), 0, 1,
    5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0074 : BasePool := (.leaf ⟨((4275, 1950, 3510), (3666,
    -3987, -2250), (1638, 3834, -4125)), 0, 1, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0075 : BasePool := (.node gPool2p21_pool21_part_0073
    gPool2p21_pool21_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0076 : BasePool := (.node gPool2p21_pool21_part_0072
    gPool2p21_pool21_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0077 : BasePool := (.node gPool2p21_pool21_part_0069
    gPool2p21_pool21_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0078 : BasePool := (.leaf ⟨((243, -5526, -1950), (-630,
    -1965, 5490), (-5826, -18,
    -675)), 0, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0079 : BasePool := (.leaf ⟨((-2061, -1398, -5310), (102,
    5661, -1530), (5490, -630,
    -1965)), 0, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0080 : BasePool := (.node gPool2p21_pool21_part_0078
    gPool2p21_pool21_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0081 : BasePool := (.leaf ⟨((2637, -4770, 2166), (-5166,
    -1965, 1962), (-870,
    -2790, -5085)), 0, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0082 : BasePool := (.leaf ⟨((-3645, -4410, 1290), (3798,
    -1965, 4014), (-2586,
    3330, 4077)), 0, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0083 : BasePool := (.node gPool2p21_pool21_part_0081
    gPool2p21_pool21_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0084 : BasePool := (.node gPool2p21_pool21_part_0080
    gPool2p21_pool21_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0085 : BasePool := (.leaf ⟨((4275, -3510, -1950), (-3978,
    -3315,
    -2754), (546, 3330, -4797)), 0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0086 : BasePool := (.leaf ⟨((-1341, 5610, -1062), (1290,
    -765,
    -5670), (-5562, -1530, -1059)), 0, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0087 : BasePool := (.node gPool2p21_pool21_part_0085
    gPool2p21_pool21_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0088 : BasePool := (.leaf ⟨((-2403, 4650, -2646), (-4854,
    -675, 3222), (2250, 3510, 4125)), 0, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0089 : BasePool := (.leaf ⟨((2205, -5082, -1926), (-3990,
    -2925,
    3150), (-3690, 126, -4557)), 0, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0090 : BasePool := (.node gPool2p21_pool21_part_0088
    gPool2p21_pool21_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0091 : BasePool := (.node gPool2p21_pool21_part_0087
    gPool2p21_pool21_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0092 : BasePool := (.node gPool2p21_pool21_part_0084
    gPool2p21_pool21_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0093 : BasePool := (.node gPool2p21_pool21_part_0077
    gPool2p21_pool21_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0094 : BasePool := (.leaf ⟨((765,
    -5406, -2142), (2370, -1683, 5094), (-5310, -1530, 1965)), 0, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0095 : BasePool := (.leaf ⟨((3645,
    -3546, -2922), (-4410, -3747, -954), (-1290, 2790, -4995)), 0, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0096 : BasePool := (.node gPool2p21_pool21_part_0094
    gPool2p21_pool21_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0097 : BasePool := (.leaf ⟨((-4865, -1220, 3040), (2212,
    2791, 4660), (-2416, 5012, -1855)), 1, 1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0098 : BasePool := (.leaf ⟨((799, -5180, 2632), (-3332,
    -2585, -4076), (4760, -940, -3295)), 1, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0099 : BasePool := (.node gPool2p21_pool21_part_0097
    gPool2p21_pool21_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0100 : BasePool := (.node gPool2p21_pool21_part_0096
    gPool2p21_pool21_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0101 : BasePool := (.leaf ⟨((193, -3020, -5024), (5780,
    935,
    -340), (976, -4940, 3007)), 1, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0102 : BasePool := (.leaf ⟨((-2849, -5000, 1132), (5032,
    -2975, -476), (980, 740, 5735)), 1, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0103 : BasePool := (.node gPool2p21_pool21_part_0101
    gPool2p21_pool21_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0104 : BasePool := (.leaf ⟨((2465, -2380, 4760), (-140,
    -5273, -2564), (5320, 964, -2273)), 1, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0105 : BasePool := (.leaf ⟨((1985, -4084, -3712), (-2860,
    -4135, 3020), (-4720, 788, -3391)), 1, 5, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0106 : BasePool := (.node gPool2p21_pool21_part_0104
    gPool2p21_pool21_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0107 : BasePool := (.node gPool2p21_pool21_part_0103
    gPool2p21_pool21_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0108 : BasePool := (.node gPool2p21_pool21_part_0100
    gPool2p21_pool21_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0109 : BasePool := (.leaf ⟨((2585, 5180, -940), (2980,
    -2303, -4496), (-4340, 1504, -3647)), 1, 6,
    5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0110 : BasePool := (.leaf ⟨((415, -1820, 5560), (-4580,
    3367, 1444), (-3640, -4444, -1183)), 1, 6, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0111 : BasePool := (.node gPool2p21_pool21_part_0109
    gPool2p21_pool21_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0112 : BasePool := (.leaf ⟨((2615, -4960, -1720), (-4000,
    -3127, 2936), (-3400, -136, -4777)), 1, 6,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0113 : BasePool := (.leaf ⟨((3175, 4924, 268), (-3260,
    2335,
    -4280), (-3700, 2168, 4001)), 1, 6, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0114 : BasePool := (.node gPool2p21_pool21_part_0112
    gPool2p21_pool21_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0115 : BasePool := (.node gPool2p21_pool21_part_0111
    gPool2p21_pool21_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0116 : BasePool := (.leaf ⟨((1055, -5416, 1988), (-5560,
    -415, 1820), (-1540, -2212,
    -5209)), 1, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0117 : BasePool := (.leaf ⟨((3145, -4496, -2072), (-1360,
    -3145, 4760), (-4760, -2072,
    -2729)), 1, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0118 : BasePool := (.node gPool2p21_pool21_part_0116
    gPool2p21_pool21_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0119 : BasePool := (.leaf ⟨((3175, 4100, -2740), (-4828,
    1921, -2720), (-1004,
    3728, 4415)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0120 : BasePool := (.leaf ⟨((-4249, -3932, 940), (-1700,
    2975, 4760), (-3668, 3176,
    -3295)), 4, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0121 : BasePool := (.node gPool2p21_pool21_part_0119
    gPool2p21_pool21_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0122 : BasePool := (.node gPool2p21_pool21_part_0118
    gPool2p21_pool21_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0123 : BasePool := (.node gPool2p21_pool21_part_0115
    gPool2p21_pool21_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0124 : BasePool := (.node gPool2p21_pool21_part_0108
    gPool2p21_pool21_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0125 : BasePool := (.node gPool2p21_pool21_part_0093
    gPool2p21_pool21_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0126 : BasePool := (.node gPool2p21_pool21_part_0062
    gPool2p21_pool21_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0127 : BasePool := (.leaf ⟨((5471, 1528,
    -1460), (-1720, 865, -5540), (-1228, 5596, 1255)), 4, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0128 : BasePool := (.leaf ⟨((-1207, 4624, 3400),
    (-3824, 1943, -4000), (-4280, -3040, 2615)), 4, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0129 : BasePool := (.node gPool2p21_pool21_part_0127
    gPool2p21_pool21_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0130 : BasePool := (.leaf ⟨((-4249, -2732,
    2980), (-2380, 5185, 1360), (-3268, -224, -4865)), 4, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0131 : BasePool := (.leaf ⟨((479, 4372, 3880),
    (-5780, 935, -340), (-872, -3796, 4385)), 4, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0132 : BasePool := (.node gPool2p21_pool21_part_0130
    gPool2p21_pool21_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0133 : BasePool := (.node gPool2p21_pool21_part_0129
    gPool2p21_pool21_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0134 : BasePool := (.leaf ⟨((-3367, 1444,
    -4580), (4444, -1183, -3640), (-1820, -5560, -415)), 4, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0135 : BasePool := (.leaf ⟨((799, 3332,
    4760), (5180, -2585, 940), (2632, 4076, -3295)), 4, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0136 : BasePool := (.node gPool2p21_pool21_part_0134
    gPool2p21_pool21_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0137 : BasePool := (.leaf ⟨((289, -5548,
    1880), (-340, -1895, -5540), (5848, 164, -415)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0138 : BasePool := (.leaf ⟨((-2657, 740, -5176),
    (-220, 5785, 940), (5224, 620, -2593)), 4, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0139 : BasePool := (.node gPool2p21_pool21_part_0137
    gPool2p21_pool21_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0140 : BasePool := (.node gPool2p21_pool21_part_0136
    gPool2p21_pool21_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0141 : BasePool := (.node gPool2p21_pool21_part_0133
    gPool2p21_pool21_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0142 : BasePool := (.leaf ⟨((-1753,
    -5420, 1396), (2060, -1985, -5120), (5204, -1040, 2497)), 4, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0143 : BasePool := (.leaf ⟨((-3689, 3200,
    3248), (-4352, -1225, -3736), (-1360, -4760, 3145)), 4, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0144 : BasePool := (.node gPool2p21_pool21_part_0142
    gPool2p21_pool21_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0145 : BasePool := (.leaf ⟨((1921,
    4100, 3728), (4828, -3175, 1004), (2720, 2740, -4415)), 4, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0146 : BasePool := (.leaf ⟨((1055, 1540,
    5560), (-5756, 665, 908), (-392, -5620, 1631)), 4, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0147 : BasePool := (.node gPool2p21_pool21_part_0145
    gPool2p21_pool21_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0148 : BasePool := (.node gPool2p21_pool21_part_0144
    gPool2p21_pool21_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0149 : BasePool := (.leaf ⟨((-457,
    3640, 4576), (-3640, 3415, -3080), (-4576, -3080, 1993)), 4, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0150 : BasePool := (.leaf ⟨((-1313,
    -5716, -40), (2284, -487, -5380), (5240, -1220, 2335)), 4, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0151 : BasePool := (.node gPool2p21_pool21_part_0149
    gPool2p21_pool21_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0152 : BasePool := (.leaf ⟨((3671,
    2872, -3560), (-1480, 5065, 2560), (4328, -704, 3895)), 4, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0153 : BasePool := (.leaf ⟨((2465, 2380,
    -4760), (140, -5273, -2564), (-5320, 964, -2273)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0154 : BasePool := (.node gPool2p21_pool21_part_0152
    gPool2p21_pool21_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0155 : BasePool := (.node gPool2p21_pool21_part_0151
    gPool2p21_pool21_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0156 : BasePool := (.node gPool2p21_pool21_part_0148
    gPool2p21_pool21_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0157 : BasePool := (.node gPool2p21_pool21_part_0141
    gPool2p21_pool21_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0158 : BasePool := (.leaf ⟨((665, -5756, -908), (1540,
    1055,
    -5560), (5620, 392, 1631)), 4, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0159 : BasePool := (.leaf ⟨((1375, 5192, -2356), (2200,
    -2719, -4708), (-5260, 220, -2585)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0160 : BasePool := (.node gPool2p21_pool21_part_0158
    gPool2p21_pool21_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0161 : BasePool := (.leaf ⟨((415, 5540, 1880), (5660,
    -857,
    1276), (1480, 1724, -5407)), 4, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0162 : BasePool := (.leaf ⟨((4265, 1720, 3640), (-3640,
    3913, 2416), (-1720, -4016, 3913)), 4, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0163 : BasePool := (.node gPool2p21_pool21_part_0161
    gPool2p21_pool21_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0164 : BasePool := (.node gPool2p21_pool21_part_0160
    gPool2p21_pool21_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0165 : BasePool := (.leaf ⟨((-4505, -1276, -3532),
    (-3740,
    1025, 4400), (-340, 5632, -1601)), 4, 6, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0166 : BasePool := (.leaf ⟨((-2465, 4340, 3080), (2380,
    -2137, 4916), (4760, 3316, -863)), 4, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0167 : BasePool := (.node gPool2p21_pool21_part_0165
    gPool2p21_pool21_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0168 : BasePool := (.leaf ⟨((765, 5610, 1530), (-1530,
    1683,
    -5406), (-5610, 306, 1683)), 0, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0169 : BasePool := (.leaf ⟨((3645, 4410, -1290), (-210,
    -1485, -5670), (-4590, 3570, -765)), 0, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0170 : BasePool := (.node gPool2p21_pool21_part_0168
    gPool2p21_pool21_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0171 : BasePool := (.node gPool2p21_pool21_part_0167
    gPool2p21_pool21_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0172 : BasePool := (.node gPool2p21_pool21_part_0164
    gPool2p21_pool21_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0173 : BasePool := (.leaf ⟨((-935, 4420, -3740), (3196,
    3553, 3400), (4828, -1496, -2975)),
    1, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0174 : BasePool := (.leaf ⟨((-5715, -270, 1290), (270,
    5379,
    2322), (-1290, 2322, -5229)), 0, 5, 7,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0175 : BasePool := (.node gPool2p21_pool21_part_0173
    gPool2p21_pool21_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0176 : BasePool := (.leaf ⟨((765, 2142, 5406), (990,
    5325,
    -2250), (-5730, 1206, 333)), 0, 5, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0177 : BasePool := (.leaf ⟨((-3315, 3510, 3330), (1530,
    -3069, 4758), (4590, 3558, 819)), 0, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0178 : BasePool := (.node gPool2p21_pool21_part_0176
    gPool2p21_pool21_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0179 : BasePool := (.node gPool2p21_pool21_part_0175
    gPool2p21_pool21_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0180 : BasePool := (.leaf ⟨((-765, -5082, 2826), (-5610,
    1395, 990), (-1530, -2574, -5043)), 0, 6,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0181 : BasePool := (.leaf ⟨((665, 5756, 908), (-1540,
    1055,
    -5560), (-5620, 392, 1631)), 1, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0182 : BasePool := (.node gPool2p21_pool21_part_0180
    gPool2p21_pool21_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0183 : BasePool := (.leaf ⟨((-5225, 208, 2656), (-2000,
    -4169, -3608), (1760, -4120, 3785)), 1, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0184 : BasePool := (.leaf ⟨((-385, -5500, 2000), (-1700,
    2023, 5236), (-5600, -236, -1727)), 1, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0185 : BasePool := (.node gPool2p21_pool21_part_0183
    gPool2p21_pool21_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0186 : BasePool := (.node gPool2p21_pool21_part_0182
    gPool2p21_pool21_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0187 : BasePool := (.node gPool2p21_pool21_part_0179
    gPool2p21_pool21_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0188 : BasePool := (.node gPool2p21_pool21_part_0172
    gPool2p21_pool21_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0189 : BasePool := (.node gPool2p21_pool21_part_0157
    gPool2p21_pool21_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0190 : BasePool := (.leaf ⟨((-4183, 2056, -3560), (3656,
    4183, -1880), (1880,
    -3560, -4265)), 4, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0191 : BasePool := (.leaf ⟨((-2615, -4792, 2144), (-1720,
    -1481, -5408), (4960,
    -3040, -745)), 4, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0192 : BasePool := (.node gPool2p21_pool21_part_0190
    gPool2p21_pool21_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0193 : BasePool := (.leaf ⟨((-2335, -2168, 4924), (4280,
    -4001, 268), (3260,
    3700, 3175)), 4, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0194 : BasePool := (.leaf ⟨((4531, -3358, 1610), (3542,
    4669, -230), (-1150, 1150,
    5635)), 4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0195 : BasePool := (.node gPool2p21_pool21_part_0193
    gPool2p21_pool21_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0196 : BasePool := (.node gPool2p21_pool21_part_0192
    gPool2p21_pool21_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0197 : BasePool := (.leaf ⟨((-3427, -4370, -1886),
    (-2714,
    -115, 5198),
    (-3910, 3910, -1955)), 4, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0198 : BasePool := (.leaf ⟨((4669, 230, 3542), (-1150,
    5635,
    1150), (-3358,
    -1610, 4531)), 4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0199 : BasePool := (.node gPool2p21_pool21_part_0197
    gPool2p21_pool21_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0200 : BasePool := (.leaf ⟨((-1921, 1360, -5372), (2720,
    5185, 340), (4828,
    -2380, -2329)), 4, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0201 : BasePool := (.leaf ⟨((-4275, 3510, -1950), (-1950,
    675, 5490), (3510, 4650,
    675)), 0, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0202 : BasePool := (.node gPool2p21_pool21_part_0200
    gPool2p21_pool21_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0203 : BasePool := (.node gPool2p21_pool21_part_0199
    gPool2p21_pool21_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0204 : BasePool := (.node gPool2p21_pool21_part_0196
    gPool2p21_pool21_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0205 : BasePool := (.leaf ⟨((-2465, -4760, 2380), (3080,
    -3415,
    -3640), (4340, -280, 3935)), 1, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0206 : BasePool := (.leaf ⟨((2975, 3740, -3400), (-740,
    4225, 4000),
    (5000, -1600, 2615)), 1, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0207 : BasePool := (.node gPool2p21_pool21_part_0205
    gPool2p21_pool21_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0208 : BasePool := (.leaf ⟨((-2945, -4960, -1060),
    (-3040,
    745,
    4960), (-4060, 3040, -2945)), 4, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0209 : BasePool := (.leaf ⟨((-1825, 4760, 2900), (5240,
    425,
    2600),
    (1900, 3400, -4385)), 1, 0, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0210 : BasePool := (.node gPool2p21_pool21_part_0208
    gPool2p21_pool21_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0211 : BasePool := (.node gPool2p21_pool21_part_0207
    gPool2p21_pool21_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0212 : BasePool := (.leaf ⟨((-425, -4760, 3400), (760,
    -3425,
    -4700), (5800, 100, 865)), 1, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0213 : BasePool := (.leaf ⟨((-985, -5660, 1180), (5780,
    -935, 340),
    (-140, 1220, 5735)), 4, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0214 : BasePool := (.node gPool2p21_pool21_part_0212
    gPool2p21_pool21_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0215 : BasePool := (.leaf ⟨((3645, -4590, -210), (-2754,
    -2397, 4590),
    (-3678, -2754, -3645)), 0, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0216 : BasePool := (.leaf ⟨((3315, -1530, 4590), (4806,
    1683, -2910), (-558,
    5406, 2205)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0217 : BasePool := (.node gPool2p21_pool21_part_0215
    gPool2p21_pool21_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0218 : BasePool := (.node gPool2p21_pool21_part_0214
    gPool2p21_pool21_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0219 : BasePool := (.node gPool2p21_pool21_part_0211
    gPool2p21_pool21_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0220 : BasePool := (.node gPool2p21_pool21_part_0204
    gPool2p21_pool21_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0221 : BasePool := (.leaf ⟨((243, -5826, 630),
    (-1950, -675, -5490), (5526, 18, -1965)), 0, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0222 : BasePool := (.leaf ⟨((1395, -990, 5610), (-4158,
    -4125, 306), (3894, -4050, -1683)), 0, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0223 : BasePool := (.node gPool2p21_pool21_part_0221
    gPool2p21_pool21_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0224 : BasePool := (.leaf ⟨((3315, -4590, -1530), (558,
    2205, -5406), (4806, 2910, 1683)), 0, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0225 : BasePool := (.leaf ⟨((1491, -5670, -162), (-5670,
    -1485,
    -210), (162, 210, -5859)), 0, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0226 : BasePool := (.node gPool2p21_pool21_part_0224
    gPool2p21_pool21_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0227 : BasePool := (.node gPool2p21_pool21_part_0223
    gPool2p21_pool21_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0228 : BasePool := (.leaf ⟨((3987, -2250, 3666), (-3834,
    -4125, 1638), (1950, -3510, -4275)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0229 : BasePool := (.leaf ⟨((-723, 5670, -1314), (5814,
    765,
    102), (270, -1290, -5715)), 0, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0230 : BasePool := (.node gPool2p21_pool21_part_0228
    gPool2p21_pool21_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0231 : BasePool := (.leaf ⟨((-1683, -5610, -306), (3894,
    -1395,
    4158), (-4050, 990, 4125)), 0, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0232 : BasePool := (.leaf ⟨((4029, -4230, -522), (-1530,
    -765, -5610),
    (3978, 3990, -1629)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0233 : BasePool := (.node gPool2p21_pool21_part_0231
    gPool2p21_pool21_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0234 : BasePool := (.node gPool2p21_pool21_part_0230
    gPool2p21_pool21_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0235 : BasePool := (.node gPool2p21_pool21_part_0227
    gPool2p21_pool21_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0236 : BasePool := (.leaf ⟨((3219, -2142, 4410),
    (-2142, 4131, 3570), (-4410, -3570, 1485)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0237 : BasePool := (.leaf ⟨((-3651, 4518, -810), (-1782,
    -2349, -5070), (-4230, -2910, 2835)), 0, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0238 : BasePool := (.node gPool2p21_pool21_part_0236
    gPool2p21_pool21_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0239 : BasePool := (.leaf ⟨((-1683, -4806, -2910),
    (1530, -3315, 4590), (-5406, 558, 2205)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0240 : BasePool := (.leaf ⟨((-4947, -54, -3150), (-1530,
    -5085, 2490), (-2754, 2922, 4275)), 0, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0241 : BasePool := (.node gPool2p21_pool21_part_0239
    gPool2p21_pool21_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0242 : BasePool := (.node gPool2p21_pool21_part_0238
    gPool2p21_pool21_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0243 : BasePool := (.leaf ⟨((-675, -5562,
    -1734), (-3510, -1005, 4590), (-4650, 1566, -3213)), 0, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0244 : BasePool := (.leaf ⟨((1155, -5742,
    306), (-1710, -45, 5610), (-5490, -1194, -1683)), 0, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0245 : BasePool := (.node gPool2p21_pool21_part_0243
    gPool2p21_pool21_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0246 : BasePool := (.leaf ⟨((765, 102,
    5814), (1290, 5715, -270), (-5670, 1314, 723)), 0, 6, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0247 : BasePool := (.leaf ⟨((627, -5814, -450),
    (-4230, -765, 3990), (-4014, -102, -4275)), 0, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0248 : BasePool := (.node gPool2p21_pool21_part_0246
    gPool2p21_pool21_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0249 : BasePool := (.node gPool2p21_pool21_part_0245
    gPool2p21_pool21_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0250 : BasePool := (.node gPool2p21_pool21_part_0242
    gPool2p21_pool21_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0251 : BasePool := (.node gPool2p21_pool21_part_0235
    gPool2p21_pool21_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0252 : BasePool := (.node gPool2p21_pool21_part_0220
    gPool2p21_pool21_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0253 : BasePool := (.node gPool2p21_pool21_part_0189
    gPool2p21_pool21_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0254 : BasePool := (.node gPool2p21_pool21_part_0126
    gPool2p21_pool21_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0255 : BasePool := (.leaf ⟨((-1155, -5490, 1710), (306,
    1683, 5610), (-5742, 1194, -45)), 0,
    1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0256 : BasePool := (.leaf ⟨((-2925, -3990, 3150), (-5082,
    2205, -1926), (126, -3690, -4557)), 0, 2, 5,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0257 : BasePool := (.node gPool2p21_pool21_part_0255
    gPool2p21_pool21_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0258 : BasePool := (.leaf ⟨((-4221, 2490, -3222), (870,
    5085, 2790), (3978, 1530, -4029)), 0, 3, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0259 : BasePool := (.leaf ⟨((-1683, 2910, -4806), (5406,
    2205, -558), (1530, -4590, -3315)), 0, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0260 : BasePool := (.node gPool2p21_pool21_part_0258
    gPool2p21_pool21_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0261 : BasePool := (.node gPool2p21_pool21_part_0257
    gPool2p21_pool21_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0262 : BasePool := (.leaf ⟨((3747, -3546, -2790), (-4410,
    -3645, -1290), (-954, 2922, -4995)), 0,
    4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0263 : BasePool := (.leaf ⟨((-1155, 5490, 1710), (-306,
    1683, -5610), (-5742, -1194, -45)), 0, 4, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0264 : BasePool := (.node gPool2p21_pool21_part_0262
    gPool2p21_pool21_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0265 : BasePool := (.leaf ⟨((-3213, -4866, 630), (3570,
    -2835, -3690), (3366, -1638, 4515)), 0, 4,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0266 : BasePool := (.leaf ⟨((4515, -3366, -1638), (-630,
    -3213, 4866), (-3690, -3570, -2835)), 0, 5, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0267 : BasePool := (.node gPool2p21_pool21_part_0265
    gPool2p21_pool21_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0268 : BasePool := (.node gPool2p21_pool21_part_0264
    gPool2p21_pool21_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0269 : BasePool := (.node gPool2p21_pool21_part_0261
    gPool2p21_pool21_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0270 : BasePool := (.leaf ⟨((1155, -3366, 4662), (3690,
    -3213, -3234), (4410, 3570,
    1485)), 0, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0271 : BasePool := (.leaf ⟨((765, -5814, -102), (-5670,
    -723, -1314), (1290, 270, -5715)),
    0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0272 : BasePool := (.node gPool2p21_pool21_part_0270
    gPool2p21_pool21_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0273 : BasePool := (.leaf ⟨((-765, 2826, -5082), (-1530,
    -5043, -2574), (-5610, 990,
    1395)), 0, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0274 : BasePool := (.leaf ⟨((-3315, 4806, 558), (1530,
    1683,
    -5406), (-4590, -2910,
    -2205)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0275 : BasePool := (.node gPool2p21_pool21_part_0273
    gPool2p21_pool21_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0276 : BasePool := (.node gPool2p21_pool21_part_0272
    gPool2p21_pool21_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0277 : BasePool := (.leaf ⟨((4275, -3978, -546), (-3510,
    -3315, -3330),
    (1950, 2754, -4797)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0278 : BasePool := (.leaf ⟨((-5085, 2754, 978), (270,
    2397,
    -5346), (-2910,
    -4590, -2205)), 0, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0279 : BasePool := (.node gPool2p21_pool21_part_0277
    gPool2p21_pool21_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0280 : BasePool := (.leaf ⟨((2355, 5346, 522), (5310,
    -2403,
    654), (810,
    210, -5805)), 0, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0281 : BasePool := (.leaf ⟨((-765, -2370, 5310), (-3570,
    4419, 1458), (-4590, -3042,
    -2019)), 0, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0282 : BasePool := (.node gPool2p21_pool21_part_0280
    gPool2p21_pool21_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0283 : BasePool := (.node gPool2p21_pool21_part_0279
    gPool2p21_pool21_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0284 : BasePool := (.node gPool2p21_pool21_part_0276
    gPool2p21_pool21_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0285 : BasePool := (.node gPool2p21_pool21_part_0269
    gPool2p21_pool21_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0286 : BasePool := (.leaf ⟨((535, 5680, 1360), (5072,
    -1129, 2720), (2896, 928, -5015)), 1, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0287 : BasePool := (.leaf ⟨((-5185, 2720, -340), (752,
    2111,
    5420), (2636, 4748, -2215)), 1, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0288 : BasePool := (.node gPool2p21_pool21_part_0286
    gPool2p21_pool21_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0289 : BasePool := (.leaf ⟨((-641, 4912, -3140), (-5120,
    -1985, -2060), (-2788, 2516, 4505)), 1, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0290 : BasePool := (.leaf ⟨((2879, 5072, 620), (4960,
    -2945,
    1060), (1228, 4, -5735)), 1, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0291 : BasePool := (.node gPool2p21_pool21_part_0289
    gPool2p21_pool21_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0292 : BasePool := (.node gPool2p21_pool21_part_0288
    gPool2p21_pool21_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0293 : BasePool := (.leaf ⟨((3241, 4888, 40), (4760,
    -3145, -1360), (-1112, 784, -5705)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0294 : BasePool := (.leaf ⟨((-5119, 2720, -892), (2608,
    5185,
    844), (1180, 340, -5735)), 1, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0295 : BasePool := (.node gPool2p21_pool21_part_0293
    gPool2p21_pool21_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0296 : BasePool := (.leaf ⟨((2977, -4940, -1064), (4940,
    2585,
    1820), (-1064, -1820, 5473)), 1, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0297 : BasePool := (.leaf ⟨((3895, -3560, 2560), (-536,
    -3785,
    -4448), (4352, 2720, -2839)), 1, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0298 : BasePool := (.node gPool2p21_pool21_part_0296
    gPool2p21_pool21_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0299 : BasePool := (.node gPool2p21_pool21_part_0295
    gPool2p21_pool21_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0300 : BasePool := (.node gPool2p21_pool21_part_0292
    gPool2p21_pool21_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0301 : BasePool := (.leaf ⟨((2465, 4760,
    -2380), (-3304, 3425, 3428), (4172, -100, 4121)), 1, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0302 : BasePool := (.leaf ⟨((-665, 2140, -5420),
    (-2876, -4865, -1568), (-5068, 2480, 1601)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0303 : BasePool := (.node gPool2p21_pool21_part_0301
    gPool2p21_pool21_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0304 : BasePool := (.leaf ⟨((641, 5120,
    -2788), (-4912, 1985, 2516), (3140, 2060, 4505)), 1, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0305 : BasePool := (.leaf ⟨((3391, 4720, -788),
    (3712, -1985, 4084), (3020, -2860, -4135)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0306 : BasePool := (.node gPool2p21_pool21_part_0304
    gPool2p21_pool21_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0307 : BasePool := (.node gPool2p21_pool21_part_0303
    gPool2p21_pool21_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0308 : BasePool := (.leaf ⟨((2303,
    -4480, -3004), (5360, 1535, 1820), (-604, -3460, 4697)), 1, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0309 : BasePool := (.leaf ⟨((-703, 2420,
    -5296), (-5780, -935, 340), (-704, 5260, 2497)), 1, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0310 : BasePool := (.node gPool2p21_pool21_part_0308
    gPool2p21_pool21_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0311 : BasePool := (.leaf ⟨((2377, -5240,
    -1136), (5000, 2615, -1600), (1936, -320, 5527)), 1, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0312 : BasePool := (.leaf ⟨((-2975, -4760,
    -1700), (4216, -3425, 2212), (-2788, -100, 5159)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0313 : BasePool := (.node gPool2p21_pool21_part_0311
    gPool2p21_pool21_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0314 : BasePool := (.node gPool2p21_pool21_part_0310
    gPool2p21_pool21_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0315 : BasePool := (.node gPool2p21_pool21_part_0307
    gPool2p21_pool21_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0316 : BasePool := (.node gPool2p21_pool21_part_0300
    gPool2p21_pool21_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0317 : BasePool := (.node gPool2p21_pool21_part_0285
    gPool2p21_pool21_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0318 : BasePool := (.leaf ⟨((-2431, 5120, 1508), (-2992,
    65,
    -5044), (-4420, -2860, 2585)), 1, 3,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0319 : BasePool := (.leaf ⟨((-2177, -4964, -2240), (-964,
    -2023, 5420), (-5360, 2380, -65)), 1, 4, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0320 : BasePool := (.node gPool2p21_pool21_part_0318
    gPool2p21_pool21_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0321 : BasePool := (.leaf ⟨((-1433, 5644, 700), (4844,
    833,
    3200), (2980, 1360, -4865)), 1, 4, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0322 : BasePool := (.leaf ⟨((2945, -4960, -1060), (-5072,
    -2879, -620), (4, 1228, -5735)), 1, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0323 : BasePool := (.node gPool2p21_pool21_part_0321
    gPool2p21_pool21_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0324 : BasePool := (.node gPool2p21_pool21_part_0320
    gPool2p21_pool21_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0325 : BasePool := (.leaf ⟨((5687, -1216, -760), (-1216,
    -5737, 80), (-760, 80, -5815)), 1, 4, 13,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0326 : BasePool := (.leaf ⟨((-3905, -560, -4340), (-3808,
    -2431, 3740), (-2156, 5308, 1255)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0327 : BasePool := (.node gPool2p21_pool21_part_0325
    gPool2p21_pool21_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0328 : BasePool := (.leaf ⟨((-425, 5800, 760), (-1768,
    599,
    -5560), (-5576, -632, 1705)), 1, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0329 : BasePool := (.leaf ⟨((-3545, 436, -4652), (-4660,
    95,
    3560), (340, 5848, 289)), 1, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0330 : BasePool := (.node gPool2p21_pool21_part_0328
    gPool2p21_pool21_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0331 : BasePool := (.node gPool2p21_pool21_part_0327
    gPool2p21_pool21_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0332 : BasePool := (.node gPool2p21_pool21_part_0324
    gPool2p21_pool21_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0333 : BasePool := (.leaf ⟨((-1255, -5716, -388), (-1460,
    -65, 5680), (-5540, 1312, -1409)), 1, 5,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0334 : BasePool := (.leaf ⟨((-5185, 980, -2560), (2380,
    4327, -3164), (1360, -3836, -4223)), 1, 5, 17,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0335 : BasePool := (.node gPool2p21_pool21_part_0333
    gPool2p21_pool21_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0336 : BasePool := (.leaf ⟨((-385, -4444, -3808), (-3460,
    -2905, 3740), (-4720, 2492, -2431)), 1, 6,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0337 : BasePool := (.leaf ⟨((-4385, 3400, 1900), (760,
    3553,
    -4604), (-3820, -3196, -3097)), 1, 6, 2,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0338 : BasePool := (.node gPool2p21_pool21_part_0336
    gPool2p21_pool21_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0339 : BasePool := (.node gPool2p21_pool21_part_0335
    gPool2p21_pool21_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0340 : BasePool := (.leaf ⟨((1535, -3196, -4672), (5660,
    935, 1220), (80, -4828, 3329)), 1,
    6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0341 : BasePool := (.leaf ⟨((95, 5492, -2056), (4660,
    -1319,
    -3308), (-3560, -1580, -4385)), 1, 6, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0342 : BasePool := (.node gPool2p21_pool21_part_0340
    gPool2p21_pool21_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0343 : BasePool := (.leaf ⟨((-385, 3200, -4900), (-4720,
    -3073, -1636), (-3460, 3836, 2777)), 1, 6,
    6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0344 : BasePool := (.leaf ⟨((2615, 2888, -4384), (4280,
    -4009, -88), (-3040, -3160, -3895)), 1, 6, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0345 : BasePool := (.node gPool2p21_pool21_part_0343
    gPool2p21_pool21_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0346 : BasePool := (.node gPool2p21_pool21_part_0342
    gPool2p21_pool21_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0347 : BasePool := (.node gPool2p21_pool21_part_0339
    gPool2p21_pool21_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0348 : BasePool := (.node gPool2p21_pool21_part_0332
    gPool2p21_pool21_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0349 : BasePool := (.leaf ⟨((3935, 2828, -3304), (2380,
    2329, 4828), (3640,
    -4580, 415)), 1, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0350 : BasePool := (.leaf ⟨((2215, 5380, -740), (4540,
    -2273, -2936), (-2980, 536,
    -5023)), 1, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0351 : BasePool := (.node gPool2p21_pool21_part_0349
    gPool2p21_pool21_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0352 : BasePool := (.leaf ⟨((-4415, 3820, -560), (2380,
    2023, -4964), (-3040,
    -3964, -3073)), 1, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0353 : BasePool := (.leaf ⟨((-1855, -5488, -916), (-3040,
    191, 5012), (-4660,
    2060, -2905)), 1, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0354 : BasePool := (.node gPool2p21_pool21_part_0352
    gPool2p21_pool21_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0355 : BasePool := (.node gPool2p21_pool21_part_0351
    gPool2p21_pool21_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0356 : BasePool := (.leaf ⟨((-5785, -52, -964), (620,
    4289,
    -3952),
    (740, -4000, -4225)), 1, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0357 : BasePool := (.leaf ⟨((-4865, 2480, -2140), (1568,
    -1601, -5420),
    (-2876, -5068, 665)), 4, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0358 : BasePool := (.node gPool2p21_pool21_part_0356
    gPool2p21_pool21_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0359 : BasePool := (.leaf ⟨((-551, -5068, 2900), (-2380,
    -2465,
    -4760), (5332, -1624, -1825)), 4, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0360 : BasePool := (.leaf ⟨((-2881, -5108, -80), (-3820,
    2215,
    -3860), (3392, -1844, -4415)), 4, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0361 : BasePool := (.node gPool2p21_pool21_part_0359
    gPool2p21_pool21_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0362 : BasePool := (.node gPool2p21_pool21_part_0358
    gPool2p21_pool21_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0363 : BasePool := (.node gPool2p21_pool21_part_0355
    gPool2p21_pool21_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0364 : BasePool := (.leaf ⟨((2329, -4828,
    -2380), (4580, 415, 3640), (-2828, -3304, 3935)), 4, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0365 : BasePool := (.leaf ⟨((-3455, 3260, 3440),
    (-3812, -4441, 380), (2816, -2012, 4735)), 4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0366 : BasePool := (.node gPool2p21_pool21_part_0364
    gPool2p21_pool21_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0367 : BasePool := (.leaf ⟨((1375, 5000, -2740),
    (2888, -3041, -4100), (-4916, -388, -3175)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0368 : BasePool := (.leaf ⟨((-4903, 1396, -2900),
    (2804, 4447, -2600), (1580, -3560, -4385)), 4, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0369 : BasePool := (.node gPool2p21_pool21_part_0367
    gPool2p21_pool21_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0370 : BasePool := (.node gPool2p21_pool21_part_0366
    gPool2p21_pool21_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0371 : BasePool := (.leaf ⟨((-4249,
    2980, -2732), (3268, 4865, 224), (2380, -1360, -5185)), 4, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0372 : BasePool := (.leaf ⟨((-1753, -5540,
    796), (100, -865, -5800), (5596, -1720, 353)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0373 : BasePool := (.node gPool2p21_pool21_part_0371
    gPool2p21_pool21_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0374 : BasePool := (.leaf ⟨((1367, -3560,
    4456), (4120, 3785, 1760), (-3944, 2720, 3383)), 4, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0375 : BasePool := (.leaf ⟨((1727, 5260, 1936),
    (-3860, 2585, -3580), (-4064, -220, 4223)), 4, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0376 : BasePool := (.node gPool2p21_pool21_part_0374
    gPool2p21_pool21_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0377 : BasePool := (.node gPool2p21_pool21_part_0373
    gPool2p21_pool21_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0378 : BasePool := (.node gPool2p21_pool21_part_0370
    gPool2p21_pool21_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0379 : BasePool := (.node gPool2p21_pool21_part_0363
    gPool2p21_pool21_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0380 : BasePool := (.node gPool2p21_pool21_part_0348
    gPool2p21_pool21_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0381 : BasePool := (.node gPool2p21_pool21_part_0317
    gPool2p21_pool21_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0382 : BasePool := (.leaf ⟨((-4009, 3160, -2888), (-88,
    3895, 4384), (4280, 3040, -2615)), 4, 3, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0383 : BasePool := (.leaf ⟨((479, -5000, 3028), (5528,
    1375,
    1396), (-1900, 2740, 4825)), 4, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0384 : BasePool := (.node gPool2p21_pool21_part_0382
    gPool2p21_pool21_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0385 : BasePool := (.leaf ⟨((5023, 740, 2936), (-2980,
    2215,
    4540), (-536, -5380, 2273)), 4, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0386 : BasePool := (.leaf ⟨((5695, -940, 1040), (-884,
    -5785, -388), (1088, 220, -5759)), 4, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0387 : BasePool := (.node gPool2p21_pool21_part_0385
    gPool2p21_pool21_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0388 : BasePool := (.node gPool2p21_pool21_part_0384
    gPool2p21_pool21_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0389 : BasePool := (.leaf ⟨((4505, -1460, 3460), (-2516,
    -5185, 1088), (2788, -2320, -4609)), 4, 3, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0390 : BasePool := (.leaf ⟨((-833, 2240, -5356), (1360,
    -5185, -2380), (-5644, -1580, 217)), 4, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0391 : BasePool := (.node gPool2p21_pool21_part_0389
    gPool2p21_pool21_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0392 : BasePool := (.leaf ⟨((1207, 2480, -5176), (1360,
    5015, 2720), (5576, -1760, 457)), 4, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0393 : BasePool := (.leaf ⟨((3329, 4828, -80), (1220,
    -935,
    -5660), (-4672, 3196, -1535)), 4, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0394 : BasePool := (.node gPool2p21_pool21_part_0392
    gPool2p21_pool21_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0395 : BasePool := (.node gPool2p21_pool21_part_0391
    gPool2p21_pool21_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0396 : BasePool := (.node gPool2p21_pool21_part_0388
    gPool2p21_pool21_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0397 : BasePool := (.leaf ⟨((-1447, 3196, -4700), (-3196,
    3553, 3400), (4700, 3400, 865)), 4, 4, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0398 : BasePool := (.leaf ⟨((2471, 1972, -4940), (-980,
    -5185, -2560), (-5228, 1904, -1855)), 4, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0399 : BasePool := (.node gPool2p21_pool21_part_0397
    gPool2p21_pool21_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0400 : BasePool := (.leaf ⟨((2135, 5320, 1240), (712,
    -1591,
    5600), (5416, -1888, -1225)), 4, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0401 : BasePool := (.leaf ⟨((2623, 4436, -2800), (-5236,
    2023, -1700), (-320, 3260, 4865)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0402 : BasePool := (.node gPool2p21_pool21_part_0400
    gPool2p21_pool21_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0403 : BasePool := (.node gPool2p21_pool21_part_0399
    gPool2p21_pool21_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0404 : BasePool := (.leaf ⟨((-1249, -4568, 3460), (4840,
    1055, 3140), (-3068, 3524, 3545)), 4, 4,
    9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0405 : BasePool := (.leaf ⟨((-1183, 4444, 3640), (1444,
    -3367, 4580), (5560, 1820, -415)), 4, 4, 11,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0406 : BasePool := (.node gPool2p21_pool21_part_0404
    gPool2p21_pool21_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0407 : BasePool := (.leaf ⟨((65, -5420, -2240), (-5812,
    -359, 700), (-784, 2212, -5375)), 4, 4, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0408 : BasePool := (.leaf ⟨((3383, -3944, -2720), (-3944,
    -4183, 1160), (-2720, 1160, -5065)), 4, 4, 17,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0409 : BasePool := (.node gPool2p21_pool21_part_0407
    gPool2p21_pool21_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0410 : BasePool := (.node gPool2p21_pool21_part_0406
    gPool2p21_pool21_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0411 : BasePool := (.node gPool2p21_pool21_part_0403
    gPool2p21_pool21_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0412 : BasePool := (.node gPool2p21_pool21_part_0396
    gPool2p21_pool21_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0413 : BasePool := (.leaf ⟨((-65, -5044, -2992), (2860,
    2585, -4420), (5120,
    -1508, 2431)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0414 : BasePool := (.leaf ⟨((3175, -388, 4916), (-4100,
    3041, 2888), (-2740, -5000,
    1375)), 4, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0415 : BasePool := (.node gPool2p21_pool21_part_0413
    gPool2p21_pool21_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0416 : BasePool := (.leaf ⟨((3815, -4268, 1276), (4180,
    2849, -2968), (1540, 2840,
    4895)), 4, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0417 : BasePool := (.leaf ⟨((385, -5500, 2000), (4900,
    -793,
    -3124), (3200, 1876, 4543)),
    4, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0418 : BasePool := (.node gPool2p21_pool21_part_0416
    gPool2p21_pool21_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0419 : BasePool := (.node gPool2p21_pool21_part_0415
    gPool2p21_pool21_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0420 : BasePool := (.leaf ⟨((1825, -5176, -2068), (5240,
    2335, -1220), (1900,
    -1468, 5351)), 4, 5, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0421 : BasePool := (.leaf ⟨((-4225, 2032, -3524), (-4000,
    -1151, 4132), (740, 5380,
    2215)), 4, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0422 : BasePool := (.node gPool2p21_pool21_part_0420
    gPool2p21_pool21_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0423 : BasePool := (.leaf ⟨((1975, -2128, 5096), (-2800,
    4279, 2872), (-4760,
    -3400, 425)), 4, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0424 : BasePool := (.leaf ⟨((-5855, 296, -172), (40,
    -2335,
    -5380), (-340, -5372,
    2329)), 4, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0425 : BasePool := (.node gPool2p21_pool21_part_0423
    gPool2p21_pool21_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0426 : BasePool := (.node gPool2p21_pool21_part_0422
    gPool2p21_pool21_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0427 : BasePool := (.node gPool2p21_pool21_part_0419
    gPool2p21_pool21_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0428 : BasePool := (.leaf ⟨((3935, -4088, -1484), (-280,
    1759,
    -5588), (4340, 3820, 985)), 4, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0429 : BasePool := (.leaf ⟨((3295, 4076, -2632), (-940,
    -2585, -5180),
    (-4760, 3332, -799)), 4, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0430 : BasePool := (.node gPool2p21_pool21_part_0428
    gPool2p21_pool21_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0431 : BasePool := (.leaf ⟨((5375, -1904, 1372), (-2240,
    -5185,
    1580), (700, -1972, -5479)), 4, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0432 : BasePool := (.leaf ⟨((-2975, -5032, 476), (5000,
    -2849, 1132),
    (-740, 980, 5735)), 4, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0433 : BasePool := (.node gPool2p21_pool21_part_0431
    gPool2p21_pool21_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0434 : BasePool := (.node gPool2p21_pool21_part_0430
    gPool2p21_pool21_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0435 : BasePool := (.leaf ⟨((-1865, -5176, -2032), (5560,
    -1705,
    -760), (80, -2168, 5449)), 4, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0436 : BasePool := (.leaf ⟨((3425, -3428, 3304), (100,
    4121,
    4172),
    (-4760, -2380, 2465)), 4, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0437 : BasePool := (.node gPool2p21_pool21_part_0435
    gPool2p21_pool21_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0438 : BasePool := (.leaf ⟨((535, 3440, -4720), (4720,
    2537,
    2384),
    (3440, -4016, -2537)), 4, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0439 : BasePool := (.leaf ⟨((4265, -632, 3976), (-1720,
    4951, 2632), (-3640,
    -3080, 3415)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0440 : BasePool := (.node gPool2p21_pool21_part_0438
    gPool2p21_pool21_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0441 : BasePool := (.node gPool2p21_pool21_part_0437
    gPool2p21_pool21_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0442 : BasePool := (.node gPool2p21_pool21_part_0434
    gPool2p21_pool21_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0443 : BasePool := (.node gPool2p21_pool21_part_0427
    gPool2p21_pool21_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0444 : BasePool := (.node gPool2p21_pool21_part_0412
    gPool2p21_pool21_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0445 : BasePool := (.leaf ⟨((1985, -2420,
    4960), (2860, -4057, -3124), (4720, 3476, -193)), 4, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0446 : BasePool := (.leaf ⟨((2615, -4280, 3040),
    (3400, -1207, -4624), (4000, 3824, 1943)), 4, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0447 : BasePool := (.node gPool2p21_pool21_part_0445
    gPool2p21_pool21_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0448 : BasePool := (.leaf ⟨((2465, 5236, 952),
    (4340, -2585, 2980), (3080, -548, -4961)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0449 : BasePool := (.leaf ⟨((2975, 1948, -4664), (1700,
    4711, 3052), (4760, -2900, 1825)), 4, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0450 : BasePool := (.node gPool2p21_pool21_part_0448
    gPool2p21_pool21_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0451 : BasePool := (.node gPool2p21_pool21_part_0447
    gPool2p21_pool21_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0452 : BasePool := (.leaf ⟨((3105, 4140, 2760),
    (-4692, 3519, 0), (-1656, -2208, 5175)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0453 : BasePool := (.leaf ⟨((765, -5730, -990), (1530,
    -765, 5610), (-5610, -990, 1395)), 0, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0454 : BasePool := (.node gPool2p21_pool21_part_0452
    gPool2p21_pool21_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0455 : BasePool := (.leaf ⟨((5185, -2720, 340), (-1360,
    -1921, 5372), (-2380, -4828, -2329)), 1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0456 : BasePool := (.leaf ⟨((5185, -2380, -1360), (2516,
    5287, 340), (1088, -884, 5695)), 4, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0457 : BasePool := (.node gPool2p21_pool21_part_0455
    gPool2p21_pool21_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0458 : BasePool := (.node gPool2p21_pool21_part_0454
    gPool2p21_pool21_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0459 : BasePool := (.node gPool2p21_pool21_part_0451
    gPool2p21_pool21_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0460 : BasePool := (.leaf ⟨((799, 4760,
    3332), (4760, -2465, 2380), (3332, 2380, -4199)), 4, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0461 : BasePool := (.leaf ⟨((-65, 5680, -1460),
    (-5360, 535, 2320), (2380, 1360, 5185)), 1, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0462 : BasePool := (.node gPool2p21_pool21_part_0460
    gPool2p21_pool21_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0463 : BasePool := (.leaf ⟨((-665, -5620, -1540),
    (-4060, -665, 4180), (-4180, 1540, -3815)), 4, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0464 : BasePool := (.leaf ⟨((745, -3040, -4960),
    (-4960, -2945, 1060), (-3040, 4060, -2945)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0465 : BasePool := (.node gPool2p21_pool21_part_0463
    gPool2p21_pool21_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0466 : BasePool := (.node gPool2p21_pool21_part_0462
    gPool2p21_pool21_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0467 : BasePool := (.leaf ⟨((535,
    -5360, 2320), (5680, -65, -1460), (1360, 2380, 5185)), 1, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0468 : BasePool := (.leaf ⟨((935, 4940,
    3020), (4420, -2585, 2860), (3740, 1820, -4135)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0469 : BasePool := (.node gPool2p21_pool21_part_0467
    gPool2p21_pool21_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0470 : BasePool := (.leaf ⟨((385, 5840,
    380), (-4720, 535, -3440), (-3460, -80, 4735)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0471 : BasePool := (.leaf ⟨((2585, 5260, 220),
    (-5180, 2585, -940), (-940, 220, 5785)), 4, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0472 : BasePool := (.node gPool2p21_pool21_part_0470
    gPool2p21_pool21_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0473 : BasePool := (.node gPool2p21_pool21_part_0469
    gPool2p21_pool21_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0474 : BasePool := (.node gPool2p21_pool21_part_0466
    gPool2p21_pool21_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0475 : BasePool := (.node gPool2p21_pool21_part_0459
    gPool2p21_pool21_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0476 : BasePool := (.leaf ⟨((-5215, 2680, -140), (1240,
    2135, -5320), (-2380, -4760, -2465)), 4, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0477 : BasePool := (.leaf ⟨((-4735, 2720, -2140), (-1760,
    -5015, -2480), (-2980, -1360, 4865)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0478 : BasePool := (.node gPool2p21_pool21_part_0476
    gPool2p21_pool21_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0479 : BasePool := (.leaf ⟨((1155, 3690, -4410), (-3366,
    -3213, -3570), (-4662, 3234, 1485)), 0, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0480 : BasePool := (.leaf ⟨((1251, 5730, 18), (-3570,
    765,
    4590), (4482, -990, 3651)), 0, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0481 : BasePool := (.node gPool2p21_pool21_part_0479
    gPool2p21_pool21_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0482 : BasePool := (.node gPool2p21_pool21_part_0478
    gPool2p21_pool21_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0483 : BasePool := (.leaf ⟨((675, -5490, 1950), (5598,
    1155,
    1314), (-1614, 1710, 5373)), 0, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0484 : BasePool := (.leaf ⟨((-675, -5598, -1614), (5490,
    -1155, 1710), (-1950, -1314, 5373)), 0, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0485 : BasePool := (.node gPool2p21_pool21_part_0483
    gPool2p21_pool21_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0486 : BasePool := (.leaf ⟨((-1341, -5610, 1062), (-1290,
    -765, -5670), (5562, -1530, -1059)), 0, 2, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0487 : BasePool := (.leaf ⟨((-2403, -4650, 2646), (4854,
    -675, 3222), (-2250, 3510, 4125)), 0, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0488 : BasePool := (.node gPool2p21_pool21_part_0486
    gPool2p21_pool21_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0489 : BasePool := (.node gPool2p21_pool21_part_0485
    gPool2p21_pool21_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0490 : BasePool := (.node gPool2p21_pool21_part_0482
    gPool2p21_pool21_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0491 : BasePool := (.leaf ⟨((-5805, 210, -810), (318,
    5805,
    -774), (774, -810, -5757)), 0,
    3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0492 : BasePool := (.leaf ⟨((2637, 4770, -2166), (5166,
    -1965, 1962), (870, -2790, -5085)), 0, 3, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0493 : BasePool := (.node gPool2p21_pool21_part_0491
    gPool2p21_pool21_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0494 : BasePool := (.leaf ⟨((-3645, 4410, -1290), (-3798,
    -1965, 4014), (2586, 3330, 4077)), 0, 3,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0495 : BasePool := (.leaf ⟨((-2925, -3150, 3990), (126,
    4557, 3690), (-5082, 1926, -2205)), 0, 4, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0496 : BasePool := (.node gPool2p21_pool21_part_0494
    gPool2p21_pool21_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0497 : BasePool := (.node gPool2p21_pool21_part_0493
    gPool2p21_pool21_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0498 : BasePool := (.leaf ⟨((-2733, -3006, -4230), (-990,
    4995, -2910), (5094, -642, -2835)),
    0, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0499 : BasePool := (.leaf ⟨((-2061, 1398, 5310), (-102,
    5661, -1530), (-5490, -630, -1965)), 0, 4,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0500 : BasePool := (.node gPool2p21_pool21_part_0498
    gPool2p21_pool21_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0501 : BasePool := (.leaf ⟨((4275, -1950, -3510), (-3666,
    -3987, -2250), (-1638, 3834, -4125)),
    0, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0502 : BasePool := (.leaf ⟨((243, 5526, 1950), (630,
    -1965,
    5490), (5826, -18, -675)), 0, 4, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0503 : BasePool := (.node gPool2p21_pool21_part_0501
    gPool2p21_pool21_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0504 : BasePool := (.node gPool2p21_pool21_part_0500
    gPool2p21_pool21_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0505 : BasePool := (.node gPool2p21_pool21_part_0497
    gPool2p21_pool21_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0506 : BasePool := (.node gPool2p21_pool21_part_0490
    gPool2p21_pool21_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0507 : BasePool := (.node gPool2p21_pool21_part_0475
    gPool2p21_pool21_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0508 : BasePool := (.node gPool2p21_pool21_part_0444
    gPool2p21_pool21_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0509 : BasePool := (.node gPool2p21_pool21_part_0381
    gPool2p21_pool21_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p21_pool21_part_0510 : BasePool := (.node gPool2p21_pool21_part_0254
    gPool2p21_pool21_part_0509)

/-- Generated certificate root. -/
noncomputable def pool21 : BasePool := gPool2p21_pool21_part_0510

theorem pool21_ok : poolValid 17 23 dirs17 dirs23 pool21 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
