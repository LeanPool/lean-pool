/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool2p20 case. -/
noncomputable abbrev gPool2p20_pool20Part0000 : BasePool := (.leaf ⟨((3315, 4590, 1530), (-558,
    2205, -5406), (-4806, 2910, 1683)), 0, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0001 : BasePool := (.leaf ⟨((3987, 2250, -3666), (3834,
    -4125,
    1638), (-1950, -3510, -4275)), 0, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0002 : BasePool := (.node gPool2p20_pool20Part0000
    gPool2p20_pool20Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0003 : BasePool := (.leaf ⟨((1491, 5670, 162), (5670,
    -1485,
    -210), (-162, 210, -5859)), 0, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0004 : BasePool := (.leaf ⟨((-723, -5670, 1314), (-5814,
    765, 102),
    (-270, -1290, -5715)), 0, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0005 : BasePool := (.node gPool2p20_pool20Part0003
    gPool2p20_pool20Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0006 : BasePool := (.node gPool2p20_pool20Part0002
    gPool2p20_pool20Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0007 : BasePool := (.leaf ⟨((3645, 4590, 210), (2754,
    -2397,
    4590), (3678, -2754, -3645)), 0, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0008 : BasePool := (.leaf ⟨((3315, 1530, -4590), (-4806,
    1683, -2910),
    (558, 5406, 2205)), 0, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0009 : BasePool := (.node gPool2p20_pool20Part0007
    gPool2p20_pool20Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0010 : BasePool := (.leaf ⟨((243, 5826, -630), (1950,
    -675,
    -5490),
    (-5526, 18, -1965)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0011 : BasePool := (.leaf ⟨((1437, 4734, 3150), (-5310,
    -45,
    2490), (2034,
    -3462, 4275)), 0, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0012 : BasePool := (.node gPool2p20_pool20Part0010
    gPool2p20_pool20Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0013 : BasePool := (.node gPool2p20_pool20Part0009
    gPool2p20_pool20Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0014 : BasePool := (.node gPool2p20_pool20Part0006
    gPool2p20_pool20Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0015 : BasePool := (.leaf ⟨((-3315, 4770, -810), (-2754,
    -1053, 5070), (3978, 3246, 2835)), 0, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0016 : BasePool := (.leaf ⟨((-3315, -3510, -3330),
    (-1530,
    -3069, 4758), (-4590, 3558, 819)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0017 : BasePool := (.node gPool2p20_pool20Part0015
    gPool2p20_pool20Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0018 : BasePool := (.leaf ⟨((-675, 5562, 1734), (3510,
    -1005, 4590), (4650, 1566, -3213)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0019 : BasePool := (.leaf ⟨((1155, 5742, -306), (1710,
    -45,
    5610), (5490, -1194, -1683)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0020 : BasePool := (.node gPool2p20_pool20Part0018
    gPool2p20_pool20Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0021 : BasePool := (.node gPool2p20_pool20Part0017
    gPool2p20_pool20Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0022 : BasePool := (.leaf ⟨((765, -102, -5814),
    (-1290, 5715, -270), (5670, 1314, 723)), 0, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0023 : BasePool := (.leaf ⟨((-765, 1290, -5670), (5610,
    -1341, -1062), (-1530, -5562, -1059)), 0, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0024 : BasePool := (.node gPool2p20_pool20Part0022
    gPool2p20_pool20Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0025 : BasePool := (.leaf ⟨((-765, 5082, -2826),
    (5610, 1395, 990), (1530, -2574, -5043)), 0, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0026 : BasePool := (.leaf ⟨((1437, -4734, 3150), (5310,
    -45, -2490), (2034, 3462, 4275)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0027 : BasePool := (.node gPool2p20_pool20Part0025
    gPool2p20_pool20Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0028 : BasePool := (.node gPool2p20_pool20Part0024
    gPool2p20_pool20Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0029 : BasePool := (.node gPool2p20_pool20Part0021
    gPool2p20_pool20Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0030 : BasePool := (.node gPool2p20_pool20Part0014
    gPool2p20_pool20Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0031 : BasePool := (.leaf ⟨((1437, -4734, -3150), (5310,
    -45, 2490), (-2034, -3462, 4275)), 0, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0032 : BasePool := (.leaf ⟨((-1155, -5490, -1710), (306,
    1683, -5610), (5742, -1194, -45)), 0, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0033 : BasePool := (.node gPool2p20_pool20Part0031
    gPool2p20_pool20Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0034 : BasePool := (.leaf ⟨((3747, 3546, 2790), (4410,
    -3645, -1290), (954, 2922, -4995)), 0, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0035 : BasePool := (.leaf ⟨((3789, 3402, -2910), (3798,
    -4461, -270), (-2370, -1710, -5085)), 0, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0036 : BasePool := (.node gPool2p20_pool20Part0034
    gPool2p20_pool20Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0037 : BasePool := (.node gPool2p20_pool20Part0033
    gPool2p20_pool20Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0038 : BasePool := (.leaf ⟨((-3315, -4770, 810), (2754,
    -1053, 5070), (-3978, 3246, 2835)), 0, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0039 : BasePool := (.leaf ⟨((-3213, 4866, -630), (-3570,
    -2835, -3690), (-3366, -1638, 4515)), 0, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0040 : BasePool := (.node gPool2p20_pool20Part0038
    gPool2p20_pool20Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0041 : BasePool := (.leaf ⟨((-1341, 5610, 1062), (1290,
    -765, 5670), (5562, 1530, -1059)), 0, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0042 : BasePool := (.leaf ⟨((-765, -4590, -3570), (3762,
    2355, -3834), (4434, -2790, 2637)), 0, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0043 : BasePool := (.node gPool2p20_pool20Part0041
    gPool2p20_pool20Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0044 : BasePool := (.node gPool2p20_pool20Part0040
    gPool2p20_pool20Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0045 : BasePool := (.node gPool2p20_pool20Part0037
    gPool2p20_pool20Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0046 : BasePool := (.leaf ⟨((-4221, -2490, 3222), (-870,
    5085, 2790), (-3978, 1530, -4029)),
    0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0047 : BasePool := (.leaf ⟨((765, -5610, -1530), (-5082,
    -1395, 2574), (-2826, 990, -5043)), 0, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0048 : BasePool := (.node gPool2p20_pool20Part0046
    gPool2p20_pool20Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0049 : BasePool := (.leaf ⟨((-1683, -2910, 4806), (-5406,
    2205, -558), (-1530, -4590, -3315)), 0,
    2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0050 : BasePool := (.leaf ⟨((-765, 4590, 3570), (-3762,
    2355, -3834), (-4434, -2790, 2637)), 0, 3, 7,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0051 : BasePool := (.node gPool2p20_pool20Part0049
    gPool2p20_pool20Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0052 : BasePool := (.node gPool2p20_pool20Part0048
    gPool2p20_pool20Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0053 : BasePool := (.leaf ⟨((-2925, 3990, -3150), (5082,
    2205, -1926), (-126, -3690, -4557)),
    0, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0054 : BasePool := (.leaf ⟨((4275, 3510, 1950), (3978,
    -3315, -2754), (-546, 3330, -4797)), 0, 3,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0055 : BasePool := (.node gPool2p20_pool20Part0053
    gPool2p20_pool20Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0056 : BasePool := (.leaf ⟨((627, 5814, 450), (4230,
    -765,
    3990), (4014, -102, -4275)), 0, 4, 2,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0057 : BasePool := (.leaf ⟨((-4419, 3042, -2370), (1458,
    -2019, -5310), (-3570, -4590, 765)), 0, 4, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0058 : BasePool := (.node gPool2p20_pool20Part0056
    gPool2p20_pool20Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0059 : BasePool := (.node gPool2p20_pool20Part0055
    gPool2p20_pool20Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0060 : BasePool := (.node gPool2p20_pool20Part0052
    gPool2p20_pool20Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0061 : BasePool := (.node gPool2p20_pool20Part0045
    gPool2p20_pool20Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0062 : BasePool := (.node gPool2p20_pool20Part0030
    gPool2p20_pool20Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0063 : BasePool := (.leaf ⟨((-1155, 5490, -1710), (-306,
    1683,
    5610), (5742, 1194, -45)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0064 : BasePool := (.leaf ⟨((4515, 3366, 1638), (630,
    -3213,
    4866),
    (3690, -3570, -2835)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0065 : BasePool := (.node gPool2p20_pool20Part0063
    gPool2p20_pool20Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0066 : BasePool := (.leaf ⟨((1155, 3366, -4662), (-3690,
    -3213,
    -3234), (-4410, 3570, 1485)), 0, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0067 : BasePool := (.leaf ⟨((3315, 3978, 2754), (810,
    2835,
    -5070),
    (-4770, 3246, 1053)), 0, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0068 : BasePool := (.node gPool2p20_pool20Part0066
    gPool2p20_pool20Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0069 : BasePool := (.node gPool2p20_pool20Part0065
    gPool2p20_pool20Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0070 : BasePool := (.leaf ⟨((765, 5814, 102), (5670,
    -723,
    -1314), (-1290, 270, -5715)), 0, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0071 : BasePool := (.leaf ⟨((-765, -2826, 5082), (1530,
    -5043,
    -2574), (5610, 990, 1395)), 0, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0072 : BasePool := (.node gPool2p20_pool20Part0070
    gPool2p20_pool20Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0073 : BasePool := (.leaf ⟨((-3315, -4806, -558), (-1530,
    1683, -5406), (4590, -2910, -2205)), 0, 5, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0074 : BasePool := (.leaf ⟨((-5085, -2754, -978), (-270,
    2397,
    -5346), (2910, -4590, -2205)), 0, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0075 : BasePool := (.node gPool2p20_pool20Part0073
    gPool2p20_pool20Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0076 : BasePool := (.node gPool2p20_pool20Part0072
    gPool2p20_pool20Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0077 : BasePool := (.node gPool2p20_pool20Part0069
    gPool2p20_pool20Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0078 : BasePool := (.leaf ⟨((4275, 3978,
    546), (3510, -3315, -3330), (-1950, 2754, -4797)), 0, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0079 : BasePool := (.leaf ⟨((-675, 4854, -3222),
    (-4650, -2403, -2646), (-3510, 2250, 4125)), 0, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0080 : BasePool := (.node gPool2p20_pool20Part0078
    gPool2p20_pool20Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0081 : BasePool := (.leaf ⟨((2355, -5346,
    -522), (-5310, -2403, 654), (-810, 210, -5805)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0082 : BasePool := (.leaf ⟨((3645, 3546, 2922),
    (4410, -3747, -954), (1290, 2790, -4995)), 0, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0083 : BasePool := (.node gPool2p20_pool20Part0081
    gPool2p20_pool20Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0084 : BasePool := (.node gPool2p20_pool20Part0080
    gPool2p20_pool20Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0085 : BasePool := (.leaf ⟨((-765,
    2370, -5310), (3570, 4419, 1458), (4590, -3042, -2019)), 0, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0086 : BasePool := (.leaf ⟨((3329, -4828,
    80), (-1220, -935, -5660), (4672, 3196, -1535)), 1, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0087 : BasePool := (.node gPool2p20_pool20Part0085
    gPool2p20_pool20Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0088 : BasePool := (.leaf ⟨((-1447, -3196,
    4700), (3196, 3553, 3400), (-4700, 3400, 865)), 1, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0089 : BasePool := (.leaf ⟨((2471, -1972, 4940),
    (980, -5185, -2560), (5228, 1904, -1855)), 1, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0090 : BasePool := (.node gPool2p20_pool20Part0088
    gPool2p20_pool20Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0091 : BasePool := (.node gPool2p20_pool20Part0087
    gPool2p20_pool20Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0092 : BasePool := (.node gPool2p20_pool20Part0084
    gPool2p20_pool20Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0093 : BasePool := (.node gPool2p20_pool20Part0077
    gPool2p20_pool20Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0094 : BasePool := (.leaf ⟨((2135, -5320, -1240), (-712,
    -1591, 5600), (-5416, -1888, -1225)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0095 : BasePool := (.leaf ⟨((65, 5420, 2240), (5812,
    -359,
    700), (784, 2212, -5375)), 1, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0096 : BasePool := (.node gPool2p20_pool20Part0094
    gPool2p20_pool20Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0097 : BasePool := (.leaf ⟨((-1183, -4444, -3640),
    (-1444,
    -3367, 4580), (-5560, 1820, -415)), 1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0098 : BasePool := (.leaf ⟨((-1249, 4568, -3460), (-4840,
    1055, 3140), (3068, 3524, 3545)), 1, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0099 : BasePool := (.node gPool2p20_pool20Part0097
    gPool2p20_pool20Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0100 : BasePool := (.node gPool2p20_pool20Part0096
    gPool2p20_pool20Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0101 : BasePool := (.leaf ⟨((2623, -4436, 2800), (5236,
    2023, -1700), (320, 3260, 4865)), 1, 1, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0102 : BasePool := (.leaf ⟨((3383, 3944, 2720), (3944,
    -4183, 1160), (2720, 1160, -5065)), 1, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0103 : BasePool := (.node gPool2p20_pool20Part0101
    gPool2p20_pool20Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0104 : BasePool := (.leaf ⟨((479, 5000, -3028), (-5528,
    1375, 1396), (1900, 2740, 4825)), 1, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0105 : BasePool := (.leaf ⟨((-4009, -3160, 2888), (88,
    3895,
    4384), (-4280, 3040, -2615)), 1, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0106 : BasePool := (.node gPool2p20_pool20Part0104
    gPool2p20_pool20Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0107 : BasePool := (.node gPool2p20_pool20Part0103
    gPool2p20_pool20Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0108 : BasePool := (.node gPool2p20_pool20Part0100
    gPool2p20_pool20Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0109 : BasePool := (.leaf ⟨((5023, -740, -2936), (2980,
    2215, 4540), (536, -5380, 2273)), 1,
    2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0110 : BasePool := (.leaf ⟨((1943, -4000, 3824), (-3040,
    2615, 4280), (-4624, -3400, -1207)), 1, 2,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0111 : BasePool := (.node gPool2p20_pool20Part0109
    gPool2p20_pool20Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0112 : BasePool := (.leaf ⟨((5695, 940, -1040), (884,
    -5785,
    -388), (-1088, 220, -5759)), 1, 2,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0113 : BasePool := (.leaf ⟨((-833, -2240, 5356), (-1360,
    -5185, -2380), (5644, -1580, 217)), 1, 2, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0114 : BasePool := (.node gPool2p20_pool20Part0112
    gPool2p20_pool20Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0115 : BasePool := (.node gPool2p20_pool20Part0111
    gPool2p20_pool20Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0116 : BasePool := (.leaf ⟨((4505, 1460, -3460), (2516,
    -5185, 1088), (-2788, -2320, -4609)),
    1, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0117 : BasePool := (.leaf ⟨((1207, -2480, 5176), (-1360,
    5015, 2720), (-5576, -1760, 457)), 1, 2,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0118 : BasePool := (.node gPool2p20_pool20Part0116
    gPool2p20_pool20Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0119 : BasePool := (.leaf ⟨((-2657, -740, 5176), (220,
    5785,
    940), (-5224, 620, -2593)), 1, 3,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0120 : BasePool := (.leaf ⟨((-4249, -2980, 2732), (-3268,
    4865, 224), (-2380, -1360, -5185)), 1, 3, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0121 : BasePool := (.node gPool2p20_pool20Part0119
    gPool2p20_pool20Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0122 : BasePool := (.node gPool2p20_pool20Part0118
    gPool2p20_pool20Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0123 : BasePool := (.node gPool2p20_pool20Part0115
    gPool2p20_pool20Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0124 : BasePool := (.node gPool2p20_pool20Part0108
    gPool2p20_pool20Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0125 : BasePool := (.node gPool2p20_pool20Part0093
    gPool2p20_pool20Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0126 : BasePool := (.node gPool2p20_pool20Part0062
    gPool2p20_pool20Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0127 : BasePool := (.leaf ⟨((1367, 3560, -4456), (-4120,
    3785, 1760), (3944, 2720, 3383)), 1, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0128 : BasePool := (.leaf ⟨((-1753, 5540, -796), (-100,
    -865,
    -5800), (-5596, -1720, 353)), 1, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0129 : BasePool := (.node gPool2p20_pool20Part0127
    gPool2p20_pool20Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0130 : BasePool := (.leaf ⟨((1727, -5260, -1936), (3860,
    2585, -3580), (4064, -220, 4223)), 1, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0131 : BasePool := (.leaf ⟨((3895, 3160, 3040), (4184,
    -3895,
    -1312), (1312, 3040, -4841)), 1, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0132 : BasePool := (.node gPool2p20_pool20Part0130
    gPool2p20_pool20Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0133 : BasePool := (.node gPool2p20_pool20Part0129
    gPool2p20_pool20Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0134 : BasePool := (.leaf ⟨((1879, 4840, 2728),
    (2728, 1705, -4904), (-4840, 2840, -1705)), 1, 3, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0135 : BasePool := (.leaf ⟨((3175, -4100, 2740),
    (4828, 1921, -2720), (1004, 3728, 4415)), 1, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0136 : BasePool := (.node gPool2p20_pool20Part0134
    gPool2p20_pool20Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0137 : BasePool := (.leaf ⟨((-4865, -2480, 2140),
    (-1568, -1601, -5420), (2876, -5068, 665)), 1, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0138 : BasePool := (.leaf ⟨((-4903, -1396, 2900),
    (-2804, 4447, -2600), (-1580, -3560, -4385)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0139 : BasePool := (.node gPool2p20_pool20Part0137
    gPool2p20_pool20Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0140 : BasePool := (.node gPool2p20_pool20Part0136
    gPool2p20_pool20Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0141 : BasePool := (.node gPool2p20_pool20Part0133
    gPool2p20_pool20Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0142 : BasePool := (.leaf ⟨((1855, 4660, 3040), (-5012,
    2791, -1220), (-2416, -2212, 4865)), 1, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0143 : BasePool := (.leaf ⟨((1375, -5000, 2740), (-2888,
    -3041, -4100), (4916, -388, -3175)), 1, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0144 : BasePool := (.node gPool2p20_pool20Part0142
    gPool2p20_pool20Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0145 : BasePool := (.leaf ⟨((-3455, -3260, -3440), (3812,
    -4441, 380), (-2816, -2012, 4735)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0146 : BasePool := (.leaf ⟨((-2881, 5108, 80), (3820,
    2215,
    -3860), (-3392, -1844, -4415)), 1, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0147 : BasePool := (.node gPool2p20_pool20Part0145
    gPool2p20_pool20Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0148 : BasePool := (.node gPool2p20_pool20Part0144
    gPool2p20_pool20Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0149 : BasePool := (.leaf ⟨((2329, 4828, 2380), (-4580,
    415,
    3640), (2828, -3304, 3935)), 1, 4, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0150 : BasePool := (.leaf ⟨((-551, 5068, -2900), (2380,
    -2465, -4760), (-5332, -1624, -1825)), 1, 4, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0151 : BasePool := (.node gPool2p20_pool20Part0149
    gPool2p20_pool20Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0152 : BasePool := (.leaf ⟨((-65, 5044, 2992), (-2860,
    2585,
    -4420), (-5120, -1508, 2431)), 1, 5, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0153 : BasePool := (.leaf ⟨((3815, 4268, -1276), (-4180,
    2849, -2968), (-1540, 2840, 4895)), 1, 5, 7,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0154 : BasePool := (.node gPool2p20_pool20Part0152
    gPool2p20_pool20Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0155 : BasePool := (.node gPool2p20_pool20Part0151
    gPool2p20_pool20Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0156 : BasePool := (.node gPool2p20_pool20Part0148
    gPool2p20_pool20Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0157 : BasePool := (.node gPool2p20_pool20Part0141
    gPool2p20_pool20Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0158 : BasePool := (.leaf ⟨((3175, 388, -4916), (4100,
    3041,
    2888), (2740,
    -5000, 1375)), 1, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0159 : BasePool := (.leaf ⟨((3295, -4076, 2632), (940,
    -2585, -5180), (4760, 3332,
    -799)), 1, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0160 : BasePool := (.node gPool2p20_pool20Part0158
    gPool2p20_pool20Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0161 : BasePool := (.leaf ⟨((1975, 2128, -5096), (2800,
    4279, 2872), (4760, -3400,
    425)), 1, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0162 : BasePool := (.leaf ⟨((-4225, -2032, 3524), (4000,
    -1151, 4132), (-740, 5380, 2215)),
    1, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0163 : BasePool := (.node gPool2p20_pool20Part0161
    gPool2p20_pool20Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0164 : BasePool := (.node gPool2p20_pool20Part0160
    gPool2p20_pool20Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0165 : BasePool := (.leaf ⟨((3935, 4088, 1484), (280,
    1759,
    -5588), (-4340, 3820,
    985)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0166 : BasePool := (.leaf ⟨((-5855, -296, 172), (-40,
    -2335,
    -5380), (340, -5372, 2329)),
    1, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0167 : BasePool := (.node gPool2p20_pool20Part0165
    gPool2p20_pool20Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0168 : BasePool := (.leaf ⟨((-385, 2000, -5500), (-5600,
    -1727, -236), (-1700, 5236,
    2023)), 1, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0169 : BasePool := (.leaf ⟨((385, 5500, -2000), (-4900,
    -793, -3124), (-3200, 1876,
    4543)), 1, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0170 : BasePool := (.node gPool2p20_pool20Part0168
    gPool2p20_pool20Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0171 : BasePool := (.node gPool2p20_pool20Part0167
    gPool2p20_pool20Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0172 : BasePool := (.node gPool2p20_pool20Part0164
    gPool2p20_pool20Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0173 : BasePool := (.leaf ⟨((1825, 5176, 2068), (-5240,
    2335,
    -1220), (-1900, -1468, 5351)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0174 : BasePool := (.leaf ⟨((5015, 2384, -1888), (1360,
    -5015,
    -2720), (-2720, 1888, -4841)), 1, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0175 : BasePool := (.node gPool2p20_pool20Part0173
    gPool2p20_pool20Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0176 : BasePool := (.leaf ⟨((-1705, 5576, 632), (-760,
    425,
    -5800), (-5560, -1768, 599)), 1, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0177 : BasePool := (.leaf ⟨((5375, 1904, -1372), (2240,
    -5185, 1580),
    (-700, -1972, -5479)), 1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0178 : BasePool := (.node gPool2p20_pool20Part0176
    gPool2p20_pool20Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0179 : BasePool := (.node gPool2p20_pool20Part0175
    gPool2p20_pool20Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0180 : BasePool := (.leaf ⟨((1375, -5192, 2356), (-2200,
    -2719, -4708), (5260, 220, -2585)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0181 : BasePool := (.leaf ⟨((1865, 4496, 3272), (5360,
    -535,
    -2320), (-1480, 3728, -4279)), 1, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0182 : BasePool := (.node gPool2p20_pool20Part0180
    gPool2p20_pool20Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0183 : BasePool := (.leaf ⟨((3425, 3428, -3304), (-100,
    4121,
    4172), (4760, -2380, 2465)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0184 : BasePool := (.leaf ⟨((535, -3440, 4720), (-4720,
    2537, 2384),
    (-3440, -4016, -2537)), 1, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0185 : BasePool := (.node gPool2p20_pool20Part0183
    gPool2p20_pool20Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0186 : BasePool := (.node gPool2p20_pool20Part0182
    gPool2p20_pool20Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0187 : BasePool := (.node gPool2p20_pool20Part0179
    gPool2p20_pool20Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0188 : BasePool := (.node gPool2p20_pool20Part0172
    gPool2p20_pool20Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0189 : BasePool := (.node gPool2p20_pool20Part0157
    gPool2p20_pool20Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0190 : BasePool := (.leaf ⟨((-2975,
    5032, -476), (-5000, -2849, 1132), (740, 980, 5735)), 1, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0191 : BasePool := (.leaf ⟨((-1865, 5176,
    2032), (-5560, -1705, -760), (-80, -2168, 5449)), 1, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0192 : BasePool := (.node gPool2p20_pool20Part0190
    gPool2p20_pool20Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0193 : BasePool := (.leaf ⟨((-2615, -2144,
    4792), (4960, 745, 3040), (-1720, 5408, 1481)), 1, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0194 : BasePool := (.leaf ⟨((-2135, 5416, 712),
    (-1240, -1225, 5600), (5320, 1888, 1591)), 1, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0195 : BasePool := (.node gPool2p20_pool20Part0193
    gPool2p20_pool20Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0196 : BasePool := (.node gPool2p20_pool20Part0192
    gPool2p20_pool20Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0197 : BasePool := (.leaf ⟨((4265, 632,
    -3976), (1720, 4951, 2632), (3640, -3080, 3415)), 1, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0198 : BasePool := (.leaf ⟨((1985, 2420, -4960),
    (-2860, -4057, -3124), (-4720, 3476, -193)), 1, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0199 : BasePool := (.node gPool2p20_pool20Part0197
    gPool2p20_pool20Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0200 : BasePool := (.leaf ⟨((2465, -5236,
    -952), (-4340, -2585, 2980), (-3080, -548, -4961)), 1, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0201 : BasePool := (.leaf ⟨((2615, 4280,
    -3040), (-3400, -1207, -4624), (-4000, 3824, 1943)), 1, 6, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0202 : BasePool := (.node gPool2p20_pool20Part0200
    gPool2p20_pool20Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0203 : BasePool := (.node gPool2p20_pool20Part0199
    gPool2p20_pool20Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0204 : BasePool := (.node gPool2p20_pool20Part0196
    gPool2p20_pool20Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0205 : BasePool := (.leaf ⟨((2975, -1948, 4664), (-1700,
    4711, 3052), (-4760, -2900, 1825)), 1, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0206 : BasePool := (.leaf ⟨((-2177, 4964, 2240), (964,
    -2023, 5420), (5360, 2380, -65)), 4, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0207 : BasePool := (.node gPool2p20_pool20Part0205
    gPool2p20_pool20Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0208 : BasePool := (.leaf ⟨((-1433, -5644, -700), (-4844,
    833, 3200), (-2980, 1360, -4865)), 4, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0209 : BasePool := (.leaf ⟨((-3905, 560, 4340), (3808,
    -2431, 3740), (2156, 5308, 1255)), 4, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0210 : BasePool := (.node gPool2p20_pool20Part0208
    gPool2p20_pool20Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0211 : BasePool := (.node gPool2p20_pool20Part0207
    gPool2p20_pool20Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0212 : BasePool := (.leaf ⟨((5687, 1216, 760), (1216,
    -5737,
    80), (760, 80, -5815)), 4, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0213 : BasePool := (.leaf ⟨((2945, 4960, 1060), (5072,
    -2879, -620), (-4, 1228, -5735)), 4, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0214 : BasePool := (.node gPool2p20_pool20Part0212
    gPool2p20_pool20Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0215 : BasePool := (.leaf ⟨((1855, -4660, -3040), (5012,
    2791, -1220), (2416, -2212, 4865)), 4, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0216 : BasePool := (.leaf ⟨((-425, -5800, -760), (1768,
    599,
    -5560), (5576, -632, 1705)), 4, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0217 : BasePool := (.node gPool2p20_pool20Part0215
    gPool2p20_pool20Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0218 : BasePool := (.node gPool2p20_pool20Part0214
    gPool2p20_pool20Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0219 : BasePool := (.node gPool2p20_pool20Part0211
    gPool2p20_pool20Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0220 : BasePool := (.node gPool2p20_pool20Part0204
    gPool2p20_pool20Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0221 : BasePool := (.leaf ⟨((641, -5120, 2788), (4912,
    1985,
    2516), (-3140, 2060, 4505)), 4,
    2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0222 : BasePool := (.leaf ⟨((3391, -4720, 788), (-3712,
    -1985, 4084), (-3020, -2860, -4135)), 4, 2, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0223 : BasePool := (.node gPool2p20_pool20Part0221
    gPool2p20_pool20Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0224 : BasePool := (.leaf ⟨((2377, 5240, 1136), (-5000,
    2615, -1600), (-1936, -320, 5527)), 4, 2, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0225 : BasePool := (.leaf ⟨((1879, -4840, -2728), (-2728,
    1705, -4904), (4840, 2840, -1705)), 4, 2, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0226 : BasePool := (.node gPool2p20_pool20Part0224
    gPool2p20_pool20Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0227 : BasePool := (.node gPool2p20_pool20Part0223
    gPool2p20_pool20Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0228 : BasePool := (.leaf ⟨((-703, -2420, 5296), (5780,
    -935, 340), (704, 5260, 2497)), 4,
    2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0229 : BasePool := (.leaf ⟨((2303, 4480, 3004), (-5360,
    1535, 1820), (604, -3460, 4697)), 4, 2, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0230 : BasePool := (.node gPool2p20_pool20Part0228
    gPool2p20_pool20Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0231 : BasePool := (.leaf ⟨((-2975, 4760, 1700), (-4216,
    -3425, 2212), (2788, -100, 5159)), 4, 2, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0232 : BasePool := (.leaf ⟨((-2431, -5120, -1508), (2992,
    65, -5044), (4420, -2860, 2585)), 4, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0233 : BasePool := (.node gPool2p20_pool20Part0231
    gPool2p20_pool20Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0234 : BasePool := (.node gPool2p20_pool20Part0230
    gPool2p20_pool20Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0235 : BasePool := (.node gPool2p20_pool20Part0227
    gPool2p20_pool20Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0236 : BasePool := (.leaf ⟨((-5119, -2720, 892), (-2608,
    5185, 844), (-1180, 340, -5735)),
    4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0237 : BasePool := (.leaf ⟨((3895, 3560, -2560), (536,
    -3785, -4448), (-4352, 2720, -2839)), 4, 3,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0238 : BasePool := (.node gPool2p20_pool20Part0236
    gPool2p20_pool20Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0239 : BasePool := (.leaf ⟨((2977, 4940, 1064), (-4940,
    2585, 1820), (1064, -1820, 5473)), 4, 3,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0240 : BasePool := (.leaf ⟨((-665, -2140, 5420), (2876,
    -4865, -1568), (5068, 2480, 1601)), 4, 3, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0241 : BasePool := (.node gPool2p20_pool20Part0239
    gPool2p20_pool20Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0242 : BasePool := (.node gPool2p20_pool20Part0238
    gPool2p20_pool20Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0243 : BasePool := (.leaf ⟨((2465, -4760, 2380), (3304,
    3425, 3428), (-4172, -100, 4121)), 4,
    3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0244 : BasePool := (.leaf ⟨((535, -5680, -1360), (-5072,
    -1129, 2720), (-2896, 928, -5015)), 4, 4, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0245 : BasePool := (.node gPool2p20_pool20Part0243
    gPool2p20_pool20Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0246 : BasePool := (.leaf ⟨((-5185, -2720, 340), (-752,
    2111, 5420), (-2636, 4748, -2215)), 4, 4, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0247 : BasePool := (.leaf ⟨((3241, -4888, -40), (-4760,
    -3145, -1360), (1112, 784, -5705)), 4, 4, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0248 : BasePool := (.node gPool2p20_pool20Part0246
    gPool2p20_pool20Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0249 : BasePool := (.node gPool2p20_pool20Part0245
    gPool2p20_pool20Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0250 : BasePool := (.node gPool2p20_pool20Part0242
    gPool2p20_pool20Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0251 : BasePool := (.node gPool2p20_pool20Part0235
    gPool2p20_pool20Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0252 : BasePool := (.node gPool2p20_pool20Part0220
    gPool2p20_pool20Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0253 : BasePool := (.node gPool2p20_pool20Part0189
    gPool2p20_pool20Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0254 : BasePool := (.node gPool2p20_pool20Part0126
    gPool2p20_pool20Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0255 : BasePool := (.leaf ⟨((1921, -4828, 2720),
    (4100, 3175, 2740), (-3728, 1004, 4415)), 4, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0256 : BasePool := (.leaf ⟨((2879, -5072, -620), (-4960,
    -2945, 1060), (-1228, 4, -5735)), 4, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0257 : BasePool := (.node gPool2p20_pool20Part0255
    gPool2p20_pool20Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0258 : BasePool := (.leaf ⟨((-641, -4912, 3140), (5120,
    -1985, -2060), (2788, 2516, 4505)), 4, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0259 : BasePool := (.leaf ⟨((-3545, -436, 4652), (4660,
    95,
    3560), (-340, 5848, 289)), 4, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0260 : BasePool := (.node gPool2p20_pool20Part0258
    gPool2p20_pool20Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0261 : BasePool := (.node gPool2p20_pool20Part0257
    gPool2p20_pool20Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0262 : BasePool := (.leaf ⟨((-385, -2000, 5500), (5600,
    -1727, -236), (1700, 5236, 2023)), 4, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0263 : BasePool := (.leaf ⟨((-1255, 5716, 388), (1460,
    -65,
    5680), (5540, 1312, -1409)), 4, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0264 : BasePool := (.node gPool2p20_pool20Part0262
    gPool2p20_pool20Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0265 : BasePool := (.leaf ⟨((-5185, -980, 2560), (-2380,
    4327,
    -3164), (-1360, -3836, -4223)), 4, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0266 : BasePool := (.leaf ⟨((1535, 3196, 4672), (-5660,
    935,
    1220),
    (-80, -4828, 3329)), 4, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0267 : BasePool := (.node gPool2p20_pool20Part0265
    gPool2p20_pool20Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0268 : BasePool := (.node gPool2p20_pool20Part0264
    gPool2p20_pool20Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0269 : BasePool := (.node gPool2p20_pool20Part0261
    gPool2p20_pool20Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0270 : BasePool := (.leaf ⟨((-1705, -5576, -632),
    (760, 425, -5800), (5560, -1768, 599)), 4, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0271 : BasePool := (.leaf ⟨((-4385, -3400, -1900), (-760,
    3553, -4604), (3820, -3196, -3097)), 4, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0272 : BasePool := (.node gPool2p20_pool20Part0270
    gPool2p20_pool20Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0273 : BasePool := (.leaf ⟨((-385, 4444, 3808), (3460,
    -2905, 3740), (4720, 2492, -2431)), 4, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0274 : BasePool := (.leaf ⟨((2215, -5380, 740), (-4540,
    -2273,
    -2936), (2980, 536, -5023)), 4, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0275 : BasePool := (.node gPool2p20_pool20Part0273
    gPool2p20_pool20Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0276 : BasePool := (.node gPool2p20_pool20Part0272
    gPool2p20_pool20Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0277 : BasePool := (.leaf ⟨((3935, -2828, 3304),
    (-2380, 2329, 4828), (-3640, -4580, 415)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0278 : BasePool := (.leaf ⟨((-385, -3200, 4900), (4720,
    -3073, -1636), (3460, 3836, 2777)), 4, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0279 : BasePool := (.node gPool2p20_pool20Part0277
    gPool2p20_pool20Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0280 : BasePool := (.leaf ⟨((2615, -2888, 4384),
    (-4280, -4009, -88), (3040, -3160, -3895)), 4, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0281 : BasePool := (.leaf ⟨((95, -5492, 2056), (-4660,
    -1319, -3308), (3560, -1580, -4385)), 4, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0282 : BasePool := (.node gPool2p20_pool20Part0280
    gPool2p20_pool20Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0283 : BasePool := (.node gPool2p20_pool20Part0279
    gPool2p20_pool20Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0284 : BasePool := (.node gPool2p20_pool20Part0276
    gPool2p20_pool20Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0285 : BasePool := (.node gPool2p20_pool20Part0269
    gPool2p20_pool20Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0286 : BasePool := (.leaf ⟨((-5785, 52, 964), (-620,
    4289,
    -3952), (-740, -4000, -4225)), 4, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0287 : BasePool := (.leaf ⟨((-1855,
    5488, 916), (3040, 191, 5012), (4660, 2060, -2905)), 4, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0288 : BasePool := (.node gPool2p20_pool20Part0286
    gPool2p20_pool20Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0289 : BasePool := (.leaf ⟨((-2135,
    -5416, -712), (1240, -1225, 5600), (-5320, 1888, 1591)), 4, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0290 : BasePool := (.leaf ⟨((-4415, -3820,
    560), (-2380, 2023, -4964), (3040, -3964, -3073)), 4, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0291 : BasePool := (.node gPool2p20_pool20Part0289
    gPool2p20_pool20Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0292 : BasePool := (.node gPool2p20_pool20Part0288
    gPool2p20_pool20Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0293 : BasePool := (.leaf ⟨((2615, 4960, 1720), (4000,
    -3127, 2936), (3400, -136, -4777)), 4, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0294 : BasePool := (.leaf ⟨((3175, -4924, -268), (3260,
    2335, -4280), (3700, 2168, 4001)), 4, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0295 : BasePool := (.node gPool2p20_pool20Part0293
    gPool2p20_pool20Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0296 : BasePool := (.leaf ⟨((4301, -782, 3910), (3082,
    4301,
    -2530), (-2530, 3910, 3565)), 4, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0297 : BasePool := (.leaf ⟨((3427,
    -3910, 2714), (1886, -1955, -5198), (4370, 3910, 115)), 4, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0298 : BasePool := (.node gPool2p20_pool20Part0296
    gPool2p20_pool20Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0299 : BasePool := (.node gPool2p20_pool20Part0295
    gPool2p20_pool20Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0300 : BasePool := (.node gPool2p20_pool20Part0292
    gPool2p20_pool20Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0301 : BasePool := (.leaf ⟨((-1955, -5290, 1610), (-782,
    1955, 5474), (-5474, 1610, -1357)), 4, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0302 : BasePool := (.leaf ⟨((1357, 5474, 1610), (-1610,
    1955, -5290), (-5474, 782, 1955)), 4, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0303 : BasePool := (.node gPool2p20_pool20Part0301
    gPool2p20_pool20Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0304 : BasePool := (.leaf ⟨((-5185, -1904, 1972), (2720,
    -4097, 3196), (340, 3740, 4505)), 4, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0305 : BasePool := (.leaf ⟨((-1683,
    -5610, 306), (-1530, 765, 5610), (-5406, 1530, -1683)), 0, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0306 : BasePool := (.node gPool2p20_pool20Part0304
    gPool2p20_pool20Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0307 : BasePool := (.node gPool2p20_pool20Part0303
    gPool2p20_pool20Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0308 : BasePool := (.leaf ⟨((5287, -340, 2516), (884,
    5695,
    -1088), (-2380, 1360, 5185)), 4, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0309 : BasePool := (.leaf ⟨((-1207,
    -5576, 1360), (3400, 425, 4760), (-4624, 1768, 3145)), 4, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0310 : BasePool := (.node gPool2p20_pool20Part0308
    gPool2p20_pool20Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0311 : BasePool := (.leaf ⟨((765,
    990, 5730), (-5610, -1395, 990), (1530, -5610, 765)), 0, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0312 : BasePool := (.leaf ⟨((765, 3990,
    -4230), (-4590, -2205, -2910), (-3570, 3690, 2835)), 0, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0313 : BasePool := (.node gPool2p20_pool20Part0311
    gPool2p20_pool20Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0314 : BasePool := (.node gPool2p20_pool20Part0310
    gPool2p20_pool20Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0315 : BasePool := (.node gPool2p20_pool20Part0307
    gPool2p20_pool20Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0316 : BasePool := (.node gPool2p20_pool20Part0300
    gPool2p20_pool20Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0317 : BasePool := (.node gPool2p20_pool20Part0285
    gPool2p20_pool20Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0318 : BasePool := (.leaf ⟨((-3935, 4340, -280), (2380,
    2465, 4760), (3640, 3080, -3415)), 4, 0, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0319 : BasePool := (.leaf ⟨((-2925, -3990, 3150), (-3150,
    4275, 2490), (-3990, -450, -4275)), 0, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0320 : BasePool := (.node gPool2p20_pool20Part0318
    gPool2p20_pool20Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0321 : BasePool := (.leaf ⟨((-1207, 5576, -1360), (-3400,
    425, 4760), (4624, 1768, 3145)), 1, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0322 : BasePool := (.leaf ⟨((-3935, -4340, 280), (-2380,
    2465, 4760), (-3640, 3080, -3415)), 1, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0323 : BasePool := (.node gPool2p20_pool20Part0321
    gPool2p20_pool20Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0324 : BasePool := (.node gPool2p20_pool20Part0320
    gPool2p20_pool20Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0325 : BasePool := (.leaf ⟨((-935, 2140, 5380), (5780,
    665,
    740), (-340, 5420, -2215)), 1, 0, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0326 : BasePool := (.leaf ⟨((-935, -2140, -5380), (-5780,
    665, 740), (340, 5420, -2215)), 4, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0327 : BasePool := (.node gPool2p20_pool20Part0325
    gPool2p20_pool20Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0328 : BasePool := (.leaf ⟨((935, -2420, 5260), (-3740,
    3815, 2420), (-4420, -3740, -935)), 4, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0329 : BasePool := (.leaf ⟨((-2925, 3990, -3150), (3150,
    4275, 2490), (3990, -450, -4275)), 0, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0330 : BasePool := (.node gPool2p20_pool20Part0328
    gPool2p20_pool20Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0331 : BasePool := (.node gPool2p20_pool20Part0327
    gPool2p20_pool20Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0332 : BasePool := (.node gPool2p20_pool20Part0324
    gPool2p20_pool20Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0333 : BasePool := (.leaf ⟨((-4275, -450, 3990), (2490,
    4275, 3150), (-3150, 3990, -2925)),
    0, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0334 : BasePool := (.leaf ⟨((765, -5730, 990), (1530,
    -765,
    -5610), (5610, 990, 1395)), 0, 0, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0335 : BasePool := (.node gPool2p20_pool20Part0333
    gPool2p20_pool20Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0336 : BasePool := (.leaf ⟨((-2975, -4760, -1700),
    (-1240,
    -1225, 5600), (-4900, 3200, -385)), 1, 0,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0337 : BasePool := (.leaf ⟨((-2615, -4280, 3040), (5240,
    -2335, 1220), (320, 3260, 4865)), 1, 0, 16,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0338 : BasePool := (.node gPool2p20_pool20Part0336
    gPool2p20_pool20Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0339 : BasePool := (.node gPool2p20_pool20Part0335
    gPool2p20_pool20Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0340 : BasePool := (.leaf ⟨((-1825, 1900, -5240), (2900,
    -4385, -2600), (-4760, -3400,
    425)), 4, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0341 : BasePool := (.leaf ⟨((-5215, 1720, -2060), (-1160,
    2615, 5120), (2420, 4960, -1985)),
    4, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0342 : BasePool := (.node gPool2p20_pool20Part0340
    gPool2p20_pool20Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0343 : BasePool := (.leaf ⟨((-2733, 3006, -4230), (990,
    4995, 2910), (5094, 642, -2835)),
    0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0344 : BasePool := (.leaf ⟨((-675, -3510, 4650), (-5562,
    -1005, -1566), (1734, -4590, -3213)), 0,
    2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0345 : BasePool := (.node gPool2p20_pool20Part0343
    gPool2p20_pool20Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0346 : BasePool := (.node gPool2p20_pool20Part0342
    gPool2p20_pool20Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0347 : BasePool := (.node gPool2p20_pool20Part0339
    gPool2p20_pool20Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0348 : BasePool := (.node gPool2p20_pool20Part0332
    gPool2p20_pool20Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0349 : BasePool := (.leaf ⟨((-1059, 1062, -5670), (-5562,
    1341, 1290),
    (1530, 5610, 765)), 0, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0350 : BasePool := (.leaf ⟨((3315, -3978, -2754), (-810,
    2835, -5070), (4770,
    3246, 1053)), 0, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0351 : BasePool := (.node gPool2p20_pool20Part0349
    gPool2p20_pool20Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0352 : BasePool := (.leaf ⟨((-765, -1290, 5670), (-5610,
    -1341, -1062),
    (1530, -5562, -1059)), 0, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0353 : BasePool := (.leaf ⟨((-765, 5310, 2370), (-4590,
    -2019, 3042), (3570,
    -1458, 4419)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0354 : BasePool := (.node gPool2p20_pool20Part0352
    gPool2p20_pool20Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0355 : BasePool := (.node gPool2p20_pool20Part0351
    gPool2p20_pool20Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0356 : BasePool := (.leaf ⟨((765, -990, -5730), (5610,
    -1395, 990),
    (-1530, -5610, 765)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0357 : BasePool := (.leaf ⟨((5287, 340, -2516), (-884,
    5695,
    -1088), (2380,
    1360, 5185)), 1, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0358 : BasePool := (.node gPool2p20_pool20Part0356
    gPool2p20_pool20Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0359 : BasePool := (.leaf ⟨((3425, -4760, 100), (760,
    425,
    -5800), (4700,
    3400, 865)), 4, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0360 : BasePool := (.leaf ⟨((385, 3200, -4900), (-5600,
    -1225, -1240), (-1700, 4760,
    2975)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0361 : BasePool := (.node gPool2p20_pool20Part0359
    gPool2p20_pool20Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0362 : BasePool := (.node gPool2p20_pool20Part0358
    gPool2p20_pool20Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0363 : BasePool := (.node gPool2p20_pool20Part0355
    gPool2p20_pool20Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0364 : BasePool := (.leaf ⟨((-2975, 4760, 1700), (1240,
    -1225,
    5600), (4900, 3200, -385)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0365 : BasePool := (.leaf ⟨((-2835, -5130, -210), (-2394,
    1533, -5130),
    (4542, -2394, -2835)), 0, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0366 : BasePool := (.node gPool2p20_pool20Part0364
    gPool2p20_pool20Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0367 : BasePool := (.leaf ⟨((-4419, -3042, 2370), (-1458,
    -2019,
    -5310), (3570, -4590, 765)), 0, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0368 : BasePool := (.leaf ⟨((-4557, -126, 3690), (3150,
    2925, 3990),
    (-1926, 5082, -2205)), 0, 1, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0369 : BasePool := (.node gPool2p20_pool20Part0367
    gPool2p20_pool20Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0370 : BasePool := (.node gPool2p20_pool20Part0366
    gPool2p20_pool20Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0371 : BasePool := (.leaf ⟨((-4131, 2142, -3570), (2142,
    -3219, -4410), (-3570, -4410, 1485)), 0, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0372 : BasePool := (.leaf ⟨((-2019, 4590, -3042), (-5310,
    -765, 2370), (1458, 3570, 4419)), 0, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0373 : BasePool := (.node gPool2p20_pool20Part0371
    gPool2p20_pool20Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0374 : BasePool := (.leaf ⟨((-4515, -3690, 630), (1638,
    -2835, -4866), (3366, -3570, 3213)), 0, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0375 : BasePool := (.leaf ⟨((3699, 1710, -4218), (1710,
    4515,
    3330), (4218, -3330, 2349)), 0, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0376 : BasePool := (.node gPool2p20_pool20Part0374
    gPool2p20_pool20Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0377 : BasePool := (.node gPool2p20_pool20Part0373
    gPool2p20_pool20Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0378 : BasePool := (.node gPool2p20_pool20Part0370
    gPool2p20_pool20Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0379 : BasePool := (.node gPool2p20_pool20Part0363
    gPool2p20_pool20Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0380 : BasePool := (.node gPool2p20_pool20Part0348
    gPool2p20_pool20Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0381 : BasePool := (.node gPool2p20_pool20Part0317
    gPool2p20_pool20Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0382 : BasePool := (.leaf ⟨((-2019, -4590, 3042), (5310,
    -765, 2370), (-1458, 3570, 4419)), 0, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0383 : BasePool := (.leaf ⟨((-2355, -5310, 810), (5346,
    -2403, -210), (522, 654, 5805)), 0, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0384 : BasePool := (.node gPool2p20_pool20Part0382
    gPool2p20_pool20Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0385 : BasePool := (.leaf ⟨((-2733, -3006, 4230), (-990,
    4995, 2910), (-5094, 642, -2835)), 0, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0386 : BasePool := (.leaf ⟨((-3213, 1734, -4590), (-4650,
    675, 3510), (1566, 5562, 1005)), 0, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0387 : BasePool := (.node gPool2p20_pool20Part0385
    gPool2p20_pool20Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0388 : BasePool := (.node gPool2p20_pool20Part0384
    gPool2p20_pool20Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0389 : BasePool := (.leaf ⟨((1155, -3690, 4410), (3366,
    -3213, -3570), (4662, 3234, 1485)), 0, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0390 : BasePool := (.leaf ⟨((3789, -3402, 2910), (-3798,
    -4461, -270), (2370, -1710, -5085)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0391 : BasePool := (.node gPool2p20_pool20Part0389
    gPool2p20_pool20Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0392 : BasePool := (.leaf ⟨((1437, 4734, -3150), (-5310,
    -45, -2490), (-2034, 3462, 4275)), 0, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0393 : BasePool := (.leaf ⟨((2835, 5070, -810), (-3246,
    1053, -4770), (-3978, 2754, 3315)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0394 : BasePool := (.node gPool2p20_pool20Part0392
    gPool2p20_pool20Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0395 : BasePool := (.node gPool2p20_pool20Part0391
    gPool2p20_pool20Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0396 : BasePool := (.node gPool2p20_pool20Part0388
    gPool2p20_pool20Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0397 : BasePool := (.leaf ⟨((4515, 1710, -3330), (1710,
    3699, 4218), (3330, -4218, 2349)), 0, 6,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0398 : BasePool := (.leaf ⟨((-353, 796, 5800), (-5596,
    -1753, -100), (1720, -5540, 865)), 1, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0399 : BasePool := (.node gPool2p20_pool20Part0397
    gPool2p20_pool20Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0400 : BasePool := (.leaf ⟨((425, -3400, 4760), (4088,
    -3241, -2680), (4184, 3512, 2135)), 1, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0401 : BasePool := (.leaf ⟨((-4441, 3812, 380), (-3260,
    -3455, -3440), (-2012, -2816, 4735)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0402 : BasePool := (.node gPool2p20_pool20Part0400
    gPool2p20_pool20Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0403 : BasePool := (.node gPool2p20_pool20Part0399
    gPool2p20_pool20Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0404 : BasePool := (.leaf ⟨((1921, 4828, -2720), (-4100,
    3175, 2740), (3728, 1004, 4415)), 1, 1,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0405 : BasePool := (.leaf ⟨((-2975, 3400, -3740), (-5032,
    -2401, 1820), (-476, 4132, 4135)), 1, 1, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0406 : BasePool := (.node gPool2p20_pool20Part0404
    gPool2p20_pool20Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0407 : BasePool := (.leaf ⟨((-833, 5356, -2240), (-5644,
    -217, 1580), (1360, 2380, 5185)), 1, 1, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0408 : BasePool := (.leaf ⟨((2849, -4180, -2968), (4268,
    3815, -1276), (2840, -1540, 4895)), 1, 2, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0409 : BasePool := (.node gPool2p20_pool20Part0407
    gPool2p20_pool20Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0410 : BasePool := (.node gPool2p20_pool20Part0406
    gPool2p20_pool20Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0411 : BasePool := (.node gPool2p20_pool20Part0403
    gPool2p20_pool20Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0412 : BasePool := (.node gPool2p20_pool20Part0396
    gPool2p20_pool20Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0413 : BasePool := (.leaf ⟨((1985, 1040, 5420), (544,
    5695,
    -1292), (-5492,
    940, 1831)), 1, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0414 : BasePool := (.leaf ⟨((1255, -1460, -5540), (-5716,
    65, -1312), (388, 5680,
    -1409)), 1, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0415 : BasePool := (.node gPool2p20_pool20Part0413
    gPool2p20_pool20Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0416 : BasePool := (.leaf ⟨((1055, -4540, 3560), (-5764,
    -985, 452), (248, -3580,
    -4639)), 1, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0417 : BasePool := (.leaf ⟨((-1985, -5120, -2060), (4912,
    -641, -3140), (2516, -2788,
    4505)), 1, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0418 : BasePool := (.node gPool2p20_pool20Part0416
    gPool2p20_pool20Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0419 : BasePool := (.node gPool2p20_pool20Part0415
    gPool2p20_pool20Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0420 : BasePool := (.leaf ⟨((-2615, 4792, -2144), (1720,
    -1481, -5408),
    (-4960, -3040, -745)), 1, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0421 : BasePool := (.leaf ⟨((935, 5588, -1516), (-5780,
    991,
    88), (340, 1480,
    5665)), 1, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0422 : BasePool := (.node gPool2p20_pool20Part0420
    gPool2p20_pool20Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0423 : BasePool := (.leaf ⟨((-2975, -4964, 952), (3740,
    -2905, -3460), (3400,
    -1148, 4639)), 1, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0424 : BasePool := (.leaf ⟨((-1025, -5500, 1760), (-4708,
    1831, 2980), (-3344, -892,
    -4735)), 4, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0425 : BasePool := (.node gPool2p20_pool20Part0423
    gPool2p20_pool20Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0426 : BasePool := (.node gPool2p20_pool20Part0422
    gPool2p20_pool20Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0427 : BasePool := (.node gPool2p20_pool20Part0419
    gPool2p20_pool20Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0428 : BasePool := (.leaf ⟨((2791, -2212, -4660), (1220,
    -4865,
    3040), (-5012, -2416, -1855)), 4, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0429 : BasePool := (.leaf ⟨((-2975, -3400, 3740), (3592,
    1631,
    4340), (-3556, 4492, 1255)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0430 : BasePool := (.node gPool2p20_pool20Part0428
    gPool2p20_pool20Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0431 : BasePool := (.leaf ⟨((-3329, -4672, 1220), (80,
    -1535,
    -5660), (4828, -3196, 935)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0432 : BasePool := (.leaf ⟨((3935, 280, -4340), (4088,
    1759,
    3820),
    (1484, -5588, 985)), 4, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0433 : BasePool := (.node gPool2p20_pool20Part0431
    gPool2p20_pool20Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0434 : BasePool := (.node gPool2p20_pool20Part0430
    gPool2p20_pool20Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0435 : BasePool := (.leaf ⟨((1985, -1040, -5420), (-544,
    5695, -1292), (5492, 940, 1831)), 4, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0436 : BasePool := (.leaf ⟨((-3145, -4760, 1360), (-616,
    1975,
    5488), (-4912, 2800, -1559)), 4, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0437 : BasePool := (.node gPool2p20_pool20Part0435
    gPool2p20_pool20Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0438 : BasePool := (.leaf ⟨((1943, 4000, -3824), (3040,
    2615,
    4280), (4624, -3400, -1207)), 4, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0439 : BasePool := (.leaf ⟨((2879, 1228, 4960), (620,
    -5735,
    1060),
    (5072, 4, -2945)), 4, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0440 : BasePool := (.node gPool2p20_pool20Part0438
    gPool2p20_pool20Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0441 : BasePool := (.node gPool2p20_pool20Part0437
    gPool2p20_pool20Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0442 : BasePool := (.node gPool2p20_pool20Part0434
    gPool2p20_pool20Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0443 : BasePool := (.node gPool2p20_pool20Part0427
    gPool2p20_pool20Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0444 : BasePool := (.node gPool2p20_pool20Part0412
    gPool2p20_pool20Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0445 : BasePool := (.leaf ⟨((-353, -796,
    -5800), (5596, -1753, -100), (-1720, -5540, 865)), 4, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0446 : BasePool := (.leaf ⟨((-1537, 16, -5660),
    (4384, 3713, -1180), (3580, -4540, -985)), 4, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0447 : BasePool := (.node gPool2p20_pool20Part0445
    gPool2p20_pool20Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0448 : BasePool := (.leaf ⟨((935, 4420, -3740),
    (-5380, -737, -2216), (-2140, 3784, 3937)), 4, 5, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0449 : BasePool := (.leaf ⟨((3425, 3304, -3428), (-4760,
    2465, -2380), (100, 4172, 4121)), 4, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0450 : BasePool := (.node gPool2p20_pool20Part0448
    gPool2p20_pool20Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0451 : BasePool := (.node gPool2p20_pool20Part0447
    gPool2p20_pool20Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0452 : BasePool := (.leaf ⟨((5015, -2384, 1888),
    (-1360, -5015, -2720), (2720, 1888, -4841)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0453 : BasePool := (.leaf ⟨((-2615, 2144, -4792),
    (-4960, 745, 3040), (1720, 5408, 1481)), 4, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0454 : BasePool := (.node gPool2p20_pool20Part0452
    gPool2p20_pool20Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0455 : BasePool := (.leaf ⟨((1985, -2060, -5120),
    (5420, 1753, 1396), (1040, -5204, 2497)), 4, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0456 : BasePool := (.leaf ⟨((1865, -4496, -3272), (-5360,
    -535, -2320), (1480, 3728, -4279)), 4, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0457 : BasePool := (.node gPool2p20_pool20Part0455
    gPool2p20_pool20Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0458 : BasePool := (.node gPool2p20_pool20Part0454
    gPool2p20_pool20Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0459 : BasePool := (.node gPool2p20_pool20Part0451
    gPool2p20_pool20Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0460 : BasePool := (.leaf ⟨((935, -3740,
    4420), (-2140, 3937, 3784), (-5380, -2216, -737)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0461 : BasePool := (.leaf ⟨((-865, -5540, 1720),
    (-100, 1753, 5596), (-5800, 796, -353)), 4, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0462 : BasePool := (.node gPool2p20_pool20Part0460
    gPool2p20_pool20Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0463 : BasePool := (.leaf ⟨((2465, 4760, -2380),
    (952, -2975, -4964), (-5236, 1700, -2023)), 1, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0464 : BasePool := (.leaf ⟨((5735, 620, -1060), (740,
    -5785, 620), (-980, -740, -5735)), 1, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0465 : BasePool := (.node gPool2p20_pool20Part0463
    gPool2p20_pool20Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0466 : BasePool := (.node gPool2p20_pool20Part0462
    gPool2p20_pool20Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0467 : BasePool := (.leaf ⟨((1535, 5380, -1760),
    (-3460, 2335, 4120), (4480, -40, 3785)), 4, 0, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0468 : BasePool := (.leaf ⟨((-1155, 1710, -5490), (-1314,
    5373, 1950), (5598, 1614, -675)), 0, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0469 : BasePool := (.node gPool2p20_pool20Part0467
    gPool2p20_pool20Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0470 : BasePool := (.leaf ⟨((3843, 426, 4410), (3990,
    2205, -3690), (-1926, 5418, 1155)), 0, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0471 : BasePool := (.leaf ⟨((-4995, -2706, -1458),
    (-2910,
    3267, 3906), (-990, 4050, -4125)), 0, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0472 : BasePool := (.node gPool2p20_pool20Part0470
    gPool2p20_pool20Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0473 : BasePool := (.node gPool2p20_pool20Part0469
    gPool2p20_pool20Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0474 : BasePool := (.node gPool2p20_pool20Part0466
    gPool2p20_pool20Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0475 : BasePool := (.node gPool2p20_pool20Part0459
    gPool2p20_pool20Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0476 : BasePool := (.leaf ⟨((765, -3570, -4590), (-2370,
    -4419, 3042), (-5310, 1458, -2019)), 0, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0477 : BasePool := (.leaf ⟨((-457, -3640, -4576), (3640,
    3415, -3080), (4576, -3080, 1993)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0478 : BasePool := (.node gPool2p20_pool20Part0476
    gPool2p20_pool20Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0479 : BasePool := (.leaf ⟨((1055, 5768, -124), (-4760,
    799,
    -3332), (-3260, 700, 4825)), 1, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0480 : BasePool := (.leaf ⟨((2135, 5320, 1240), (5000,
    -1367, -2744), (-2200, 2056, -5033)), 4, 6, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0481 : BasePool := (.node gPool2p20_pool20Part0479
    gPool2p20_pool20Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0482 : BasePool := (.node gPool2p20_pool20Part0478
    gPool2p20_pool20Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0483 : BasePool := (.leaf ⟨((-5661, 1530, -102), (102,
    765,
    5814), (1530, 5610, -765)), 0, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0484 : BasePool := (.leaf ⟨((-1985, -1040, -5420), (4720,
    2665, -2240), (2860, -5120, -65)), 1, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0485 : BasePool := (.node gPool2p20_pool20Part0483
    gPool2p20_pool20Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0486 : BasePool := (.leaf ⟨((765, 5610, 1530), (5082,
    -1395,
    2574), (2826, 990, -5043)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0487 : BasePool := (.leaf ⟨((-765, -4434, 3762), (-3570,
    -2637, -3834), (4590, -2790, -2355)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0488 : BasePool := (.node gPool2p20_pool20Part0486
    gPool2p20_pool20Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0489 : BasePool := (.node gPool2p20_pool20Part0485
    gPool2p20_pool20Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0490 : BasePool := (.node gPool2p20_pool20Part0482
    gPool2p20_pool20Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0491 : BasePool := (.leaf ⟨((3935, -280, 4340), (-4088,
    1759, 3820), (-1484, -5588, 985)),
    1, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0492 : BasePool := (.leaf ⟨((-2975, -476, 5032), (3740,
    -4135, 1820), (3400, 4132, 2401)), 1, 5,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0493 : BasePool := (.node gPool2p20_pool20Part0491
    gPool2p20_pool20Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0494 : BasePool := (.leaf ⟨((935, 3740, -4420), (2140,
    3937,
    3784), (5380, -2216, -737)), 1, 6,
    5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0495 : BasePool := (.leaf ⟨((-1985, 5120, 2060), (-4912,
    -641, -3140), (-2516, -2788, 4505)), 4, 1, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0496 : BasePool := (.node gPool2p20_pool20Part0494
    gPool2p20_pool20Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0497 : BasePool := (.node gPool2p20_pool20Part0493
    gPool2p20_pool20Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0498 : BasePool := (.leaf ⟨((-2975, -3400, 3740), (952,
    -4639, -3460), (4964, -1148, 2905)),
    4, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0499 : BasePool := (.leaf ⟨((3895, -3160, -3040), (-4184,
    -3895, -1312), (-1312, 3040, -4841)), 4,
    2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0500 : BasePool := (.node gPool2p20_pool20Part0498
    gPool2p20_pool20Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0501 : BasePool := (.leaf ⟨((-793, 3124, 4900), (1876,
    -4543, 3200), (5500, 2000, -385)), 4,
    4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0502 : BasePool := (.leaf ⟨((3197, -4646, -1610), (4370,
    3565, -1610), (2254, -322, 5405)), 4, 4, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0503 : BasePool := (.node gPool2p20_pool20Part0501
    gPool2p20_pool20Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0504 : BasePool := (.node gPool2p20_pool20Part0500
    gPool2p20_pool20Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0505 : BasePool := (.node gPool2p20_pool20Part0497
    gPool2p20_pool20Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0506 : BasePool := (.node gPool2p20_pool20Part0490
    gPool2p20_pool20Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0507 : BasePool := (.node gPool2p20_pool20Part0475
    gPool2p20_pool20Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0508 : BasePool := (.node gPool2p20_pool20Part0444
    gPool2p20_pool20Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0509 : BasePool := (.node gPool2p20_pool20Part0381
    gPool2p20_pool20Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p20_pool20Part0510 : BasePool := (.node gPool2p20_pool20Part0254
    gPool2p20_pool20Part0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool2p20_pool20Part0510

theorem pool20_ok : poolValid 17 23 dirs17 dirs23 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
