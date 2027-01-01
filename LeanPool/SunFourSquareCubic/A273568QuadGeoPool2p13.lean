/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p13 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool13` for the quad geo pool2p13 case. -/
noncomputable abbrev gPool2p13_pool13_part_0000 : BasePool := (.leaf ⟨((-1485, -5670, -210), (-5670,
    1491, -162), (210, 162, -5859)), 0, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0001 : BasePool := (.leaf ⟨((-4995, -3006, 642), (-990,
    2733,
    5094), (-2910, 4230, -2835)), 0, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0002 : BasePool := (.node gPool2p13_pool13_part_0000
    gPool2p13_pool13_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0003 : BasePool := (.leaf ⟨((3315, 3978, 2754), (3510,
    -4275, 1950), (3330, 546, -4797)), 0, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0004 : BasePool := (.leaf ⟨((5085, -54, -2922), (1530,
    -4947,
    2754), (-2490, -3150, -4275)), 0, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0005 : BasePool := (.node gPool2p13_pool13_part_0003
    gPool2p13_pool13_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0006 : BasePool := (.node gPool2p13_pool13_part_0002
    gPool2p13_pool13_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0007 : BasePool := (.leaf ⟨((-765, -5310, 2370),
    (4590, -2019, -3042), (3570, 1458, 4419)), 0, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0008 : BasePool := (.leaf ⟨((-3315, -4770, -810),
    (-4590, 3411, -1302), (1530, -102, -5661)), 0, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0009 : BasePool := (.node gPool2p13_pool13_part_0007
    gPool2p13_pool13_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0010 : BasePool := (.leaf ⟨((-5085, 2490,
    1530), (870, 4221, -3978), (-2790, -3222, -4029)), 0, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0011 : BasePool := (.leaf ⟨((-5325, 1206, 2142),
    (-2250, -333, -5406), (-990, -5730, 765)), 0, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0012 : BasePool := (.node gPool2p13_pool13_part_0010
    gPool2p13_pool13_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0013 : BasePool := (.node gPool2p13_pool13_part_0009
    gPool2p13_pool13_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0014 : BasePool := (.node gPool2p13_pool13_part_0006
    gPool2p13_pool13_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0015 : BasePool := (.leaf ⟨((1155, 306, 5742), (5490,
    1683,
    -1194), (-1710, 5610, 45)), 0, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0016 : BasePool := (.leaf ⟨((-2835,
    -4542, -2394), (210, -2835, 5130), (-5130, 2394, 1533)), 0, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0017 : BasePool := (.node gPool2p13_pool13_part_0015
    gPool2p13_pool13_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0018 : BasePool := (.leaf ⟨((-5715, -1290, 270), (-1290,
    5229, -2322), (270, -2322, -5379)), 0, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0019 : BasePool := (.leaf ⟨((-5085, 1962, -2166), (2790,
    1965, -4770), (-870, -5166, -2637)), 0, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0020 : BasePool := (.node gPool2p13_pool13_part_0018
    gPool2p13_pool13_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0021 : BasePool := (.node gPool2p13_pool13_part_0017
    gPool2p13_pool13_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0022 : BasePool := (.leaf ⟨((-1965, 630, -5490), (-1530,
    -5661, -102), (-5310, 1398, 2061)), 0, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0023 : BasePool := (.leaf ⟨((765, 5814, -102), (5670,
    -723,
    1314), (1290, -270, -5715)), 0, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0024 : BasePool := (.node gPool2p13_pool13_part_0022
    gPool2p13_pool13_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0025 : BasePool := (.leaf ⟨((5085, 270, -2910), (1710,
    4461,
    3402), (2370, -3798, 3789)), 0, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0026 : BasePool := (.leaf ⟨((-4135, -1820, 3740), (-2860,
    -2585, -4420), (3020, -4940, 935)), 3, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0027 : BasePool := (.node gPool2p13_pool13_part_0025
    gPool2p13_pool13_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0028 : BasePool := (.node gPool2p13_pool13_part_0024
    gPool2p13_pool13_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0029 : BasePool := (.node gPool2p13_pool13_part_0021
    gPool2p13_pool13_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0030 : BasePool := (.node gPool2p13_pool13_part_0014
    gPool2p13_pool13_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0031 : BasePool := (.leaf ⟨((-2215, -5420, -340), (-740,
    665, -5780), (5380, -2140, -935)),
    3, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0032 : BasePool := (.leaf ⟨((-3455, -4540, 1360), (-3260,
    1055, -4760), (3440, -3560, -3145)), 3,
    0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0033 : BasePool := (.node gPool2p13_pool13_part_0031
    gPool2p13_pool13_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0034 : BasePool := (.leaf ⟨((-5015, 1760, -2480), (-2720,
    -4735, 2140), (-1360, 2980, 4865)),
    3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0035 : BasePool := (.leaf ⟨((-3455, -4540, -1360),
    (-3260,
    1055, 4760), (-3440, 3560, -3145)), 4,
    0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0036 : BasePool := (.node gPool2p13_pool13_part_0034
    gPool2p13_pool13_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0037 : BasePool := (.node gPool2p13_pool13_part_0033
    gPool2p13_pool13_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0038 : BasePool := (.leaf ⟨((-5661, 102, 1530), (1302,
    3411,
    4590), (-810, 4770,
    -3315)), 0, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0039 : BasePool := (.leaf ⟨((4797, 546, -3330), (-1950,
    -4275, -3510), (-2754, 3978,
    -3315)), 0, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0040 : BasePool := (.node gPool2p13_pool13_part_0038
    gPool2p13_pool13_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0041 : BasePool := (.leaf ⟨((3651, -1782, 4230), (-4518,
    -2349, 2910), (810,
    -5070, -2835)), 0, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0042 : BasePool := (.leaf ⟨((669, 5742, 990), (5742,
    -819,
    870), (990, 870,
    -5715)), 0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0043 : BasePool := (.node gPool2p13_pool13_part_0041
    gPool2p13_pool13_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0044 : BasePool := (.node gPool2p13_pool13_part_0040
    gPool2p13_pool13_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0045 : BasePool := (.node gPool2p13_pool13_part_0037
    gPool2p13_pool13_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0046 : BasePool := (.leaf ⟨((-765, -3570, -4590), (4434,
    2637,
    -2790), (3762, -3834, 2355)), 0, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0047 : BasePool := (.leaf ⟨((-5859, -162, 210), (-162,
    -1491, -5670),
    (210, -5670, 1485)), 0, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0048 : BasePool := (.node gPool2p13_pool13_part_0046
    gPool2p13_pool13_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0049 : BasePool := (.leaf ⟨((-1683, -5094, -2370), (1530,
    1965,
    -5310), (5406, -2142, 765)), 0, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0050 : BasePool := (.leaf ⟨((1683, 3894, 4050), (5610,
    -1395, -990),
    (306, 4158, -4125)), 0, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0051 : BasePool := (.node gPool2p13_pool13_part_0049
    gPool2p13_pool13_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0052 : BasePool := (.node gPool2p13_pool13_part_0048
    gPool2p13_pool13_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0053 : BasePool := (.leaf ⟨((5427, -1530, -1614), (-2214,
    -3315, -4302), (210, 4590, -3645)), 0, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0054 : BasePool := (.leaf ⟨((-3651, -4590, -18), (990,
    -765,
    -5730), (4482, -3570, 1251)), 0, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0055 : BasePool := (.node gPool2p13_pool13_part_0053
    gPool2p13_pool13_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0056 : BasePool := (.leaf ⟨((-1533, -5130, -2394), (2394,
    -2835, 4542), (-5130, 210, 2835)), 0, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0057 : BasePool := (.leaf ⟨((4275, -3510, 1950), (-1638,
    -4125,
    -3834), (3666, 2250, -3987)), 0, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0058 : BasePool := (.node gPool2p13_pool13_part_0056
    gPool2p13_pool13_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0059 : BasePool := (.node gPool2p13_pool13_part_0055
    gPool2p13_pool13_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0060 : BasePool := (.node gPool2p13_pool13_part_0052
    gPool2p13_pool13_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0061 : BasePool := (.node gPool2p13_pool13_part_0045
    gPool2p13_pool13_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0062 : BasePool := (.node gPool2p13_pool13_part_0030
    gPool2p13_pool13_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0063 : BasePool := (.leaf ⟨((573, 3150, 4914), (-4914,
    2925,
    -1302), (-3150, -3990, 2925)), 0, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0064 : BasePool := (.leaf ⟨((-3645, -4590, 210), (4302,
    -3315, 2214), (-1614, 1530, 5427)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0065 : BasePool := (.node gPool2p13_pool13_part_0063
    gPool2p13_pool13_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0066 : BasePool := (.leaf ⟨((1683, 1530, 5406), (-5094,
    -1965, 2142), (2370, -5310, 765)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0067 : BasePool := (.leaf ⟨((3411,
    4770, 102), (-4590, 3315, -1530), (-1302, 810, 5661)), 0, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0068 : BasePool := (.node gPool2p13_pool13_part_0066
    gPool2p13_pool13_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0069 : BasePool := (.node gPool2p13_pool13_part_0065
    gPool2p13_pool13_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0070 : BasePool := (.leaf ⟨((5085, 2490, -1530), (-2922,
    4275, -2754), (-54, 3150, 4947)), 0, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0071 : BasePool := (.leaf ⟨((-5373, -1950, 1314), (1614,
    -675, 5598), (-1710, 5490, 1155)), 0, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0072 : BasePool := (.node gPool2p13_pool13_part_0070
    gPool2p13_pool13_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0073 : BasePool := (.leaf ⟨((5805, -810, 210), (522,
    2355,
    -5346), (654, 5310, 2403)), 0, 3, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0074 : BasePool := (.leaf ⟨((-5373,
    -1710, 1614), (1314, 1155, 5598), (-1950, 5490, -675)), 0, 3, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0075 : BasePool := (.node gPool2p13_pool13_part_0073
    gPool2p13_pool13_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0076 : BasePool := (.node gPool2p13_pool13_part_0072
    gPool2p13_pool13_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0077 : BasePool := (.node gPool2p13_pool13_part_0069
    gPool2p13_pool13_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0078 : BasePool := (.leaf ⟨((4461, -270, -3798), (1710,
    -5085, 2370), (-3402, -2910, -3789)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0079 : BasePool := (.leaf ⟨((1437, 3150, 4734), (2034,
    4275,
    -3462), (-5310, 2490, -45)), 0, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0080 : BasePool := (.node gPool2p13_pool13_part_0078
    gPool2p13_pool13_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0081 : BasePool := (.leaf ⟨((1485, -210, 5670), (5502,
    1485,
    -1386), (-1386, 5670, 573)), 0, 3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0082 : BasePool := (.leaf ⟨((-765, -990, -5730), (-2142,
    -5325, 1206), (-5406, 2250, 333)), 0, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0083 : BasePool := (.node gPool2p13_pool13_part_0081
    gPool2p13_pool13_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0084 : BasePool := (.node gPool2p13_pool13_part_0080
    gPool2p13_pool13_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0085 : BasePool := (.leaf ⟨((4029, 2790, -3222), (1530,
    -5085, -2490), (-3978, 870, -4221)), 0, 3, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0086 : BasePool := (.leaf ⟨((-4653, 54, 3570), (-3510,
    1005,
    -4590), (-654, -5778, -765)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0087 : BasePool := (.node gPool2p13_pool13_part_0085
    gPool2p13_pool13_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0088 : BasePool := (.leaf ⟨((-1437, -2034, -5310), (3150,
    4275, -2490), (4734, -3462, 45)), 0, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0089 : BasePool := (.leaf ⟨((2403, -654, 5310), (210,
    -5805,
    -810), (5346, 522, -2355)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0090 : BasePool := (.node gPool2p13_pool13_part_0088
    gPool2p13_pool13_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0091 : BasePool := (.node gPool2p13_pool13_part_0087
    gPool2p13_pool13_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0092 : BasePool := (.node gPool2p13_pool13_part_0084
    gPool2p13_pool13_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0093 : BasePool := (.node gPool2p13_pool13_part_0077
    gPool2p13_pool13_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0094 : BasePool := (.leaf ⟨((-4275, 3150, -2490), (-2034,
    1437, 5310), (3462, 4734, 45)), 0,
    4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0095 : BasePool := (.leaf ⟨((765, 1530, 5610), (2826,
    -5043,
    990), (5082, 2574, -1395)), 0, 4, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0096 : BasePool := (.node gPool2p13_pool13_part_0094
    gPool2p13_pool13_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0097 : BasePool := (.leaf ⟨((3843, 426, -4410), (3990,
    2205,
    3690), (1926, -5418, 1155)), 0, 4, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0098 : BasePool := (.leaf ⟨((-3645, -1290, -4410), (2586,
    4077, -3330), (3798, -4014, -1965)), 0, 4, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0099 : BasePool := (.node gPool2p13_pool13_part_0097
    gPool2p13_pool13_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0100 : BasePool := (.node gPool2p13_pool13_part_0096
    gPool2p13_pool13_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0101 : BasePool := (.leaf ⟨((4275, 546, 3978), (1950,
    4797,
    -2754), (-3510, 3330, 3315)), 0,
    5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0102 : BasePool := (.leaf ⟨((-3645, -3678, -2754), (-210,
    3645, -4590), (4590, -2754, -2397)), 0, 5, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0103 : BasePool := (.node gPool2p13_pool13_part_0101
    gPool2p13_pool13_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0104 : BasePool := (.leaf ⟨((2205, -558, 5406), (4590,
    3315,
    -1530), (-2910, 4806, 1683)), 0, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0105 : BasePool := (.leaf ⟨((-4275, 102, -4014), (3990,
    765,
    -4230), (450, -5814, -627)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0106 : BasePool := (.node gPool2p13_pool13_part_0104
    gPool2p13_pool13_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0107 : BasePool := (.node gPool2p13_pool13_part_0103
    gPool2p13_pool13_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0108 : BasePool := (.node gPool2p13_pool13_part_0100
    gPool2p13_pool13_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0109 : BasePool := (.leaf ⟨((-1965, -5310, -1530), (5490,
    -2061, 102), (-630, -1398, 5661)),
    0, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0110 : BasePool := (.leaf ⟨((-4125, -4158, 306), (-990,
    1395, 5610), (-4050, 3894, -1683)), 0, 5,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0111 : BasePool := (.node gPool2p13_pool13_part_0109
    gPool2p13_pool13_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0112 : BasePool := (.leaf ⟨((3645, 2586, 3798), (-1290,
    -4077, 4014), (4410, -3330, -1965)), 0,
    5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0113 : BasePool := (.leaf ⟨((-1965, -1962, -5166),
    (-2790,
    5085, -870), (4770, 2166, -2637)), 0, 5,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0114 : BasePool := (.node gPool2p13_pool13_part_0112
    gPool2p13_pool13_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0115 : BasePool := (.node gPool2p13_pool13_part_0111
    gPool2p13_pool13_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0116 : BasePool := (.leaf ⟨((-4995, 2538, -1734), (2790,
    2355, -4590), (-1290, -4734,
    -3213)), 0, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0117 : BasePool := (.leaf ⟨((3315, 1530, -4590), (810,
    -5661, -1302), (-4770, 102,
    -3411)), 0, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0118 : BasePool := (.node gPool2p13_pool13_part_0116
    gPool2p13_pool13_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0119 : BasePool := (.leaf ⟨((-3645, 3678, -2754), (210,
    3645, 4590), (4590, 2754,
    -2397)), 0, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0120 : BasePool := (.leaf ⟨((1155, 1314, 5598), (-1710,
    -5373, 1614), (5490, -1950,
    -675)), 0, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0121 : BasePool := (.node gPool2p13_pool13_part_0119
    gPool2p13_pool13_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0122 : BasePool := (.node gPool2p13_pool13_part_0118
    gPool2p13_pool13_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0123 : BasePool := (.node gPool2p13_pool13_part_0115
    gPool2p13_pool13_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0124 : BasePool := (.node gPool2p13_pool13_part_0108
    gPool2p13_pool13_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0125 : BasePool := (.node gPool2p13_pool13_part_0093
    gPool2p13_pool13_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0126 : BasePool := (.node gPool2p13_pool13_part_0062
    gPool2p13_pool13_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0127 : BasePool := (.leaf ⟨((4275, 1638,
    3666), (-3510, 4125, 2250), (-1950, -3834, 3987)), 0, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0128 : BasePool := (.leaf ⟨((-3645, 1614, -4302),
    (210, -5427, -2214), (-4590, -1530, 3315)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0129 : BasePool := (.node gPool2p13_pool13_part_0127
    gPool2p13_pool13_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0130 : BasePool := (.leaf ⟨((-4125, 3222,
    -2646), (3510, 675, -4650), (-2250, -4854, -2403)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0131 : BasePool := (.leaf ⟨((2925, 5082, -126),
    (3990, -2205, 3690), (3150, -1926, -4557)), 0, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0132 : BasePool := (.node gPool2p13_pool13_part_0130
    gPool2p13_pool13_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0133 : BasePool := (.node gPool2p13_pool13_part_0129
    gPool2p13_pool13_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0134 : BasePool := (.leaf ⟨((-2835,
    -5130, 210), (-2394, 1533, 5130), (-4542, 2394, -2835)), 0, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0135 : BasePool := (.leaf ⟨((-4221, 1722,
    -3690), (-1722, -5571, -630), (-3690, 630, 4515)), 0, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0136 : BasePool := (.node gPool2p13_pool13_part_0134
    gPool2p13_pool13_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0137 : BasePool := (.leaf ⟨((-5661,
    1530, 102), (-810, -3315, 4770), (1302, 4590, 3411)), 0, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0138 : BasePool := (.leaf ⟨((-1629, -5610,
    -522), (3990, -765, -4230), (3978, -1530, 4029)), 0, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0139 : BasePool := (.node gPool2p13_pool13_part_0137
    gPool2p13_pool13_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0140 : BasePool := (.node gPool2p13_pool13_part_0136
    gPool2p13_pool13_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0141 : BasePool := (.node gPool2p13_pool13_part_0133
    gPool2p13_pool13_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0142 : BasePool := (.leaf ⟨((3315, 4590, -1530), (-558,
    2205, 5406), (4806, -2910, 1683)), 0, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0143 : BasePool := (.leaf ⟨((-3315, 810, -4770), (-3978,
    2835, 3246), (2754, 5070, -1053)), 0, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0144 : BasePool := (.node gPool2p13_pool13_part_0142
    gPool2p13_pool13_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0145 : BasePool := (.leaf ⟨((3219, 4410, -2142), (-4410,
    1485, -3570), (-2142, 3570, 4131)), 0, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0146 : BasePool := (.leaf ⟨((-4221, 3690, -1722), (3690,
    4515, 630), (1722, -630, -5571)), 0, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0147 : BasePool := (.node gPool2p13_pool13_part_0145
    gPool2p13_pool13_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0148 : BasePool := (.node gPool2p13_pool13_part_0144
    gPool2p13_pool13_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0149 : BasePool := (.leaf ⟨((3651, 990, 4482), (4590,
    -765,
    -3570), (-18, 5730, -1251)), 0, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0150 : BasePool := (.leaf ⟨((2403, -210, 5346), (-654,
    5805,
    522), (-5310, -810, 2355)), 0, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0151 : BasePool := (.node gPool2p13_pool13_part_0149
    gPool2p13_pool13_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0152 : BasePool := (.leaf ⟨((1629, 3978, 3990), (-522,
    -4029, 4230), (5610, -1530, -765)), 0, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0153 : BasePool := (.leaf ⟨((1155,
    5742, 306), (1710, -45, -5610), (-5490, 1194, -1683)), 0, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0154 : BasePool := (.node gPool2p13_pool13_part_0152
    gPool2p13_pool13_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0155 : BasePool := (.node gPool2p13_pool13_part_0151
    gPool2p13_pool13_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0156 : BasePool := (.node gPool2p13_pool13_part_0148
    gPool2p13_pool13_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0157 : BasePool := (.node gPool2p13_pool13_part_0141
    gPool2p13_pool13_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0158 : BasePool := (.leaf ⟨((4515, 3330, -1710), (3330,
    -2349, 4218), (1710, -4218, -3699)), 0, 5, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0159 : BasePool := (.leaf ⟨((5805, -522, 654), (-810,
    -2355,
    5310), (-210, -5346, -2403)), 0, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0160 : BasePool := (.node gPool2p13_pool13_part_0158
    gPool2p13_pool13_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0161 : BasePool := (.leaf ⟨((2355, -522, 5346), (810,
    5805,
    210), (-5310, 654, 2403)), 0, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0162 : BasePool := (.leaf ⟨((4249, -3668, -1700), (-940,
    -3295, 4760), (-3932, -3176, -2975)), 1, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0163 : BasePool := (.node gPool2p13_pool13_part_0161
    gPool2p13_pool13_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0164 : BasePool := (.node gPool2p13_pool13_part_0160
    gPool2p13_pool13_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0165 : BasePool := (.leaf ⟨((-5705, 1360, 40), (848,
    3689,
    -4480), (-1064, -4352, -3785)), 1, 1, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0166 : BasePool := (.leaf ⟨((-3391, -4588, -1360),
    (-4660,
    3545, -340), (1088, 884, -5695)), 1, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0167 : BasePool := (.node gPool2p13_pool13_part_0165
    gPool2p13_pool13_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0168 : BasePool := (.leaf ⟨((-1111, -4648, -3400), (-280,
    -3415, 4760), (-5752, 1064, 425)), 1, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0169 : BasePool := (.leaf ⟨((-5593, 476, 1700), (-1276,
    -4993, -2800), (1220, -3040, 4865)), 1, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0170 : BasePool := (.node gPool2p13_pool13_part_0168
    gPool2p13_pool13_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0171 : BasePool := (.node gPool2p13_pool13_part_0167
    gPool2p13_pool13_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0172 : BasePool := (.node gPool2p13_pool13_part_0164
    gPool2p13_pool13_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0173 : BasePool := (.leaf ⟨((4777, 136, 3400), (3064,
    2377,
    -4400), (-1480, 5360, 1865)), 1,
    1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0174 : BasePool := (.leaf ⟨((-193, -3124, -4960), (3476,
    -4057, 2420), (-4720, -2860, 1985)), 1, 1, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0175 : BasePool := (.node gPool2p13_pool13_part_0173
    gPool2p13_pool13_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0176 : BasePool := (.leaf ⟨((-4385, -1580, -3560), (3308,
    1319, -4660), (2056, -5492, -95)), 1, 1,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0177 : BasePool := (.leaf ⟨((2465, -2380, 4760), (-4172,
    -4121, 100), (3304, -3428, -3425)), 1, 1, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0178 : BasePool := (.node gPool2p13_pool13_part_0176
    gPool2p13_pool13_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0179 : BasePool := (.node gPool2p13_pool13_part_0175
    gPool2p13_pool13_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0180 : BasePool := (.leaf ⟨((-4865, -320, -3260), (-848,
    5761, 700), (3164, 1052, -4825)),
    1, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0181 : BasePool := (.leaf ⟨((4183, -3656, -1880), (-2056,
    -4183, 3560), (-3560, -1880, -4265)), 1,
    1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0182 : BasePool := (.node gPool2p13_pool13_part_0180
    gPool2p13_pool13_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0183 : BasePool := (.leaf ⟨((4279, 2872, 2800), (3400,
    -425,
    -4760), (-2128, 5096, -1975)),
    1, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0184 : BasePool := (.leaf ⟨((-3671, -4328, 1480), (3560,
    -3895, -2560), (2872, -704, 5065)), 1, 1,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0185 : BasePool := (.node gPool2p13_pool13_part_0183
    gPool2p13_pool13_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0186 : BasePool := (.node gPool2p13_pool13_part_0182
    gPool2p13_pool13_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0187 : BasePool := (.node gPool2p13_pool13_part_0179
    gPool2p13_pool13_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0188 : BasePool := (.node gPool2p13_pool13_part_0172
    gPool2p13_pool13_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0189 : BasePool := (.node gPool2p13_pool13_part_0157
    gPool2p13_pool13_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0190 : BasePool := (.leaf ⟨((1207, -1424, 5560), (-4624,
    -3607,
    80), (3400, -4400, -1865)), 1, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0191 : BasePool := (.leaf ⟨((-4583, 340, -3644), (-1460,
    5185, 2320),
    (3356, 2720, -3967)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0192 : BasePool := (.node gPool2p13_pool13_part_0190
    gPool2p13_pool13_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0193 : BasePool := (.leaf ⟨((2497, 340, 5296), (-5260,
    935,
    2420),
    (-704, -5780, 703)), 1, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0194 : BasePool := (.leaf ⟨((-5441, 1900, -1088), (2188,
    4825, -2516), (80,
    -2740, -5185)), 1, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0195 : BasePool := (.node gPool2p13_pool13_part_0193
    gPool2p13_pool13_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0196 : BasePool := (.node gPool2p13_pool13_part_0192
    gPool2p13_pool13_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0197 : BasePool := (.leaf ⟨((-1319, -1580, -5492),
    (-3308,
    -4385,
    2056), (-4660, 3560, 95)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0198 : BasePool := (.leaf ⟨((5215, -2060, 1720), (524,
    -2905, -5068),
    (2632, 4660, -2399)), 1, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0199 : BasePool := (.node gPool2p13_pool13_part_0197
    gPool2p13_pool13_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0200 : BasePool := (.leaf ⟨((-3073, -3040, -3964), (-560,
    -4415,
    3820), (-4964, 2380, 2023)), 1, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0201 : BasePool := (.leaf ⟨((1591, 5320, 1888), (712,
    -2135,
    5416),
    (5600, -1240, -1225)), 1, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0202 : BasePool := (.node gPool2p13_pool13_part_0200
    gPool2p13_pool13_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0203 : BasePool := (.node gPool2p13_pool13_part_0199
    gPool2p13_pool13_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0204 : BasePool := (.node gPool2p13_pool13_part_0196
    gPool2p13_pool13_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0205 : BasePool := (.leaf ⟨((3871, 3460, 2728),
    (4228, -1895, -3596), (-1240, 4340, -3745)), 1, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0206 : BasePool := (.leaf ⟨((5375, 2240, -700), (784,
    -65, 5812), (2212, -5420, -359)), 1, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0207 : BasePool := (.node gPool2p13_pool13_part_0205
    gPool2p13_pool13_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0208 : BasePool := (.leaf ⟨((3239, 4700, -1348), (3748,
    -3425, -2936), (-3140, 760, -4895)), 1, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0209 : BasePool := (.leaf ⟨((2975, 4760, 1700), (-3176,
    3295,
    -3668), (-3932, 940, 4249)), 1, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0210 : BasePool := (.node gPool2p13_pool13_part_0208
    gPool2p13_pool13_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0211 : BasePool := (.node gPool2p13_pool13_part_0207
    gPool2p13_pool13_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0212 : BasePool := (.leaf ⟨((2975, 3740, -3400),
    (4444, -3815, -308), (-2408, -2420, -4769)), 1, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0213 : BasePool := (.leaf ⟨((3239, 3140, -3748),
    (-1348, 4895, 2936), (4700, -760, 3425)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0214 : BasePool := (.node gPool2p13_pool13_part_0212
    gPool2p13_pool13_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0215 : BasePool := (.leaf ⟨((-3145, -4840, 1040),
    (3944, -1705, 3992), (-2992, 2840, 4169)), 1, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0216 : BasePool := (.leaf ⟨((-5287, -2380, 884), (2380,
    -3935, 3640), (-884, 3640, 4513)), 1, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0217 : BasePool := (.node gPool2p13_pool13_part_0215
    gPool2p13_pool13_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0218 : BasePool := (.node gPool2p13_pool13_part_0214
    gPool2p13_pool13_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0219 : BasePool := (.node gPool2p13_pool13_part_0211
    gPool2p13_pool13_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0220 : BasePool := (.node gPool2p13_pool13_part_0204
    gPool2p13_pool13_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0221 : BasePool := (.leaf ⟨((-4097, -80, -4196), (2720,
    4415, -2740), (3196, -3860, -3047)), 1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0222 : BasePool := (.leaf ⟨((-1207, -3400, -4624),
    (-5560,
    1865, 80), (1424, 4400, -3607)), 1, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0223 : BasePool := (.node gPool2p13_pool13_part_0221
    gPool2p13_pool13_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0224 : BasePool := (.leaf ⟨((-1375, -5260, -2200), (5644,
    -935, -1292), (808, -2420, 5281)), 1, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0225 : BasePool := (.leaf ⟨((-2585, -4940, -1820), (-364,
    -1855, 5552), (-5252, 2560, 511)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0226 : BasePool := (.node gPool2p13_pool13_part_0224
    gPool2p13_pool13_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0227 : BasePool := (.node gPool2p13_pool13_part_0223
    gPool2p13_pool13_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0228 : BasePool := (.leaf ⟨((-2905, 2060, -4660), (524,
    -5215, -2632), (-5068, -1720, 2399)), 1, 3, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0229 : BasePool := (.leaf ⟨((4097, 2720, -3196), (80,
    4415,
    3860), (4196, -2740, 3047)), 1, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0230 : BasePool := (.node gPool2p13_pool13_part_0228
    gPool2p13_pool13_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0231 : BasePool := (.leaf ⟨((4735, 3460, -80), (-2524,
    3545,
    3932), (2368, -3140, 4351)), 1, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0232 : BasePool := (.leaf ⟨((1943, 5360, 1376), (-2320,
    -535, 5360), (5024, -2320, 1943)), 1, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0233 : BasePool := (.node gPool2p13_pool13_part_0231
    gPool2p13_pool13_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0234 : BasePool := (.node gPool2p13_pool13_part_0230
    gPool2p13_pool13_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0235 : BasePool := (.node gPool2p13_pool13_part_0227
    gPool2p13_pool13_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0236 : BasePool := (.leaf ⟨((1705, 760, 5560), (-5576,
    -425,
    1768), (632, -5800, 599)), 1,
    3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0237 : BasePool := (.leaf ⟨((2615, -3040, 4280), (-4384,
    -3895, -88), (2888, -3160, -4009)), 1, 3, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0238 : BasePool := (.node gPool2p13_pool13_part_0236
    gPool2p13_pool13_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0239 : BasePool := (.leaf ⟨((425, 5240, 2600), (5576,
    425,
    -1768), (-1768, 2600, -4951)), 1, 3, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0240 : BasePool := (.leaf ⟨((-4063, -3820, -1816), (-340,
    -2215, 5420), (-4216, 3860, 1313)), 1, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0241 : BasePool := (.node gPool2p13_pool13_part_0239
    gPool2p13_pool13_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0242 : BasePool := (.node gPool2p13_pool13_part_0238
    gPool2p13_pool13_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0243 : BasePool := (.leaf ⟨((3425, -100, 4760), (3428,
    4121,
    -2380), (-3304, 4172, 2465)), 1, 4, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0244 : BasePool := (.leaf ⟨((3047, -3196, 3860), (-4196,
    -4097, -80), (2740, -2720, -4415)), 1, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0245 : BasePool := (.node gPool2p13_pool13_part_0243
    gPool2p13_pool13_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0246 : BasePool := (.leaf ⟨((3295, 340, 4840), (-4372,
    -2329, 3140), (2104, -5372, -1055)), 1, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0247 : BasePool := (.leaf ⟨((5855, -40, -340), (248,
    4511,
    3740), (236, -3748, 4505)), 1, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0248 : BasePool := (.node gPool2p13_pool13_part_0246
    gPool2p13_pool13_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0249 : BasePool := (.node gPool2p13_pool13_part_0245
    gPool2p13_pool13_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0250 : BasePool := (.node gPool2p13_pool13_part_0242
    gPool2p13_pool13_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0251 : BasePool := (.node gPool2p13_pool13_part_0235
    gPool2p13_pool13_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0252 : BasePool := (.node gPool2p13_pool13_part_0220
    gPool2p13_pool13_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0253 : BasePool := (.node gPool2p13_pool13_part_0189
    gPool2p13_pool13_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0254 : BasePool := (.node gPool2p13_pool13_part_0126
    gPool2p13_pool13_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0255 : BasePool := (.leaf ⟨((-2527, -5164, 1160), (4564,
    -2777,
    -2420), (2680, -140, 5215)), 1, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0256 : BasePool := (.leaf ⟨((-1129, -5728, 560), (-5600,
    1225, 1240),
    (-1328, -296, -5705)), 1, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0257 : BasePool := (.node gPool2p13_pool13_part_0255
    gPool2p13_pool13_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0258 : BasePool := (.leaf ⟨((-3553, -3196, -3400),
    (-4604,
    3097,
    1900), (760, 3820, -4385)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0259 : BasePool := (.leaf ⟨((-5567, -1844, -80), (-556,
    1433, 5660),
    (-1760, 5380, -1535)), 1, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0260 : BasePool := (.node gPool2p13_pool13_part_0258
    gPool2p13_pool13_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0261 : BasePool := (.node gPool2p13_pool13_part_0257
    gPool2p13_pool13_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0262 : BasePool := (.leaf ⟨((287, 4184, 4100), (-5816,
    -287, 700), (700, -4100, 4135)), 1, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0263 : BasePool := (.leaf ⟨((4631, -2608, 2480), (-2000,
    -5225,
    -1760), (2992, 544, -5015)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0264 : BasePool := (.node gPool2p13_pool13_part_0262
    gPool2p13_pool13_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0265 : BasePool := (.leaf ⟨((-5593, 1724, 380), (-476,
    -257,
    -5840), (-1700, -5600, 385)), 1, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0266 : BasePool := (.leaf ⟨((2431, 5092, 1600), (-4420,
    935,
    3740),
    (2992, -2756, 4225)), 1, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0267 : BasePool := (.node gPool2p13_pool13_part_0265
    gPool2p13_pool13_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0268 : BasePool := (.node gPool2p13_pool13_part_0264
    gPool2p13_pool13_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0269 : BasePool := (.node gPool2p13_pool13_part_0261
    gPool2p13_pool13_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0270 : BasePool := (.leaf ⟨((3145, 4840, -1040),
    (-1768, 2249, 5120), (4624, -2432, 2665)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0271 : BasePool := (.leaf ⟨((-935, -3020, -4940), (1292,
    4769, -3160), (5644, -1592, -95)), 1, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0272 : BasePool := (.node gPool2p13_pool13_part_0270
    gPool2p13_pool13_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0273 : BasePool := (.leaf ⟨((985, 2452, 5236), (5780,
    -289, -952), (-140, 5320, -2465)), 1, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0274 : BasePool := (.leaf ⟨((-4135, -700, 4100), (-1820,
    5503,
    -896), (-3740, -1904, -4097)), 1, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0275 : BasePool := (.node gPool2p13_pool13_part_0273
    gPool2p13_pool13_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0276 : BasePool := (.node gPool2p13_pool13_part_0272
    gPool2p13_pool13_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0277 : BasePool := (.leaf ⟨((2615, 5000, -1600),
    (-1160, -1193, -5624), (-5120, 2824, 457)), 1, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0278 : BasePool := (.leaf ⟨((95, -52, 5864), (4940,
    3161, -52), (-3160, 4940, 95)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0279 : BasePool := (.node gPool2p13_pool13_part_0277
    gPool2p13_pool13_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0280 : BasePool := (.leaf ⟨((4735, -80, 3460), (1760,
    -4993,
    -2524), (2980, 3076, -4007)), 1, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0281 : BasePool := (.leaf ⟨((-3425, 3748, -2936), (4700,
    3239,
    -1348), (760, -3140, -4895)), 1, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0282 : BasePool := (.node gPool2p13_pool13_part_0280
    gPool2p13_pool13_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0283 : BasePool := (.node gPool2p13_pool13_part_0279
    gPool2p13_pool13_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0284 : BasePool := (.node gPool2p13_pool13_part_0276
    gPool2p13_pool13_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0285 : BasePool := (.node gPool2p13_pool13_part_0269
    gPool2p13_pool13_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0286 : BasePool := (.leaf ⟨((-2135,
    -5000, 2200), (2680, -3017, -4256), (4760, -544, 3383)), 1, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0287 : BasePool := (.leaf ⟨((-2465,
    -3080, -4340), (-4760, -863, 3316), (-2380, 4916, -2137)), 1, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0288 : BasePool := (.node gPool2p13_pool13_part_0286
    gPool2p13_pool13_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0289 : BasePool := (.leaf ⟨((4505, -3196, -1972), (-3460,
    -2335, -4120), (1460, 4328, -3679)), 1, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0290 : BasePool := (.leaf ⟨((1055, 5756, 392), (-1540,
    665,
    -5620), (-5560, 908, 1631)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0291 : BasePool := (.node gPool2p13_pool13_part_0289
    gPool2p13_pool13_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0292 : BasePool := (.node gPool2p13_pool13_part_0288
    gPool2p13_pool13_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0293 : BasePool := (.leaf ⟨((3415, -3080, 3640), (-3080,
    1993, 4576), (-3640, -4576, -457)), 1, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0294 : BasePool := (.leaf ⟨((-2615, -1160, -5120),
    (-5000,
    -1193, 2824), (-1600, 5624, -457)), 1, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0295 : BasePool := (.node gPool2p13_pool13_part_0293
    gPool2p13_pool13_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0296 : BasePool := (.leaf ⟨((-1255, -388, -5716), (-5540,
    -1409, 1312), (-1460, 5680, -65)), 1, 6, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0297 : BasePool := (.leaf ⟨((2945, 1424, 4868), (-4960,
    1985, 2420), (-1060, -5332, 2201)), 1, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0298 : BasePool := (.node gPool2p13_pool13_part_0296
    gPool2p13_pool13_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0299 : BasePool := (.node gPool2p13_pool13_part_0295
    gPool2p13_pool13_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0300 : BasePool := (.node gPool2p13_pool13_part_0292
    gPool2p13_pool13_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0301 : BasePool := (.leaf ⟨((-4385, 2056, -3308), (3560,
    95,
    -4660), (-1580, -5492, -1319)),
    1, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0302 : BasePool := (.leaf ⟨((4511, 248, -3740), (-40,
    5855,
    340), (3748, -236, 4505)), 2, 1, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0303 : BasePool := (.node gPool2p13_pool13_part_0301
    gPool2p13_pool13_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0304 : BasePool := (.leaf ⟨((-5759, 388, 1040), (-220,
    -5785, 940), (1088, 884, 5695)), 2, 1, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0305 : BasePool := (.leaf ⟨((479, -3028, -5000), (-1900,
    -4825, 2740), (-5528, 1396, -1375)), 2, 1, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0306 : BasePool := (.node gPool2p13_pool13_part_0304
    gPool2p13_pool13_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0307 : BasePool := (.node gPool2p13_pool13_part_0303
    gPool2p13_pool13_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0308 : BasePool := (.leaf ⟨((-5737, -1216, -80), (-1216,
    5687, 760), (-80, 760, -5815)), 2,
    1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0309 : BasePool := (.leaf ⟨((5089, -1148, -2680), (1220,
    5735, -140), (2648, -436, 5215)), 2, 1, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0310 : BasePool := (.node gPool2p13_pool13_part_0308
    gPool2p13_pool13_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0311 : BasePool := (.leaf ⟨((4097, -3904, 1540), (-1904,
    -3647, -4180), (3740, 2420, -3815)), 2, 1,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0312 : BasePool := (.leaf ⟨((-4063, -2284, -3560), (2516,
    2663, -4580), (3400, -4700, -865)), 2, 1, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0313 : BasePool := (.node gPool2p13_pool13_part_0311
    gPool2p13_pool13_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0314 : BasePool := (.node gPool2p13_pool13_part_0310
    gPool2p13_pool13_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0315 : BasePool := (.node gPool2p13_pool13_part_0307
    gPool2p13_pool13_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0316 : BasePool := (.node gPool2p13_pool13_part_0300
    gPool2p13_pool13_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0317 : BasePool := (.node gPool2p13_pool13_part_0285
    gPool2p13_pool13_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0318 : BasePool := (.leaf ⟨((-5665, -340, 1480), (1516,
    -935, 5588),
    (-88, 5780, 991)), 2, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0319 : BasePool := (.leaf ⟨((5735, -340, 1180), (-844,
    -5185, 2608), (892,
    -2720, -5119)), 2, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0320 : BasePool := (.node gPool2p13_pool13_part_0318
    gPool2p13_pool13_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0321 : BasePool := (.leaf ⟨((-4265, -3560, 1880), (3944,
    -3145, 2992),
    (-808, 3440, 4681)), 2, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0322 : BasePool := (.leaf ⟨((5081, -1540, -2492), (2492,
    4895, 2056), (1540,
    -2840, 4895)), 2, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0323 : BasePool := (.node gPool2p13_pool13_part_0321
    gPool2p13_pool13_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0324 : BasePool := (.node gPool2p13_pool13_part_0320
    gPool2p13_pool13_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0325 : BasePool := (.leaf ⟨((-4001, -4280, -268), (2168,
    -2335,
    4924), (-3700, 3260, 3175)), 2, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0326 : BasePool := (.leaf ⟨((-5567, -80, 1844), (-1760,
    -1535, -5380),
    (556, -5660, 1433)), 2, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0327 : BasePool := (.node gPool2p13_pool13_part_0325
    gPool2p13_pool13_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0328 : BasePool := (.leaf ⟨((-3383, -4760, -544), (-2200,
    2135,
    -5000), (4256, -2680, -3017)), 2, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0329 : BasePool := (.leaf ⟨((-1369, -5380, -1892), (1508,
    1535,
    -5456), (5500, -1760, 1025)), 2, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0330 : BasePool := (.node gPool2p13_pool13_part_0328
    gPool2p13_pool13_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0331 : BasePool := (.node gPool2p13_pool13_part_0327
    gPool2p13_pool13_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0332 : BasePool := (.node gPool2p13_pool13_part_0324
    gPool2p13_pool13_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0333 : BasePool := (.leaf ⟨((-3041, -5000,
    -388), (2888, -1375, -4916), (4100, -2740, 3175)), 2, 2, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0334 : BasePool := (.leaf ⟨((4289, -4000, 52),
    (3952, 4225, -964), (620, 740, 5785)), 2, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0335 : BasePool := (.node gPool2p13_pool13_part_0333
    gPool2p13_pool13_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0336 : BasePool := (.leaf ⟨((3553, 3400, -3196),
    (3400, 865, 4700), (3196, -4700, -1447)), 2, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0337 : BasePool := (.leaf ⟨((-5015, 3040, 80), (544, 745,
    5792), (2992, 4960, -919)), 2, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0338 : BasePool := (.node gPool2p13_pool13_part_0336
    gPool2p13_pool13_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0339 : BasePool := (.node gPool2p13_pool13_part_0335
    gPool2p13_pool13_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0340 : BasePool := (.leaf ⟨((4199, 1820, -3668),
    (3332, 1535, 4576), (2380, -5360, 65)), 2, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0341 : BasePool := (.leaf ⟨((2471, 4940, 1972), (-5228,
    1855, 1904), (980, -2560, 5185)), 2, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0342 : BasePool := (.node gPool2p13_pool13_part_0340
    gPool2p13_pool13_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0343 : BasePool := (.leaf ⟨((-3553, -4420, -1496),
    (-1220, -935, 5660), (-4504, 3740, -353)), 2, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0344 : BasePool := (.leaf ⟨((-1313, -5420, -1816),
    (-3860, 2215, -3820), (4216, 340, -4063)), 2, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0345 : BasePool := (.node gPool2p13_pool13_part_0343
    gPool2p13_pool13_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0346 : BasePool := (.node gPool2p13_pool13_part_0342
    gPool2p13_pool13_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0347 : BasePool := (.node gPool2p13_pool13_part_0339
    gPool2p13_pool13_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0348 : BasePool := (.node gPool2p13_pool13_part_0332
    gPool2p13_pool13_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0349 : BasePool := (.leaf ⟨((-4865, -3260, 320), (3164,
    -4825, -1052), (848, -700, 5761)), 2, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0350 : BasePool := (.leaf ⟨((4825, -3260, -700), (-124,
    1055, -5768), (3332, 4760, 799)), 2, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0351 : BasePool := (.node gPool2p13_pool13_part_0349
    gPool2p13_pool13_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0352 : BasePool := (.leaf ⟨((2497, -1040, 5204), (5120,
    1985, -2060), (-1396, 5420, 1753)), 2, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0353 : BasePool := (.leaf ⟨((4505, -340, -3740), (3244,
    3295, 3608), (1892, -4840, 2719)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0354 : BasePool := (.node gPool2p13_pool13_part_0352
    gPool2p13_pool13_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0355 : BasePool := (.node gPool2p13_pool13_part_0351
    gPool2p13_pool13_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0356 : BasePool := (.leaf ⟨((2713, -2900, 4316), (3860,
    4385, 520), (-3484, 2600, 3937)), 2, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0357 : BasePool := (.leaf ⟨((3937, 1180, 4184), (-1060,
    5735, -620), (-4216, -340, 4063)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0358 : BasePool := (.node gPool2p13_pool13_part_0356
    gPool2p13_pool13_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0359 : BasePool := (.leaf ⟨((-833, -4340, -3856), (5780,
    -985, -140), (-544, -3820, 4417)), 2, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0360 : BasePool := (.leaf ⟨((-2329, -4900, -2228), (4828,
    -2975, 1496), (-2380, -1240, 5215)), 2, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0361 : BasePool := (.node gPool2p13_pool13_part_0359
    gPool2p13_pool13_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0362 : BasePool := (.node gPool2p13_pool13_part_0358
    gPool2p13_pool13_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0363 : BasePool := (.node gPool2p13_pool13_part_0355
    gPool2p13_pool13_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0364 : BasePool := (.leaf ⟨((-4249, -3268, 2380), (2980,
    -4865, -1360), (2732, 224, 5185)), 2, 4,
    1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0365 : BasePool := (.leaf ⟨((5303, -2104, 1360), (-2504,
    -4553, 2720), (80, -3040, -5015)), 2, 4, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0366 : BasePool := (.node gPool2p13_pool13_part_0364
    gPool2p13_pool13_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0367 : BasePool := (.leaf ⟨((-4417, -544, 3820), (3856,
    -833, 4340), (140, 5780, 985)), 2, 4, 3,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0368 : BasePool := (.leaf ⟨((-665, -5780, 740), (-3052,
    -289, -5000), (4964, -952, -2975)), 2, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0369 : BasePool := (.node gPool2p13_pool13_part_0367
    gPool2p13_pool13_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0370 : BasePool := (.node gPool2p13_pool13_part_0366
    gPool2p13_pool13_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0371 : BasePool := (.leaf ⟨((4289, -3952, -620), (-4000,
    -4225, -740), (52, 964, -5785)), 2, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0372 : BasePool := (.leaf ⟨((-3913, -2416, 3640), (4016,
    -3913, 1720), (1720, 3640, 4265)), 2, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0373 : BasePool := (.node gPool2p13_pool13_part_0371
    gPool2p13_pool13_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0374 : BasePool := (.leaf ⟨((-1993, -4576, -3080),
    (-4576,
    -457, 3640), (-3080, 3640, -3415)), 2, 4, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0375 : BasePool := (.leaf ⟨((5527, -1136, -1600), (1936,
    2377, 5000), (-320, -5240, 2615)), 2, 4, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0376 : BasePool := (.node gPool2p13_pool13_part_0374
    gPool2p13_pool13_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0377 : BasePool := (.node gPool2p13_pool13_part_0373
    gPool2p13_pool13_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0378 : BasePool := (.node gPool2p13_pool13_part_0370
    gPool2p13_pool13_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0379 : BasePool := (.node gPool2p13_pool13_part_0363
    gPool2p13_pool13_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0380 : BasePool := (.node gPool2p13_pool13_part_0348
    gPool2p13_pool13_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0381 : BasePool := (.node gPool2p13_pool13_part_0317
    gPool2p13_pool13_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0382 : BasePool := (.leaf ⟨((4631, -2608, -2480), (-2000,
    -5225, 1760), (-2992, -544, -5015)), 2, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0383 : BasePool := (.leaf ⟨((4417, -2156, 3200), (-2956,
    -5017, 700), (2480, -2140, -4865)), 2, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0384 : BasePool := (.node gPool2p13_pool13_part_0382
    gPool2p13_pool13_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0385 : BasePool := (.leaf ⟨((-3367, -1444, -4580),
    (-4444, -1183, 3640), (-1820, 5560, -415)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0386 : BasePool := (.leaf ⟨((-551, 5068, 2900), (2380,
    -2465, 4760), (5332, 1624, -1825)), 2, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0387 : BasePool := (.node gPool2p13_pool13_part_0385
    gPool2p13_pool13_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0388 : BasePool := (.node gPool2p13_pool13_part_0384
    gPool2p13_pool13_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0389 : BasePool := (.leaf ⟨((-4777, 2936,
    1720), (-136, -3127, 4960), (3400, 4000, 2615)), 2, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0390 : BasePool := (.leaf ⟨((2975, 5000, -740),
    (-952, -289, -5780), (-4964, 3052, 665)), 2, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0391 : BasePool := (.node gPool2p13_pool13_part_0389
    gPool2p13_pool13_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0392 : BasePool := (.leaf ⟨((-5185, 980, 2560),
    (-1972, 2471, -4940), (-1904, -5228, -1855)), 2, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0393 : BasePool := (.leaf ⟨((4865, 3164, -848),
    (3260, -4825, 700), (-320, -1052, -5761)), 2, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0394 : BasePool := (.node gPool2p13_pool13_part_0392
    gPool2p13_pool13_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0395 : BasePool := (.node gPool2p13_pool13_part_0391
    gPool2p13_pool13_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0396 : BasePool := (.node gPool2p13_pool13_part_0388
    gPool2p13_pool13_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0397 : BasePool := (.leaf ⟨((2615, 5000, 1600), (-5240,
    2377, 1136), (320, -1936, 5527)), 2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0398 : BasePool := (.leaf ⟨((1055,
    5768, 124), (-4760, 799, 3332), (3260, -700, 4825)), 2, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0399 : BasePool := (.node gPool2p13_pool13_part_0397
    gPool2p13_pool13_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0400 : BasePool := (.leaf ⟨((-665,
    -2876, -5068), (-2140, 4865, -2480), (5420, 1568, -1601)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0401 : BasePool := (.leaf ⟨((-3545,
    -3524, 3068), (-3140, -1055, -4840), (3460, -4568, -1249)), 2, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0402 : BasePool := (.node gPool2p13_pool13_part_0400
    gPool2p13_pool13_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0403 : BasePool := (.node gPool2p13_pool13_part_0399
    gPool2p13_pool13_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0404 : BasePool := (.leaf ⟨((4265, 632, 3976), (1720,
    4951,
    -2632), (-3640, 3080, 3415)), 2, 5, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0405 : BasePool := (.leaf ⟨((-3785, -3608, -2656),
    (-4120,
    4169, 208), (1760, 2000, -5225)), 2, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0406 : BasePool := (.node gPool2p13_pool13_part_0404
    gPool2p13_pool13_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0407 : BasePool := (.leaf ⟨((4865, 848, -3164), (320,
    -5761,
    -1052), (-3260, 700, -4825)), 2, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0408 : BasePool := (.leaf ⟨((985,
    1180, 5660), (4540, -3713, -16), (3580, 4384, -1537)), 2, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0409 : BasePool := (.node gPool2p13_pool13_part_0407
    gPool2p13_pool13_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0410 : BasePool := (.node gPool2p13_pool13_part_0406
    gPool2p13_pool13_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0411 : BasePool := (.node gPool2p13_pool13_part_0403
    gPool2p13_pool13_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0412 : BasePool := (.node gPool2p13_pool13_part_0396
    gPool2p13_pool13_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0413 : BasePool := (.leaf ⟨((-1535, -5660, 80), (5380,
    -1433, 1844), (-1760, 556, 5567)), 2, 6, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0414 : BasePool := (.leaf ⟨((-3545, -3068, 3524), (-3460,
    -1249, -4568), (3140, -4840, -1055)), 2, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0415 : BasePool := (.node gPool2p13_pool13_part_0413
    gPool2p13_pool13_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0416 : BasePool := (.leaf ⟨((2215, 4132, 3524), (-5380,
    1151, 2032), (740, -4000, 4225)), 2, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0417 : BasePool := (.leaf ⟨((-2465, -4172, -3304),
    (-2380,
    4121, -3428), (4760, -100, -3425)), 2, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0418 : BasePool := (.node gPool2p13_pool13_part_0416
    gPool2p13_pool13_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0419 : BasePool := (.node gPool2p13_pool13_part_0415
    gPool2p13_pool13_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0420 : BasePool := (.leaf ⟨((5015, 1760, -2480), (-2720,
    457, -5176), (-1360, 5576, 1207)), 2, 6,
    18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0421 : BasePool := (.leaf ⟨((641, 2788, 5120), (3140,
    -4505,
    2060), (4912, 2516, -1985)), 3, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0422 : BasePool := (.node gPool2p13_pool13_part_0420
    gPool2p13_pool13_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0423 : BasePool := (.leaf ⟨((-5215, 2380, -1240), (-2228,
    -2329, 4900), (1496, 4828, 2975)), 3, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0424 : BasePool := (.leaf ⟨((5695, -340, 1360), (-268,
    -5849, -340), (1376, 268, -5695)), 3, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0425 : BasePool := (.node gPool2p13_pool13_part_0423
    gPool2p13_pool13_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0426 : BasePool := (.node gPool2p13_pool13_part_0422
    gPool2p13_pool13_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0427 : BasePool := (.node gPool2p13_pool13_part_0419
    gPool2p13_pool13_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0428 : BasePool := (.leaf ⟨((3479, 3472, 3200), (4720,
    -2665, -2240), (128, 3904, -4375)), 3, 1, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0429 : BasePool := (.leaf ⟨((191, -5012, -3040), (-2060,
    -2905, 4660), (-5488, 916, -1855)), 3, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0430 : BasePool := (.node gPool2p13_pool13_part_0428
    gPool2p13_pool13_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0431 : BasePool := (.leaf ⟨((-5471, -1228, 1720), (1460,
    1255, 5540), (-1528, 5596, -865)), 3, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0432 : BasePool := (.leaf ⟨((-4121, 4172, 100), (2380,
    2465,
    -4760), (-3428, -3304, -3425)), 3, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0433 : BasePool := (.node gPool2p13_pool13_part_0431
    gPool2p13_pool13_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0434 : BasePool := (.node gPool2p13_pool13_part_0430
    gPool2p13_pool13_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0435 : BasePool := (.leaf ⟨((1895, 3460, 4340), (4228,
    -3871, 1240), (3596, 2728, -3745)), 3, 1,
    14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0436 : BasePool := (.leaf ⟨((-5185, -80, -2740), (-1088,
    5441, 1900), (2516, 2188, -4825)), 3, 1, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0437 : BasePool := (.node gPool2p13_pool13_part_0435
    gPool2p13_pool13_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0438 : BasePool := (.leaf ⟨((-3383, -544, -4760), (-544,
    5833, -280), (4760, 280, -3415)), 3, 1, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0439 : BasePool := (.leaf ⟨((-3553, -4604, -760), (3196,
    -3097, 3820), (-3400, 1900, 4385)), 3, 1, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0440 : BasePool := (.node gPool2p13_pool13_part_0438
    gPool2p13_pool13_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0441 : BasePool := (.node gPool2p13_pool13_part_0437
    gPool2p13_pool13_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0442 : BasePool := (.node gPool2p13_pool13_part_0434
    gPool2p13_pool13_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0443 : BasePool := (.node gPool2p13_pool13_part_0427
    gPool2p13_pool13_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0444 : BasePool := (.node gPool2p13_pool13_part_0412
    gPool2p13_pool13_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0445 : BasePool := (.leaf ⟨((3689, 1360, 4352), (3248,
    3145,
    -3736),
    (-3200, 4760, 1225)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0446 : BasePool := (.leaf ⟨((1825, 4760, -2900), (-4664,
    2975, 1948), (3052,
    1700, 4711)), 3, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0447 : BasePool := (.node gPool2p13_pool13_part_0445
    gPool2p13_pool13_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0448 : BasePool := (.leaf ⟨((4697, 3460, -604), (1820,
    -1535, 5360), (3004,
    -4480, -2303)), 3, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0449 : BasePool := (.leaf ⟨((-2713, -3860, -3484), (2900,
    -4385, 2600), (-4316,
    -520, 3937)), 3, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0450 : BasePool := (.node gPool2p13_pool13_part_0448
    gPool2p13_pool13_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0451 : BasePool := (.node gPool2p13_pool13_part_0447
    gPool2p13_pool13_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0452 : BasePool := (.leaf ⟨((-5593, -1700, 476), (1220,
    -4865,
    -3040), (1276, -2800, 4993)), 3, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0453 : BasePool := (.leaf ⟨((-4009, 3160, 2888), (-88,
    3895,
    -4384),
    (-4280, -3040, -2615)), 3, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0454 : BasePool := (.node gPool2p13_pool13_part_0452
    gPool2p13_pool13_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0455 : BasePool := (.leaf ⟨((3041, -4100, 2888), (-388,
    3175, 4916),
    (-5000, -2740, 1375)), 3, 2, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0456 : BasePool := (.leaf ⟨((-4417, -140, -3856), (-3820,
    985, 4340), (544,
    5780, -833)), 3, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0457 : BasePool := (.node gPool2p13_pool13_part_0455
    gPool2p13_pool13_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0458 : BasePool := (.node gPool2p13_pool13_part_0454
    gPool2p13_pool13_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0459 : BasePool := (.node gPool2p13_pool13_part_0451
    gPool2p13_pool13_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0460 : BasePool := (.leaf ⟨((-3905, 560, -4340), (3136,
    4415,
    -2252), (3052, -3820, -3239)), 3, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0461 : BasePool := (.leaf ⟨((-4225, -740, -4000), (964,
    -5785, 52),
    (-3952, -620, 4289)), 3, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0462 : BasePool := (.node gPool2p13_pool13_part_0460
    gPool2p13_pool13_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0463 : BasePool := (.leaf ⟨((-2665, -2240, -4720), (3904,
    -4375,
    -128), (-3472, -3200, 3479)), 3, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0464 : BasePool := (.leaf ⟨((-5695, 1360, -340), (128,
    1921,
    5540),
    (1396, 5372, -1895)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0465 : BasePool := (.node gPool2p13_pool13_part_0463
    gPool2p13_pool13_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0466 : BasePool := (.node gPool2p13_pool13_part_0462
    gPool2p13_pool13_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0467 : BasePool := (.leaf ⟨((-5705, -1360, 40), (-848,
    3689,
    4480), (-1064, 4352, -3785)), 3, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0468 : BasePool := (.leaf ⟨((2471, 1972, 4940), (-980,
    -5185, 2560),
    (5228, -1904, -1855)), 3, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0469 : BasePool := (.node gPool2p13_pool13_part_0467
    gPool2p13_pool13_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0470 : BasePool := (.leaf ⟨((1313, 4216, 3860), (1816,
    -4063, 3820),
    (5420, 340, -2215)), 3, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0471 : BasePool := (.leaf ⟨((2585, 4420, -2860), (-1508,
    -2431, -5120),
    (-5044, 2992, 65)), 3, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0472 : BasePool := (.node gPool2p13_pool13_part_0470
    gPool2p13_pool13_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0473 : BasePool := (.node gPool2p13_pool13_part_0469
    gPool2p13_pool13_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0474 : BasePool := (.node gPool2p13_pool13_part_0466
    gPool2p13_pool13_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0475 : BasePool := (.node gPool2p13_pool13_part_0459
    gPool2p13_pool13_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0476 : BasePool := (.leaf ⟨((5087, -2516,
    -1480), (-2516, -5287, 340), (-1480, 340, -5665)), 3, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0477 : BasePool := (.leaf ⟨((5185, -2380, 1360),
    (1708, 5081, 2380), (-2144, -1708, 5185)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0478 : BasePool := (.node gPool2p13_pool13_part_0476
    gPool2p13_pool13_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0479 : BasePool := (.leaf ⟨((-4639, -248,
    -3580), (-3560, 1055, 4540), (452, 5764, -985)), 3, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0480 : BasePool := (.leaf ⟨((425, 3400, 4760),
    (-4088, -3241, 2680), (4184, -3512, 2135)), 3, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0481 : BasePool := (.node gPool2p13_pool13_part_0479
    gPool2p13_pool13_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0482 : BasePool := (.node gPool2p13_pool13_part_0478
    gPool2p13_pool13_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0483 : BasePool := (.leaf ⟨((2135,
    5320, -1240), (712, -1591, -5600), (-5416, 1888, -1225)), 3, 4, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0484 : BasePool := (.leaf ⟨((4951, 632,
    -3080), (-1720, -4265, -3640), (-2632, 3976, -3415)), 3, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0485 : BasePool := (.node gPool2p13_pool13_part_0483
    gPool2p13_pool13_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0486 : BasePool := (.leaf ⟨((3073,
    3836, -3200), (-1636, -2777, -4900), (-4720, 3460, -385)), 3, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0487 : BasePool := (.leaf ⟨((1759, 4088,
    3820), (280, 3935, -4340), (-5588, 1484, 985)), 3, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0488 : BasePool := (.node gPool2p13_pool13_part_0486
    gPool2p13_pool13_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0489 : BasePool := (.node gPool2p13_pool13_part_0485
    gPool2p13_pool13_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0490 : BasePool := (.node gPool2p13_pool13_part_0482
    gPool2p13_pool13_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0491 : BasePool := (.leaf ⟨((-5017, 2956, -700), (2156,
    4417, 3200), (2140, 2480, -4865)), 3, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0492 : BasePool := (.leaf ⟨((-5033, -2056, 2200), (-2744,
    1367, -5000), (1240, -5320, -2135)), 3, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0493 : BasePool := (.node gPool2p13_pool13_part_0491
    gPool2p13_pool13_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0494 : BasePool := (.leaf ⟨((4151, 2632, 3200), (3400,
    425,
    -4760), (-2368, 5224, -1225)), 3, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0495 : BasePool := (.leaf ⟨((1369, 1508, 5500), (5380,
    1535,
    -1760), (-1892, 5456, -1025)), 3, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0496 : BasePool := (.node gPool2p13_pool13_part_0494
    gPool2p13_pool13_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0497 : BasePool := (.node gPool2p13_pool13_part_0493
    gPool2p13_pool13_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0498 : BasePool := (.leaf ⟨((5287, 1484, -2060), (884,
    -5537, -1720), (-2380, 1240, -5215)), 3, 4, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0499 : BasePool := (.leaf ⟨((2945, -3332, 3824), (4060,
    4199, 532), (-3040, 2380, 4415)), 3, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0500 : BasePool := (.node gPool2p13_pool13_part_0498
    gPool2p13_pool13_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0501 : BasePool := (.leaf ⟨((-4415, 3392, -1844), (-80,
    -2881, -5108), (-3860, -3820, 2215)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0502 : BasePool := (.leaf ⟨((-3905, -3136, 3052), (-560,
    4415, 3820), (-4340, 2252, -3239)), 3, 5, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0503 : BasePool := (.node gPool2p13_pool13_part_0501
    gPool2p13_pool13_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0504 : BasePool := (.node gPool2p13_pool13_part_0500
    gPool2p13_pool13_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0505 : BasePool := (.node gPool2p13_pool13_part_0497
    gPool2p13_pool13_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0506 : BasePool := (.node gPool2p13_pool13_part_0490
    gPool2p13_pool13_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0507 : BasePool := (.node gPool2p13_pool13_part_0475
    gPool2p13_pool13_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0508 : BasePool := (.node gPool2p13_pool13_part_0444
    gPool2p13_pool13_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0509 : BasePool := (.node gPool2p13_pool13_part_0381
    gPool2p13_pool13_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p13_pool13_part_0510 : BasePool := (.node gPool2p13_pool13_part_0254
    gPool2p13_pool13_part_0509)

/-- Generated certificate root. -/
noncomputable def pool13 : BasePool := gPool2p13_pool13_part_0510

theorem pool13_ok : poolValid 17 23 dirs17 dirs23 pool13 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
