/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p49 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool49` for the quad geo pool3p49 case. -/
noncomputable abbrev gPool3p49_pool49_part_0000 : BasePool := (.leaf ⟨((145, 6670, 3190), (6050,
    1727,
    -3886), (-4250, 2686, -5423)), 1, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0001 : BasePool := (.leaf ⟨((-4495, 1682, -5626), (-1090,
    -7201,
    -1282), (-5770, 50, 4625)), 1, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0002 : BasePool := (.node gPool3p49_pool49_part_0000
    gPool3p49_pool49_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0003 : BasePool := (.leaf ⟨((5105, 2834, 4538), (-3170,
    6655,
    -590), (-4310, -1538, 5809)), 1, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0004 : BasePool := (.leaf ⟨((5215, -5198, -686), (-5230,
    -5089,
    -1198), (370, 1330, -7265)), 1, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0005 : BasePool := (.node gPool3p49_pool49_part_0003
    gPool3p49_pool49_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0006 : BasePool := (.node gPool3p49_pool49_part_0002
    gPool3p49_pool49_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0007 : BasePool := (.leaf ⟨((1825, 6862, -2066),
    (2350, 1441, 6862), (6770, -2350, -1825)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0008 : BasePool := (.leaf ⟨((-7135, 1814, 698), (230,
    3425, -6550), (-1930, -6298, -3361)), 1, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0009 : BasePool := (.node gPool3p49_pool49_part_0007
    gPool3p49_pool49_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0010 : BasePool := (.leaf ⟨((2975, -406, 6758),
    (-5270, 4495, 2590), (-4250, -5858, 1519)), 1, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0011 : BasePool := (.leaf ⟨((-7201, 782, -1490), (1630,
    1615, -7030), (-418, -7174, -1745)), 2, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0012 : BasePool := (.node gPool3p49_pool49_part_0010
    gPool3p49_pool49_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0013 : BasePool := (.node gPool3p49_pool49_part_0009
    gPool3p49_pool49_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0014 : BasePool := (.node gPool3p49_pool49_part_0006
    gPool3p49_pool49_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0015 : BasePool := (.leaf ⟨((5185,
    4930, -1870), (-2078, 4321, 5630), (4846, -3422, 4415)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0016 : BasePool := (.leaf ⟨((-7201, 1682,
    -50), (-1090, -4495, 5770), (1282, 5626, 4625)), 2, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0017 : BasePool := (.node gPool3p49_pool49_part_0015
    gPool3p49_pool49_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0018 : BasePool := (.leaf ⟨((1393, 5974,
    4130), (-1574, -3857, 6110), (7090, -2030, 545)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0019 : BasePool := (.leaf ⟨((-1711, 2030, -6902),
    (-3598, -6385, -986), (-6230, 3130, 2465)), 2, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0020 : BasePool := (.node gPool3p49_pool49_part_0018
    gPool3p49_pool49_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0021 : BasePool := (.node gPool3p49_pool49_part_0017
    gPool3p49_pool49_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0022 : BasePool := (.leaf ⟨((1297,
    -3170, 6554), (5150, 5105, 1450), (-5146, 4310, 3103)), 2, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0023 : BasePool := (.leaf ⟨((-881, 70,
    -7342), (-2842, 6815, 406), (6770, 2870, -785)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0024 : BasePool := (.node gPool3p49_pool49_part_0022
    gPool3p49_pool49_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0025 : BasePool := (.leaf ⟨((-7135, 230,
    1930), (1814, 3425, 6298), (-698, 6550, -3361)), 2, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0026 : BasePool := (.leaf ⟨((7009, -2270, 638),
    (-562, 335, 7366), (-2290, -7030, 145)), 2, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0027 : BasePool := (.node gPool3p49_pool49_part_0025
    gPool3p49_pool49_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0028 : BasePool := (.node gPool3p49_pool49_part_0024
    gPool3p49_pool49_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0029 : BasePool := (.node gPool3p49_pool49_part_0021
    gPool3p49_pool49_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0030 : BasePool := (.node gPool3p49_pool49_part_0014
    gPool3p49_pool49_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0031 : BasePool := (.leaf ⟨((3185, 230, 6670), (-4186,
    5825,
    1798), (-5198, -4550, 2639)), 2, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0032 : BasePool := (.leaf ⟨((6671,
    -2650, -1778), (-2822, -2975, -6154), (1490, 6230, -3695)), 2, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0033 : BasePool := (.node gPool3p49_pool49_part_0031
    gPool3p49_pool49_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0034 : BasePool := (.leaf ⟨((2129, 3950, 5878), (-3778,
    5825, -2546), (-5990, -2270, 3695)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0035 : BasePool := (.leaf ⟨((-6785, -2570, 1430), (-694,
    -2095, -7058), (2858, -6610, 1681)), 2, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0036 : BasePool := (.node gPool3p49_pool49_part_0034
    gPool3p49_pool49_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0037 : BasePool := (.node gPool3p49_pool49_part_0033
    gPool3p49_pool49_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0038 : BasePool := (.leaf ⟨((-4145, 4270, -4390), (-274,
    -5425, -5018), (-6118, -2650, 3199)), 2, 3, 11,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0039 : BasePool := (.leaf ⟨((-1247, -7250, -754), (-6830,
    895, 2690), (-2546, 1150, -6847)), 2, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0040 : BasePool := (.node gPool3p49_pool49_part_0038
    gPool3p49_pool49_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0041 : BasePool := (.leaf ⟨((-4927, 2690, -4814), (3470,
    -3505, -5510), (-4286, -5930, 1073)), 2, 3, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0042 : BasePool := (.leaf ⟨((6239, -3970, -2), (3298,
    5185,
    -4114), (2210, 3470, 6145)), 2, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0043 : BasePool := (.node gPool3p49_pool49_part_0041
    gPool3p49_pool49_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0044 : BasePool := (.node gPool3p49_pool49_part_0040
    gPool3p49_pool49_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0045 : BasePool := (.node gPool3p49_pool49_part_0037
    gPool3p49_pool49_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0046 : BasePool := (.leaf ⟨((-799, -6610, -3218), (782,
    -3295, 6574), (-7310, 370, 1055)),
    2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0047 : BasePool := (.leaf ⟨((-4097, -4454, 4250), (2746,
    3247, 6050), (-5510, 4930, -145)), 2, 4,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0048 : BasePool := (.node gPool3p49_pool49_part_0046
    gPool3p49_pool49_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0049 : BasePool := (.leaf ⟨((6511, 3502, 170), (-2350,
    4625,
    -5270), (-2602, 4586, 5185)), 2, 4,
    4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0050 : BasePool := (.leaf ⟨((-2015, -1430, -6970),
    (-6998,
    -911, 2210), (-1286, 7198, -1105)), 2, 4, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0051 : BasePool := (.node gPool3p49_pool49_part_0049
    gPool3p49_pool49_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0052 : BasePool := (.node gPool3p49_pool49_part_0048
    gPool3p49_pool49_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0053 : BasePool := (.leaf ⟨((5119, -842, 5270), (1370,
    7265,
    -170), (-5158, 1094, 5185)), 2,
    4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0054 : BasePool := (.leaf ⟨((5521, 1822, -4570), (-4030,
    5615, -2630), (2822, 4454, 5185)), 2, 4, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0055 : BasePool := (.node gPool3p49_pool49_part_0053
    gPool3p49_pool49_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0056 : BasePool := (.leaf ⟨((-6719, 2842, -1210), (2870,
    6815, 70), (1142, -406, -7295)), 2, 4, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0057 : BasePool := (.leaf ⟨((4913, 5066, -2210), (3866,
    -5263, -3470), (-3950, 1150, -6145)), 2, 4, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0058 : BasePool := (.node gPool3p49_pool49_part_0056
    gPool3p49_pool49_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0059 : BasePool := (.node gPool3p49_pool49_part_0055
    gPool3p49_pool49_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0060 : BasePool := (.node gPool3p49_pool49_part_0052
    gPool3p49_pool49_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0061 : BasePool := (.node gPool3p49_pool49_part_0045
    gPool3p49_pool49_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0062 : BasePool := (.node gPool3p49_pool49_part_0030
    gPool3p49_pool49_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0063 : BasePool := (.leaf ⟨((6385, 670, -3670), (2942,
    3569,
    5770),
    (2294, -6442, 2815)), 2, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0064 : BasePool := (.leaf ⟨((4463, 4466, 3850), (-4466,
    5713, -1450),
    (-3850, -1450, 6145)), 2, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0065 : BasePool := (.node gPool3p49_pool49_part_0063
    gPool3p49_pool49_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0066 : BasePool := (.leaf ⟨((-5345, -4046, 3122), (2030,
    2465,
    6670), (-4690, 5678, -671)), 2, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0067 : BasePool := (.leaf ⟨((3775, 6358, -106), (4250,
    -2431, 5542),
    (4730, -2890, -4895)), 2, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0068 : BasePool := (.node gPool3p49_pool49_part_0066
    gPool3p49_pool49_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0069 : BasePool := (.node gPool3p49_pool49_part_0065
    gPool3p49_pool49_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0070 : BasePool := (.leaf ⟨((7105, -986, -1798), (-1270,
    2975, -6650), (1610, 6698, 2689)), 2, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0071 : BasePool := (.leaf ⟨((-1055, -3218, -6574), (7310,
    -799,
    -782), (-370, -6610, 3295)), 2, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0072 : BasePool := (.node gPool3p49_pool49_part_0070
    gPool3p49_pool49_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0073 : BasePool := (.leaf ⟨((-7295, -1142, -406), (-1210,
    6719, 2842), (-70, 2870, -6815)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0074 : BasePool := (.leaf ⟨((-6545, 238, 3434), (2290,
    5809,
    3962), (-2570, 4570, -5215)), 2, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0075 : BasePool := (.node gPool3p49_pool49_part_0073
    gPool3p49_pool49_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0076 : BasePool := (.node gPool3p49_pool49_part_0072
    gPool3p49_pool49_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0077 : BasePool := (.node gPool3p49_pool49_part_0069
    gPool3p49_pool49_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0078 : BasePool := (.leaf ⟨((6145, -314,
    -4102), (-2470, 5615, -4130), (3290, 4802, 4561)), 2, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0079 : BasePool := (.leaf ⟨((-7135, 1814, -698),
    (230, 3425, 6550), (1930, 6298, -3361)), 2, 5, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0080 : BasePool := (.node gPool3p49_pool49_part_0078
    gPool3p49_pool49_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0081 : BasePool := (.leaf ⟨((-3535, -2806,
    -5858), (-6170, 3535, 2030), (2030, 5858, -4031)), 2, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0082 : BasePool := (.leaf ⟨((-7135, -1342,
    -1406), (-1870, 3281, 6358), (-530, 6490, -3505)), 2, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0083 : BasePool := (.node gPool3p49_pool49_part_0081
    gPool3p49_pool49_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0084 : BasePool := (.node gPool3p49_pool49_part_0080
    gPool3p49_pool49_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0085 : BasePool := (.leaf ⟨((-1055, -6110, -4030),
    (-6110,
    2977, -2914), (4030, 2914, -5473)), 2, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0086 : BasePool := (.leaf ⟨((-1745, -7166, -538), (-6770,
    1825, -2350), (2410, -62, -6991)), 2, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0087 : BasePool := (.node gPool3p49_pool49_part_0085
    gPool3p49_pool49_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0088 : BasePool := (.leaf ⟨((6305, -3298, 2014), (2210,
    6239, 3298), (-3170, -2210, 6305)), 2, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0089 : BasePool := (.leaf ⟨((-7295, -782, 926), (1010,
    -799,
    7282), (-670, 7310, 895)), 2, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0090 : BasePool := (.node gPool3p49_pool49_part_0088
    gPool3p49_pool49_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0091 : BasePool := (.node gPool3p49_pool49_part_0087
    gPool3p49_pool49_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0092 : BasePool := (.node gPool3p49_pool49_part_0084
    gPool3p49_pool49_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0093 : BasePool := (.node gPool3p49_pool49_part_0077
    gPool3p49_pool49_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0094 : BasePool := (.leaf ⟨((385, -3434, -6538), (470,
    6545,
    -3410), (7370, -238, 559)), 2, 6, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0095 : BasePool := (.leaf ⟨((-3295, -2206, -6242), (6530,
    65, -3470), (1090, -7058, 1919)), 2, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0096 : BasePool := (.node gPool3p49_pool49_part_0094
    gPool3p49_pool49_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0097 : BasePool := (.leaf ⟨((-1105, -4954, -5378), (-170,
    5455, -4990), (7310, -622, -929)), 2, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0098 : BasePool := (.leaf ⟨((7055, -1870, -1190), (-1870,
    -7153, 154), (-1190, 154, -7297)), 2, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0099 : BasePool := (.node gPool3p49_pool49_part_0097
    gPool3p49_pool49_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0100 : BasePool := (.node gPool3p49_pool49_part_0096
    gPool3p49_pool49_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0101 : BasePool := (.leaf ⟨((6545, -3010, -1670), (-1870,
    -97, -7154), (2890, 6754, -847)), 2, 6,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0102 : BasePool := (.leaf ⟨((-7201, -1490, 782), (418,
    1745,
    7174), (-1630, 7030, -1615)), 3, 2, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0103 : BasePool := (.node gPool3p49_pool49_part_0101
    gPool3p49_pool49_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0104 : BasePool := (.leaf ⟨((-2095, -2570, -6610), (694,
    6785, -2858), (7058, -1430, -1681)), 3, 2,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0105 : BasePool := (.leaf ⟨((4033, 5990, 1594), (4730,
    -1745, -5410), (-4006, 3970, -4783)), 3, 2, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0106 : BasePool := (.node gPool3p49_pool49_part_0104
    gPool3p49_pool49_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0107 : BasePool := (.node gPool3p49_pool49_part_0103
    gPool3p49_pool49_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0108 : BasePool := (.node gPool3p49_pool49_part_0100
    gPool3p49_pool49_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0109 : BasePool := (.leaf ⟨((1393, 4130, 5974), (7090,
    545,
    -2030), (-1574, 6110,
    -3857)), 3, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0110 : BasePool := (.leaf ⟨((-6463, -2210, 2834), (3250,
    -1105, 6550), (-1534, 6970,
    1937)), 3, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0111 : BasePool := (.node gPool3p49_pool49_part_0109
    gPool3p49_pool49_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0112 : BasePool := (.leaf ⟨((6511, 170, 3502), (-2602,
    5185,
    4586), (-2350, -5270,
    4625)), 3, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0113 : BasePool := (.leaf ⟨((-2015, -6970, -1430),
    (-1286,
    -1105, 7198), (-6998, 2210,
    -911)), 3, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0114 : BasePool := (.node gPool3p49_pool49_part_0112
    gPool3p49_pool49_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0115 : BasePool := (.node gPool3p49_pool49_part_0111
    gPool3p49_pool49_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0116 : BasePool := (.leaf ⟨((-6529, -590, 3422), (3422,
    145,
    6554), (-590,
    7370, 145)), 3, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0117 : BasePool := (.leaf ⟨((-6385, 3730, -70), (-1666,
    -2975, -6562), (-3338, -5650,
    3409)), 3, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0118 : BasePool := (.node gPool3p49_pool49_part_0116
    gPool3p49_pool49_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0119 : BasePool := (.leaf ⟨((4463, 3850, 4466), (-3850,
    6145, -1450), (-4466,
    -1450, 5713)), 3, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0120 : BasePool := (.leaf ⟨((7343, -50, -874), (290,
    7105,
    2030), (826, -2050,
    7057)), 3, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0121 : BasePool := (.node gPool3p49_pool49_part_0119
    gPool3p49_pool49_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0122 : BasePool := (.node gPool3p49_pool49_part_0118
    gPool3p49_pool49_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0123 : BasePool := (.node gPool3p49_pool49_part_0115
    gPool3p49_pool49_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0124 : BasePool := (.node gPool3p49_pool49_part_0108
    gPool3p49_pool49_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0125 : BasePool := (.node gPool3p49_pool49_part_0093
    gPool3p49_pool49_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0126 : BasePool := (.node gPool3p49_pool49_part_0062
    gPool3p49_pool49_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0127 : BasePool := (.leaf ⟨((4913, -2210,
    5066), (-3950, -6145, 1150), (3866, -3470, -5263)), 3, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0128 : BasePool := (.leaf ⟨((5999, 4318, 230),
    (2030, -2465, -6670), (-3818, 5474, -3185)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0129 : BasePool := (.node gPool3p49_pool49_part_0127
    gPool3p49_pool49_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0130 : BasePool := (.leaf ⟨((-7135, 1930, 230),
    (698, 3361, -6550), (-1814, -6298, -3425)), 3, 4, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0131 : BasePool := (.leaf ⟨((-6385, 3130, 2030),
    (-3178, -6671, 290), (1954, -622, 7105)), 3, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0132 : BasePool := (.node gPool3p49_pool49_part_0130
    gPool3p49_pool49_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0133 : BasePool := (.node gPool3p49_pool49_part_0129
    gPool3p49_pool49_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0134 : BasePool := (.leaf ⟨((7217, -1406,
    -790), (-94, -3983, 6230), (-1610, -6070, -3905)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0135 : BasePool := (.leaf ⟨((-7183, 994, -1450),
    (706, 7217, 1450), (1610, 1270, -7105)), 3, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0136 : BasePool := (.node gPool3p49_pool49_part_0134
    gPool3p49_pool49_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0137 : BasePool := (.leaf ⟨((6671, -1778, -2650),
    (1490, -3695, 6230), (-2822, -6154, -2975)), 3, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0138 : BasePool := (.leaf ⟨((-3535, -6170, 2030),
    (4838, -959, 5510), (-4334, 3962, 4495)), 3, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0139 : BasePool := (.node gPool3p49_pool49_part_0137
    gPool3p49_pool49_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0140 : BasePool := (.node gPool3p49_pool49_part_0136
    gPool3p49_pool49_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0141 : BasePool := (.node gPool3p49_pool49_part_0133
    gPool3p49_pool49_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0142 : BasePool := (.leaf ⟨((-1247, -754, -7250), (-2546,
    -6847, 1150), (-6830, 2690, 895)), 3, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0143 : BasePool := (.leaf ⟨((-6785, 1430, -2570), (-2858,
    -1681, 6610), (694, 7058, 2095)), 3, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0144 : BasePool := (.node gPool3p49_pool49_part_0142
    gPool3p49_pool49_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0145 : BasePool := (.leaf ⟨((-4927, -4814, 2690), (4286,
    -1073, 5930), (-3470, 5510, 3505)), 3, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0146 : BasePool := (.leaf ⟨((-5839, -3698, 2630), (4510,
    -4255, 4030), (-502, 4786, 5615)), 3, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0147 : BasePool := (.node gPool3p49_pool49_part_0145
    gPool3p49_pool49_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0148 : BasePool := (.node gPool3p49_pool49_part_0144
    gPool3p49_pool49_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0149 : BasePool := (.leaf ⟨((6481, -958, 3430), (370,
    7265,
    1330), (-3542, -994, 6415)), 3, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0150 : BasePool := (.leaf ⟨((6239, -2, -3970), (-2210,
    -6145, -3470), (-3298, 4114, -5185)), 3, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0151 : BasePool := (.node gPool3p49_pool49_part_0149
    gPool3p49_pool49_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0152 : BasePool := (.leaf ⟨((-799, -3218, -6610), (7310,
    -1055, -370), (-782, -6574, 3295)), 3, 4, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0153 : BasePool := (.leaf ⟨((6305, 2014, -3298), (-3170,
    6305, -2210), (2210, 3298, 6239)), 3, 5, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0154 : BasePool := (.node gPool3p49_pool49_part_0152
    gPool3p49_pool49_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0155 : BasePool := (.node gPool3p49_pool49_part_0151
    gPool3p49_pool49_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0156 : BasePool := (.node gPool3p49_pool49_part_0148
    gPool3p49_pool49_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0157 : BasePool := (.node gPool3p49_pool49_part_0141
    gPool3p49_pool49_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0158 : BasePool := (.leaf ⟨((4465, 446, 5878), (5570,
    2095,
    -4390), (-1930,
    7078, 929)), 3, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0159 : BasePool := (.leaf ⟨((3695, 502, 6386), (4090,
    5489,
    -2798), (-4930, 4930,
    2465)), 3, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0160 : BasePool := (.node gPool3p49_pool49_part_0158
    gPool3p49_pool49_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0161 : BasePool := (.leaf ⟨((4655, 5386, -2002), (5270,
    -2975, 4250), (2290, -4102,
    -5711)), 3, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0162 : BasePool := (.leaf ⟨((-3295, -6242, -2206), (1090,
    1919, -7058), (6530, -3470,
    65)), 3, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0163 : BasePool := (.node gPool3p49_pool49_part_0161
    gPool3p49_pool49_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0164 : BasePool := (.node gPool3p49_pool49_part_0160
    gPool3p49_pool49_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0165 : BasePool := (.leaf ⟨((6545, -1670, -3010), (2890,
    -847, 6754),
    (-1870, -7154, -97)), 3, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0166 : BasePool := (.leaf ⟨((-1105, -5378, -4954), (7310,
    -929, -622),
    (-170, -4990, 5455)), 3, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0167 : BasePool := (.node gPool3p49_pool49_part_0165
    gPool3p49_pool49_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0168 : BasePool := (.leaf ⟨((7055, -1190, -1870), (-1190,
    -7297,
    154), (-1870, 154, -7153)), 3, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0169 : BasePool := (.leaf ⟨((-5345, 3122, -4046), (-4690,
    -671, 5678),
    (2030, 6670, 2465)), 3, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0170 : BasePool := (.node gPool3p49_pool49_part_0168
    gPool3p49_pool49_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0171 : BasePool := (.node gPool3p49_pool49_part_0167
    gPool3p49_pool49_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0172 : BasePool := (.node gPool3p49_pool49_part_0164
    gPool3p49_pool49_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0173 : BasePool := (.leaf ⟨((7105, -1798, -986),
    (-1610, -2689, -6698), (1270, 6650, -2975)), 3, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0174 : BasePool := (.leaf ⟨((-5345, 2534, 4438), (-70,
    6385, -3730), (-5110, -2738, -4591)), 3, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0175 : BasePool := (.node gPool3p49_pool49_part_0173
    gPool3p49_pool49_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0176 : BasePool := (.leaf ⟨((-1055, -6574, -3218),
    (370, -3295, 6610), (-7310, 782, 799)), 3, 6, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0177 : BasePool := (.leaf ⟨((1745, 2410, 6770), (-7030,
    2017, 1094), (-1490, -6694, 2767)), 3, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0178 : BasePool := (.node gPool3p49_pool49_part_0176
    gPool3p49_pool49_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0179 : BasePool := (.node gPool3p49_pool49_part_0175
    gPool3p49_pool49_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0180 : BasePool := (.leaf ⟨((6145, -4102,
    -314), (3290, 4561, 4802), (-2470, -4130, 5615)), 3, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0181 : BasePool := (.leaf ⟨((-7135, -1406,
    -1342), (-530, -3505, 6490), (-1870, 6358, 3281)), 3, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0182 : BasePool := (.node gPool3p49_pool49_part_0180
    gPool3p49_pool49_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0183 : BasePool := (.leaf ⟨((-1055,
    -4030, -6110), (4030, -5473, 2914), (-6110, -2914, 2977)), 3, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0184 : BasePool := (.leaf ⟨((7265,
    -1286, -502), (1370, 6385, 3470), (-170, -3502, 6511)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0185 : BasePool := (.node gPool3p49_pool49_part_0183
    gPool3p49_pool49_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0186 : BasePool := (.node gPool3p49_pool49_part_0182
    gPool3p49_pool49_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0187 : BasePool := (.node gPool3p49_pool49_part_0179
    gPool3p49_pool49_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0188 : BasePool := (.node gPool3p49_pool49_part_0172
    gPool3p49_pool49_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0189 : BasePool := (.node gPool3p49_pool49_part_0157
    gPool3p49_pool49_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0190 : BasePool := (.leaf ⟨((-1055, -5626, -4682), (1370,
    4495, -5710), (7190, -1682, 401)),
    3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0191 : BasePool := (.leaf ⟨((-3535, -5858, -2806), (2030,
    -4031, 5858), (-6170, 2030, 3535)), 3, 6,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0192 : BasePool := (.node gPool3p49_pool49_part_0190
    gPool3p49_pool49_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0193 : BasePool := (.leaf ⟨((3263, 6634, -170), (-1066,
    337,
    -7310), (-6550, 3250, 1105)), 4, 1,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0194 : BasePool := (.leaf ⟨((5119, 842, 5270), (-1370,
    7265,
    170), (-5158, -1094, 5185)), 4, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0195 : BasePool := (.node gPool3p49_pool49_part_0193
    gPool3p49_pool49_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0196 : BasePool := (.node gPool3p49_pool49_part_0192
    gPool3p49_pool49_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0197 : BasePool := (.leaf ⟨((-2255, -6790, -1870),
    (-6182,
    2849, -2890), (3374, 682, -6545)), 4, 1,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0198 : BasePool := (.leaf ⟨((6913, -1666, 2030), (-434,
    4913, 5510), (-2590, -5270, 4495)), 4, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0199 : BasePool := (.node gPool3p49_pool49_part_0197
    gPool3p49_pool49_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0200 : BasePool := (.leaf ⟨((-7135, 1870, -530), (1342,
    3281, -6490), (-1406, -6358, -3505)), 4, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0201 : BasePool := (.leaf ⟨((-5423, 986, -4930), (2486,
    -5777, -3890), (-4370, -4510, 3905)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0202 : BasePool := (.node gPool3p49_pool49_part_0200
    gPool3p49_pool49_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0203 : BasePool := (.node gPool3p49_pool49_part_0199
    gPool3p49_pool49_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0204 : BasePool := (.node gPool3p49_pool49_part_0196
    gPool3p49_pool49_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0205 : BasePool := (.leaf ⟨((7343, 874, -50), (-826,
    7057,
    2050), (290, -2030, 7105)), 4, 1,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0206 : BasePool := (.leaf ⟨((4945, -4690, 2870), (-1442,
    -4831, -5410), (5306, 3058, -4145)), 4, 1, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0207 : BasePool := (.node gPool3p49_pool49_part_0205
    gPool3p49_pool49_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0208 : BasePool := (.leaf ⟨((7183, -706, 1610), (-994,
    -7217, 1270), (1450, -1450, -7105)), 4, 1,
    14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0209 : BasePool := (.leaf ⟨((3505, 2690, 5930), (4318,
    -6001, 170), (4874, 3382, -4415)), 4, 1, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0210 : BasePool := (.node gPool3p49_pool49_part_0208
    gPool3p49_pool49_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0211 : BasePool := (.node gPool3p49_pool49_part_0207
    gPool3p49_pool49_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0212 : BasePool := (.leaf ⟨((-6511, 2602, 2350), (170,
    5185,
    -5270), (-3502, -4586, -4625)),
    4, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0213 : BasePool := (.leaf ⟨((6913, 2030, -1666), (-2590,
    4495, -5270), (-434, 5510, 4913)), 4, 2,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0214 : BasePool := (.node gPool3p49_pool49_part_0212
    gPool3p49_pool49_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0215 : BasePool := (.leaf ⟨((3263, -170, 6634), (-6550,
    1105, 3250), (-1066, -7310, 337)), 4, 2,
    2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0216 : BasePool := (.leaf ⟨((5119, 5270, 842), (-5158,
    5185,
    -1094), (-1370, 170, 7265)), 4, 2, 2,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0217 : BasePool := (.node gPool3p49_pool49_part_0215
    gPool3p49_pool49_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0218 : BasePool := (.node gPool3p49_pool49_part_0214
    gPool3p49_pool49_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0219 : BasePool := (.node gPool3p49_pool49_part_0211
    gPool3p49_pool49_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0220 : BasePool := (.node gPool3p49_pool49_part_0204
    gPool3p49_pool49_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0221 : BasePool := (.leaf ⟨((-5423, -4930, 986), (-4370,
    3905, -4510),
    (2486, -3890, -5777)), 4, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0222 : BasePool := (.leaf ⟨((6433, -2650, -2506), (2330,
    6895, -1310), (2806,
    350, 6833)), 4, 2, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0223 : BasePool := (.node gPool3p49_pool49_part_0221
    gPool3p49_pool49_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0224 : BasePool := (.leaf ⟨((4945, 2870, -4690), (5306,
    -4145, 3058), (-1442,
    -5410, -4831)), 4, 2, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0225 : BasePool := (.leaf ⟨((7343, -50, 874), (290, 7105,
    -2030), (-826, 2050,
    7057)), 4, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0226 : BasePool := (.node gPool3p49_pool49_part_0224
    gPool3p49_pool49_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0227 : BasePool := (.node gPool3p49_pool49_part_0223
    gPool3p49_pool49_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0228 : BasePool := (.leaf ⟨((3505, 5930, 2690), (4874,
    -4415, 3382),
    (4318, 170, -6001)), 4, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0229 : BasePool := (.leaf ⟨((-6511, 2350, 2602), (-3502,
    -4625, -4586), (170,
    -5270, 5185)), 4, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0230 : BasePool := (.node gPool3p49_pool49_part_0228
    gPool3p49_pool49_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0231 : BasePool := (.leaf ⟨((-1711, -2030, -6902), (6398,
    2815, -2414),
    (3290, -6530, 1105)), 4, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0232 : BasePool := (.leaf ⟨((7393, 170, 26), (170, -7055,
    -2210), (-26, 2210,
    -7057)), 4, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0233 : BasePool := (.node gPool3p49_pool49_part_0231
    gPool3p49_pool49_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0234 : BasePool := (.node gPool3p49_pool49_part_0230
    gPool3p49_pool49_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0235 : BasePool := (.node gPool3p49_pool49_part_0227
    gPool3p49_pool49_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0236 : BasePool := (.leaf ⟨((6511, 1190, -3298), (-1798,
    7105,
    -986), (3010, 1670, 6545)), 4, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0237 : BasePool := (.leaf ⟨((2513, -1610, 6766), (5930,
    4255, -1190),
    (-3634, 5830, 2737)), 4, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0238 : BasePool := (.node gPool3p49_pool49_part_0236
    gPool3p49_pool49_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0239 : BasePool := (.leaf ⟨((3377, 3430, 5614), (-6230,
    3695, 1490),
    (-2114, -5410, 4577)), 4, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0240 : BasePool := (.leaf ⟨((-6767, -1450, 2606), (-2630,
    -145, -6910),
    (1406, -7250, -383)), 4, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0241 : BasePool := (.node gPool3p49_pool49_part_0239
    gPool3p49_pool49_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0242 : BasePool := (.node gPool3p49_pool49_part_0238
    gPool3p49_pool49_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0243 : BasePool := (.leaf ⟨((1969, 6530, 2858), (-6158,
    65,
    4094), (3590, -3470, 5455)), 4, 3, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0244 : BasePool := (.leaf ⟨((-2815, -2030, -6530), (526,
    -7105, 1982),
    (-6818, 290, 2849)), 4, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0245 : BasePool := (.node gPool3p49_pool49_part_0243
    gPool3p49_pool49_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0246 : BasePool := (.leaf ⟨((-4927, -3590, 4186), (-4250,
    -1105,
    -5950), (3514, -6370, -1327)), 4, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0247 : BasePool := (.leaf ⟨((4255, -5830, 1610), (6026,
    4255,
    -518), (-518, 1610, 7199)), 4, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0248 : BasePool := (.node gPool3p49_pool49_part_0246
    gPool3p49_pool49_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0249 : BasePool := (.node gPool3p49_pool49_part_0245
    gPool3p49_pool49_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0250 : BasePool := (.node gPool3p49_pool49_part_0242
    gPool3p49_pool49_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0251 : BasePool := (.node gPool3p49_pool49_part_0235
    gPool3p49_pool49_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0252 : BasePool := (.node gPool3p49_pool49_part_0220
    gPool3p49_pool49_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0253 : BasePool := (.node gPool3p49_pool49_part_0189
    gPool3p49_pool49_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0254 : BasePool := (.node gPool3p49_pool49_part_0126
    gPool3p49_pool49_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0255 : BasePool := (.leaf ⟨((-2305, -3470, -6110), (254,
    6385, -3722), (7022, -1370, -1871)), 4, 3, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0256 : BasePool := (.leaf ⟨((7055, -2030, -890), (-1666,
    -6815, 2338), (-1462, -2030, -6959)), 4, 3, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0257 : BasePool := (.node gPool3p49_pool49_part_0255
    gPool3p49_pool49_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0258 : BasePool := (.leaf ⟨((-1711, -6902, -2030), (3290,
    1105, -6530), (6398, -2414, 2815)), 4, 4,
    2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0259 : BasePool := (.leaf ⟨((2513, 6766, -1610), (3634,
    -2737, -5830), (-5930, 1190, -4255)), 4, 4, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0260 : BasePool := (.node gPool3p49_pool49_part_0258
    gPool3p49_pool49_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0261 : BasePool := (.node gPool3p49_pool49_part_0257
    gPool3p49_pool49_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0262 : BasePool := (.leaf ⟨((7393, 26, 170), (26, 7057,
    -2210), (-170, 2210, 7055)), 4, 4,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0263 : BasePool := (.leaf ⟨((3857, 5974, -2030), (1574,
    1393, 7090), (6110, -4130, -545)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0264 : BasePool := (.node gPool3p49_pool49_part_0262
    gPool3p49_pool49_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0265 : BasePool := (.leaf ⟨((1969, 2858, 6530), (-3590,
    -5455, 3470), (6158, -4094, -65)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0266 : BasePool := (.leaf ⟨((4255, 1610, -5830), (518,
    -7199, -1610), (-6026, 518, -4255)), 4, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0267 : BasePool := (.node gPool3p49_pool49_part_0265
    gPool3p49_pool49_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0268 : BasePool := (.node gPool3p49_pool49_part_0264
    gPool3p49_pool49_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0269 : BasePool := (.node gPool3p49_pool49_part_0261
    gPool3p49_pool49_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0270 : BasePool := (.leaf ⟨((-2305, -6110, -3470),
    (-7022,
    1871, 1370), (-254, 3722,
    -6385)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0271 : BasePool := (.leaf ⟨((-2815, -6530, -2030), (6818,
    -2849, -290), (-526, -1982,
    7105)), 4, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0272 : BasePool := (.node gPool3p49_pool49_part_0270
    gPool3p49_pool49_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0273 : BasePool := (.leaf ⟨((6239, -2, 3970), (-2210,
    -6145,
    3470), (3298, -4114,
    -5185)), 4, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0274 : BasePool := (.leaf ⟨((3695, 4930, 4090), (-2270,
    5423, -4486), (-5990, 986,
    4223)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0275 : BasePool := (.node gPool3p49_pool49_part_0273
    gPool3p49_pool49_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0276 : BasePool := (.node gPool3p49_pool49_part_0272
    gPool3p49_pool49_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0277 : BasePool := (.leaf ⟨((6655, -2890, 1430), (3190,
    5423, -3886), (470,
    4114, 6127)), 4, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0278 : BasePool := (.leaf ⟨((5455, -4930, -790), (4990,
    5423, 614), (170, -986,
    7327)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0279 : BasePool := (.node gPool3p49_pool49_part_0277
    gPool3p49_pool49_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0280 : BasePool := (.leaf ⟨((-2735, -6826, 782), (5770,
    -1825, 4250), (-3730, 2182,
    6001)), 4, 5, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0281 : BasePool := (.leaf ⟨((5345, 4690, -2030), (3010,
    -5263, -4234), (-4130, 2234,
    -5713)), 4, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0282 : BasePool := (.node gPool3p49_pool49_part_0280
    gPool3p49_pool49_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0283 : BasePool := (.node gPool3p49_pool49_part_0279
    gPool3p49_pool49_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0284 : BasePool := (.node gPool3p49_pool49_part_0276
    gPool3p49_pool49_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0285 : BasePool := (.node gPool3p49_pool49_part_0269
    gPool3p49_pool49_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0286 : BasePool := (.leaf ⟨((2975, 4102, 5386), (4250,
    -5711, 2002), (5270, 2290, -4655)), 4, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0287 : BasePool := (.leaf ⟨((1105, 7190, -1330), (4250,
    463,
    6034), (5950, -1666, -4063)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0288 : BasePool := (.node gPool3p49_pool49_part_0286
    gPool3p49_pool49_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0289 : BasePool := (.leaf ⟨((-7055, -1930, -1090), (170,
    -4097, 6154), (-2210, 5846, 3953)), 4, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0290 : BasePool := (.leaf ⟨((3905, 6070, -1610), (-6230,
    3983,
    -94), (790, 1406, 7217)), 4, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0291 : BasePool := (.node gPool3p49_pool49_part_0289
    gPool3p49_pool49_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0292 : BasePool := (.node gPool3p49_pool49_part_0288
    gPool3p49_pool49_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0293 : BasePool := (.leaf ⟨((4145, -2870, 5410), (-1450,
    5887, 4234), (-5950, -3434, 2737)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0294 : BasePool := (.leaf ⟨((5345, -2030, 4690), (-4130,
    -5713, 2234), (3010, -4234, -5263)), 4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0295 : BasePool := (.node gPool3p49_pool49_part_0293
    gPool3p49_pool49_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0296 : BasePool := (.leaf ⟨((2975, 5386, 4102), (5270,
    -4655, 2290), (4250, 2002, -5711)), 4, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0297 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6902,
    2465,
    986), (-986, -4930, 5423)), 4, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0298 : BasePool := (.node gPool3p49_pool49_part_0296
    gPool3p49_pool49_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0299 : BasePool := (.node gPool3p49_pool49_part_0295
    gPool3p49_pool49_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0300 : BasePool := (.node gPool3p49_pool49_part_0292
    gPool3p49_pool49_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0301 : BasePool := (.leaf ⟨((2465, -6670,
    -2030), (-4930, -145, -5510), (4930, 3190, -4495)), 2, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0302 : BasePool := (.leaf ⟨((3915, -348, 6264),
    (5220, -3915, -3480), (3480, 6264, -1827)), 0, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0303 : BasePool := (.node gPool3p49_pool49_part_0301
    gPool3p49_pool49_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0304 : BasePool := (.leaf ⟨((-435, -1044,
    -7308), (-5220, -5133, 1044), (-5220, 5220, -435)), 0, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0305 : BasePool := (.leaf ⟨((-435, 1044, 7308),
    (5220, -5133, 1044), (5220, 5220, -435)), 0, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0306 : BasePool := (.node gPool3p49_pool49_part_0304
    gPool3p49_pool49_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0307 : BasePool := (.node gPool3p49_pool49_part_0303
    gPool3p49_pool49_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0308 : BasePool := (.leaf ⟨((2465, -4930,
    -4930), (6970, 1615, 1870), (-170, -5270, 5185)), 1, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0309 : BasePool := (.leaf ⟨((-2805, -3060,
    -6120), (6732, -51, -3060), (1224, -6732, 2805)), 0, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0310 : BasePool := (.node gPool3p49_pool49_part_0308
    gPool3p49_pool49_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0311 : BasePool := (.leaf ⟨((7055, -1666,
    1462), (-2210, -4913, 5066), (-170, -5270, -5185)), 2, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0312 : BasePool := (.leaf ⟨((-6645, -180,
    -3240), (3060, -2805, -6120), (-1080, -6840, 2595)), 0, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0313 : BasePool := (.node gPool3p49_pool49_part_0311
    gPool3p49_pool49_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0314 : BasePool := (.node gPool3p49_pool49_part_0310
    gPool3p49_pool49_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0315 : BasePool := (.node gPool3p49_pool49_part_0307
    gPool3p49_pool49_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0316 : BasePool := (.node gPool3p49_pool49_part_0300
    gPool3p49_pool49_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0317 : BasePool := (.node gPool3p49_pool49_part_0285
    gPool3p49_pool49_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0318 : BasePool := (.leaf ⟨((833, 7106, 1870), (1870,
    1615,
    -6970), (-7106, 1258, -1615)), 2, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0319 : BasePool := (.leaf ⟨((7055, -170, 2210), (1462,
    -5185, -5066), (1666, 5270, -4913)), 3, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0320 : BasePool := (.node gPool3p49_pool49_part_0318
    gPool3p49_pool49_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0321 : BasePool := (.leaf ⟨((833, -1870, 7106), (7106,
    -1615, -1258), (1870, 6970, 1615)), 1, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0322 : BasePool := (.leaf ⟨((-2805, -2088, -6516), (6120,
    -3915, -1380), (-3060, -5916, 3213)), 0, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0323 : BasePool := (.node gPool3p49_pool49_part_0321
    gPool3p49_pool49_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0324 : BasePool := (.node gPool3p49_pool49_part_0320
    gPool3p49_pool49_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0325 : BasePool := (.leaf ⟨((-2805, 3060, 6120), (-5580,
    2805, -3960), (-3960, -6120, 1245)), 0, 0,
    3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0326 : BasePool := (.leaf ⟨((3915, -3480, -5220), (-1080,
    -6435, 3480), (-6180, -1080, -3915)), 0, 0, 11,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0327 : BasePool := (.node gPool3p49_pool49_part_0325
    gPool3p49_pool49_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0328 : BasePool := (.leaf ⟨((765, -4080, -6120), (-720,
    -6165, 4020), (-7320, 180, -1035)), 0, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0329 : BasePool := (.leaf ⟨((799, -7310, -782), (-5950,
    -1105, 4250), (-4318, 170, -6001)), 1, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0330 : BasePool := (.node gPool3p49_pool49_part_0328
    gPool3p49_pool49_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0331 : BasePool := (.node gPool3p49_pool49_part_0327
    gPool3p49_pool49_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0332 : BasePool := (.node gPool3p49_pool49_part_0324
    gPool3p49_pool49_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0333 : BasePool := (.leaf ⟨((799, -782, -7310), (-4318,
    -6001, 170), (-5950, 4250, -1105)),
    1, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0334 : BasePool := (.leaf ⟨((-335, -6230, 3970), (2270,
    3695, 5990), (-7030, 1490, 1745)), 1, 0, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0335 : BasePool := (.node gPool3p49_pool49_part_0333
    gPool3p49_pool49_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0336 : BasePool := (.leaf ⟨((-6385, -3670, 670), (-3730,
    6305, -1010), (-70, -1210, -7295)), 2, 0,
    9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0337 : BasePool := (.leaf ⟨((2805, -1224, -6732), (-3960,
    5643, -2676), (5580, 4620, 1485)), 0, 5, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0338 : BasePool := (.node gPool3p49_pool49_part_0336
    gPool3p49_pool49_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0339 : BasePool := (.node gPool3p49_pool49_part_0335
    gPool3p49_pool49_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0340 : BasePool := (.leaf ⟨((5355, 780, 5040), (5100,
    -819,
    -5292), (0, 7308, -1131)), 0, 5,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0341 : BasePool := (.leaf ⟨((5355, -4620, 2160), (-5100,
    -4851, 2268), (0, -3132, -6699)), 0, 6, 17,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0342 : BasePool := (.node gPool3p49_pool49_part_0340
    gPool3p49_pool49_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0343 : BasePool := (.leaf ⟨((-405, 5760, 4620), (6720,
    2205,
    -2160), (-3060, 4080, -5355)), 0, 0,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0344 : BasePool := (.leaf ⟨((2095, 6610, -2570), (-4790,
    3295, 4570), (5230, 370, 5215)), 1, 0, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0345 : BasePool := (.node gPool3p49_pool49_part_0343
    gPool3p49_pool49_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0346 : BasePool := (.node gPool3p49_pool49_part_0342
    gPool3p49_pool49_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0347 : BasePool := (.node gPool3p49_pool49_part_0339
    gPool3p49_pool49_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0348 : BasePool := (.node gPool3p49_pool49_part_0332
    gPool3p49_pool49_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0349 : BasePool := (.leaf ⟨((4655, -3430, -4610), (-1330,
    -6415, 3430),
    (-5590, -1330, -4655)), 2, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0350 : BasePool := (.leaf ⟨((5375, 1850, -4730), (4270,
    -5375, 2750),
    (-2750, -4730, -4975)), 2, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0351 : BasePool := (.node gPool3p49_pool49_part_0349
    gPool3p49_pool49_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0352 : BasePool := (.leaf ⟨((2095, -6970, -1310), (6830,
    1615,
    2330), (-1910, -1870, 6895)), 3, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0353 : BasePool := (.leaf ⟨((5375, -4730, 1850), (-2750,
    -4975,
    -4730), (4270, 2750, -5375)), 3, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0354 : BasePool := (.node gPool3p49_pool49_part_0352
    gPool3p49_pool49_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0355 : BasePool := (.node gPool3p49_pool49_part_0351
    gPool3p49_pool49_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0356 : BasePool := (.leaf ⟨((-405, -7380, 240),
    (-7308, 435, 1044), (-1056, -180, -7317)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0357 : BasePool := (.leaf ⟨((4365, -3780, -4620), (-252,
    -5835, 4536), (-5964, -2520, -3573)), 0, 3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0358 : BasePool := (.node gPool3p49_pool49_part_0356
    gPool3p49_pool49_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0359 : BasePool := (.leaf ⟨((1269, -6840, 2508),
    (-6840, -1995, -1980), (2508, -1980, -6669)), 0, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0360 : BasePool := (.leaf ⟨((4275, 6012, 516),
    (1980, -1995, 6840), (5700, -3816, -2763)), 0, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0361 : BasePool := (.node gPool3p49_pool49_part_0359
    gPool3p49_pool49_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0362 : BasePool := (.node gPool3p49_pool49_part_0358
    gPool3p49_pool49_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0363 : BasePool := (.node gPool3p49_pool49_part_0355
    gPool3p49_pool49_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0364 : BasePool := (.leaf ⟨((-3555, 6288, 1584), (4080,
    765,
    6120), (5040, 3816, -3837)), 0, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0365 : BasePool := (.leaf ⟨((-3555, 1584, 6288), (-5040,
    3837, -3816), (-4080, -6120, -765)), 0, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0366 : BasePool := (.node gPool3p49_pool49_part_0364
    gPool3p49_pool49_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0367 : BasePool := (.leaf ⟨((3313, 6610, -134), (-6530,
    3295, 1090), (1034, -370, 7313)), 1, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0368 : BasePool := (.leaf ⟨((3313, -134, 6610), (1034,
    7313,
    -370), (-6530, 1090, 3295)), 1, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0369 : BasePool := (.node gPool3p49_pool49_part_0367
    gPool3p49_pool49_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0370 : BasePool := (.node gPool3p49_pool49_part_0366
    gPool3p49_pool49_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0371 : BasePool := (.leaf ⟨((6785, 134, -2938), (1430,
    6305,
    3590), (2570, -3862, 5759)), 1, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0372 : BasePool := (.leaf ⟨((1105, 6550, 3250), (-6970,
    1937, -1534), (-2210, -2834, 6463)), 1, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0373 : BasePool := (.node gPool3p49_pool49_part_0371
    gPool3p49_pool49_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0374 : BasePool := (.leaf ⟨((-1615, -6862, 2234), (-1870,
    2609, 6662), (-6970, 890, -2305)), 1, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0375 : BasePool := (.leaf ⟨((1105, 3250, 6550), (-2210,
    6463, -2834), (-6970, -1534, 1937)), 1, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0376 : BasePool := (.node gPool3p49_pool49_part_0374
    gPool3p49_pool49_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0377 : BasePool := (.node gPool3p49_pool49_part_0373
    gPool3p49_pool49_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0378 : BasePool := (.node gPool3p49_pool49_part_0370
    gPool3p49_pool49_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0379 : BasePool := (.node gPool3p49_pool49_part_0363
    gPool3p49_pool49_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0380 : BasePool := (.node gPool3p49_pool49_part_0348
    gPool3p49_pool49_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0381 : BasePool := (.node gPool3p49_pool49_part_0317
    gPool3p49_pool49_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0382 : BasePool := (.leaf ⟨((-1615, 2234, -6862), (-6970,
    -2305, 890),
    (-1870, 6662, 2609)), 1, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0383 : BasePool := (.leaf ⟨((6673, 2470, -2014), (-2470,
    1055, -6890),
    (-2014, 6890, 1777)), 2, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0384 : BasePool := (.node gPool3p49_pool49_part_0382
    gPool3p49_pool49_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0385 : BasePool := (.leaf ⟨((1841, 50, 7162), (-6562,
    2975,
    1666),
    (-2870, -6770, 785)), 2, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0386 : BasePool := (.leaf ⟨((1055, 1370, -7190), (-5626,
    -4495, -1682),
    (-4682, 5710, 401)), 2, 3, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0387 : BasePool := (.node gPool3p49_pool49_part_0385
    gPool3p49_pool49_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0388 : BasePool := (.node gPool3p49_pool49_part_0384
    gPool3p49_pool49_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0389 : BasePool := (.leaf ⟨((-5185, 170, -5270), (-1094,
    -7265, 842), (-5158, 1370, 5119)), 2, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0390 : BasePool := (.leaf ⟨((1393, -1574, -7090), (-5974,
    3857,
    -2030), (4130, 6110, -545)), 2, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0391 : BasePool := (.node gPool3p49_pool49_part_0389
    gPool3p49_pool49_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0392 : BasePool := (.leaf ⟨((-4145, 2410, 5630), (-5542,
    -4369, -2210), (2606, -5458, 4255)), 2, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0393 : BasePool := (.leaf ⟨((-2543, -4226, 5510), (3026,
    4607,
    4930), (-6250, 3950, 145)), 2, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0394 : BasePool := (.node gPool3p49_pool49_part_0392
    gPool3p49_pool49_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0395 : BasePool := (.node gPool3p49_pool49_part_0391
    gPool3p49_pool49_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0396 : BasePool := (.node gPool3p49_pool49_part_0388
    gPool3p49_pool49_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0397 : BasePool := (.leaf ⟨((-895, -1150,
    -7250), (-2690, 6847, -754), (6830, 2546, -1247)), 2, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0398 : BasePool := (.leaf ⟨((1135, -6974,
    -2182), (5570, 2255, -4310), (4730, -982, 5599)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0399 : BasePool := (.node gPool3p49_pool49_part_0397
    gPool3p49_pool49_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0400 : BasePool := (.leaf ⟨((1343, 6970,
    -2074), (-6890, 545, -2630), (-2326, 2410, 6593)), 3, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0401 : BasePool := (.leaf ⟨((-1217, 2030, 7006),
    (50, 7105, -2050), (-7294, -290, -1183)), 3, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0402 : BasePool := (.node gPool3p49_pool49_part_0400
    gPool3p49_pool49_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0403 : BasePool := (.node gPool3p49_pool49_part_0399
    gPool3p49_pool49_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0404 : BasePool := (.leaf ⟨((385, 470,
    -7370), (-7238, -1441, -470), (-1466, 7238, 385)), 3, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0405 : BasePool := (.leaf ⟨((1841, 7162, 50),
    (-2870, 785, -6770), (-6562, 1666, 2975)), 3, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0406 : BasePool := (.node gPool3p49_pool49_part_0404
    gPool3p49_pool49_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0407 : BasePool := (.leaf ⟨((-5185, -5270,
    170), (5158, -5119, -1370), (1094, -842, 7265)), 3, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0408 : BasePool := (.leaf ⟨((-895, -7250, -1150),
    (6830, -1247, 2546), (-2690, -754, 6847)), 3, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0409 : BasePool := (.node gPool3p49_pool49_part_0407
    gPool3p49_pool49_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0410 : BasePool := (.node gPool3p49_pool49_part_0406
    gPool3p49_pool49_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0411 : BasePool := (.node gPool3p49_pool49_part_0403
    gPool3p49_pool49_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0412 : BasePool := (.node gPool3p49_pool49_part_0396
    gPool3p49_pool49_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0413 : BasePool := (.leaf ⟨((-1105, 5950, 4250), (5230,
    3647, -3746), (-5110, 2446, -4753)), 3, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0414 : BasePool := (.leaf ⟨((-2255, 1010, -6970), (-5570,
    4223, 2414), (4310, 5986, -527)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0415 : BasePool := (.node gPool3p49_pool49_part_0413
    gPool3p49_pool49_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0416 : BasePool := (.leaf ⟨((7055, 1462, 1666), (-1190,
    -2191, 6962), (1870, -6910, -1855)), 4, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0417 : BasePool := (.leaf ⟨((-5215, 2842, -4406), (-2570,
    4031, 5642), (4570, 5510, -1855)), 4, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0418 : BasePool := (.node gPool3p49_pool49_part_0416
    gPool3p49_pool49_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0419 : BasePool := (.node gPool3p49_pool49_part_0415
    gPool3p49_pool49_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0420 : BasePool := (.leaf ⟨((3915, 348, -6264), (-5220,
    -3915, -3480), (-3480, 6264, -1827)), 0, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0421 : BasePool := (.leaf ⟨((2975, -238, -6766), (-3230,
    -6545, -1190), (-5950, 3434, -2737)), 1, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0422 : BasePool := (.node gPool3p49_pool49_part_0420
    gPool3p49_pool49_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0423 : BasePool := (.leaf ⟨((2805, -6840, -180), (6120,
    2595, -3240), (3060, 1080, 6645)), 0, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0424 : BasePool := (.leaf ⟨((-7055, 1090, 1930), (-1190,
    -7295, -230), (1870, -530, 7135)), 1, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0425 : BasePool := (.node gPool3p49_pool49_part_0423
    gPool3p49_pool49_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0426 : BasePool := (.node gPool3p49_pool49_part_0422
    gPool3p49_pool49_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0427 : BasePool := (.node gPool3p49_pool49_part_0419
    gPool3p49_pool49_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0428 : BasePool := (.leaf ⟨((-7055, 170, -2210), (2030,
    -2465, -6670), (-890, -6970, 2305)),
    3, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0429 : BasePool := (.leaf ⟨((-5345, 4970, 1190), (4130,
    5215, -3230), (-3010, -1670, -6545)), 4, 0,
    4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0430 : BasePool := (.node gPool3p49_pool49_part_0428
    gPool3p49_pool49_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0431 : BasePool := (.leaf ⟨((5355, -780, -5040), (-5100,
    -819, -5292), (0, 7308, -1131)), 0, 5,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0432 : BasePool := (.leaf ⟨((1855, -5642, -4406), (5510,
    4031, -2842), (4570, -2570, 5215)), 1, 5, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0433 : BasePool := (.node gPool3p49_pool49_part_0431
    gPool3p49_pool49_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0434 : BasePool := (.node gPool3p49_pool49_part_0430
    gPool3p49_pool49_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0435 : BasePool := (.leaf ⟨((-2975, 3394, -5858), (3230,
    6335, 2030), (5950, -1742, -4031)),
    1, 5, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0436 : BasePool := (.leaf ⟨((1855, -4406, -5642), (4570,
    5215, -2570), (5510, -2842, 4031)), 1, 6,
    15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0437 : BasePool := (.node gPool3p49_pool49_part_0435
    gPool3p49_pool49_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0438 : BasePool := (.leaf ⟨((4705, -4730, -3190), (-3190,
    1247, -6554), (4730, 5546, -1247)), 2,
    5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0439 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 4437,
    -5916),
    (0, -5916, -4437)), 0, 6, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0440 : BasePool := (.node gPool3p49_pool49_part_0438
    gPool3p49_pool49_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0441 : BasePool := (.node gPool3p49_pool49_part_0437
    gPool3p49_pool49_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0442 : BasePool := (.node gPool3p49_pool49_part_0434
    gPool3p49_pool49_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0443 : BasePool := (.node gPool3p49_pool49_part_0427
    gPool3p49_pool49_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0444 : BasePool := (.node gPool3p49_pool49_part_0412
    gPool3p49_pool49_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0445 : BasePool := (.leaf ⟨((-3915, -3480, 5220), (6264,
    -1827, 3480), (-348,
    6264, 3915)), 0, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0446 : BasePool := (.leaf ⟨((1035, 180, 7320), (7308,
    435,
    -1044), (-456, 7380,
    -117)), 0, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0447 : BasePool := (.node gPool3p49_pool49_part_0445
    gPool3p49_pool49_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0448 : BasePool := (.leaf ⟨((5355, -4620, 2160), (-1428,
    -4365, -5796), (4896,
    3780, -4053)), 0, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0449 : BasePool := (.leaf ⟨((5355, -5040, 780), (-4896,
    -5397, -1260), (1428, 396,
    -7245)), 0, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0450 : BasePool := (.node gPool3p49_pool49_part_0448
    gPool3p49_pool49_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0451 : BasePool := (.node gPool3p49_pool49_part_0447
    gPool3p49_pool49_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0452 : BasePool := (.leaf ⟨((-1025, -6230, 3850), (-6986,
    -335, -2402),
    (2198, -3970, -5839)), 1, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0453 : BasePool := (.leaf ⟨((-5185, -670, -5230), (3298,
    5311, -3950),
    (4114, -5102, -3425)), 1, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0454 : BasePool := (.node gPool3p49_pool49_part_0452
    gPool3p49_pool49_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0455 : BasePool := (.leaf ⟨((929, -4390, 5878), (7078,
    2095,
    446),
    (-1930, 5570, 4465)), 2, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0456 : BasePool := (.leaf ⟨((929, 5878, -4390), (1930,
    -4465, -5570), (-7078,
    -446, -2095)), 3, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0457 : BasePool := (.node gPool3p49_pool49_part_0455
    gPool3p49_pool49_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0458 : BasePool := (.node gPool3p49_pool49_part_0454
    gPool3p49_pool49_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0459 : BasePool := (.node gPool3p49_pool49_part_0451
    gPool3p49_pool49_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0460 : BasePool := (.leaf ⟨((-1777, -1930, -6914), (5350,
    -5105, 50), (-4786, -4990, 2623)), 2, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0461 : BasePool := (.leaf ⟨((4945, -2030, 5110), (2870,
    6815,
    -70), (-4690, 2030, 5345)), 1, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0462 : BasePool := (.node gPool3p49_pool49_part_0460
    gPool3p49_pool49_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0463 : BasePool := (.leaf ⟨((4895, -5350, 1450), (-5150,
    -5105,
    -1450), (2050, -50, -7105)), 2, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0464 : BasePool := (.leaf ⟨((3505, 3130, -5710), (3470,
    -6385, -1370),
    (-5510, -2030, -4495)), 2, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0465 : BasePool := (.node gPool3p49_pool49_part_0463
    gPool3p49_pool49_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0466 : BasePool := (.node gPool3p49_pool49_part_0462
    gPool3p49_pool49_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0467 : BasePool := (.leaf ⟨((-6545, 1870, -2890), (3010,
    97,
    -6754), (-1670, -7154, -847)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0468 : BasePool := (.leaf ⟨((-2975, -6698, 986), (6650,
    -2689, 1798),
    (-1270, 1610, 7105)), 2, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0469 : BasePool := (.node gPool3p49_pool49_part_0467
    gPool3p49_pool49_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0470 : BasePool := (.leaf ⟨((-1777, -6914, -1930), (4786,
    -2623,
    4990), (-5350, -50, 5105)), 3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0471 : BasePool := (.leaf ⟨((2465, -6670, 2030), (6902,
    2639, 290),
    (-986, 1798, 7105)), 1, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0472 : BasePool := (.node gPool3p49_pool49_part_0470
    gPool3p49_pool49_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0473 : BasePool := (.node gPool3p49_pool49_part_0469
    gPool3p49_pool49_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0474 : BasePool := (.node gPool3p49_pool49_part_0466
    gPool3p49_pool49_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0475 : BasePool := (.node gPool3p49_pool49_part_0459
    gPool3p49_pool49_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0476 : BasePool := (.leaf ⟨((4495, -5510,
    2030), (5858, 4031, -2030), (406, 2842, 6815)), 2, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0477 : BasePool := (.leaf ⟨((-4607, 4930, 3026),
    (-5474, -2465, -4318), (-1870, -4930, 5185)), 2, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0478 : BasePool := (.node gPool3p49_pool49_part_0476
    gPool3p49_pool49_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0479 : BasePool := (.leaf ⟨((-4607, 3026,
    4930), (1870, -5185, 4930), (5474, 4318, 2465)), 3, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0480 : BasePool := (.leaf ⟨((-6001, 4318, 170),
    (782, 799, 7310), (4250, 5950, -1105)), 3, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0481 : BasePool := (.node gPool3p49_pool49_part_0479
    gPool3p49_pool49_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0482 : BasePool := (.node gPool3p49_pool49_part_0478
    gPool3p49_pool49_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0483 : BasePool := (.leaf ⟨((3915, 3480,
    -5220), (-6120, 765, -4080), (-1380, 6480, 3285)), 0, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0484 : BasePool := (.leaf ⟨((5423, 4930, 986),
    (-2686, 1615, 6698), (4250, -5270, 2975)), 3, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0485 : BasePool := (.node gPool3p49_pool49_part_0483
    gPool3p49_pool49_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0486 : BasePool := (.leaf ⟨((-4913, 1666, 5270),
    (2210, 7055, -170), (-5066, 1462, -5185)), 2, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0487 : BasePool := (.leaf ⟨((-3295, -6610, 370), (-4790,
    2095, -5230), (4570, -2570, -5215)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0488 : BasePool := (.node gPool3p49_pool49_part_0486
    gPool3p49_pool49_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0489 : BasePool := (.node gPool3p49_pool49_part_0485
    gPool3p49_pool49_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0490 : BasePool := (.node gPool3p49_pool49_part_0482
    gPool3p49_pool49_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0491 : BasePool := (.leaf ⟨((4945,
    2030, -5110), (-2870, 6815, -70), (4690, 2030, 5345)), 4, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0492 : BasePool := (.leaf ⟨((6315, -3780,
    -720), (-1692, -1485, -7044), (3456, 6180, -2133)), 0, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0493 : BasePool := (.node gPool3p49_pool49_part_0491
    gPool3p49_pool49_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0494 : BasePool := (.leaf ⟨((-3905,
    6070, -1610), (4370, 1265, -5830), (-4510, -4030, -4255)), 1, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0495 : BasePool := (.leaf ⟨((5185,
    -2330, 4730), (4930, 4495, -3190), (-1870, 5390, 4705)), 2, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0496 : BasePool := (.node gPool3p49_pool49_part_0494
    gPool3p49_pool49_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0497 : BasePool := (.node gPool3p49_pool49_part_0493
    gPool3p49_pool49_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0498 : BasePool := (.leaf ⟨((5185, 4730, -2330), (-1870,
    4705, 5390), (4930, -3190, 4495)), 3, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0499 : BasePool := (.leaf ⟨((6545, 2890, 1870), (2290,
    -6655, 2270), (2570, -1430, -6785)), 4, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0500 : BasePool := (.node gPool3p49_pool49_part_0498
    gPool3p49_pool49_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0501 : BasePool := (.leaf ⟨((-117, -456, 7380), (7320,
    1035,
    180), (-1044, 7308, 435)), 0, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0502 : BasePool := (.leaf ⟨((-6219,
    3108, -2520), (3108, 819, -6660), (-2520, -6660, -1995)), 0, 1, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0503 : BasePool := (.node gPool3p49_pool49_part_0501
    gPool3p49_pool49_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0504 : BasePool := (.node gPool3p49_pool49_part_0500
    gPool3p49_pool49_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0505 : BasePool := (.node gPool3p49_pool49_part_0497
    gPool3p49_pool49_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0506 : BasePool := (.node gPool3p49_pool49_part_0490
    gPool3p49_pool49_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0507 : BasePool := (.node gPool3p49_pool49_part_0475
    gPool3p49_pool49_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0508 : BasePool := (.node gPool3p49_pool49_part_0444
    gPool3p49_pool49_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0509 : BasePool := (.node gPool3p49_pool49_part_0381
    gPool3p49_pool49_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p49_pool49_part_0510 : BasePool := (.node gPool3p49_pool49_part_0254
    gPool3p49_pool49_part_0509)

/-- Generated certificate root. -/
noncomputable def pool49 : BasePool := gPool3p49_pool49_part_0510

theorem pool49_ok : poolValid 17 29 dirs17 dirs29 pool49 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
