/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p66 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool66` for the quad geo pool3p66 case. -/
noncomputable abbrev gPool3p66_pool66_part_0000 : BasePool := (.leaf ⟨((5423, -4370, 2486), (-4930,
    -3905, 3890), (-986, -4510, -5777)), 3, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0001 : BasePool := (.leaf ⟨((2975, 1666, -6562), (-6770,
    785,
    -2870), (50, 7162, 1841)), 3, 5, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0002 : BasePool := (.node gPool3p66_pool66_part_0000
    gPool3p66_pool66_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0003 : BasePool := (.leaf ⟨((-3745, 3970, -4990), (290,
    5887,
    4466), (6370, 2066, -3137)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0004 : BasePool := (.leaf ⟨((5185, -1462, -5066), (-2330,
    -7009, -362),
    (-4730, 1850, -5375)), 3, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0005 : BasePool := (.node gPool3p66_pool66_part_0003
    gPool3p66_pool66_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0006 : BasePool := (.node gPool3p66_pool66_part_0002
    gPool3p66_pool66_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0007 : BasePool := (.leaf ⟨((3905, -986, -6202), (-6070,
    -2465, -3430), (-1610, 6902, -2111)), 3, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0008 : BasePool := (.leaf ⟨((-5215, 4318, -2974), (4130,
    799,
    -6082), (-3230, -5950, -2975)), 3, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0009 : BasePool := (.node gPool3p66_pool66_part_0007
    gPool3p66_pool66_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0010 : BasePool := (.leaf ⟨((895, 6830, -2690), (7250,
    -1247, -754), (-1150, -2546, -6847)), 3, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0011 : BasePool := (.leaf ⟨((-2305, -254, 7022), (3470,
    6385,
    1370), (-6110, 3722, -1871)), 3, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0012 : BasePool := (.node gPool3p66_pool66_part_0010
    gPool3p66_pool66_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0013 : BasePool := (.node gPool3p66_pool66_part_0009
    gPool3p66_pool66_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0014 : BasePool := (.node gPool3p66_pool66_part_0006
    gPool3p66_pool66_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0015 : BasePool := (.leaf ⟨((-895, -6638,
    3134), (2690, 2641, 6362), (-6830, 1910, 2095)), 3, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0016 : BasePool := (.leaf ⟨((-2095, -3134, 6362),
    (-6830, -895, -2690), (1910, -6638, -2641)), 3, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0017 : BasePool := (.node gPool3p66_pool66_part_0015
    gPool3p66_pool66_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0018 : BasePool := (.leaf ⟨((3905, 154,
    6278), (-6230, 1025, 3850), (-790, -7322, 671)), 3, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0019 : BasePool := (.leaf ⟨((-335, 2402, -6986),
    (3970, -5839, -2198), (-6230, -3850, -1025)), 3, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0020 : BasePool := (.node gPool3p66_pool66_part_0018
    gPool3p66_pool66_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0021 : BasePool := (.node gPool3p66_pool66_part_0017
    gPool3p66_pool66_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0022 : BasePool := (.leaf ⟨((1745,
    2134, -6862), (-4730, -4975, -2750), (-5410, 5038, 191)), 3, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0023 : BasePool := (.leaf ⟨((5215, 2114,
    4798), (5230, -2575, -4550), (370, 6602, -3311)), 3, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0024 : BasePool := (.node gPool3p66_pool66_part_0022
    gPool3p66_pool66_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0025 : BasePool := (.leaf ⟨((-145,
    -2630, -6910), (-1450, -6767, 2606), (-7250, 1406, -383)), 3, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0026 : BasePool := (.leaf ⟨((-4159,
    238, -6110), (5650, 2975, -3730), (2338, -6766, -1855)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0027 : BasePool := (.node gPool3p66_pool66_part_0025
    gPool3p66_pool66_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0028 : BasePool := (.node gPool3p66_pool66_part_0024
    gPool3p66_pool66_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0029 : BasePool := (.node gPool3p66_pool66_part_0021
    gPool3p66_pool66_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0030 : BasePool := (.node gPool3p66_pool66_part_0014
    gPool3p66_pool66_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0031 : BasePool := (.leaf ⟨((-6785, 2270, -1870), (1198,
    -2161, -6970), (-2686, -6698, 1615)), 4,
    1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0032 : BasePool := (.leaf ⟨((-1681, -2858, 6610), (1430,
    -6785, -2570), (7058, 694, 2095)), 4, 1, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0033 : BasePool := (.node gPool3p66_pool66_part_0031
    gPool3p66_pool66_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0034 : BasePool := (.leaf ⟨((-2737, 3634, 5830), (6766,
    2513, 1610), (-1190, 5930, -4255)), 4, 1,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0035 : BasePool := (.leaf ⟨((2431, -5542, 4250), (-2890,
    -4895, -4730), (6358, -106, -3775)), 4, 1, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0036 : BasePool := (.node gPool3p66_pool66_part_0034
    gPool3p66_pool66_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0037 : BasePool := (.node gPool3p66_pool66_part_0033
    gPool3p66_pool66_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0038 : BasePool := (.leaf ⟨((145, -4930, 5510), (-7106,
    -1615, -1258), (2042, -5270,
    -4769)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0039 : BasePool := (.leaf ⟨((-4625, 5270, -2350), (4646,
    1615, -5522), (-3422, -4930,
    -4321)), 4, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0040 : BasePool := (.node gPool3p66_pool66_part_0038
    gPool3p66_pool66_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0041 : BasePool := (.leaf ⟨((2977, 6110, -2914), (6110,
    -1055, 4030), (2914,
    -4030, -5473)), 4, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0042 : BasePool := (.leaf ⟨((-4655, -1330, -5590), (5746,
    -1105, -4522), (-22,
    -7190, 1729)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0043 : BasePool := (.node gPool3p66_pool66_part_0041
    gPool3p66_pool66_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0044 : BasePool := (.node gPool3p66_pool66_part_0040
    gPool3p66_pool66_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0045 : BasePool := (.node gPool3p66_pool66_part_0037
    gPool3p66_pool66_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0046 : BasePool := (.leaf ⟨((6239, 1870, 3502), (3502,
    -5665, -3214), (1870, 4370, -5665)), 4, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0047 : BasePool := (.leaf ⟨((-6001, -1310, -4118), (4318,
    -2095, -5626), (-170, -6970, 2465)), 4, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0048 : BasePool := (.node gPool3p66_pool66_part_0046
    gPool3p66_pool66_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0049 : BasePool := (.leaf ⟨((-5185, 4570, -2630),
    (-5066, -3295, 4262), (1462, 4790, 5441)), 4, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0050 : BasePool := (.leaf ⟨((3887, 3730, -5066),
    (-3170, 6305, 2210), (5434, 1010, 4913)), 4, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0051 : BasePool := (.node gPool3p66_pool66_part_0049
    gPool3p66_pool66_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0052 : BasePool := (.node gPool3p66_pool66_part_0048
    gPool3p66_pool66_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0053 : BasePool := (.leaf ⟨((2849, 2890,
    -6182), (682, 6545, 3374), (6790, -1870, 2255)), 4, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0054 : BasePool := (.leaf ⟨((-2639, 290, 6902),
    (-3298, -6545, -986), (6070, -3430, 2465)), 4, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0055 : BasePool := (.node gPool3p66_pool66_part_0053
    gPool3p66_pool66_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0056 : BasePool := (.leaf ⟨((2239, -7030, -502),
    (2602, 335, 6914), (-6550, -2270, 2575)), 4, 3, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0057 : BasePool := (.leaf ⟨((1247, -4730, -5546), (3190,
    -4705, 4730), (-6554, -3190, 1247)), 4, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0058 : BasePool := (.node gPool3p66_pool66_part_0056
    gPool3p66_pool66_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0059 : BasePool := (.node gPool3p66_pool66_part_0055
    gPool3p66_pool66_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0060 : BasePool := (.node gPool3p66_pool66_part_0052
    gPool3p66_pool66_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0061 : BasePool := (.node gPool3p66_pool66_part_0045
    gPool3p66_pool66_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0062 : BasePool := (.node gPool3p66_pool66_part_0030
    gPool3p66_pool66_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0063 : BasePool := (.leaf ⟨((1393, 4130, -5974), (7090,
    545,
    2030), (1574, -6110, -3857)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0064 : BasePool := (.leaf ⟨((2273, 1450, 6886), (-7030,
    145,
    2290), (314, -7250, 1423)), 4, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0065 : BasePool := (.node gPool3p66_pool66_part_0063
    gPool3p66_pool66_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0066 : BasePool := (.leaf ⟨((4913, -5510, -434), (-5270,
    -4495, -2590), (1666, 2030, -6913)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0067 : BasePool := (.leaf ⟨((-1855, -350, 7150), (6910,
    -2017, 1694), (1870, 7106, 833)), 4, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0068 : BasePool := (.node gPool3p66_pool66_part_0066
    gPool3p66_pool66_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0069 : BasePool := (.node gPool3p66_pool66_part_0065
    gPool3p66_pool66_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0070 : BasePool := (.leaf ⟨((-2575, -2114, -6602), (5230,
    -5215, -370), (-4550, -4798, 3311)), 4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0071 : BasePool := (.leaf ⟨((6385, 254, 3722), (-3470,
    -2305, 6110), (1370, -7022, -1871)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0072 : BasePool := (.node gPool3p66_pool66_part_0070
    gPool3p66_pool66_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0073 : BasePool := (.leaf ⟨((-5455, -2858, -4094),
    (-3590,
    -1969, 6158), (-3470, 6530, 65)), 4, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0074 : BasePool := (.leaf ⟨((-5185, -638, -5234), (1870,
    6641, -2662), (4930, -3190, -4495)), 4, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0075 : BasePool := (.node gPool3p66_pool66_part_0073
    gPool3p66_pool66_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0076 : BasePool := (.node gPool3p66_pool66_part_0072
    gPool3p66_pool66_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0077 : BasePool := (.node gPool3p66_pool66_part_0069
    gPool3p66_pool66_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0078 : BasePool := (.leaf ⟨((1825, 5942, -4006), (4250,
    2431, 5542), (5770, -3670, -2815)), 4, 6,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0079 : BasePool := (.leaf ⟨((2975, 238, 6766), (-5650,
    4159,
    2338), (-3730, -6110, 1855)), 4, 6, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0080 : BasePool := (.node gPool3p66_pool66_part_0078
    gPool3p66_pool66_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0081 : BasePool := (.leaf ⟨((4655, -4610, 3430), (-2290,
    -5537, -4334), (5270, 1666, -4913)), 4, 6,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0082 : BasePool := (.leaf ⟨((-4255, -1610, 5830), (5930,
    -2513, 3634), (1190, 6766, 2737)), 4, 6, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0083 : BasePool := (.node gPool3p66_pool66_part_0081
    gPool3p66_pool66_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0084 : BasePool := (.node gPool3p66_pool66_part_0080
    gPool3p66_pool66_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0085 : BasePool := (.leaf ⟨((3695, -2270, -5990), (4930,
    5423, 986), (4090, -4486, 4223)),
    4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0086 : BasePool := (.leaf ⟨((-6545, 2890, 1870), (2890,
    2431, 6358), (1870, 6358, -3281)), 1, 5,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0087 : BasePool := (.node gPool3p66_pool66_part_0085
    gPool3p66_pool66_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0088 : BasePool := (.leaf ⟨((-4131, -6120, -408), (3240,
    -2595, 6120), (-5208, 3240, 4131)), 0, 2,
    4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0089 : BasePool := (.leaf ⟨((2927, 6686, 1190), (6286,
    -2177, -3230), (-2570, 2290, -6545)), 1, 1, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0090 : BasePool := (.node gPool3p66_pool66_part_0088
    gPool3p66_pool66_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0091 : BasePool := (.node gPool3p66_pool66_part_0087
    gPool3p66_pool66_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0092 : BasePool := (.node gPool3p66_pool66_part_0084
    gPool3p66_pool66_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0093 : BasePool := (.node gPool3p66_pool66_part_0077
    gPool3p66_pool66_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0094 : BasePool := (.leaf ⟨((-7135, 1870, 530), (1342,
    3281,
    6490), (1406,
    6358, -3505)), 3, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0095 : BasePool := (.leaf ⟨((3151, 518, 6670), (-5110,
    4945,
    2030), (-4318, -5474,
    2465)), 3, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0096 : BasePool := (.node gPool3p66_pool66_part_0094
    gPool3p66_pool66_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0097 : BasePool := (.leaf ⟨((65, 3142, -6694), (-2470,
    6319,
    2942), (6970, 2210,
    1105)), 3, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0098 : BasePool := (.leaf ⟨((6001, -3382, 2690), (-170,
    4415, 5930), (-4318, -4874,
    3505)), 4, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0099 : BasePool := (.node gPool3p66_pool66_part_0097
    gPool3p66_pool66_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0100 : BasePool := (.node gPool3p66_pool66_part_0096
    gPool3p66_pool66_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0101 : BasePool := (.leaf ⟨((-2095, 6970, -1310), (-5626,
    -2465, -4118),
    (-4318, -170, 6001)), 4, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0102 : BasePool := (.leaf ⟨((-2305, -254, -7022), (3470,
    6385, -1370), (6110,
    -3722, -1871)), 4, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0103 : BasePool := (.node gPool3p66_pool66_part_0101
    gPool3p66_pool66_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0104 : BasePool := (.leaf ⟨((5215, -4130, -3230), (-4970,
    -5345, -1190),
    (-1670, 3010, -6545)), 1, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0105 : BasePool := (.leaf ⟨((-4415, -1870, -5630),
    (-4642,
    -3281, 4730),
    (-3694, 6358, 785)), 3, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0106 : BasePool := (.node gPool3p66_pool66_part_0104
    gPool3p66_pool66_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0107 : BasePool := (.node gPool3p66_pool66_part_0103
    gPool3p66_pool66_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0108 : BasePool := (.node gPool3p66_pool66_part_0100
    gPool3p66_pool66_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0109 : BasePool := (.leaf ⟨((-7105, 1270, 1610),
    (-2030, -3535, -6170), (-290, -6370, 3745)), 3, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0110 : BasePool := (.leaf ⟨((-5423, 370, -5014),
    (-4930, 1055, 5410), (986, 7310, -527)), 2, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0111 : BasePool := (.node gPool3p66_pool66_part_0109
    gPool3p66_pool66_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0112 : BasePool := (.leaf ⟨((-4655, -2290, 5270),
    (5510, 145, 4930), (-1630, 7030, 1615)), 4, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0113 : BasePool := (.leaf ⟨((2595, 6120, -3240), (4968,
    765, 5424), (4824, -4080, -3843)), 0, 2, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0114 : BasePool := (.node gPool3p66_pool66_part_0112
    gPool3p66_pool66_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0115 : BasePool := (.node gPool3p66_pool66_part_0111
    gPool3p66_pool66_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0116 : BasePool := (.leaf ⟨((-2639, -290,
    -6902), (3298, -6545, -986), (-6070, -3430, 2465)), 1, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0117 : BasePool := (.leaf ⟨((-4895, -4730,
    2890), (106, 3775, 6358), (-5542, 4250, -2431)), 1, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0118 : BasePool := (.node gPool3p66_pool66_part_0116
    gPool3p66_pool66_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0119 : BasePool := (.leaf ⟨((-2815, -3670,
    5770), (5542, 2431, 4250), (-4006, 5942, 1825)), 2, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0120 : BasePool := (.leaf ⟨((6385, 3502, 1286),
    (3470, -6511, 502), (1370, 170, -7265)), 2, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0121 : BasePool := (.node gPool3p66_pool66_part_0119
    gPool3p66_pool66_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0122 : BasePool := (.node gPool3p66_pool66_part_0118
    gPool3p66_pool66_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0123 : BasePool := (.node gPool3p66_pool66_part_0115
    gPool3p66_pool66_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0124 : BasePool := (.node gPool3p66_pool66_part_0108
    gPool3p66_pool66_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0125 : BasePool := (.node gPool3p66_pool66_part_0093
    gPool3p66_pool66_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0126 : BasePool := (.node gPool3p66_pool66_part_0062
    gPool3p66_pool66_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0127 : BasePool := (.leaf ⟨((-5489, 2798, 4090), (4930,
    2465, 4930), (502, 6386, -3695)), 3, 1, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0128 : BasePool := (.leaf ⟨((6481, -3430, -958), (3542,
    6415, 994), (370, -1330, 7265)), 4, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0129 : BasePool := (.node gPool3p66_pool66_part_0127
    gPool3p66_pool66_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0130 : BasePool := (.leaf ⟨((3745, 6170, 1610), (-4054,
    3745, -4922), (-4922, 1610, 5279)), 4, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0131 : BasePool := (.leaf ⟨((785, -5630, -4730), (-3694,
    -4415, 4642), (-6358, 1870, -3281)), 4, 3, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0132 : BasePool := (.node gPool3p66_pool66_part_0130
    gPool3p66_pool66_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0133 : BasePool := (.node gPool3p66_pool66_part_0129
    gPool3p66_pool66_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0134 : BasePool := (.leaf ⟨((2305, -6442, -2806), (4010,
    3631, -5042), (5770, 50, 4625)), 4, 5, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0135 : BasePool := (.leaf ⟨((2095, -2410, 6670), (-7090,
    -545, 2030), (-170, -6970, -2465)), 3, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0136 : BasePool := (.node gPool3p66_pool66_part_0134
    gPool3p66_pool66_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0137 : BasePool := (.leaf ⟨((7343, -826, 290), (874,
    7057,
    -2030), (-50, 2050, 7105)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0138 : BasePool := (.leaf ⟨((-3617, -6250, 1594), (-3190,
    145, -6670), (5606, -3950, -2767)), 3, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0139 : BasePool := (.node gPool3p66_pool66_part_0137
    gPool3p66_pool66_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0140 : BasePool := (.node gPool3p66_pool66_part_0136
    gPool3p66_pool66_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0141 : BasePool := (.node gPool3p66_pool66_part_0133
    gPool3p66_pool66_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0142 : BasePool := (.leaf ⟨((7105, 290, 2030), (1450,
    -5887,
    -4234), (1450, 4466, -5713)),
    4, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0143 : BasePool := (.leaf ⟨((6655, 1430, -2890), (2270,
    -6785, 1870), (-2290, -2570, -6545)), 4, 0,
    1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0144 : BasePool := (.node gPool3p66_pool66_part_0142
    gPool3p66_pool66_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0145 : BasePool := (.leaf ⟨((-4705, 1870, -5390), (-4730,
    -5185, 2330), (-3190, 4930, 4495)), 4,
    0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0146 : BasePool := (.leaf ⟨((-5711, 2002, -4250), (-2290,
    4655, 5270), (4102, 5386, -2975)), 1, 1, 1,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0147 : BasePool := (.node gPool3p66_pool66_part_0145
    gPool3p66_pool66_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0148 : BasePool := (.node gPool3p66_pool66_part_0144
    gPool3p66_pool66_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0149 : BasePool := (.leaf ⟨((-1615, 2330, 6830), (-4454,
    5185, -2822), (-5678, -4730, 271)),
    1, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0150 : BasePool := (.leaf ⟨((-3247, 5270, -4046), (-6250,
    -895, 3850), (2254, 5110, 4847)), 2, 2,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0151 : BasePool := (.node gPool3p66_pool66_part_0149
    gPool3p66_pool66_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0152 : BasePool := (.leaf ⟨((5215, -2114, -4798), (-5230,
    -2575, -4550), (-370, 6602, -3311)),
    2, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0153 : BasePool := (.leaf ⟨((847, -6754, 2890), (-7154,
    -97,
    1870), (-1670, -3010, -6545)), 3, 1,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0154 : BasePool := (.node gPool3p66_pool66_part_0152
    gPool3p66_pool66_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0155 : BasePool := (.node gPool3p66_pool66_part_0151
    gPool3p66_pool66_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0156 : BasePool := (.node gPool3p66_pool66_part_0148
    gPool3p66_pool66_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0157 : BasePool := (.node gPool3p66_pool66_part_0141
    gPool3p66_pool66_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0158 : BasePool := (.leaf ⟨((145, -3190, 6670), (-4618,
    -5249, -2410),
    (5774, -4118, -2095)), 3, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0159 : BasePool := (.leaf ⟨((-1073, 7286, 670), (-986,
    527,
    -7310), (-7250,
    -1150, 895)), 3, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0160 : BasePool := (.node gPool3p66_pool66_part_0158
    gPool3p66_pool66_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0161 : BasePool := (.leaf ⟨((3295, -4570, -4790), (5510,
    -1073, 4814),
    (-3670, -5714, 2927)), 3, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0162 : BasePool := (.leaf ⟨((5825, -2270, -3950), (-2546,
    3695, -5878),
    (3778, 5990, 2129)), 4, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0163 : BasePool := (.node gPool3p66_pool66_part_0161
    gPool3p66_pool66_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0164 : BasePool := (.node gPool3p66_pool66_part_0160
    gPool3p66_pool66_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0165 : BasePool := (.leaf ⟨((-1745, 3026, 6518), (3970,
    -5185,
    3470), (5990, 4318, -401)), 4, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0166 : BasePool := (.leaf ⟨((-3185, -4186, 5198), (230,
    -5825, -4550),
    (6670, -1798, 2639)), 4, 6, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0167 : BasePool := (.node gPool3p66_pool66_part_0165
    gPool3p66_pool66_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0168 : BasePool := (.leaf ⟨((-6305, 1430, -3590), (3170,
    -2015,
    -6370), (-2210, -6970, 1105)), 3, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0169 : BasePool := (.leaf ⟨((5455, 4930, -790), (-4990,
    5423,
    -614), (170, 986, 7327)), 2, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0170 : BasePool := (.node gPool3p66_pool66_part_0168
    gPool3p66_pool66_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0171 : BasePool := (.node gPool3p66_pool66_part_0167
    gPool3p66_pool66_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0172 : BasePool := (.node gPool3p66_pool66_part_0164
    gPool3p66_pool66_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0173 : BasePool := (.leaf ⟨((-6335, -2030, -3230),
    (-3746, 4495, 4522), (722, 5510, -4879)), 1, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0174 : BasePool := (.leaf ⟨((-1745, 7166, -538), (6770,
    1825, 2350), (2410, 62, -6991)), 4, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0175 : BasePool := (.node gPool3p66_pool66_part_0173
    gPool3p66_pool66_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0176 : BasePool := (.leaf ⟨((-1855, 350, -7150), (-6910,
    -2017, 1694), (-1870, 7106, 833)), 1, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0177 : BasePool := (.leaf ⟨((-6385, -986, 3598), (-3130,
    -2465,
    -6230), (2030, -6902, 1711)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0178 : BasePool := (.node gPool3p66_pool66_part_0176
    gPool3p66_pool66_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0179 : BasePool := (.node gPool3p66_pool66_part_0175
    gPool3p66_pool66_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0180 : BasePool := (.leaf ⟨((4655, 4610, -3430),
    (2290, -5537, -4334), (-5270, 1666, -4913)), 1, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0181 : BasePool := (.leaf ⟨((2305, -6970, -890),
    (5770, 1343, 4426), (-4010, -2074, 5857)), 3, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0182 : BasePool := (.node gPool3p66_pool66_part_0180
    gPool3p66_pool66_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0183 : BasePool := (.leaf ⟨((145, -3190, 6670),
    (-4250, 5423, 2686), (-6050, -3886, -1727)), 3, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0184 : BasePool := (.leaf ⟨((3695, -6398, 314), (5410,
    3311, 3802), (-3430, -1670, 6335)), 3, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0185 : BasePool := (.node gPool3p66_pool66_part_0183
    gPool3p66_pool66_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0186 : BasePool := (.node gPool3p66_pool66_part_0182
    gPool3p66_pool66_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0187 : BasePool := (.node gPool3p66_pool66_part_0179
    gPool3p66_pool66_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0188 : BasePool := (.node gPool3p66_pool66_part_0172
    gPool3p66_pool66_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0189 : BasePool := (.node gPool3p66_pool66_part_0157
    gPool3p66_pool66_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0190 : BasePool := (.leaf ⟨((2767, 1490, -6694), (6770,
    -1745, 2410), (-1094, -7030, -2017)), 4, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0191 : BasePool := (.leaf ⟨((2095, -6610, -2570), (4790,
    3295, -4570), (5230, -370, 5215)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0192 : BasePool := (.node gPool3p66_pool66_part_0190
    gPool3p66_pool66_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0193 : BasePool := (.leaf ⟨((6525, -2784, 2088), (-2400,
    -6813, -1584), (2520, 720, -6915)), 0, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0194 : BasePool := (.leaf ⟨((5355, -4896, 1428), (-5040,
    -5397, 396), (780, -1260, -7245)), 0, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0195 : BasePool := (.node gPool3p66_pool66_part_0193
    gPool3p66_pool66_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0196 : BasePool := (.node gPool3p66_pool66_part_0192
    gPool3p66_pool66_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0197 : BasePool := (.leaf ⟨((-5215, 1646, -4978), (-4130,
    -5615, 2470), (-3230, 4522, 4879)), 1, 6, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0198 : BasePool := (.leaf ⟨((2785, 6802, 814), (-6830,
    2689,
    898), (530, -1090, 7295)), 1, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0199 : BasePool := (.node gPool3p66_pool66_part_0197
    gPool3p66_pool66_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0200 : BasePool := (.leaf ⟨((-1265, -7286, -2), (-6070,
    1055, -4090), (4030, -698, -6161)), 1, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0201 : BasePool := (.leaf ⟨((-6593, 1330, 3074), (1630,
    -4655, 5510), (2926, 5590, 3857)), 2, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0202 : BasePool := (.node gPool3p66_pool66_part_0200
    gPool3p66_pool66_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0203 : BasePool := (.node gPool3p66_pool66_part_0199
    gPool3p66_pool66_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0204 : BasePool := (.node gPool3p66_pool66_part_0196
    gPool3p66_pool66_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0205 : BasePool := (.leaf ⟨((5825, -3502, 2914), (3950,
    6239, -398), (-2270, 1870, 6785)),
    2, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0206 : BasePool := (.leaf ⟨((-5425, 1142, 4894), (2650,
    6769, 1358), (-4270, 2750, -5375)), 2, 6,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0207 : BasePool := (.node gPool3p66_pool66_part_0205
    gPool3p66_pool66_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0208 : BasePool := (.leaf ⟨((-1519, 4990, -5242), (-7042,
    -2255, -106), (-1670, 4970, 5215)), 3,
    2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0209 : BasePool := (.leaf ⟨((2015, -6998, 1286), (-1430,
    911, 7198), (-6970, -2210, -1105)), 3, 5, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0210 : BasePool := (.node gPool3p66_pool66_part_0208
    gPool3p66_pool66_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0211 : BasePool := (.node gPool3p66_pool66_part_0207
    gPool3p66_pool66_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0212 : BasePool := (.leaf ⟨((-719, 170, 7358), (5258,
    5185,
    394), (-5150, 5270, -625)), 4,
    2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0213 : BasePool := (.leaf ⟨((-5441, 2630, 4262), (1462,
    -5185, 5066), (4790, 4570, 3295)), 4, 2, 8,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0214 : BasePool := (.node gPool3p66_pool66_part_0212
    gPool3p66_pool66_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0215 : BasePool := (.leaf ⟨((-1519, -1670, 7042), (5242,
    -5215, -106), (4990, 4970, 2255)), 4, 3, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0216 : BasePool := (.leaf ⟨((-4303, -3410, 4954), (2050,
    4895, 5150), (-5654, 4370, -1903)), 4, 3, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0217 : BasePool := (.node gPool3p66_pool66_part_0215
    gPool3p66_pool66_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0218 : BasePool := (.node gPool3p66_pool66_part_0214
    gPool3p66_pool66_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0219 : BasePool := (.node gPool3p66_pool66_part_0211
    gPool3p66_pool66_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0220 : BasePool := (.node gPool3p66_pool66_part_0204
    gPool3p66_pool66_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0221 : BasePool := (.leaf ⟨((-6001, -170, 4318), (3382,
    4415, 4874), (-2690,
    5930, -3505)), 4, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0222 : BasePool := (.leaf ⟨((-385, 6670, -3170), (4046,
    -2465, -5678), (-6178,
    -2030, -3521)), 4, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0223 : BasePool := (.node gPool3p66_pool66_part_0221
    gPool3p66_pool66_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0224 : BasePool := (.leaf ⟨((2785, -6802, -814), (6830,
    2689, 898), (-530,
    -1090, 7295)), 4, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0225 : BasePool := (.leaf ⟨((-5215, -1646, 4978), (4130,
    -5615, 2470), (3230, 4522,
    4879)), 4, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0226 : BasePool := (.node gPool3p66_pool66_part_0224
    gPool3p66_pool66_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0227 : BasePool := (.node gPool3p66_pool66_part_0223
    gPool3p66_pool66_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0228 : BasePool := (.leaf ⟨((-4495, 5626, -1682), (-1370,
    1055, 7190),
    (5710, 4682, 401)), 4, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0229 : BasePool := (.leaf ⟨((-5455, 3590, 3470), (4990,
    3745, 3970), (170, 5270,
    -5185)), 1, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0230 : BasePool := (.node gPool3p66_pool66_part_0228
    gPool3p66_pool66_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0231 : BasePool := (.leaf ⟨((3775, 1234, 6238), (-3730,
    6305, 1010), (-5150,
    -3662, 3841)), 1, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0232 : BasePool := (.leaf ⟨((-1055, 6070, 4090), (-1370,
    -4223, 5914), (7190, 86,
    1727)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0233 : BasePool := (.node gPool3p66_pool66_part_0231
    gPool3p66_pool66_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0234 : BasePool := (.node gPool3p66_pool66_part_0230
    gPool3p66_pool66_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0235 : BasePool := (.node gPool3p66_pool66_part_0227
    gPool3p66_pool66_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0236 : BasePool := (.leaf ⟨((-2095, -6830, -1910), (5230,
    -2833,
    4394), (-4790, -106, 5633)), 4, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0237 : BasePool := (.leaf ⟨((5355, 4896, -1428), (5040,
    -5397, 396),
    (-780, -1260, -7245)), 0, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0238 : BasePool := (.node gPool3p66_pool66_part_0236
    gPool3p66_pool66_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0239 : BasePool := (.leaf ⟨((-1519, 1670, -7042), (-5242,
    -5215,
    -106), (-4990, 4970, 2255)), 1, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0240 : BasePool := (.leaf ⟨((3915, -3480, -5220), (2088,
    6525, -2784),
    (5916, 0, 4437)), 0, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0241 : BasePool := (.node gPool3p66_pool66_part_0239
    gPool3p66_pool66_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0242 : BasePool := (.node gPool3p66_pool66_part_0238
    gPool3p66_pool66_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0243 : BasePool := (.leaf ⟨((4369, 442, -5950), (5542,
    2431,
    4250), (2210, -6970, 1105)), 2, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0244 : BasePool := (.leaf ⟨((-5615, 4030, 2630), (-2470,
    1055, -6890),
    (-4130, -6110, 545)), 2, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0245 : BasePool := (.node gPool3p66_pool66_part_0243
    gPool3p66_pool66_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0246 : BasePool := (.leaf ⟨((2691, 1512, 6720), (-1512,
    -6909, 2160),
    (6720, -2160, -2205)), 0, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0247 : BasePool := (.leaf ⟨((-6525, 3432, 576), (3480,
    6435,
    1080), (0,
    1224, -7293)), 0, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0248 : BasePool := (.node gPool3p66_pool66_part_0246
    gPool3p66_pool66_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0249 : BasePool := (.node gPool3p66_pool66_part_0245
    gPool3p66_pool66_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0250 : BasePool := (.node gPool3p66_pool66_part_0242
    gPool3p66_pool66_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0251 : BasePool := (.node gPool3p66_pool66_part_0235
    gPool3p66_pool66_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0252 : BasePool := (.node gPool3p66_pool66_part_0220
    gPool3p66_pool66_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0253 : BasePool := (.node gPool3p66_pool66_part_0189
    gPool3p66_pool66_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0254 : BasePool := (.node gPool3p66_pool66_part_0126
    gPool3p66_pool66_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0255 : BasePool := (.leaf ⟨((-1245, -3960, 6120), (-504,
    -6147, -4080), (7272, -1104, 765)), 0, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0256 : BasePool := (.leaf ⟨((-1711, 6902, 2030), (6230,
    2465, -3130), (-3598, 986, -6385)), 1, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0257 : BasePool := (.node gPool3p66_pool66_part_0255
    gPool3p66_pool66_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0258 : BasePool := (.leaf ⟨((-2161, -1198, -6970),
    (-2270,
    -6785, 1870), (-6698, 2686, 1615)), 1, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0259 : BasePool := (.leaf ⟨((-4975, 2750, 4730), (5038,
    -191, 5410), (2134, 6862, -1745)), 1, 1, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0260 : BasePool := (.node gPool3p66_pool66_part_0258
    gPool3p66_pool66_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0261 : BasePool := (.node gPool3p66_pool66_part_0257
    gPool3p66_pool66_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0262 : BasePool := (.leaf ⟨((2465, -4930, -4930), (-2798,
    -5489, 4090), (-6386, 502, -3695)), 1, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0263 : BasePool := (.leaf ⟨((-2975, -50, -6770), (238,
    -7391, -50), (-6766, -238, 2975)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0264 : BasePool := (.node gPool3p66_pool66_part_0262
    gPool3p66_pool66_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0265 : BasePool := (.leaf ⟨((-191, 5410, 5038), (6862,
    -1745, 2134), (2750, 4730, -4975)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0266 : BasePool := (.leaf ⟨((-4495, 2030, 5510), (3746,
    6335, 722), (-4522, 3230, -4879)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0267 : BasePool := (.node gPool3p66_pool66_part_0265
    gPool3p66_pool66_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0268 : BasePool := (.node gPool3p66_pool66_part_0264
    gPool3p66_pool66_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0269 : BasePool := (.node gPool3p66_pool66_part_0261
    gPool3p66_pool66_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0270 : BasePool := (.leaf ⟨((271, 22, 7390), (-6550,
    3425,
    230), (-3422, -6554, 145)), 1, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0271 : BasePool := (.leaf ⟨((-5423, 5014, 370), (-986,
    -527,
    -7310), (-4930, -5410, 1055)), 1, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0272 : BasePool := (.node gPool3p66_pool66_part_0270
    gPool3p66_pool66_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0273 : BasePool := (.leaf ⟨((-5345, 70, 5110), (4970,
    1793,
    5174), (-1190, 7174, -1343)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0274 : BasePool := (.leaf ⟨((145, 5542, 4894), (3190,
    4369,
    -5042), (-6670, 2210, -2305)), 1, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0275 : BasePool := (.node gPool3p66_pool66_part_0273
    gPool3p66_pool66_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0276 : BasePool := (.node gPool3p66_pool66_part_0272
    gPool3p66_pool66_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0277 : BasePool := (.leaf ⟨((6785, 398, -2914), (1870,
    -6239, 3502), (-2270, -3950, -5825)), 1, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0278 : BasePool := (.leaf ⟨((-145, -4618, 5774), (-3190,
    5249, 4118), (-6670, -2410, -2095)), 1, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0279 : BasePool := (.node gPool3p66_pool66_part_0277
    gPool3p66_pool66_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0280 : BasePool := (.leaf ⟨((3775, 562, 6334), (-5150,
    4591,
    2662), (-3730, -5770, 2735)), 1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0281 : BasePool := (.leaf ⟨((-3535, 4334, 4838), (-2030,
    4495, -5510), (-6170, -3962, -959)), 1, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0282 : BasePool := (.node gPool3p66_pool66_part_0280
    gPool3p66_pool66_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0283 : BasePool := (.node gPool3p66_pool66_part_0279
    gPool3p66_pool66_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0284 : BasePool := (.node gPool3p66_pool66_part_0276
    gPool3p66_pool66_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0285 : BasePool := (.node gPool3p66_pool66_part_0269
    gPool3p66_pool66_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0286 : BasePool := (.leaf ⟨((2639, -3298, 6070), (-290,
    -6545, -3430), (6902, 986,
    -2465)), 2, 1, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0287 : BasePool := (.leaf ⟨((-5839, 2198, 3970), (3850,
    -1025, 6230), (2402, 6986, -335)),
    2, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0288 : BasePool := (.node gPool3p66_pool66_part_0286
    gPool3p66_pool66_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0289 : BasePool := (.leaf ⟨((-3023, -4814, 4730), (-4114,
    5423, 2890), (-5350, -1450,
    -4895)), 2, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0290 : BasePool := (.leaf ⟨((-2975, -50, 6770), (238,
    -7391,
    50), (6766, 238, 2975)), 2,
    1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0291 : BasePool := (.node gPool3p66_pool66_part_0289
    gPool3p66_pool66_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0292 : BasePool := (.node gPool3p66_pool66_part_0288
    gPool3p66_pool66_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0293 : BasePool := (.leaf ⟨((1025, 6230, 3850), (-154,
    3905,
    -6278), (-7322, 790,
    671)), 2, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0294 : BasePool := (.leaf ⟨((3023, -4114, 5350), (4814,
    5423, 1450), (-4730, 2890, 4895)), 2,
    4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0295 : BasePool := (.node gPool3p66_pool66_part_0293
    gPool3p66_pool66_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0296 : BasePool := (.leaf ⟨((-5423, -986, -4930), (-614,
    7327, -790), (4990, -170, -5455)), 2,
    4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0297 : BasePool := (.leaf ⟨((3263, -6634, -170), (1066,
    337,
    7310), (-6550, -3250, 1105)), 2, 4, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0298 : BasePool := (.node gPool3p66_pool66_part_0296
    gPool3p66_pool66_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0299 : BasePool := (.node gPool3p66_pool66_part_0295
    gPool3p66_pool66_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0300 : BasePool := (.node gPool3p66_pool66_part_0292
    gPool3p66_pool66_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0301 : BasePool := (.leaf ⟨((-2737, -3634, 5830), (-6766,
    2513, -1610), (-1190,
    -5930, -4255)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0302 : BasePool := (.leaf ⟨((-3505, -4318, -4874), (2690,
    -6001, 3382), (-5930,
    -170, 4415)), 2, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0303 : BasePool := (.node gPool3p66_pool66_part_0301
    gPool3p66_pool66_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0304 : BasePool := (.leaf ⟨((65, 1142, 7306), (6970,
    2431,
    -442), (-2470,
    6890, -1055)), 2, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0305 : BasePool := (.leaf ⟨((145, 4930, 5510), (6050,
    -3247,
    2746), (4250, 4454,
    -4097)), 2, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0306 : BasePool := (.node gPool3p66_pool66_part_0304
    gPool3p66_pool66_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0307 : BasePool := (.node gPool3p66_pool66_part_0303
    gPool3p66_pool66_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0308 : BasePool := (.leaf ⟨((-4495, 5270, 2590), (5510,
    4913, -434),
    (-2030, 1666, -6913)), 2, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0309 : BasePool := (.leaf ⟨((4655, -2842, -4994), (5510,
    4031, 2842), (1630,
    -5510, 4655)), 2, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0310 : BasePool := (.node gPool3p66_pool66_part_0308
    gPool3p66_pool66_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0311 : BasePool := (.leaf ⟨((-6655, 1454, 2878), (2270,
    -2575, 6550), (2290,
    6778, 1871)), 2, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0312 : BasePool := (.leaf ⟨((-6305, -1430, 3590), (3670,
    -4367, 4706), (1210, 5794,
    4433)), 2, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0313 : BasePool := (.node gPool3p66_pool66_part_0311
    gPool3p66_pool66_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0314 : BasePool := (.node gPool3p66_pool66_part_0310
    gPool3p66_pool66_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0315 : BasePool := (.node gPool3p66_pool66_part_0307
    gPool3p66_pool66_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0316 : BasePool := (.node gPool3p66_pool66_part_0300
    gPool3p66_pool66_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0317 : BasePool := (.node gPool3p66_pool66_part_0285
    gPool3p66_pool66_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0318 : BasePool := (.leaf ⟨((-2465, -5474, -4318),
    (-6670, 3185, -230), (2030, 3818, -5999)), 2, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0319 : BasePool := (.leaf ⟨((-7055, -170, 2210), (-170,
    7393, 26), (-2210, -26, -7057)), 2, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0320 : BasePool := (.node gPool3p66_pool66_part_0318
    gPool3p66_pool66_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0321 : BasePool := (.leaf ⟨((2465, -1234, 6862), (-4930,
    -5455, 790), (4930, -4838, -2641)), 2, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0322 : BasePool := (.leaf ⟨((-4577, 5150, 2686), (-3250,
    -5105, 4250), (4814, 1450, 5423)), 3, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0323 : BasePool := (.node gPool3p66_pool66_part_0321
    gPool3p66_pool66_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0324 : BasePool := (.node gPool3p66_pool66_part_0320
    gPool3p66_pool66_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0325 : BasePool := (.leaf ⟨((-1055, -370, -7310),
    (-6574, 3295, 782), (3218, 6610, -799)), 3, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0326 : BasePool := (.leaf ⟨((2255, 6970, 1010), (6554,
    -2465, 2378), (2578, 170, -6929)), 3, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0327 : BasePool := (.node gPool3p66_pool66_part_0325
    gPool3p66_pool66_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0328 : BasePool := (.leaf ⟨((3775, -3730, -5150),
    (-1234, -6305, 3662), (-6238, -1010, -3841)), 3, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0329 : BasePool := (.leaf ⟨((-4319, 1310, -5858),
    (2642, 6895, -406), (5390, -2330, -4495)), 3, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0330 : BasePool := (.node gPool3p66_pool66_part_0328
    gPool3p66_pool66_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0331 : BasePool := (.node gPool3p66_pool66_part_0327
    gPool3p66_pool66_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0332 : BasePool := (.node gPool3p66_pool66_part_0324
    gPool3p66_pool66_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0333 : BasePool := (.leaf ⟨((-4097, 5510, 2746), (-4250,
    -145, -6050), (-4454, -4930, 3247)), 3, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0334 : BasePool := (.leaf ⟨((-2975, -1270, -6650), (-986,
    -7105, 1798), (-6698, 1610, 2689)), 3, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0335 : BasePool := (.node gPool3p66_pool66_part_0333
    gPool3p66_pool66_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0336 : BasePool := (.leaf ⟨((-895, -2690, 6830), (6638,
    2641, 1910), (-3134, 6362, 2095)), 3, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0337 : BasePool := (.leaf ⟨((2129, 3778, 5990), (-3950,
    5825, -2270), (-5878, -2546, 3695)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0338 : BasePool := (.node gPool3p66_pool66_part_0336
    gPool3p66_pool66_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0339 : BasePool := (.node gPool3p66_pool66_part_0335
    gPool3p66_pool66_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0340 : BasePool := (.leaf ⟨((-673, -4886, 5510), (-6986,
    -1327, -2030), (2330, -5390, -4495)), 3, 4, 13,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0341 : BasePool := (.leaf ⟨((881, 2842, 6770), (-70,
    -6815,
    2870), (7342, -406, -785)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0342 : BasePool := (.node gPool3p66_pool66_part_0340
    gPool3p66_pool66_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0343 : BasePool := (.leaf ⟨((-1489, 4702, 5510), (1870,
    -5185, 4930), (6998, 2386, -145)), 3, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0344 : BasePool := (.leaf ⟨((-3073, -2486, -6250),
    (-5786,
    -2527, 3850), (-3430, 6490, -895)), 3, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0345 : BasePool := (.node gPool3p66_pool66_part_0343
    gPool3p66_pool66_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0346 : BasePool := (.node gPool3p66_pool66_part_0342
    gPool3p66_pool66_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0347 : BasePool := (.node gPool3p66_pool66_part_0339
    gPool3p66_pool66_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0348 : BasePool := (.node gPool3p66_pool66_part_0332
    gPool3p66_pool66_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0349 : BasePool := (.leaf ⟨((-7105, -1190, 1670), (1450,
    1343, 7126), (-1450, 7174, -1057)),
    3, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0350 : BasePool := (.leaf ⟨((-3745, -4922, -4054), (1610,
    -5279, 4922), (-6170, 1610, 3745)), 3, 6,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0351 : BasePool := (.node gPool3p66_pool66_part_0349
    gPool3p66_pool66_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0352 : BasePool := (.leaf ⟨((-4465, 1798, -5614), (4970,
    -2639, -4798), (-3170, -6670, 385)), 3,
    6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0353 : BasePool := (.leaf ⟨((-4495, 5626, 1682), (-1370,
    1055, -7190), (-5710, -4682, 401)), 3, 6, 8,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0354 : BasePool := (.node gPool3p66_pool66_part_0352
    gPool3p66_pool66_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0355 : BasePool := (.node gPool3p66_pool66_part_0351
    gPool3p66_pool66_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0356 : BasePool := (.leaf ⟨((2255, -3374, 6182), (1870,
    6545, 2890), (-6790, 682, 2849)), 3,
    6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0357 : BasePool := (.leaf ⟨((2255, -1010, 6970), (-2578,
    -6929, -170), (6554, -2378, -2465)), 4, 1,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0358 : BasePool := (.node gPool3p66_pool66_part_0356
    gPool3p66_pool66_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0359 : BasePool := (.leaf ⟨((-5185, 1870, 4930), (-638,
    6641, -3190), (-5234, -2662, -4495)), 4,
    1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0360 : BasePool := (.leaf ⟨((5887, 2066, -3970), (-4466,
    3137, -4990), (290, 6370, 3745)), 4, 1, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0361 : BasePool := (.node gPool3p66_pool66_part_0359
    gPool3p66_pool66_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0362 : BasePool := (.node gPool3p66_pool66_part_0358
    gPool3p66_pool66_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0363 : BasePool := (.node gPool3p66_pool66_part_0355
    gPool3p66_pool66_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0364 : BasePool := (.leaf ⟨((2017, -6694, -2410), (-1094,
    -2767, 6770), (-7030,
    -1490, -1745)), 4, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0365 : BasePool := (.leaf ⟨((3311, -6398, -1670), (-5410,
    -3695, 3430), (-3802,
    -314, -6335)), 4, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0366 : BasePool := (.node gPool3p66_pool66_part_0364
    gPool3p66_pool66_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0367 : BasePool := (.leaf ⟨((527, -986, -7310), (7286,
    -1073, 670), (-1150,
    -7250, 895)), 4, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0368 : BasePool := (.leaf ⟨((5455, 170, -4990), (-790,
    7327,
    -614), (4930, 986,
    5423)), 4, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0369 : BasePool := (.node gPool3p66_pool66_part_0367
    gPool3p66_pool66_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0370 : BasePool := (.node gPool3p66_pool66_part_0366
    gPool3p66_pool66_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0371 : BasePool := (.leaf ⟨((-4655, 4418, 3674), (4610,
    49,
    5782), (3430,
    5930, -2785)), 4, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0372 : BasePool := (.leaf ⟨((1025, 658, 7294), (5950,
    -4369,
    -442), (4270, 5930,
    -1135)), 4, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0373 : BasePool := (.node gPool3p66_pool66_part_0371
    gPool3p66_pool66_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0374 : BasePool := (.leaf ⟨((-6335, 722, 3746), (-3230,
    -4879, -4522), (2030,
    -5510, 4495)), 4, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0375 : BasePool := (.leaf ⟨((-6305, 3590, 1430), (1210,
    4433, -5794), (-3670,
    -4706, -4367)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0376 : BasePool := (.node gPool3p66_pool66_part_0374
    gPool3p66_pool66_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0377 : BasePool := (.node gPool3p66_pool66_part_0373
    gPool3p66_pool66_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0378 : BasePool := (.node gPool3p66_pool66_part_0370
    gPool3p66_pool66_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0379 : BasePool := (.node gPool3p66_pool66_part_0363
    gPool3p66_pool66_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0380 : BasePool := (.node gPool3p66_pool66_part_0348
    gPool3p66_pool66_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0381 : BasePool := (.node gPool3p66_pool66_part_0317
    gPool3p66_pool66_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0382 : BasePool := (.leaf ⟨((4465,
    5518, 2074), (-5570, 4801, -782), (-1930, -1090, 7055)), 1, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0383 : BasePool := (.leaf ⟨((625, 7306,
    -958), (-4730, 1135, 5570), (5650, 142, 4769)), 2, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0384 : BasePool := (.node gPool3p66_pool66_part_0382
    gPool3p66_pool66_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0385 : BasePool := (.leaf ⟨((145, 7250,
    -1450), (-7390, 97, -254), (-230, 1454, 7247)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0386 : BasePool := (.leaf ⟨((2785, -5146, -4522),
    (5930, 4255, -1190), (3430, -3178, 5729)), 4, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0387 : BasePool := (.node gPool3p66_pool66_part_0385
    gPool3p66_pool66_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0388 : BasePool := (.node gPool3p66_pool66_part_0384
    gPool3p66_pool66_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0389 : BasePool := (.leaf ⟨((-1615,
    2686, -6698), (1870, 6785, 2270), (6970, -1198, -2161)), 4, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0390 : BasePool := (.leaf ⟨((4751, -2182,
    -5230), (-3670, -6385, -670), (-4318, 3026, -5185)), 1, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0391 : BasePool := (.node gPool3p66_pool66_part_0389
    gPool3p66_pool66_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0392 : BasePool := (.leaf ⟨((2431,
    6358, 2890), (6970, -2015, -1430), (-442, 3194, -6655)), 1, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0393 : BasePool := (.leaf ⟨((-1217,
    -2030, 7006), (-50, 7105, 2050), (-7294, 290, -1183)), 1, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0394 : BasePool := (.node gPool3p66_pool66_part_0392
    gPool3p66_pool66_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0395 : BasePool := (.node gPool3p66_pool66_part_0391
    gPool3p66_pool66_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0396 : BasePool := (.node gPool3p66_pool66_part_0388
    gPool3p66_pool66_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0397 : BasePool := (.leaf ⟨((-607, -1450, 7226), (-7370,
    145, -590), (-26, -7250, -1457)), 1, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0398 : BasePool := (.leaf ⟨((-6001, -1882, 3890), (-4250,
    3775, -4730), (-782, -6074, -4145)), 1, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0399 : BasePool := (.node gPool3p66_pool66_part_0397
    gPool3p66_pool66_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0400 : BasePool := (.leaf ⟨((-1615, 4454, 5678), (-6970,
    545, -2410), (-1870, -5878, 4079)), 1, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0401 : BasePool := (.leaf ⟨((3313, -2666, 6050), (-3466,
    -6463, -950), (5630, -2410, -4145)), 2, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0402 : BasePool := (.node gPool3p66_pool66_part_0400
    gPool3p66_pool66_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0403 : BasePool := (.node gPool3p66_pool66_part_0399
    gPool3p66_pool66_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0404 : BasePool := (.leaf ⟨((-3377, -2114, 6230), (5614,
    -4577, 1490), (3430, 5410, 3695)), 2, 4,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0405 : BasePool := (.leaf ⟨((1105, -2414, 6902), (-6370,
    -3745, -290), (3590, -5902, -2639)), 2, 6, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0406 : BasePool := (.node gPool3p66_pool66_part_0404
    gPool3p66_pool66_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0407 : BasePool := (.leaf ⟨((-2095, 4118, -5774), (-2410,
    5249, 4618), (6670, 3190, -145)), 2, 6, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0408 : BasePool := (.leaf ⟨((1825, -5770, -4250), (-4006,
    2815, -5542), (5942, 3670, -2431)), 3, 3, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0409 : BasePool := (.node gPool3p66_pool66_part_0407
    gPool3p66_pool66_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0410 : BasePool := (.node gPool3p66_pool66_part_0406
    gPool3p66_pool66_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0411 : BasePool := (.node gPool3p66_pool66_part_0403
    gPool3p66_pool66_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0412 : BasePool := (.node gPool3p66_pool66_part_0396
    gPool3p66_pool66_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0413 : BasePool := (.leaf ⟨((-3857, 3074, 5510), (-2926,
    -6593, 1630), (5590,
    -1330, 4655)), 4, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0414 : BasePool := (.leaf ⟨((-4145, -4390, -4270), (6118,
    -3199, -2650), (-274,
    -5018, 5425)), 4, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0415 : BasePool := (.node gPool3p66_pool66_part_0413
    gPool3p66_pool66_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0416 : BasePool := (.leaf ⟨((-5423, -3886, -3190),
    (-4114,
    6127, -470),
    (2890, 1430, -6655)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0417 : BasePool := (.leaf ⟨((3425, -1814, 6298), (-230,
    -7135, -1930),
    (6550, 698, -3361)), 4, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0418 : BasePool := (.node gPool3p66_pool66_part_0416
    gPool3p66_pool66_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0419 : BasePool := (.node gPool3p66_pool66_part_0415
    gPool3p66_pool66_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0420 : BasePool := (.leaf ⟨((1105, 3590, -6370), (4250,
    4927,
    3514), (5950, -4186, -1327)), 4, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0421 : BasePool := (.leaf ⟨((6511, -3502, 170), (-3298,
    -6239,
    -2210), (1190, 1870, -7055)), 4, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0422 : BasePool := (.node gPool3p66_pool66_part_0420
    gPool3p66_pool66_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0423 : BasePool := (.leaf ⟨((-7055, 1190, -1870), (-1462,
    2191, 6910), (1666, 6962, -1855)), 4, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0424 : BasePool := (.leaf ⟨((-5777, -986, 4510), (2486,
    5423,
    4370), (-3890, 4930, -3905)), 1, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0425 : BasePool := (.node gPool3p66_pool66_part_0423
    gPool3p66_pool66_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0426 : BasePool := (.node gPool3p66_pool66_part_0422
    gPool3p66_pool66_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0427 : BasePool := (.node gPool3p66_pool66_part_0419
    gPool3p66_pool66_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0428 : BasePool := (.leaf ⟨((4063, 1666,
    5950), (-4466, 5713, 1450), (-4270, -4390, 4145)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0429 : BasePool := (.leaf ⟨((-175, -6574,
    3382), (-3230, -2975, -5950), (6650, -1618, -2801)), 2, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0430 : BasePool := (.node gPool3p66_pool66_part_0428
    gPool3p66_pool66_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0431 : BasePool := (.leaf ⟨((-2095,
    -1822, 6854), (-3890, 6271, 478), (-5930, -3470, -2735)), 1, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0432 : BasePool := (.leaf ⟨((2801, 1618,
    -6650), (-5950, -2975, -3230), (-3382, 6574, 175)), 4, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0433 : BasePool := (.node gPool3p66_pool66_part_0431
    gPool3p66_pool66_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0434 : BasePool := (.node gPool3p66_pool66_part_0430
    gPool3p66_pool66_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0435 : BasePool := (.leaf ⟨((-5105, 5150, -1450), (-3250,
    -4577, -4814), (-4250, -2686, 5423)), 4, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0436 : BasePool := (.leaf ⟨((4495, -2030, -5510), (-5510,
    -3857, -3074), (-2030, 5974, -3857)), 1, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0437 : BasePool := (.node gPool3p66_pool66_part_0435
    gPool3p66_pool66_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0438 : BasePool := (.leaf ⟨((-6655, -3190, 470), (2182,
    -5249, -4730), (2374, -4118, 5665)), 1, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0439 : BasePool := (.leaf ⟨((5455, 4990, 170), (-622,
    929,
    -7310), (-4954, 5378, 1105)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0440 : BasePool := (.node gPool3p66_pool66_part_0438
    gPool3p66_pool66_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0441 : BasePool := (.node gPool3p66_pool66_part_0437
    gPool3p66_pool66_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0442 : BasePool := (.node gPool3p66_pool66_part_0434
    gPool3p66_pool66_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0443 : BasePool := (.node gPool3p66_pool66_part_0427
    gPool3p66_pool66_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0444 : BasePool := (.node gPool3p66_pool66_part_0412
    gPool3p66_pool66_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0445 : BasePool := (.leaf ⟨((-4223, 986, 5990), (-4486,
    -5423, -2270), (4090, -4930,
    3695)), 4, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0446 : BasePool := (.leaf ⟨((-2095, 6022, -3746), (-4790,
    1679, 5378), (5230, 3950, 3425)),
    4, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0447 : BasePool := (.node gPool3p66_pool66_part_0445
    gPool3p66_pool66_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0448 : BasePool := (.leaf ⟨((-7055, -2210, -170), (-1090,
    3953, -6154), (1930, -5846,
    -4097)), 1, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0449 : BasePool := (.leaf ⟨((-799, 4318, 5950), (-4130,
    -5215, 3230), (6082, -2974, 2975)),
    4, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0450 : BasePool := (.node gPool3p66_pool66_part_0448
    gPool3p66_pool66_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0451 : BasePool := (.node gPool3p66_pool66_part_0447
    gPool3p66_pool66_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0452 : BasePool := (.leaf ⟨((-2305, -6670, 2210), (-3470,
    3103, 5746), (-6110, 754,
    -4097)), 1, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0453 : BasePool := (.leaf ⟨((5663, 2134, -4250), (-3434,
    -2737, -5950), (-3290, 6530,
    -1105)), 4, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0454 : BasePool := (.node gPool3p66_pool66_part_0452
    gPool3p66_pool66_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0455 : BasePool := (.leaf ⟨((-1105, 2210, -6970), (-7250,
    -1247, 754), (-950,
    6946, 2353)), 1, 5, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0456 : BasePool := (.leaf ⟨((4495, -2030, -5510), (-5770,
    -2815, -3670), (-1090,
    6530, -3295)), 1, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0457 : BasePool := (.node gPool3p66_pool66_part_0455
    gPool3p66_pool66_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0458 : BasePool := (.node gPool3p66_pool66_part_0454
    gPool3p66_pool66_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0459 : BasePool := (.node gPool3p66_pool66_part_0451
    gPool3p66_pool66_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0460 : BasePool := (.leaf ⟨((1855, -5510, 4570), (-2650,
    3857, 5726), (-6650, -3074, -1007)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0461 : BasePool := (.leaf ⟨((-3295, -6574, 782), (-370,
    1055,
    7310), (-6610, 3218, -799)), 1, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0462 : BasePool := (.node gPool3p66_pool66_part_0460
    gPool3p66_pool66_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0463 : BasePool := (.leaf ⟨((-1055, -3218, 6574), (7310,
    -799,
    782), (370, 6610, 3295)), 1, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0464 : BasePool := (.leaf ⟨((-401, -4682, -5710), (-7190,
    -1055, 1370),
    (-1682, 5626, -4495)), 2, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0465 : BasePool := (.node gPool3p66_pool66_part_0463
    gPool3p66_pool66_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0466 : BasePool := (.node gPool3p66_pool66_part_0462
    gPool3p66_pool66_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0467 : BasePool := (.leaf ⟨((5185, 3470, -3970), (170,
    5455, 4990), (5270, -3590, 3745)), 4, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0468 : BasePool := (.leaf ⟨((-4131, 408, -6120), (5208,
    4131,
    -3240), (3240, -6120, -2595)), 0, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0469 : BasePool := (.node gPool3p66_pool66_part_0467
    gPool3p66_pool66_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0470 : BasePool := (.leaf ⟨((5729, -4522, -1190), (3430,
    2785, 5930), (-3178, -5146, 4255)), 2, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0471 : BasePool := (.leaf ⟨((1825, -5942, -4006), (-4250,
    2431,
    -5542), (5770, 3670, -2815)), 2, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0472 : BasePool := (.node gPool3p66_pool66_part_0470
    gPool3p66_pool66_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0473 : BasePool := (.node gPool3p66_pool66_part_0469
    gPool3p66_pool66_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0474 : BasePool := (.node gPool3p66_pool66_part_0466
    gPool3p66_pool66_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0475 : BasePool := (.node gPool3p66_pool66_part_0459
    gPool3p66_pool66_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0476 : BasePool := (.leaf ⟨((-1951,
    6782, -2210), (-7090, -2095, -170), (-782, 2074, 7055)), 2, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0477 : BasePool := (.leaf ⟨((-7105, 290,
    2030), (1190, 6545, 3230), (-1670, 3430, -6335)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0478 : BasePool := (.node gPool3p66_pool66_part_0476
    gPool3p66_pool66_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0479 : BasePool := (.leaf ⟨((7105, 1670,
    -1190), (2030, -6335, 3230), (-290, -3430, -6545)), 3, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0480 : BasePool := (.leaf ⟨((-5235, 180, 5220),
    (-3276, 5643, -3480), (-4068, -4776, -3915)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0481 : BasePool := (.node gPool3p66_pool66_part_0479
    gPool3p66_pool66_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0482 : BasePool := (.node gPool3p66_pool66_part_0478
    gPool3p66_pool66_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0483 : BasePool := (.leaf ⟨((-65,
    -2470, 6970), (-3470, -6145, -2210), (6530, -3290, -1105)), 3, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0484 : BasePool := (.leaf ⟨((1485,
    2676, 6732), (-4620, 5643, -1224), (-5580, -3960, 2805)), 0, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0485 : BasePool := (.node gPool3p66_pool66_part_0483
    gPool3p66_pool66_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0486 : BasePool := (.leaf ⟨((2849, -2890, 6182), (-682,
    6545, 3374), (-6790, -1870, 2255)), 1, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0487 : BasePool := (.leaf ⟨((3887, -3730, 5066), (3170,
    6305, 2210), (-5434, 1010, 4913)), 1, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0488 : BasePool := (.node gPool3p66_pool66_part_0486
    gPool3p66_pool66_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0489 : BasePool := (.node gPool3p66_pool66_part_0485
    gPool3p66_pool66_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0490 : BasePool := (.node gPool3p66_pool66_part_0482
    gPool3p66_pool66_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0491 : BasePool := (.leaf ⟨((1247, 4730, 5546), (-3190,
    -4705, 4730), (6554, -3190, 1247)), 1, 2,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0492 : BasePool := (.leaf ⟨((2239, 7030, 502), (-2602,
    335,
    6914), (6550, -2270, 2575)), 1, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0493 : BasePool := (.node gPool3p66_pool66_part_0491
    gPool3p66_pool66_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0494 : BasePool := (.leaf ⟨((2273, -1450, -6886), (7030,
    145, 2290), (-314, -7250, 1423)), 1, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0495 : BasePool := (.leaf ⟨((1393, -4130, 5974), (-7090,
    545, 2030), (-1574, -6110, -3857)), 1, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0496 : BasePool := (.node gPool3p66_pool66_part_0494
    gPool3p66_pool66_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0497 : BasePool := (.node gPool3p66_pool66_part_0493
    gPool3p66_pool66_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0498 : BasePool := (.leaf ⟨((4913, 5510, 434), (5270,
    -4495,
    -2590), (-1666, 2030, -6913)), 1, 2,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0499 : BasePool := (.leaf ⟨((145, 4930, -5510), (7106,
    -1615, -1258), (-2042, -5270, -4769)), 1, 3, 2,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0500 : BasePool := (.node gPool3p66_pool66_part_0498
    gPool3p66_pool66_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0501 : BasePool := (.leaf ⟨((2977, -6110, 2914), (-6110,
    -1055, 4030), (-2914, -4030, -5473)), 1, 3,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0502 : BasePool := (.leaf ⟨((-4655, 1330, 5590), (-5746,
    -1105, -4522), (22, -7190, 1729)), 1, 3, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0503 : BasePool := (.node gPool3p66_pool66_part_0501
    gPool3p66_pool66_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0504 : BasePool := (.node gPool3p66_pool66_part_0500
    gPool3p66_pool66_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0505 : BasePool := (.node gPool3p66_pool66_part_0497
    gPool3p66_pool66_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0506 : BasePool := (.node gPool3p66_pool66_part_0490
    gPool3p66_pool66_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0507 : BasePool := (.node gPool3p66_pool66_part_0475
    gPool3p66_pool66_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0508 : BasePool := (.node gPool3p66_pool66_part_0444
    gPool3p66_pool66_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0509 : BasePool := (.node gPool3p66_pool66_part_0381
    gPool3p66_pool66_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p66_pool66_part_0510 : BasePool := (.node gPool3p66_pool66_part_0254
    gPool3p66_pool66_part_0509)

/-- Generated certificate root. -/
noncomputable def pool66 : BasePool := gPool3p66_pool66_part_0510

theorem pool66_ok : poolValid 17 29 dirs17 dirs29 pool66 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
