/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p67 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool67` for the quad geo pool3p67 case. -/
noncomputable abbrev gPool3p67_pool67_part_0000 : BasePool := (.leaf ⟨((6239, -1870, -3502), (-3502,
    -5665, -3214), (-1870, 4370, -5665)), 1, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0001 : BasePool := (.leaf ⟨((-6001, 1310, 4118), (-4318,
    -2095, -5626), (170, -6970, 2465)), 1, 3, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0002 : BasePool := (.node gPool3p67_pool67_part_0000
    gPool3p67_pool67_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0003 : BasePool := (.leaf ⟨((-5185, -4570, 2630),
    (5066, -3295, 4262), (-1462, 4790, 5441)), 1, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0004 : BasePool := (.leaf ⟨((-6785, -2270, 1870),
    (-1198, -2161, -6970), (2686, -6698, 1615)), 1, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0005 : BasePool := (.node gPool3p67_pool67_part_0003
    gPool3p67_pool67_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0006 : BasePool := (.node gPool3p67_pool67_part_0002
    gPool3p67_pool67_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0007 : BasePool := (.leaf ⟨((-4159,
    -238, 6110), (-5650, 2975, -3730), (-2338, -6766, -1855)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0008 : BasePool := (.leaf ⟨((-1681, 2858,
    -6610), (-1430, -6785, -2570), (-7058, 694, 2095)), 1, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0009 : BasePool := (.node gPool3p67_pool67_part_0007
    gPool3p67_pool67_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0010 : BasePool := (.leaf ⟨((-2737,
    -3634, -5830), (-6766, 2513, 1610), (1190, 5930, -4255)), 1, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0011 : BasePool := (.leaf ⟨((2431, 5542,
    -4250), (2890, -4895, -4730), (-6358, -106, -3775)), 1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0012 : BasePool := (.node gPool3p67_pool67_part_0010
    gPool3p67_pool67_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0013 : BasePool := (.node gPool3p67_pool67_part_0009
    gPool3p67_pool67_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0014 : BasePool := (.node gPool3p67_pool67_part_0006
    gPool3p67_pool67_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0015 : BasePool := (.leaf ⟨((-2575, 2114, 6602), (-5230,
    -5215, -370), (4550, -4798, 3311)), 1, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0016 : BasePool := (.leaf ⟨((6385, -254, -3722), (3470,
    -2305, 6110), (-1370, -7022, -1871)), 1, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0017 : BasePool := (.node gPool3p67_pool67_part_0015
    gPool3p67_pool67_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0018 : BasePool := (.leaf ⟨((-5455, 2858, 4094), (3590,
    -1969, 6158), (3470, 6530, 65)), 1, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0019 : BasePool := (.leaf ⟨((-5185, 638, 5234), (-1870,
    6641, -2662), (-4930, -3190, -4495)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0020 : BasePool := (.node gPool3p67_pool67_part_0018
    gPool3p67_pool67_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0021 : BasePool := (.node gPool3p67_pool67_part_0017
    gPool3p67_pool67_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0022 : BasePool := (.leaf ⟨((3695, 2270, 5990), (-4930,
    5423, 986), (-4090, -4486, 4223)), 1, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0023 : BasePool := (.leaf ⟨((2975, -238, -6766), (5650,
    4159, 2338), (3730, -6110, 1855)), 1, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0024 : BasePool := (.node gPool3p67_pool67_part_0022
    gPool3p67_pool67_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0025 : BasePool := (.leaf ⟨((1825, -5942, 4006), (-4250,
    2431, 5542), (-5770, -3670, -2815)), 1, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0026 : BasePool := (.leaf ⟨((-5185, -4930, 1870), (-2386,
    -145, -6998), (4702, -5510, -1489)), 2, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0027 : BasePool := (.node gPool3p67_pool67_part_0025
    gPool3p67_pool67_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0028 : BasePool := (.node gPool3p67_pool67_part_0024
    gPool3p67_pool67_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0029 : BasePool := (.node gPool3p67_pool67_part_0021
    gPool3p67_pool67_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0030 : BasePool := (.node gPool3p67_pool67_part_0014
    gPool3p67_pool67_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0031 : BasePool := (.leaf ⟨((671, -4510, -5822), (-5822,
    -3905, 2354), (-4510, 4370,
    -3905)), 2, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0032 : BasePool := (.leaf ⟨((-1247, 3190, 6554), (4730,
    -4705, 3190), (5546, 4730,
    -1247)), 2, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0033 : BasePool := (.node gPool3p67_pool67_part_0031
    gPool3p67_pool67_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0034 : BasePool := (.leaf ⟨((3361, 6550, 698), (6298,
    -3425,
    1814), (1930, -230,
    -7135)), 2, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0035 : BasePool := (.leaf ⟨((6433, 2650, -2506), (-2330,
    6895, 1310), (2806, -350,
    6833)), 2, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0036 : BasePool := (.node gPool3p67_pool67_part_0034
    gPool3p67_pool67_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0037 : BasePool := (.node gPool3p67_pool67_part_0033
    gPool3p67_pool67_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0038 : BasePool := (.leaf ⟨((3247, 6250, -2254), (5270,
    -895, 5110),
    (4046, -3850, -4847)), 2, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0039 : BasePool := (.leaf ⟨((5423, 4370, -2486), (4930,
    -3905, 3890), (986,
    -4510, -5777)), 2, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0040 : BasePool := (.node gPool3p67_pool67_part_0038
    gPool3p67_pool67_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0041 : BasePool := (.leaf ⟨((-1055, 2470, 6890), (-7306,
    65,
    -1142),
    (-442, -6970, 2431)), 2, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0042 : BasePool := (.leaf ⟨((2641, -2690, 6362), (6638,
    -895, -3134), (1910,
    6830, 2095)), 2, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0043 : BasePool := (.node gPool3p67_pool67_part_0041
    gPool3p67_pool67_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0044 : BasePool := (.node gPool3p67_pool67_part_0040
    gPool3p67_pool67_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0045 : BasePool := (.node gPool3p67_pool67_part_0037
    gPool3p67_pool67_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0046 : BasePool := (.leaf ⟨((-6655, 470, 3190), (-2374,
    -5665, -4118), (2182, -4730, 5249)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0047 : BasePool := (.leaf ⟨((3857, 2030, 5974), (-6110,
    -545,
    4130), (1574, -7090, 1393)), 2, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0048 : BasePool := (.node gPool3p67_pool67_part_0046
    gPool3p67_pool67_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0049 : BasePool := (.leaf ⟨((-4223, -986, 5990), (4486,
    -5423,
    2270), (4090, 4930, 3695)), 2, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0050 : BasePool := (.leaf ⟨((1825, 2350, 6770), (62,
    -6991,
    2410),
    (7166, -538, -1745)), 2, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0051 : BasePool := (.node gPool3p67_pool67_part_0049
    gPool3p67_pool67_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0052 : BasePool := (.node gPool3p67_pool67_part_0048
    gPool3p67_pool67_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0053 : BasePool := (.leaf ⟨((-3233, -5306, 4010), (106,
    4417,
    5930), (-6650, 2650, -1855)), 2, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0054 : BasePool := (.leaf ⟨((-1871, 2878, -6550), (-2290,
    -6655,
    -2270), (-6778, 1454, 2575)), 2, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0055 : BasePool := (.node gPool3p67_pool67_part_0053
    gPool3p67_pool67_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0056 : BasePool := (.leaf ⟨((4927, -4286, 3470), (4814,
    1073,
    -5510), (2690, 5930, 3505)), 2, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0057 : BasePool := (.leaf ⟨((2975, 4250, -5270), (-6758,
    1519, -2590),
    (-406, 5858, 4495)), 2, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0058 : BasePool := (.node gPool3p67_pool67_part_0056
    gPool3p67_pool67_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0059 : BasePool := (.node gPool3p67_pool67_part_0055
    gPool3p67_pool67_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0060 : BasePool := (.node gPool3p67_pool67_part_0052
    gPool3p67_pool67_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0061 : BasePool := (.node gPool3p67_pool67_part_0045
    gPool3p67_pool67_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0062 : BasePool := (.node gPool3p67_pool67_part_0030
    gPool3p67_pool67_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0063 : BasePool := (.leaf ⟨((4591,
    562, -5770), (-5150, 3775, -3730), (2662, 6334, 2735)), 2, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0064 : BasePool := (.leaf ⟨((-3311, 4798,
    4550), (-370, -5215, 5230), (6602, 2114, 2575)), 2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0065 : BasePool := (.node gPool3p67_pool67_part_0063
    gPool3p67_pool67_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0066 : BasePool := (.leaf ⟨((-5887,
    -4234, 1450), (3034, -5537, -3850), (3290, -2470, 6145)), 2, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0067 : BasePool := (.leaf ⟨((-4913,
    -3866, 3950), (-5066, 5263, -1150), (-2210, -3470, -6145)), 2, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0068 : BasePool := (.node gPool3p67_pool67_part_0066
    gPool3p67_pool67_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0069 : BasePool := (.node gPool3p67_pool67_part_0065
    gPool3p67_pool67_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0070 : BasePool := (.leaf ⟨((5185, 1462, 5066), (2330,
    -7009, -362), (4730, 1850, -5375)), 2, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0071 : BasePool := (.leaf ⟨((-3745, -3970, 4990), (-290,
    5887, 4466), (-6370, 2066, -3137)), 2, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0072 : BasePool := (.node gPool3p67_pool67_part_0070
    gPool3p67_pool67_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0073 : BasePool := (.leaf ⟨((2975, -1666, 6562), (6770,
    785,
    -2870), (-50, 7162, 1841)), 2, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0074 : BasePool := (.leaf ⟨((3905, 986, 6202), (6070,
    -2465,
    -3430), (1610, 6902, -2111)), 2, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0075 : BasePool := (.node gPool3p67_pool67_part_0073
    gPool3p67_pool67_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0076 : BasePool := (.node gPool3p67_pool67_part_0072
    gPool3p67_pool67_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0077 : BasePool := (.node gPool3p67_pool67_part_0069
    gPool3p67_pool67_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0078 : BasePool := (.leaf ⟨((-5215, -4318, 2974), (-4130,
    799, -6082), (3230, -5950, -2975)), 2, 6, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0079 : BasePool := (.leaf ⟨((-2305, 254, -7022), (-3470,
    6385, 1370), (6110, 3722, -1871)), 2, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0080 : BasePool := (.node gPool3p67_pool67_part_0078
    gPool3p67_pool67_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0081 : BasePool := (.leaf ⟨((895, -6830, 2690), (-7250,
    -1247, -754), (1150, -2546, -6847)), 2, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0082 : BasePool := (.leaf ⟨((1745, -2134, 6862), (4730,
    -4975, -2750), (5410, 5038, 191)), 2, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0083 : BasePool := (.node gPool3p67_pool67_part_0081
    gPool3p67_pool67_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0084 : BasePool := (.node gPool3p67_pool67_part_0080
    gPool3p67_pool67_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0085 : BasePool := (.leaf ⟨((-145, 2630, 6910), (1450,
    -6767, 2606), (7250, 1406, -383)), 2, 6, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0086 : BasePool := (.leaf ⟨((-335, -2402, 6986), (-3970,
    -5839, -2198), (6230, -3850, -1025)), 2, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0087 : BasePool := (.node gPool3p67_pool67_part_0085
    gPool3p67_pool67_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0088 : BasePool := (.leaf ⟨((-2095, 3134, -6362), (6830,
    -895, -2690), (-1910, -6638, -2641)), 2, 6, 15,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0089 : BasePool := (.leaf ⟨((3905, -154, -6278), (6230,
    1025, 3850), (790, -7322, 671)), 2, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0090 : BasePool := (.node gPool3p67_pool67_part_0088
    gPool3p67_pool67_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0091 : BasePool := (.node gPool3p67_pool67_part_0087
    gPool3p67_pool67_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0092 : BasePool := (.node gPool3p67_pool67_part_0084
    gPool3p67_pool67_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0093 : BasePool := (.node gPool3p67_pool67_part_0077
    gPool3p67_pool67_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0094 : BasePool := (.leaf ⟨((-895, 6638, -3134), (-2690,
    2641, 6362), (6830, 1910,
    2095)), 2, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0095 : BasePool := (.leaf ⟨((-97, 1870, 7154), (3010,
    6545,
    -1670), (-6754, 2890, -847)),
    3, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0096 : BasePool := (.node gPool3p67_pool67_part_0094
    gPool3p67_pool67_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0097 : BasePool := (.leaf ⟨((-1247, 6830, -2546), (-7250,
    -895, 1150), (754, 2690, 6847)),
    3, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0098 : BasePool := (.leaf ⟨((1393, 6110, -3926), (-7150,
    1855, 350), (1274, 3730, 6257)), 3, 2, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0099 : BasePool := (.node gPool3p67_pool67_part_0097
    gPool3p67_pool67_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0100 : BasePool := (.node gPool3p67_pool67_part_0096
    gPool3p67_pool67_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0101 : BasePool := (.leaf ⟨((-6305, -3670, 1210), (3046,
    -3295, 5878), (-2378, 5510, 4321)),
    3, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0102 : BasePool := (.leaf ⟨((2095, -6670, 2410), (5774,
    145,
    -4618), (4118, 3190, 5249)), 3, 2,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0103 : BasePool := (.node gPool3p67_pool67_part_0101
    gPool3p67_pool67_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0104 : BasePool := (.leaf ⟨((2833, 6830, 106), (-5230,
    2095,
    4790), (4394, -1910, 5633)), 3, 3,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0105 : BasePool := (.leaf ⟨((2609, -890, -6862), (6662,
    2305, 2234), (1870, -6970, 1615)), 3, 3, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0106 : BasePool := (.node gPool3p67_pool67_part_0104
    gPool3p67_pool67_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0107 : BasePool := (.node gPool3p67_pool67_part_0103
    gPool3p67_pool67_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0108 : BasePool := (.node gPool3p67_pool67_part_0100
    gPool3p67_pool67_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0109 : BasePool := (.leaf ⟨((-2849, 290, -6818), (-1982,
    -7105, 526), (-6530, 2030,
    2815)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0110 : BasePool := (.leaf ⟨((-5551, 1270, 4718), (3718,
    -3535, 5326), (3170, 6370, 2015)),
    3, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0111 : BasePool := (.node gPool3p67_pool67_part_0109
    gPool3p67_pool67_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0112 : BasePool := (.leaf ⟨((-2255, 4970, 4990), (-106,
    5215, -5242), (-7042, -1670,
    -1519)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0113 : BasePool := (.leaf ⟨((-6655, -3170, 590), (2834,
    -5105, 4538), (-1538, 4310,
    5809)), 3, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0114 : BasePool := (.node gPool3p67_pool67_part_0112
    gPool3p67_pool67_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0115 : BasePool := (.node gPool3p67_pool67_part_0111
    gPool3p67_pool67_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0116 : BasePool := (.leaf ⟨((2785, 530, -6830), (-814,
    -7295, -898),
    (-6802, 1090, -2689)), 3, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0117 : BasePool := (.leaf ⟨((-4097, 2210, 5746), (6110,
    2305, 3470), (-754,
    6670, -3103)), 3, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0118 : BasePool := (.node gPool3p67_pool67_part_0116
    gPool3p67_pool67_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0119 : BasePool := (.leaf ⟨((-2767, -3950, 5606), (6670,
    -145, 3190),
    (-1594, 6250, 3617)), 3, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0120 : BasePool := (.leaf ⟨((4561, 5390, -2198), (5698,
    -4705, 286), (-1190,
    -1870, -7055)), 3, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0121 : BasePool := (.node gPool3p67_pool67_part_0119
    gPool3p67_pool67_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0122 : BasePool := (.node gPool3p67_pool67_part_0118
    gPool3p67_pool67_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0123 : BasePool := (.node gPool3p67_pool67_part_0115
    gPool3p67_pool67_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0124 : BasePool := (.node gPool3p67_pool67_part_0108
    gPool3p67_pool67_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0125 : BasePool := (.node gPool3p67_pool67_part_0093
    gPool3p67_pool67_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0126 : BasePool := (.node gPool3p67_pool67_part_0062
    gPool3p67_pool67_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0127 : BasePool := (.leaf ⟨((2353,
    950, 6946), (6970, -1105, -2210), (754, 7250, -1247)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0128 : BasePool := (.leaf ⟨((-4625, -5626,
    1282), (-5770, 4495, -1090), (50, -1682, -7201)), 3, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0129 : BasePool := (.node gPool3p67_pool67_part_0127
    gPool3p67_pool67_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0130 : BasePool := (.leaf ⟨((3775, -562,
    6334), (5150, 4591, -2662), (-3730, 5770, 2735)), 3, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0131 : BasePool := (.leaf ⟨((4145, 4270, -4390),
    (-5950, 4063, -1666), (1450, 4466, 5713)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0132 : BasePool := (.node gPool3p67_pool67_part_0130
    gPool3p67_pool67_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0133 : BasePool := (.node gPool3p67_pool67_part_0129
    gPool3p67_pool67_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0134 : BasePool := (.leaf ⟨((-1615,
    -5678, 4454), (1870, 4079, 5878), (-6970, 2410, 545)), 3, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0135 : BasePool := (.leaf ⟨((7057, 2210,
    26), (-2210, 7055, 170), (26, -170, 7393)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0136 : BasePool := (.node gPool3p67_pool67_part_0134
    gPool3p67_pool67_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0137 : BasePool := (.leaf ⟨((-1969, -3590,
    -6158), (-2858, -5455, 4094), (-6530, 3470, 65)), 4, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0138 : BasePool := (.leaf ⟨((1841, -50, 7162),
    (6562, 2975, -1666), (-2870, 6770, 785)), 4, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0139 : BasePool := (.node gPool3p67_pool67_part_0137
    gPool3p67_pool67_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0140 : BasePool := (.node gPool3p67_pool67_part_0136
    gPool3p67_pool67_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0141 : BasePool := (.node gPool3p67_pool67_part_0133
    gPool3p67_pool67_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0142 : BasePool := (.leaf ⟨((-4607, 3950, 4226), (-4930,
    145, -5510), (-3026, -6250, 2543)), 4, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0143 : BasePool := (.leaf ⟨((-2975, 4250, 5270), (-2282,
    -6049, 3590), (6374, -182, 3745)), 4, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0144 : BasePool := (.node gPool3p67_pool67_part_0142
    gPool3p67_pool67_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0145 : BasePool := (.leaf ⟨((3313, 2666, 6050), (3466,
    -6463, 950), (5630, 2410, -4145)), 4, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0146 : BasePool := (.leaf ⟨((2785,
    -3430, 5930), (4522, 5729, 1190), (-5146, 3178, 4255)), 4, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0147 : BasePool := (.node gPool3p67_pool67_part_0145
    gPool3p67_pool67_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0148 : BasePool := (.node gPool3p67_pool67_part_0144
    gPool3p67_pool67_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0149 : BasePool := (.leaf ⟨((-2975, -5950, 3230), (1618,
    2801, 6650), (-6574, 3382, 175)), 4, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0150 : BasePool := (.leaf ⟨((1711,
    -3598, 6230), (-2030, -6385, -3130), (6902, -986, -2465)), 4, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0151 : BasePool := (.node gPool3p67_pool67_part_0149
    gPool3p67_pool67_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0152 : BasePool := (.leaf ⟨((-3295, 1090, -6530), (370,
    7313, 1034), (6610, 134, -3313)), 4, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0153 : BasePool := (.leaf ⟨((1055,
    370, -7310), (4930, 5423, 986), (5410, -5014, 527)), 4, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0154 : BasePool := (.node gPool3p67_pool67_part_0152
    gPool3p67_pool67_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0155 : BasePool := (.node gPool3p67_pool67_part_0151
    gPool3p67_pool67_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0156 : BasePool := (.node gPool3p67_pool67_part_0148
    gPool3p67_pool67_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0157 : BasePool := (.node gPool3p67_pool67_part_0141
    gPool3p67_pool67_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0158 : BasePool := (.leaf ⟨((-145, 6250, -3950), (-5510,
    2543, 4226), (4930, 3026, 4607)), 4, 6, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0159 : BasePool := (.leaf ⟨((7105, -290, -2030), (-1450,
    -5887, -4234), (-1450, 4466, -5713)), 1, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0160 : BasePool := (.node gPool3p67_pool67_part_0158
    gPool3p67_pool67_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0161 : BasePool := (.leaf ⟨((5825, 2270, 3950), (2546,
    3695,
    -5878), (-3778, 5990, 2129)), 1, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0162 : BasePool := (.leaf ⟨((-1745, -3026, -6518),
    (-3970,
    -5185, 3470), (-5990, 4318, -401)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0163 : BasePool := (.node gPool3p67_pool67_part_0161
    gPool3p67_pool67_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0164 : BasePool := (.node gPool3p67_pool67_part_0160
    gPool3p67_pool67_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0165 : BasePool := (.leaf ⟨((847, 6754, -2890), (7154,
    -97,
    1870), (1670, -3010, -6545)), 2, 4, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0166 : BasePool := (.leaf ⟨((-1073, -7286, -670), (986,
    527,
    -7310), (7250, -1150, 895)), 2, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0167 : BasePool := (.node gPool3p67_pool67_part_0165
    gPool3p67_pool67_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0168 : BasePool := (.leaf ⟨((145, 3190, -6670), (4618,
    -5249, -2410), (-5774, -4118, -2095)), 2, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0169 : BasePool := (.leaf ⟨((3295, 4570, 4790), (-5510,
    -1073, 4814), (3670, -5714, 2927)), 2, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0170 : BasePool := (.node gPool3p67_pool67_part_0168
    gPool3p67_pool67_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0171 : BasePool := (.node gPool3p67_pool67_part_0167
    gPool3p67_pool67_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0172 : BasePool := (.node gPool3p67_pool67_part_0164
    gPool3p67_pool67_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0173 : BasePool := (.leaf ⟨((-1615, -2330, -6830), (4454,
    5185, -2822), (5678, -4730, 271)),
    4, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0174 : BasePool := (.leaf ⟨((-5711, -2002, 4250), (2290,
    4655, 5270), (-4102, 5386, -2975)), 4, 4,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0175 : BasePool := (.node gPool3p67_pool67_part_0173
    gPool3p67_pool67_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0176 : BasePool := (.leaf ⟨((-6385, 986, -3598), (3130,
    -2465, -6230), (-2030, -6902, 1711)), 1,
    6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0177 : BasePool := (.leaf ⟨((2767, -1490, 6694), (-6770,
    -1745, 2410), (1094, -7030, -2017)), 1, 3, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0178 : BasePool := (.node gPool3p67_pool67_part_0176
    gPool3p67_pool67_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0179 : BasePool := (.node gPool3p67_pool67_part_0175
    gPool3p67_pool67_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0180 : BasePool := (.leaf ⟨((2305, 6970, 890), (-5770,
    1343,
    4426), (4010, -2074, 5857)), 2,
    6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0181 : BasePool := (.leaf ⟨((145, 3190, -6670), (4250,
    5423,
    2686), (6050, -3886, -1727)), 2, 6, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0182 : BasePool := (.node gPool3p67_pool67_part_0180
    gPool3p67_pool67_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0183 : BasePool := (.leaf ⟨((3695, 6398, -314), (-5410,
    3311, 3802), (3430, -1670, 6335)), 2, 6, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0184 : BasePool := (.leaf ⟨((-6305, -1430, 3590), (-3170,
    -2015, -6370), (2210, -6970, 1105)), 2, 0, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0185 : BasePool := (.node gPool3p67_pool67_part_0183
    gPool3p67_pool67_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0186 : BasePool := (.node gPool3p67_pool67_part_0182
    gPool3p67_pool67_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0187 : BasePool := (.node gPool3p67_pool67_part_0179
    gPool3p67_pool67_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0188 : BasePool := (.node gPool3p67_pool67_part_0172
    gPool3p67_pool67_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0189 : BasePool := (.node gPool3p67_pool67_part_0157
    gPool3p67_pool67_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0190 : BasePool := (.leaf ⟨((3151, -518, -6670), (5110,
    4945, 2030),
    (4318, -5474, 2465)), 2, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0191 : BasePool := (.leaf ⟨((-5423, -370, 5014), (4930,
    1055, 5410), (-986,
    7310, -527)), 3, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0192 : BasePool := (.node gPool3p67_pool67_part_0190
    gPool3p67_pool67_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0193 : BasePool := (.leaf ⟨((5455, -4930, 790), (4990,
    5423,
    -614), (-170,
    986, 7327)), 3, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0194 : BasePool := (.leaf ⟨((-1745, -7166, 538), (-6770,
    1825, 2350), (-2410, 62,
    -6991)), 1, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0195 : BasePool := (.node gPool3p67_pool67_part_0193
    gPool3p67_pool67_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0196 : BasePool := (.node gPool3p67_pool67_part_0192
    gPool3p67_pool67_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0197 : BasePool := (.leaf ⟨((-6335, 2030, 3230), (3746,
    4495, 4522),
    (-722, 5510, -4879)), 4, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0198 : BasePool := (.leaf ⟨((2095, 6610, 2570), (-4790,
    3295, -4570), (-5230,
    -370, 5215)), 2, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0199 : BasePool := (.node gPool3p67_pool67_part_0197
    gPool3p67_pool67_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0200 : BasePool := (.leaf ⟨((6525, 2784, -2088), (2400,
    -6813, -1584), (-2520,
    720, -6915)), 0, 5, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0201 : BasePool := (.leaf ⟨((-4303, 3410, -4954), (-2050,
    4895, 5150), (5654, 4370,
    -1903)), 1, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0202 : BasePool := (.node gPool3p67_pool67_part_0200
    gPool3p67_pool67_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0203 : BasePool := (.node gPool3p67_pool67_part_0199
    gPool3p67_pool67_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0204 : BasePool := (.node gPool3p67_pool67_part_0196
    gPool3p67_pool67_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0205 : BasePool := (.leaf ⟨((-6001, 170, -4318), (-3382,
    4415,
    4874), (2690, 5930, -3505)), 1, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0206 : BasePool := (.leaf ⟨((6481, 3430, 958), (-3542,
    6415,
    994),
    (-370, -1330, 7265)), 1, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0207 : BasePool := (.node gPool3p67_pool67_part_0205
    gPool3p67_pool67_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0208 : BasePool := (.leaf ⟨((-385, -6670, 3170), (-4046,
    -2465,
    -5678), (6178, -2030, -3521)), 1, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0209 : BasePool := (.leaf ⟨((-719, -170, -7358), (-5258,
    5185, 394),
    (5150, 5270, -625)), 1, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0210 : BasePool := (.node gPool3p67_pool67_part_0208
    gPool3p67_pool67_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0211 : BasePool := (.node gPool3p67_pool67_part_0207
    gPool3p67_pool67_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0212 : BasePool := (.leaf ⟨((-5441, -2630, -4262),
    (-1462,
    -5185, 5066), (-4790, 4570, 3295)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0213 : BasePool := (.leaf ⟨((-1519, -4990, 5242), (7042,
    -2255,
    -106), (1670, 4970, 5215)), 2, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0214 : BasePool := (.node gPool3p67_pool67_part_0212
    gPool3p67_pool67_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0215 : BasePool := (.leaf ⟨((2015, 6998, -1286), (1430,
    911,
    7198), (6970, -2210, -1105)), 2, 5, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0216 : BasePool := (.leaf ⟨((5825, 3502, -2914), (-3950,
    6239, -398),
    (2270, 1870, 6785)), 3, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0217 : BasePool := (.node gPool3p67_pool67_part_0215
    gPool3p67_pool67_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0218 : BasePool := (.node gPool3p67_pool67_part_0214
    gPool3p67_pool67_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0219 : BasePool := (.node gPool3p67_pool67_part_0211
    gPool3p67_pool67_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0220 : BasePool := (.node gPool3p67_pool67_part_0204
    gPool3p67_pool67_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0221 : BasePool := (.leaf ⟨((-5425, -1142,
    -4894), (-2650, 6769, 1358), (4270, 2750, -5375)), 3, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0222 : BasePool := (.leaf ⟨((-4895, 4730,
    -2890), (-106, 3775, 6358), (5542, 4250, -2431)), 4, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0223 : BasePool := (.node gPool3p67_pool67_part_0221
    gPool3p67_pool67_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0224 : BasePool := (.leaf ⟨((-1265, 7286,
    2), (6070, 1055, -4090), (-4030, -698, -6161)), 4, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0225 : BasePool := (.leaf ⟨((-2095, 6830, 1910),
    (-5230, -2833, 4394), (4790, -106, 5633)), 1, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0226 : BasePool := (.node gPool3p67_pool67_part_0224
    gPool3p67_pool67_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0227 : BasePool := (.node gPool3p67_pool67_part_0223
    gPool3p67_pool67_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0228 : BasePool := (.leaf ⟨((-1055,
    -6070, -4090), (1370, -4223, 5914), (-7190, 86, 1727)), 4, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0229 : BasePool := (.leaf ⟨((-5455, -3590,
    -3470), (-4990, 3745, 3970), (-170, 5270, -5185)), 4, 0, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0230 : BasePool := (.node gPool3p67_pool67_part_0228
    gPool3p67_pool67_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0231 : BasePool := (.leaf ⟨((-4495,
    -5626, 1682), (1370, 1055, 7190), (-5710, 4682, 401)), 1, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0232 : BasePool := (.leaf ⟨((3775, -1234,
    -6238), (3730, 6305, 1010), (5150, -3662, 3841)), 4, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0233 : BasePool := (.node gPool3p67_pool67_part_0231
    gPool3p67_pool67_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0234 : BasePool := (.node gPool3p67_pool67_part_0230
    gPool3p67_pool67_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0235 : BasePool := (.node gPool3p67_pool67_part_0227
    gPool3p67_pool67_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0236 : BasePool := (.leaf ⟨((-6545, -2890, -1870),
    (-2890,
    2431, 6358), (-1870, 6358, -3281)), 4, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0237 : BasePool := (.leaf ⟨((-4131, 6120, 408), (-3240,
    -2595, 6120), (5208, 3240, 4131)), 0, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0238 : BasePool := (.node gPool3p67_pool67_part_0236
    gPool3p67_pool67_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0239 : BasePool := (.leaf ⟨((-2095, -6970, 1310), (5626,
    -2465, -4118), (4318, -170, 6001)), 1, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0240 : BasePool := (.leaf ⟨((6001, 3382, -2690), (170,
    4415,
    5930), (4318, -4874, 3505)), 1, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0241 : BasePool := (.node gPool3p67_pool67_part_0239
    gPool3p67_pool67_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0242 : BasePool := (.node gPool3p67_pool67_part_0238
    gPool3p67_pool67_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0243 : BasePool := (.leaf ⟨((-2305, 254, 7022), (-3470,
    6385, -1370), (-6110, -3722, -1871)), 1, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0244 : BasePool := (.leaf ⟨((-7135, -1870, -530), (-1342,
    3281, 6490), (-1406, 6358, -3505)), 2, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0245 : BasePool := (.node gPool3p67_pool67_part_0243
    gPool3p67_pool67_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0246 : BasePool := (.leaf ⟨((65, -3142, 6694), (2470,
    6319,
    2942), (-6970, 2210, 1105)), 2, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0247 : BasePool := (.leaf ⟨((2927, -6686, -1190), (-6286,
    -2177, -3230), (2570, 2290, -6545)), 4, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0248 : BasePool := (.node gPool3p67_pool67_part_0246
    gPool3p67_pool67_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0249 : BasePool := (.node gPool3p67_pool67_part_0245
    gPool3p67_pool67_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0250 : BasePool := (.node gPool3p67_pool67_part_0242
    gPool3p67_pool67_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0251 : BasePool := (.node gPool3p67_pool67_part_0235
    gPool3p67_pool67_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0252 : BasePool := (.node gPool3p67_pool67_part_0220
    gPool3p67_pool67_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0253 : BasePool := (.node gPool3p67_pool67_part_0189
    gPool3p67_pool67_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0254 : BasePool := (.node gPool3p67_pool67_part_0126
    gPool3p67_pool67_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0255 : BasePool := (.leaf ⟨((-7105, -1270, -1610), (2030,
    -3535,
    -6170), (290, -6370, 3745)), 2, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0256 : BasePool := (.leaf ⟨((5215, 4130, 3230), (4970,
    -5345, -1190),
    (1670, 3010, -6545)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0257 : BasePool := (.node gPool3p67_pool67_part_0255
    gPool3p67_pool67_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0258 : BasePool := (.leaf ⟨((-4415, 1870, 5630), (4642,
    -3281, 4730),
    (3694, 6358, 785)), 2, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0259 : BasePool := (.leaf ⟨((2595, -6120, 3240), (-4968,
    765, 5424), (-4824,
    -4080, -3843)), 0, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0260 : BasePool := (.node gPool3p67_pool67_part_0258
    gPool3p67_pool67_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0261 : BasePool := (.node gPool3p67_pool67_part_0257
    gPool3p67_pool67_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0262 : BasePool := (.leaf ⟨((-5489, -2798, -4090),
    (-4930,
    2465,
    4930), (-502, 6386, -3695)), 2, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0263 : BasePool := (.leaf ⟨((-2815, 3670, -5770), (-5542,
    2431, 4250),
    (4006, 5942, 1825)), 3, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0264 : BasePool := (.node gPool3p67_pool67_part_0262
    gPool3p67_pool67_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0265 : BasePool := (.leaf ⟨((6385, -3502, -1286), (-3470,
    -6511,
    502), (-1370, 170, -7265)), 3, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0266 : BasePool := (.leaf ⟨((3745, -6170, -1610), (4054,
    3745, -4922),
    (4922, 1610, 5279)), 1, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0267 : BasePool := (.node gPool3p67_pool67_part_0265
    gPool3p67_pool67_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0268 : BasePool := (.node gPool3p67_pool67_part_0264
    gPool3p67_pool67_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0269 : BasePool := (.node gPool3p67_pool67_part_0261
    gPool3p67_pool67_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0270 : BasePool := (.leaf ⟨((2305, 6442, 2806),
    (-4010, 3631, -5042), (-5770, 50, 4625)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0271 : BasePool := (.leaf ⟨((7343, 826, -290), (-874,
    7057, -2030), (50, 2050, 7105)), 4, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0272 : BasePool := (.node gPool3p67_pool67_part_0270
    gPool3p67_pool67_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0273 : BasePool := (.leaf ⟨((-3617, 6250, -1594), (3190,
    145, -6670), (-5606, -3950, -2767)), 2, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0274 : BasePool := (.leaf ⟨((785, 5630, 4730), (3694,
    -4415,
    4642), (6358, 1870, -3281)), 1, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0275 : BasePool := (.node gPool3p67_pool67_part_0273
    gPool3p67_pool67_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0276 : BasePool := (.node gPool3p67_pool67_part_0272
    gPool3p67_pool67_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0277 : BasePool := (.leaf ⟨((-527, -2414, -6970),
    (7310, -1105, -170), (-986, -6902, 2465)), 2, 4, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0278 : BasePool := (.leaf ⟨((-1615, 2686, 6698), (-4930,
    -5423, 986), (5270, -4250, 2975)), 3, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0279 : BasePool := (.node gPool3p67_pool67_part_0277
    gPool3p67_pool67_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0280 : BasePool := (.leaf ⟨((-895, 1150, 7250), (3850,
    -6145, 1450), (6250, 3950, 145)), 3, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0281 : BasePool := (.leaf ⟨((765, -4080, 6120), (-1104,
    -6147,
    -3960), (7272, -504, -1245)), 0, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0282 : BasePool := (.node gPool3p67_pool67_part_0280
    gPool3p67_pool67_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0283 : BasePool := (.node gPool3p67_pool67_part_0279
    gPool3p67_pool67_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0284 : BasePool := (.node gPool3p67_pool67_part_0276
    gPool3p67_pool67_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0285 : BasePool := (.node gPool3p67_pool67_part_0269
    gPool3p67_pool67_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0286 : BasePool := (.leaf ⟨((-1035,
    6120, -4020), (4248, -2805, -5364), (-5964, -3060, -3123)), 0, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0287 : BasePool := (.leaf ⟨((1485,
    -4620, -5580), (-7212, -405, -1584), (684, 5760, -4587)), 0, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0288 : BasePool := (.node gPool3p67_pool67_part_0286
    gPool3p67_pool67_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0289 : BasePool := (.leaf ⟨((-765, -3480, -6480), (408,
    -6525, 3456), (-7344, 0, 867)), 0, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0290 : BasePool := (.leaf ⟨((-6525,
    -3456, 408), (0, -867, -7344), (3480, -6480, 765)), 0, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0291 : BasePool := (.node gPool3p67_pool67_part_0289
    gPool3p67_pool67_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0292 : BasePool := (.node gPool3p67_pool67_part_0288
    gPool3p67_pool67_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0293 : BasePool := (.leaf ⟨((-2273, -6914, 1310), (-2414,
    -527, -6970), (6610, -2570, -2095)), 2, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0294 : BasePool := (.leaf ⟨((383, 7250, -1406), (6910,
    145,
    2630), (2606, -1450, -6767)), 2, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0295 : BasePool := (.node gPool3p67_pool67_part_0293
    gPool3p67_pool67_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0296 : BasePool := (.leaf ⟨((1055, -4930, 5410), (6914,
    2465, 898), (-2402, 4930, 4961)), 2, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0297 : BasePool := (.leaf ⟨((-3103,
    -6670, 754), (5570, -2095, 4390), (-3746, 2410, 5903)), 2, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0298 : BasePool := (.node gPool3p67_pool67_part_0296
    gPool3p67_pool67_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0299 : BasePool := (.node gPool3p67_pool67_part_0295
    gPool3p67_pool67_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0300 : BasePool := (.node gPool3p67_pool67_part_0292
    gPool3p67_pool67_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0301 : BasePool := (.leaf ⟨((-5713, 2030, 4234), (2030,
    -4945, 5110), (4234, 5110, 3263)), 2, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0302 : BasePool := (.leaf ⟨((5777, 530, -4586), (-1090,
    7295, -530), (4486, 1090, 5777)), 2, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0303 : BasePool := (.node gPool3p67_pool67_part_0301
    gPool3p67_pool67_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0304 : BasePool := (.leaf ⟨((-3295, -370, 6610), (6574,
    -1055, 3218), (782, 7310, 799)), 2, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0305 : BasePool := (.leaf ⟨((-3745,
    290, 6370), (-3970, -5887, -2066), (4990, -4466, 3137)), 2, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0306 : BasePool := (.node gPool3p67_pool67_part_0304
    gPool3p67_pool67_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0307 : BasePool := (.node gPool3p67_pool67_part_0303
    gPool3p67_pool67_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0308 : BasePool := (.leaf ⟨((2255, -4990, -4970), (-1870,
    4607, -5474), (6790, 2926, 143)), 2, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0309 : BasePool := (.leaf ⟨((1025, -7294, 658), (-4270,
    -1135, -5930), (5950, 442, -4369)), 2, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0310 : BasePool := (.node gPool3p67_pool67_part_0308
    gPool3p67_pool67_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0311 : BasePool := (.leaf ⟨((6655, -470, -3190), (1430,
    -6127, 3886), (-2890, -4114, -5423)), 2, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0312 : BasePool := (.leaf ⟨((-2767, 1594, -6670), (-5606,
    3617, 3190), (3950, 6250, -145)), 3, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0313 : BasePool := (.node gPool3p67_pool67_part_0311
    gPool3p67_pool67_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0314 : BasePool := (.node gPool3p67_pool67_part_0310
    gPool3p67_pool67_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0315 : BasePool := (.node gPool3p67_pool67_part_0307
    gPool3p67_pool67_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0316 : BasePool := (.node gPool3p67_pool67_part_0300
    gPool3p67_pool67_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0317 : BasePool := (.node gPool3p67_pool67_part_0285
    gPool3p67_pool67_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0318 : BasePool := (.leaf ⟨((-5455, -3590, 3470), (2858,
    1969, 6530), (-4094, 6158,
    -65)), 3, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0319 : BasePool := (.leaf ⟨((-6545, 290, 3430), (3298,
    2639,
    6070), (-986, 6902, -2465)),
    3, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0320 : BasePool := (.node gPool3p67_pool67_part_0318
    gPool3p67_pool67_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0321 : BasePool := (.leaf ⟨((-2431, 442, -6970), (-2890,
    6655, 1430), (6358, 3194, -2015)),
    3, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0322 : BasePool := (.leaf ⟨((1055, 4930, -5410), (-6914,
    2465, 898), (2402, 4930, 4961)), 3, 2, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0323 : BasePool := (.node gPool3p67_pool67_part_0321
    gPool3p67_pool67_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0324 : BasePool := (.node gPool3p67_pool67_part_0320
    gPool3p67_pool67_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0325 : BasePool := (.leaf ⟨((-2161, 6970, -1198), (-6698,
    -1615, 2686), (2270, 1870, 6785)),
    3, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0326 : BasePool := (.leaf ⟨((1601, -3890, -6082), (-4418,
    -5455, 2326), (-5710, 3130, -3505)), 3,
    2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0327 : BasePool := (.node gPool3p67_pool67_part_0325
    gPool3p67_pool67_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0328 : BasePool := (.leaf ⟨((-5567, 3170, 3694), (-2270,
    -6655, 2290), (4306, 590, 5983)), 3,
    2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0329 : BasePool := (.leaf ⟨((-799, -2750, 6818), (4318,
    5375, 2674), (-5950, 4270, 1025)), 3, 2, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0330 : BasePool := (.node gPool3p67_pool67_part_0328
    gPool3p67_pool67_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0331 : BasePool := (.node gPool3p67_pool67_part_0327
    gPool3p67_pool67_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0332 : BasePool := (.node gPool3p67_pool67_part_0324
    gPool3p67_pool67_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0333 : BasePool := (.leaf ⟨((5729, 3430, -3178), (-4522,
    2785, -5146), (-1190, 5930,
    4255)), 3, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0334 : BasePool := (.leaf ⟨((-2177, 3230, 6286), (-2290,
    -6545, 2570), (6686, -1190,
    2927)), 3, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0335 : BasePool := (.node gPool3p67_pool67_part_0333
    gPool3p67_pool67_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0336 : BasePool := (.leaf ⟨((-5215, 370, -5230), (-686,
    7265, 1198), (5198, 1330,
    -5089)), 3, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0337 : BasePool := (.leaf ⟨((3775, 4250, -4730), (1882,
    -6001, -3890), (-6074, 782,
    -4145)), 3, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0338 : BasePool := (.node gPool3p67_pool67_part_0336
    gPool3p67_pool67_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0339 : BasePool := (.node gPool3p67_pool67_part_0335
    gPool3p67_pool67_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0340 : BasePool := (.leaf ⟨((-5249, 782, -5150), (-4930,
    1615, 5270),
    (1682, 7174, -625)), 3, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0341 : BasePool := (.leaf ⟨((3745, 3590, -5270), (-182,
    -6049, -4250), (-6374,
    2282, -2975)), 3, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0342 : BasePool := (.node gPool3p67_pool67_part_0340
    gPool3p67_pool67_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0343 : BasePool := (.leaf ⟨((-2575, -4550, -5230),
    (-6602,
    3311, 370),
    (2114, 4798, -5215)), 3, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0344 : BasePool := (.leaf ⟨((4769, 958, 5570), (5650,
    -625,
    -4730), (-142,
    7306, -1135)), 3, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0345 : BasePool := (.node gPool3p67_pool67_part_0343
    gPool3p67_pool67_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0346 : BasePool := (.node gPool3p67_pool67_part_0342
    gPool3p67_pool67_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0347 : BasePool := (.node gPool3p67_pool67_part_0339
    gPool3p67_pool67_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0348 : BasePool := (.node gPool3p67_pool67_part_0332
    gPool3p67_pool67_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0349 : BasePool := (.leaf ⟨((2095, 2570, 6610),
    (6970, 527, -2414), (-1310, 6914, -2273)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0350 : BasePool := (.leaf ⟨((1855, -2650, -6650), (-5510,
    3857, -3074), (4570, 5726, -1007)), 3, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0351 : BasePool := (.node gPool3p67_pool67_part_0349
    gPool3p67_pool67_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0352 : BasePool := (.leaf ⟨((1105, -5230, 5110),
    (5950, 3647, 2446), (-4250, 3746, 4753)), 3, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0353 : BasePool := (.leaf ⟨((-1035, -6120, 4020),
    (-4248, -2805, -5364), (5964, -3060, -3123)), 0, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0354 : BasePool := (.node gPool3p67_pool67_part_0352
    gPool3p67_pool67_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0355 : BasePool := (.node gPool3p67_pool67_part_0351
    gPool3p67_pool67_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0356 : BasePool := (.leaf ⟨((6545,
    1670, 3010), (986, -7105, 1798), (3298, -1190, -6511)), 2, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0357 : BasePool := (.leaf ⟨((895, 5110,
    5270), (3850, -4847, 4046), (6250, 2254, -3247)), 2, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0358 : BasePool := (.node gPool3p67_pool67_part_0356
    gPool3p67_pool67_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0359 : BasePool := (.leaf ⟨((1485, 4620,
    5580), (7212, -405, -1584), (-684, 5760, -4587)), 0, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0360 : BasePool := (.leaf ⟨((3857, -2926, 5590),
    (3074, 6593, 1330), (-5510, 1630, 4655)), 2, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0361 : BasePool := (.node gPool3p67_pool67_part_0359
    gPool3p67_pool67_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0362 : BasePool := (.node gPool3p67_pool67_part_0358
    gPool3p67_pool67_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0363 : BasePool := (.node gPool3p67_pool67_part_0355
    gPool3p67_pool67_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0364 : BasePool := (.leaf ⟨((1745, 4730, 5410), (-2134,
    -4975, 5038), (6862, -2750, 191)), 2, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0365 : BasePool := (.leaf ⟨((-2431, -442, 6970), (2890,
    6655, 1430), (-6358, 3194, -2015)), 2, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0366 : BasePool := (.node gPool3p67_pool67_part_0364
    gPool3p67_pool67_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0367 : BasePool := (.leaf ⟨((671, 4690, 5678), (-3122,
    5345,
    -4046), (-6670, -2030, 2465)), 3, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0368 : BasePool := (.leaf ⟨((-1135, -4270, -5930), (4730,
    4145, -3890), (5570, -4390, 2095)), 2, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0369 : BasePool := (.node gPool3p67_pool67_part_0367
    gPool3p67_pool67_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0370 : BasePool := (.node gPool3p67_pool67_part_0366
    gPool3p67_pool67_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0371 : BasePool := (.leaf ⟨((4145, 2606, 5542), (5630,
    -4255, -2210), (2410, 5458, -4369)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0372 : BasePool := (.leaf ⟨((3425, -3746, 5378), (-5230,
    2095, 4790), (-3950, -6022, -1679)), 3, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0373 : BasePool := (.node gPool3p67_pool67_part_0371
    gPool3p67_pool67_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0374 : BasePool := (.leaf ⟨((1343, -7174, -1190), (6970,
    1615, -1870), (2074, -782, 7055)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0375 : BasePool := (.leaf ⟨((1343, 7174, 1190), (-6970,
    1615, -1870), (-2074, -782, 7055)), 3, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0376 : BasePool := (.node gPool3p67_pool67_part_0374
    gPool3p67_pool67_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0377 : BasePool := (.node gPool3p67_pool67_part_0373
    gPool3p67_pool67_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0378 : BasePool := (.node gPool3p67_pool67_part_0370
    gPool3p67_pool67_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0379 : BasePool := (.node gPool3p67_pool67_part_0363
    gPool3p67_pool67_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0380 : BasePool := (.node gPool3p67_pool67_part_0348
    gPool3p67_pool67_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0381 : BasePool := (.node gPool3p67_pool67_part_0317
    gPool3p67_pool67_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0382 : BasePool := (.leaf ⟨((1937, 2834, 6550), (1534,
    6463,
    -3250),
    (-6970, 2210, 1105)), 2, 4, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0383 : BasePool := (.leaf ⟨((-2767, -1594, 6670), (5606,
    3617, 3190), (-3950,
    6250, -145)), 2, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0384 : BasePool := (.node gPool3p67_pool67_part_0382
    gPool3p67_pool67_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0385 : BasePool := (.leaf ⟨((-6545, -290, -3430), (-3298,
    2639, 6070), (986,
    6902, -2465)), 2, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0386 : BasePool := (.leaf ⟨((5825, 554, 4522), (230,
    7295,
    -1190), (-4550, 1078,
    5729)), 2, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0387 : BasePool := (.node gPool3p67_pool67_part_0385
    gPool3p67_pool67_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0388 : BasePool := (.node gPool3p67_pool67_part_0384
    gPool3p67_pool67_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0389 : BasePool := (.leaf ⟨((-3505, 5510, -3470), (-5930,
    -1073, 4286),
    (2690, 4814, 4927)), 2, 5, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0390 : BasePool := (.leaf ⟨((1105, 5230, -5110), (-5950,
    3647, 2446), (4250,
    3746, 4753)), 2, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0391 : BasePool := (.node gPool3p67_pool67_part_0389
    gPool3p67_pool67_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0392 : BasePool := (.leaf ⟨((3857, 2926, -5590), (-3074,
    6593, 1330), (5510,
    1630, 4655)), 3, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0393 : BasePool := (.leaf ⟨((-4415, 3422, 4846), (-5630,
    -4321, -2078), (1870,
    -4930, 5185)), 3, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0394 : BasePool := (.node gPool3p67_pool67_part_0392
    gPool3p67_pool67_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0395 : BasePool := (.node gPool3p67_pool67_part_0391
    gPool3p67_pool67_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0396 : BasePool := (.node gPool3p67_pool67_part_0388
    gPool3p67_pool67_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0397 : BasePool := (.leaf ⟨((-3521, 4022, 5110), (4250,
    -2975, 5270), (4922, 5446, -895)), 3, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0398 : BasePool := (.leaf ⟨((3915, -2088, -5916), (-3480,
    -6525,
    0), (-5220, 2784, -4437)), 0, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0399 : BasePool := (.node gPool3p67_pool67_part_0397
    gPool3p67_pool67_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0400 : BasePool := (.leaf ⟨((-1615, -2686, -6698), (4930,
    -5423,
    986), (-5270, -4250, 2975)), 2, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0401 : BasePool := (.leaf ⟨((-6545, 3298, 986), (1870,
    5185,
    -4930),
    (-2890, -4114, -5423)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0402 : BasePool := (.node gPool3p67_pool67_part_0400
    gPool3p67_pool67_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0403 : BasePool := (.node gPool3p67_pool67_part_0399
    gPool3p67_pool67_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0404 : BasePool := (.leaf ⟨((-3521, -4022, -5110),
    (-4250,
    -2975, 5270), (-4922, 5446, -895)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0405 : BasePool := (.leaf ⟨((2639, 5198, -4550), (-6670,
    3185,
    -230), (1798, 4186, 5825)), 2, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0406 : BasePool := (.node gPool3p67_pool67_part_0404
    gPool3p67_pool67_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0407 : BasePool := (.leaf ⟨((-5345, 4886, 1498), (-4970,
    -4465, -3170), (-1190, -3298, 6511)), 3, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0408 : BasePool := (.leaf ⟨((-145, 3422, -6554), (5510,
    -4321, -2378), (-4930, -4930, -2465)), 2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0409 : BasePool := (.node gPool3p67_pool67_part_0407
    gPool3p67_pool67_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0410 : BasePool := (.node gPool3p67_pool67_part_0406
    gPool3p67_pool67_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0411 : BasePool := (.node gPool3p67_pool67_part_0403
    gPool3p67_pool67_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0412 : BasePool := (.node gPool3p67_pool67_part_0396
    gPool3p67_pool67_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0413 : BasePool := (.leaf ⟨((545, -5878, -4454), (-2410,
    4079, -5678), (6970, 1870, -1615)), 2, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0414 : BasePool := (.leaf ⟨((895, -4922, -5446), (-5110,
    3521, -4022), (5270, 4250, -2975)), 2, 5, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0415 : BasePool := (.node gPool3p67_pool67_part_0413
    gPool3p67_pool67_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0416 : BasePool := (.leaf ⟨((1105, 5950, 4250), (-6370,
    -1327, 3514), (3590, -4186, 4927)), 2, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0417 : BasePool := (.leaf ⟨((5185, -3026, -4318), (670,
    6385, -3670), (5230, 2182, 4751)), 2, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0418 : BasePool := (.node gPool3p67_pool67_part_0416
    gPool3p67_pool67_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0419 : BasePool := (.node gPool3p67_pool67_part_0415
    gPool3p67_pool67_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0420 : BasePool := (.leaf ⟨((2095, 5626, -4318), (-6970,
    2465, -170), (1310, 4118, 6001)), 2, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0421 : BasePool := (.leaf ⟨((1855, -5510, -4570), (-2650,
    3857, -5726), (6650, 3074, -1007)), 2, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0422 : BasePool := (.node gPool3p67_pool67_part_0420
    gPool3p67_pool67_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0423 : BasePool := (.leaf ⟨((929, 622, 7310), (-4990,
    5455,
    170), (-5378, -4954, 1105)), 3, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0424 : BasePool := (.leaf ⟨((-5215, -3962, 3434), (4570,
    -5809, 238), (2570, 2290, 6545)), 3, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0425 : BasePool := (.node gPool3p67_pool67_part_0423
    gPool3p67_pool67_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0426 : BasePool := (.node gPool3p67_pool67_part_0422
    gPool3p67_pool67_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0427 : BasePool := (.node gPool3p67_pool67_part_0419
    gPool3p67_pool67_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0428 : BasePool := (.leaf ⟨((-6305, 134, 3862), (-1430,
    6785, -2570), (-3590, -2938, -5759)), 3, 5,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0429 : BasePool := (.leaf ⟨((-3905, -4510, -4370), (3890,
    -5777, 2486), (-4930, -986, 5423)), 3, 6, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0430 : BasePool := (.node gPool3p67_pool67_part_0428
    gPool3p67_pool67_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0431 : BasePool := (.leaf ⟨((-4365, 5796, -1428), (3780,
    4053, 4896), (4620, 2160, -5355)), 0, 6, 4,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0432 : BasePool := (.leaf ⟨((-3915, -5220, -3480),
    (-2844,
    5133, -4500), (5592, -1044, -4725)), 0, 1, 16,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0433 : BasePool := (.node gPool3p67_pool67_part_0431
    gPool3p67_pool67_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0434 : BasePool := (.node gPool3p67_pool67_part_0430
    gPool3p67_pool67_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0435 : BasePool := (.leaf ⟨((-4655, -1630, -5510),
    (-1330,
    -6593, 3074), (-5590, 2926,
    3857)), 3, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0436 : BasePool := (.leaf ⟨((3915, 2088, 5916), (3480,
    -6525, 0), (5220, 2784, -4437)), 0,
    6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0437 : BasePool := (.node gPool3p67_pool67_part_0435
    gPool3p67_pool67_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0438 : BasePool := (.leaf ⟨((-5249, -1682, 4930), (-3190,
    -4495, -4930), (4118, -5626, 2465)),
    1, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0439 : BasePool := (.leaf ⟨((-3505, -2690, -5930),
    (-6490,
    895, 3430), (-530, 6830, -2785)), 4, 0,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0440 : BasePool := (.node gPool3p67_pool67_part_0438
    gPool3p67_pool67_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0441 : BasePool := (.node gPool3p67_pool67_part_0437
    gPool3p67_pool67_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0442 : BasePool := (.node gPool3p67_pool67_part_0434
    gPool3p67_pool67_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0443 : BasePool := (.node gPool3p67_pool67_part_0427
    gPool3p67_pool67_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0444 : BasePool := (.node gPool3p67_pool67_part_0412
    gPool3p67_pool67_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0445 : BasePool := (.leaf ⟨((5643, 1224, -4620), (3960,
    2805,
    5580), (2676, -6732, 1485)), 0, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0446 : BasePool := (.leaf ⟨((-2997, 3480, -5796), (-4296,
    3915, 4572),
    (5220, 5220, 435)), 0, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0447 : BasePool := (.node gPool3p67_pool67_part_0445
    gPool3p67_pool67_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0448 : BasePool := (.leaf ⟨((4415, 170, -5930), (-1870,
    7055, -1190),
    (5630, 2210, 4255)), 2, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0449 : BasePool := (.leaf ⟨((4495, 2330, 5390), (4930,
    -5185, -1870), (3190,
    4730, -4705)), 4, 0, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0450 : BasePool := (.node gPool3p67_pool67_part_0448
    gPool3p67_pool67_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0451 : BasePool := (.node gPool3p67_pool67_part_0447
    gPool3p67_pool67_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0452 : BasePool := (.leaf ⟨((1827, 2136, 6840), (-3480,
    6435,
    -1080), (-6264, -2952, 2595)), 0, 1, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0453 : BasePool := (.leaf ⟨((765, 4080, -6120), (1104,
    -6147,
    -3960), (-7272, -504, -1245)), 0, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0454 : BasePool := (.node gPool3p67_pool67_part_0452
    gPool3p67_pool67_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0455 : BasePool := (.leaf ⟨((145, -6910, -2630), (5510,
    1855, -4570), (4930, -1870, 5185)), 3, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0456 : BasePool := (.leaf ⟨((-405, -4620, 5760), (-7212,
    1485,
    684), (-1584, -5580, -4587)), 0, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0457 : BasePool := (.node gPool3p67_pool67_part_0455
    gPool3p67_pool67_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0458 : BasePool := (.node gPool3p67_pool67_part_0454
    gPool3p67_pool67_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0459 : BasePool := (.node gPool3p67_pool67_part_0451
    gPool3p67_pool67_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0460 : BasePool := (.leaf ⟨((-5133, -4356,
    3060), (-5220, 3285, -4080), (1044, -4992, -5355)), 0, 4, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0461 : BasePool := (.leaf ⟨((-7125, -1188,
    1584), (-1980, 4275, -5700), (0, -5916, -4437)), 0, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0462 : BasePool := (.node gPool3p67_pool67_part_0460
    gPool3p67_pool67_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0463 : BasePool := (.leaf ⟨((3151, 4318,
    5110), (6670, -2465, -2030), (518, 5474, -4945)), 1, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0464 : BasePool := (.leaf ⟨((-143, -5474, -4970),
    (2926, -4607, 4990), (-6790, -1870, 2255)), 1, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0465 : BasePool := (.node gPool3p67_pool67_part_0463
    gPool3p67_pool67_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0466 : BasePool := (.node gPool3p67_pool67_part_0462
    gPool3p67_pool67_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0467 : BasePool := (.leaf ⟨((-1343,
    2326, -6890), (2074, -6593, -2630), (-6970, -2410, 545)), 1, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0468 : BasePool := (.leaf ⟨((1025,
    -4270, -5950), (7294, 1135, 442), (658, -5930, 4369)), 1, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0469 : BasePool := (.node gPool3p67_pool67_part_0467
    gPool3p67_pool67_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0470 : BasePool := (.leaf ⟨((2609,
    -1870, 6662), (-6862, -1615, 2234), (890, -6970, -2305)), 1, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0471 : BasePool := (.leaf ⟨((-2575, 2270,
    -6550), (1454, -6655, -2878), (-6778, -2290, 1871)), 1, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0472 : BasePool := (.node gPool3p67_pool67_part_0470
    gPool3p67_pool67_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0473 : BasePool := (.node gPool3p67_pool67_part_0469
    gPool3p67_pool67_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0474 : BasePool := (.node gPool3p67_pool67_part_0466
    gPool3p67_pool67_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0475 : BasePool := (.node gPool3p67_pool67_part_0459
    gPool3p67_pool67_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0476 : BasePool := (.leaf ⟨((3521, 4922, 4250), (5110,
    895,
    -5270), (-4022, 5446, -2975)), 1, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0477 : BasePool := (.leaf ⟨((1153, 5746, 4510), (4654,
    -4097, 4030), (5630, 2210, -4255)), 1, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0478 : BasePool := (.node gPool3p67_pool67_part_0476
    gPool3p67_pool67_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0479 : BasePool := (.leaf ⟨((5249, 1682, 4930), (-5150,
    625,
    5270), (782, -7174, 1615)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0480 : BasePool := (.leaf ⟨((-1153, -4654, -5630), (5746,
    -4097, 2210), (-4510, -4030, 4255)), 2, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0481 : BasePool := (.node gPool3p67_pool67_part_0479
    gPool3p67_pool67_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0482 : BasePool := (.node gPool3p67_pool67_part_0478
    gPool3p67_pool67_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0483 : BasePool := (.leaf ⟨((3505, 3130, -5710), (2326,
    5455, 4418), (6082, -3890, 1601)), 2, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0484 : BasePool := (.leaf ⟨((-545, -2630, 6890), (7366,
    145,
    638), (-362, 6910, 2609)), 2, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0485 : BasePool := (.node gPool3p67_pool67_part_0483
    gPool3p67_pool67_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0486 : BasePool := (.leaf ⟨((-625, 4730, 5650), (-7306,
    -1135, 142), (958, -5570, 4769)), 2, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0487 : BasePool := (.leaf ⟨((-6785, -1430, 2570), (134,
    6305, 3862), (-2938, 3590, -5759)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0488 : BasePool := (.node gPool3p67_pool67_part_0486
    gPool3p67_pool67_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0489 : BasePool := (.node gPool3p67_pool67_part_0485
    gPool3p67_pool67_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0490 : BasePool := (.node gPool3p67_pool67_part_0482
    gPool3p67_pool67_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0491 : BasePool := (.leaf ⟨((3311, -370, -6602), (-4798,
    -5215, -2114), (-4550, 5230, -2575)), 2,
    2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0492 : BasePool := (.leaf ⟨((3569, -670, 6442), (2942,
    -6385, -2294), (5770, 3670, -2815)), 2, 2, 15,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0493 : BasePool := (.node gPool3p67_pool67_part_0491
    gPool3p67_pool67_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0494 : BasePool := (.leaf ⟨((-5825, -230, 4550), (4186,
    -3185, 5198), (1798, 6670, 2639)), 2, 2, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0495 : BasePool := (.leaf ⟨((209, 4370, 5962), (2462,
    -5665,
    4066), (6970, 1870, -1615)), 2, 2, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0496 : BasePool := (.node gPool3p67_pool67_part_0494
    gPool3p67_pool67_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0497 : BasePool := (.node gPool3p67_pool67_part_0493
    gPool3p67_pool67_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0498 : BasePool := (.leaf ⟨((2975, -5950, -3230), (-5858,
    -4031, 2030), (-3394, 1742, -6335)), 2,
    4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0499 : BasePool := (.leaf ⟨((2465, 2030, 6670), (4318,
    -5999, 230), (5474, 3818, -3185)), 2, 4, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0500 : BasePool := (.node gPool3p67_pool67_part_0498
    gPool3p67_pool67_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0501 : BasePool := (.leaf ⟨((-145, 4250, -6050), (-3190,
    5423, 3886), (6670, 2686, 1727)), 2, 6, 2,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0502 : BasePool := (.leaf ⟨((-5345, -1190, 4970), (-5110,
    1343, -5174), (-70, -7174, -1793)), 2, 6, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0503 : BasePool := (.node gPool3p67_pool67_part_0501
    gPool3p67_pool67_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0504 : BasePool := (.node gPool3p67_pool67_part_0500
    gPool3p67_pool67_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0505 : BasePool := (.node gPool3p67_pool67_part_0497
    gPool3p67_pool67_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0506 : BasePool := (.node gPool3p67_pool67_part_0490
    gPool3p67_pool67_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0507 : BasePool := (.node gPool3p67_pool67_part_0475
    gPool3p67_pool67_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0508 : BasePool := (.node gPool3p67_pool67_part_0444
    gPool3p67_pool67_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0509 : BasePool := (.node gPool3p67_pool67_part_0381
    gPool3p67_pool67_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p67_pool67_part_0510 : BasePool := (.node gPool3p67_pool67_part_0254
    gPool3p67_pool67_part_0509)

/-- Generated certificate root. -/
noncomputable def pool67 : BasePool := gPool3p67_pool67_part_0510

theorem pool67_ok : poolValid 17 29 dirs17 dirs29 pool67 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
