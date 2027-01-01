/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p31 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool31` for the quad geo pool3p31 case. -/
noncomputable abbrev gPool3p31_pool31_part_0000 : BasePool := (.leaf ⟨((-4577, -5614, -1490), (2114,
    -3377, 6230), (-5410, 3430, 3695)), 3, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0001 : BasePool := (.leaf ⟨((1105, 7310, -170), (5378,
    -929,
    -4990), (-4954, 622, -5455)), 3, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0002 : BasePool := (.node gPool3p31_pool31_part_0000
    gPool3p31_pool31_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0003 : BasePool := (.leaf ⟨((-6593, 3074, 1330), (-2926,
    -3857, -5590), (-1630, -5510, 4655)), 3, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0004 : BasePool := (.leaf ⟨((-385, -4046, -6178), (-6670,
    -2465, 2030), (-3170, 5678, -3521)), 3, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0005 : BasePool := (.node gPool3p31_pool31_part_0003
    gPool3p31_pool31_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0006 : BasePool := (.node gPool3p31_pool31_part_0002
    gPool3p31_pool31_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0007 : BasePool := (.leaf ⟨((-3535, 3718,
    -5326), (1270, -5551, -4718), (-6370, -3170, 2015)), 3, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0008 : BasePool := (.leaf ⟨((2785, 3674,
    5782), (3430, 4655, -4610), (-5930, 4418, 49)), 3, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0009 : BasePool := (.node gPool3p31_pool31_part_0007
    gPool3p31_pool31_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0010 : BasePool := (.leaf ⟨((545, -2030,
    -7090), (6110, -3857, 1574), (-4130, -5974, 1393)), 3, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0011 : BasePool := (.leaf ⟨((-3905, -5458,
    3106), (3890, 769, 6242), (-4930, 4930, 2465)), 3, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0012 : BasePool := (.node gPool3p31_pool31_part_0010
    gPool3p31_pool31_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0013 : BasePool := (.node gPool3p31_pool31_part_0009
    gPool3p31_pool31_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0014 : BasePool := (.node gPool3p31_pool31_part_0006
    gPool3p31_pool31_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0015 : BasePool := (.leaf ⟨((-5665, -4118, -2374),
    (-4730,
    5249, 2182), (470, 3190, -6655)), 3, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0016 : BasePool := (.leaf ⟨((335, 7366, -562), (-7030,
    145,
    -2290), (-2270, 638, 7009)), 3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0017 : BasePool := (.node gPool3p31_pool31_part_0015
    gPool3p31_pool31_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0018 : BasePool := (.leaf ⟨((2465, 5626, 4118), (-170,
    4415,
    -5930), (-6970, 1882, 1601)), 3, 5, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0019 : BasePool := (.leaf ⟨((1105, -1330, -7190), (5950,
    -4063, 1666), (-4250, -6034, 463)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0020 : BasePool := (.node gPool3p31_pool31_part_0018
    gPool3p31_pool31_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0021 : BasePool := (.node gPool3p31_pool31_part_0017
    gPool3p31_pool31_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0022 : BasePool := (.leaf ⟨((1855, -6766, 2338), (3730,
    2975, 5650), (-6110, -238, 4159)), 3, 6, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0023 : BasePool := (.leaf ⟨((-2735, -6826, -782), (5770,
    -1825, -4250), (3730, -2182, 6001)), 3, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0024 : BasePool := (.node gPool3p31_pool31_part_0022
    gPool3p31_pool31_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0025 : BasePool := (.leaf ⟨((3695, -6386, -502), (4930,
    2465, 4930), (-4090, -2798, 5489)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0026 : BasePool := (.leaf ⟨((-3505, -6446, -922), (3470,
    -2735, 5930), (-5510, 2378, 4321)), 3, 6, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0027 : BasePool := (.node gPool3p31_pool31_part_0025
    gPool3p31_pool31_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0028 : BasePool := (.node gPool3p31_pool31_part_0024
    gPool3p31_pool31_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0029 : BasePool := (.node gPool3p31_pool31_part_0021
    gPool3p31_pool31_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0030 : BasePool := (.node gPool3p31_pool31_part_0014
    gPool3p31_pool31_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0031 : BasePool := (.leaf ⟨((4145, -4730, 3890), (950,
    5137,
    5234), (-6050, -2434,
    3487)), 3, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0032 : BasePool := (.leaf ⟨((2465, -6386, 2798), (4930,
    3695, 4090), (-4930, 502, 5489)),
    3, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0033 : BasePool := (.node gPool3p31_pool31_part_0031
    gPool3p31_pool31_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0034 : BasePool := (.leaf ⟨((2975, -6374, 2282), (5270,
    3745, 3590), (-4250, 182, 6049)),
    3, 6, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0035 : BasePool := (.leaf ⟨((-545, -2410, -6970), (5878,
    4079, -1870), (4454, -5678, 1615)), 4, 1,
    1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0036 : BasePool := (.node gPool3p31_pool31_part_0034
    gPool3p31_pool31_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0037 : BasePool := (.node gPool3p31_pool31_part_0033
    gPool3p31_pool31_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0038 : BasePool := (.leaf ⟨((4495, -3190, -4930), (5098,
    -961, 5270), (-2914, -6602,
    1615)), 4, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0039 : BasePool := (.leaf ⟨((-719, 7358, 170), (-5150,
    -625,
    5270), (5258, 394, 5185)), 4,
    1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0040 : BasePool := (.node gPool3p31_pool31_part_0038
    gPool3p31_pool31_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0041 : BasePool := (.leaf ⟨((-6929, 2378, 1010), (-170,
    2465, -6970), (-2578, -6554, -2255)),
    4, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0042 : BasePool := (.leaf ⟨((2641, 6638, 1910), (-2690,
    -895, 6830), (6362, -3134, 2095)), 4, 1,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0043 : BasePool := (.node gPool3p31_pool31_part_0041
    gPool3p31_pool31_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0044 : BasePool := (.node gPool3p31_pool31_part_0040
    gPool3p31_pool31_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0045 : BasePool := (.node gPool3p31_pool31_part_0037
    gPool3p31_pool31_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0046 : BasePool := (.leaf ⟨((-65, -6970, -2470), (6694,
    -1105, 2942), (-3142,
    -2210, 6319)), 4, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0047 : BasePool := (.leaf ⟨((-1025, -4270, -5950), (2674,
    5375, -4318), (6818,
    -2750, 799)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0048 : BasePool := (.node gPool3p31_pool31_part_0046
    gPool3p31_pool31_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0049 : BasePool := (.leaf ⟨((-1423, -7250, -314), (2290,
    -145, -7030), (6886,
    -1450, 2273)), 4, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0050 : BasePool := (.leaf ⟨((-6335, 1670, -3430), (-1366,
    5215, 5062), (3562, 4970,
    -4159)), 4, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0051 : BasePool := (.node gPool3p31_pool31_part_0049
    gPool3p31_pool31_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0052 : BasePool := (.node gPool3p31_pool31_part_0048
    gPool3p31_pool31_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0053 : BasePool := (.leaf ⟨((1937, 6550, -2834), (-6970,
    1105, -2210),
    (-1534, 3250, 6463)), 4, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0054 : BasePool := (.leaf ⟨((3505, -3130, -5710), (-2326,
    5455, -4418),
    (6082, 3890, 1601)), 4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0055 : BasePool := (.node gPool3p31_pool31_part_0053
    gPool3p31_pool31_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0056 : BasePool := (.leaf ⟨((-1871, -6550, -2878), (6778,
    -2575,
    1454), (-2290, -2270, 6655)), 4, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0057 : BasePool := (.leaf ⟨((5345, -4130, 3010), (-3934,
    -545, 6238),
    (-3262, -6110, -2591)), 4, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0058 : BasePool := (.node gPool3p31_pool31_part_0056
    gPool3p31_pool31_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0059 : BasePool := (.node gPool3p31_pool31_part_0055
    gPool3p31_pool31_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0060 : BasePool := (.node gPool3p31_pool31_part_0052
    gPool3p31_pool31_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0061 : BasePool := (.node gPool3p31_pool31_part_0045
    gPool3p31_pool31_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0062 : BasePool := (.node gPool3p31_pool31_part_0030
    gPool3p31_pool31_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0063 : BasePool := (.leaf ⟨((-1615,
    4930, -5270), (-2914, 4495, 5098), (6602, 3190, 961)), 4, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0064 : BasePool := (.leaf ⟨((-2095, -6830,
    -1910), (3134, 895, -6638), (6362, -2690, 2641)), 4, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0065 : BasePool := (.node gPool3p31_pool31_part_0063
    gPool3p31_pool31_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0066 : BasePool := (.leaf ⟨((1423,
    -2290, -6886), (7250, 145, 1450), (-314, -7030, 2273)), 4, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0067 : BasePool := (.leaf ⟨((-1121, 2030,
    7022), (-1778, 6815, -2254), (-7090, -2030, -545)), 4, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0068 : BasePool := (.node gPool3p31_pool31_part_0066
    gPool3p31_pool31_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0069 : BasePool := (.node gPool3p31_pool31_part_0065
    gPool3p31_pool31_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0070 : BasePool := (.leaf ⟨((-97, 3010, 6754), (1870,
    6545,
    -2890), (-7154, 1670, -847)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0071 : BasePool := (.leaf ⟨((-5215, -4970, -1670), (106,
    2255, -7042), (5242, -4990, -1519)), 4, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0072 : BasePool := (.node gPool3p31_pool31_part_0070
    gPool3p31_pool31_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0073 : BasePool := (.leaf ⟨((5185, 4730, 2330), (5066,
    -5375, -362), (1462, 1850, -7009)), 4, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0074 : BasePool := (.leaf ⟨((-4879, 2470, 4978), (-4522,
    -5615, -1646), (3230, -4130, 5215)), 4, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0075 : BasePool := (.node gPool3p31_pool31_part_0073
    gPool3p31_pool31_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0076 : BasePool := (.node gPool3p31_pool31_part_0072
    gPool3p31_pool31_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0077 : BasePool := (.node gPool3p31_pool31_part_0069
    gPool3p31_pool31_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0078 : BasePool := (.leaf ⟨((-4607, -4990, -2926), (1870,
    2255, -6790), (5474, -4970, -143)), 4, 2,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0079 : BasePool := (.leaf ⟨((-4321, 4930, -3422), (-2078,
    -5185, -4846), (-5630, -1870, 4415)), 4, 3, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0080 : BasePool := (.node gPool3p31_pool31_part_0078
    gPool3p31_pool31_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0081 : BasePool := (.leaf ⟨((-5263, 3010, 4234), (4690,
    5345, 2030), (-2234, 4130, -5713)), 4, 3, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0082 : BasePool := (.leaf ⟨((-5777, 3890, 2486), (-4510,
    -3905, -4370), (-986, -4930, 5423)), 4, 3, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0083 : BasePool := (.node gPool3p31_pool31_part_0081
    gPool3p31_pool31_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0084 : BasePool := (.node gPool3p31_pool31_part_0080
    gPool3p31_pool31_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0085 : BasePool := (.leaf ⟨((929, 1930, 7078), (-5878,
    4465,
    -446), (-4390, -5570, 2095)),
    4, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0086 : BasePool := (.leaf ⟨((4063, -4270, 4466), (-5950,
    -4145, 1450), (1666, -4390, -5713)), 4,
    3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0087 : BasePool := (.node gPool3p31_pool31_part_0085
    gPool3p31_pool31_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0088 : BasePool := (.leaf ⟨((1615, -1870, -6970), (2686,
    6785, -1198), (6698, -2270, 2161)),
    4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0089 : BasePool := (.leaf ⟨((2737, -6766, 1190), (-6866,
    -2737, 230), (230, -1190, -7295)), 4, 4,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0090 : BasePool := (.node gPool3p31_pool31_part_0088
    gPool3p31_pool31_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0091 : BasePool := (.node gPool3p31_pool31_part_0087
    gPool3p31_pool31_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0092 : BasePool := (.node gPool3p31_pool31_part_0084
    gPool3p31_pool31_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0093 : BasePool := (.node gPool3p31_pool31_part_0077
    gPool3p31_pool31_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0094 : BasePool := (.leaf ⟨((497, -4046, -6170), (6446,
    3247, -1610),
    (3590, -5270, 3745)), 4, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0095 : BasePool := (.leaf ⟨((-2639, 6902, 290), (3590,
    1105,
    6370), (5902,
    2414, -3745)), 4, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0096 : BasePool := (.node gPool3p31_pool31_part_0094
    gPool3p31_pool31_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0097 : BasePool := (.leaf ⟨((-7057, 826, 2050), (-874,
    -7343, -50), (2030,
    -290, 7105)), 4, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0098 : BasePool := (.leaf ⟨((3073, 5786, -3430), (2486,
    2527, 6490), (6250, -3850,
    -895)), 4, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0099 : BasePool := (.node gPool3p31_pool31_part_0097
    gPool3p31_pool31_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0100 : BasePool := (.node gPool3p31_pool31_part_0096
    gPool3p31_pool31_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0101 : BasePool := (.leaf ⟨((-1777, -6914, 1930), (4786,
    -2623, -4990),
    (5350, 50, 5105)), 4, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0102 : BasePool := (.leaf ⟨((-6655, 2290, -2270), (-2878,
    -1871, 6550), (1454,
    6778, 2575)), 4, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0103 : BasePool := (.node gPool3p31_pool31_part_0101
    gPool3p31_pool31_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0104 : BasePool := (.leaf ⟨((1343, -5174, 5110), (7174,
    1793, -70), (-1190,
    4970, 5345)), 4, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0105 : BasePool := (.leaf ⟨((6305, -3170, -2210), (3730,
    3887, 5066), (-1010, -5434,
    4913)), 4, 5, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0106 : BasePool := (.node gPool3p31_pool31_part_0104
    gPool3p31_pool31_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0107 : BasePool := (.node gPool3p31_pool31_part_0103
    gPool3p31_pool31_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0108 : BasePool := (.node gPool3p31_pool31_part_0100
    gPool3p31_pool31_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0109 : BasePool := (.leaf ⟨((2465, -6902, -986), (3430,
    2111,
    -6202), (6070, 1610, 3905)), 4, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0110 : BasePool := (.leaf ⟨((4145, -6050, -950), (3890,
    3487, -5234),
    (4730, 2434, 5137)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0111 : BasePool := (.node gPool3p31_pool31_part_0109
    gPool3p31_pool31_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0112 : BasePool := (.leaf ⟨((-5345, 4130, -3010), (-2030,
    -5713,
    -4234), (-4690, -2234, 5263)), 4, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0113 : BasePool := (.leaf ⟨((2015, -4718, 5326), (3170,
    5551, 3718),
    (-6370, 1270, 3535)), 4, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0114 : BasePool := (.node gPool3p31_pool31_part_0112
    gPool3p31_pool31_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0115 : BasePool := (.node gPool3p31_pool31_part_0111
    gPool3p31_pool31_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0116 : BasePool := (.leaf ⟨((-1055, -2158, -6994), (6110,
    3631, -2042), (4030, -6070, 1265)), 4, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0117 : BasePool := (.leaf ⟨((-4895, 5150, -2050), (-2050,
    -4223, -5714), (-5150, -3214, 4223)), 4, 5, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0118 : BasePool := (.node gPool3p31_pool31_part_0116
    gPool3p31_pool31_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0119 : BasePool := (.leaf ⟨((3425, 22, -6554),
    (6550, -271, 3422), (-230, -7390, -145)), 4, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0120 : BasePool := (.leaf ⟨((-4255, 5830, -1610), (1190,
    2737, 6766), (5930, 3634, -2513)), 4, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0121 : BasePool := (.node gPool3p31_pool31_part_0119
    gPool3p31_pool31_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0122 : BasePool := (.node gPool3p31_pool31_part_0118
    gPool3p31_pool31_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0123 : BasePool := (.node gPool3p31_pool31_part_0115
    gPool3p31_pool31_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0124 : BasePool := (.node gPool3p31_pool31_part_0108
    gPool3p31_pool31_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0125 : BasePool := (.node gPool3p31_pool31_part_0093
    gPool3p31_pool31_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0126 : BasePool := (.node gPool3p31_pool31_part_0062
    gPool3p31_pool31_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0127 : BasePool := (.leaf ⟨((-1105, 4954, -5378), (170,
    5455, 4990), (7310, 622, -929)), 4, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0128 : BasePool := (.leaf ⟨((385, -6538, 3434), (7370,
    559,
    238), (-470, 3410, 6545)), 4, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0129 : BasePool := (.node gPool3p31_pool31_part_0127
    gPool3p31_pool31_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0130 : BasePool := (.leaf ⟨((-2095, 6970, -1310), (2570,
    -527, -6914), (-6610, -2414, -2273)), 4, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0131 : BasePool := (.leaf ⟨((1135, -442, -7294), (5930,
    4369, 658), (4270, -5950, 1025)), 4, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0132 : BasePool := (.node gPool3p31_pool31_part_0130
    gPool3p31_pool31_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0133 : BasePool := (.node gPool3p31_pool31_part_0129
    gPool3p31_pool31_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0134 : BasePool := (.leaf ⟨((-4655, 5510, -1630), (-5590,
    -3857, 2926), (1330, 3074, 6593)), 4, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0135 : BasePool := (.leaf ⟨((5615, -4802, -314), (-4130,
    -4561, -4102), (2470, 3290, -6145)), 4, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0136 : BasePool := (.node gPool3p31_pool31_part_0134
    gPool3p31_pool31_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0137 : BasePool := (.leaf ⟨((-3745, 4054, -4922), (-6170,
    -3745, 1610), (-1610, 4922, 5279)), 4, 6, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0138 : BasePool := (.leaf ⟨((-2095, -3890, -5930), (7090,
    -1297, -1654), (-170, -6154, 4097)), 4, 6, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0139 : BasePool := (.node gPool3p31_pool31_part_0137
    gPool3p31_pool31_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0140 : BasePool := (.node gPool3p31_pool31_part_0136
    gPool3p31_pool31_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0141 : BasePool := (.node gPool3p31_pool31_part_0133
    gPool3p31_pool31_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0142 : BasePool := (.leaf ⟨((-5665, 4618, 1126), (-470,
    1199, -7282), (-4730, -5650,
    -625)), 4, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0143 : BasePool := (.leaf ⟨((-4255, 4030, 4510), (-2210,
    4097, -5746), (-5630, -4654,
    -1153)), 4, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0144 : BasePool := (.node gPool3p31_pool31_part_0142
    gPool3p31_pool31_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0145 : BasePool := (.leaf ⟨((-4975, -638, 5434), (-2750,
    6641, -1738), (-4730,
    -3190, -4705)), 4, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0146 : BasePool := (.leaf ⟨((-3505, -2690, -5930), (3470,
    4927, -4286), (5510,
    -4814, -1073)), 4, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0147 : BasePool := (.node gPool3p31_pool31_part_0145
    gPool3p31_pool31_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0148 : BasePool := (.node gPool3p31_pool31_part_0144
    gPool3p31_pool31_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0149 : BasePool := (.leaf ⟨((1025, 7294, 658), (4270,
    -1135,
    5930), (5950, -442, -4369)), 4, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0150 : BasePool := (.leaf ⟨((1615, 4646, 5522), (5270,
    -4625, 2350),
    (4930, 3422, -4321)), 4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0151 : BasePool := (.node gPool3p31_pool31_part_0149
    gPool3p31_pool31_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0152 : BasePool := (.leaf ⟨((799, -7310, 782), (-5950,
    -1105,
    -4250), (4318, -170, -6001)), 2, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0153 : BasePool := (.leaf ⟨((5185, 5066, -1462), (5270,
    -4913, 1666),
    (170, -2210, -7055)), 4, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0154 : BasePool := (.node gPool3p31_pool31_part_0152
    gPool3p31_pool31_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0155 : BasePool := (.node gPool3p31_pool31_part_0151
    gPool3p31_pool31_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0156 : BasePool := (.node gPool3p31_pool31_part_0148
    gPool3p31_pool31_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0157 : BasePool := (.node gPool3p31_pool31_part_0141
    gPool3p31_pool31_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0158 : BasePool := (.leaf ⟨((145, 5510,
    -4930), (-2290, -4655, -5270), (-7030, 1630, 1615)), 4, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0159 : BasePool := (.leaf ⟨((2095, 5570,
    -4390), (-5930, -1135, -4270), (-3890, 4730, 4145)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0160 : BasePool := (.node gPool3p31_pool31_part_0158
    gPool3p31_pool31_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0161 : BasePool := (.leaf ⟨((7295,
    -70, 1210), (-670, -6385, 3670), (1010, -3730, -6305)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0162 : BasePool := (.leaf ⟨((765, -4080,
    6120), (6480, 3285, 1380), (-3480, 5220, 3915)), 0, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0163 : BasePool := (.node gPool3p31_pool31_part_0161
    gPool3p31_pool31_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0164 : BasePool := (.node gPool3p31_pool31_part_0160
    gPool3p31_pool31_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0165 : BasePool := (.leaf ⟨((5455,
    -170, -4990), (-3470, 5185, -3970), (3590, 5270, 3745)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0166 : BasePool := (.leaf ⟨((2095, -6670,
    -2410), (-170, 2465, -6970), (7090, 2030, 545)), 4, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0167 : BasePool := (.node gPool3p31_pool31_part_0165
    gPool3p31_pool31_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0168 : BasePool := (.leaf ⟨((-867, 6480,
    -3456), (7344, 765, -408), (0, -3480, -6525)), 0, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0169 : BasePool := (.leaf ⟨((1485, -6180, -3780),
    (-7044, -2133, 720), (-1692, 3456, -6315)), 0, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0170 : BasePool := (.node gPool3p31_pool31_part_0168
    gPool3p31_pool31_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0171 : BasePool := (.node gPool3p31_pool31_part_0167
    gPool3p31_pool31_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0172 : BasePool := (.node gPool3p31_pool31_part_0164
    gPool3p31_pool31_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0173 : BasePool := (.leaf ⟨((405, 7308, -1056), (-7380,
    435,
    180), (240, 1044, 7317)), 0, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0174 : BasePool := (.leaf ⟨((6385,
    -1370, 3470), (-2030, 4495, 5510), (-3130, -5710, 3505)), 2, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0175 : BasePool := (.node gPool3p31_pool31_part_0173
    gPool3p31_pool31_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0176 : BasePool := (.leaf ⟨((-1899, 5868, 4080), (6732,
    51,
    3060), (2400, 4500, -5355)), 0, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0177 : BasePool := (.leaf ⟨((-693,
    -7260, 1224), (2724, -1395, -6732), (6840, -180, 2805)), 0, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0178 : BasePool := (.node gPool3p31_pool31_part_0176
    gPool3p31_pool31_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0179 : BasePool := (.node gPool3p31_pool31_part_0175
    gPool3p31_pool31_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0180 : BasePool := (.leaf ⟨((1245, -3960, 6120), (6840,
    2781, 408), (-2520, 5592, 4131)), 0, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0181 : BasePool := (.leaf ⟨((-3915,
    2088, -5916), (1080, -6645, -3060), (-6180, -2484, 3213)), 0, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0182 : BasePool := (.node gPool3p31_pool31_part_0180
    gPool3p31_pool31_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0183 : BasePool := (.leaf ⟨((5809, -1538, 4310), (590,
    -6655, -3170), (4538, 2834, -5105)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0184 : BasePool := (.leaf ⟨((-5423, 4930, 986), (370,
    -1055,
    7310), (5014, 5410, 527)), 2, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0185 : BasePool := (.node gPool3p31_pool31_part_0183
    gPool3p31_pool31_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0186 : BasePool := (.node gPool3p31_pool31_part_0182
    gPool3p31_pool31_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0187 : BasePool := (.node gPool3p31_pool31_part_0179
    gPool3p31_pool31_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0188 : BasePool := (.node gPool3p31_pool31_part_0172
    gPool3p31_pool31_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0189 : BasePool := (.node gPool3p31_pool31_part_0157
    gPool3p31_pool31_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0190 : BasePool := (.leaf ⟨((7105, -1670, 1190), (986,
    6545,
    3298), (-1798, -3010, 6511)),
    2, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0191 : BasePool := (.leaf ⟨((-5425, 3230, 3850), (1826,
    6545, -2918), (-4682, -1190, -5599)), 2, 3,
    2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0192 : BasePool := (.node gPool3p31_pool31_part_0190
    gPool3p31_pool31_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0193 : BasePool := (.leaf ⟨((7343, -874, -50), (826,
    7057,
    -2050), (290, 2030, 7105)), 2, 4, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0194 : BasePool := (.leaf ⟨((-1615, -4066, 5962), (-1870,
    -5665, -4370), (6970, -2462, 209)), 2, 5, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0195 : BasePool := (.node gPool3p31_pool31_part_0193
    gPool3p31_pool31_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0196 : BasePool := (.node gPool3p31_pool31_part_0192
    gPool3p31_pool31_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0197 : BasePool := (.leaf ⟨((-5615, 1822, 4454), (-4030,
    -5521, -2822), (2630, -4570,
    5185)), 2, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0198 : BasePool := (.leaf ⟨((5185, -5066, -1462), (-4730,
    -5375, 1850), (-2330, -362,
    -7009)), 2, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0199 : BasePool := (.node gPool3p31_pool31_part_0197
    gPool3p31_pool31_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0200 : BasePool := (.leaf ⟨((3295, 3046, -5878), (-3670,
    6305, 1210), (5510, 2378,
    4321)), 2, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0201 : BasePool := (.leaf ⟨((-6305, 3670, -1210), (1430,
    4367, 5794), (3590, 4706,
    -4433)), 2, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0202 : BasePool := (.node gPool3p31_pool31_part_0200
    gPool3p31_pool31_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0203 : BasePool := (.node gPool3p31_pool31_part_0199
    gPool3p31_pool31_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0204 : BasePool := (.node gPool3p31_pool31_part_0196
    gPool3p31_pool31_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0205 : BasePool := (.leaf ⟨((4913, -5510, 434), (-5270,
    -4495,
    2590), (-1666, -2030, -6913)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0206 : BasePool := (.leaf ⟨((-4607, 3950, -4226), (-4930,
    145,
    5510), (3026, 6250, 2543)), 3, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0207 : BasePool := (.node gPool3p31_pool31_part_0205
    gPool3p31_pool31_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0208 : BasePool := (.leaf ⟨((-3695, 6230, -1490), (-6154,
    -2975, 2822), (1778, 2650, 6671)), 3, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0209 : BasePool := (.leaf ⟨((6545, -3230, 1190), (1406,
    175,
    -7258), (3142, 6650, 769)), 3, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0210 : BasePool := (.node gPool3p31_pool31_part_0208
    gPool3p31_pool31_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0211 : BasePool := (.node gPool3p31_pool31_part_0207
    gPool3p31_pool31_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0212 : BasePool := (.leaf ⟨((-1073, 5714, 4570),
    (4814, -2927, 4790), (5510, 3670, -3295)), 3, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0213 : BasePool := (.leaf ⟨((799, -6082, -4130), (5950,
    2975, -3230), (4318, -2974, 5215)), 3, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0214 : BasePool := (.node gPool3p31_pool31_part_0212
    gPool3p31_pool31_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0215 : BasePool := (.leaf ⟨((7327, 614, 790), (986,
    -5423, -4930), (170, 4990, -5455)), 3, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0216 : BasePool := (.leaf ⟨((527, 5014, -5410), (986,
    -5423,
    -4930), (-7310, -370, -1055)), 3, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0217 : BasePool := (.node gPool3p31_pool31_part_0215
    gPool3p31_pool31_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0218 : BasePool := (.node gPool3p31_pool31_part_0214
    gPool3p31_pool31_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0219 : BasePool := (.node gPool3p31_pool31_part_0211
    gPool3p31_pool31_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0220 : BasePool := (.node gPool3p31_pool31_part_0204
    gPool3p31_pool31_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0221 : BasePool := (.leaf ⟨((-6815,
    2030, 2030), (-2338, -6959, -890), (1666, -1462, 7055)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0222 : BasePool := (.leaf ⟨((-3425, 3950,
    -5230), (5102, 5311, 670), (4114, -3298, -5185)), 4, 1, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0223 : BasePool := (.node gPool3p31_pool31_part_0221
    gPool3p31_pool31_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0224 : BasePool := (.leaf ⟨((2641, -4930,
    4838), (-6862, -2465, 1234), (790, -4930, -5455)), 4, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0225 : BasePool := (.leaf ⟨((-7135, 1870, -530),
    (-974, -5185, -5182), (-1682, -4930, 5249)), 4, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0226 : BasePool := (.node gPool3p31_pool31_part_0224
    gPool3p31_pool31_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0227 : BasePool := (.node gPool3p31_pool31_part_0223
    gPool3p31_pool31_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0228 : BasePool := (.leaf ⟨((-5185,
    4930, 1870), (2386, -145, 6998), (4702, 5510, -1489)), 4, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0229 : BasePool := (.leaf ⟨((1105, -5230,
    -5110), (-5746, 2575, -3878), (4522, 4550, -3679)), 4, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0230 : BasePool := (.node gPool3p31_pool31_part_0228
    gPool3p31_pool31_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0231 : BasePool := (.leaf ⟨((-7057,
    2050, 826), (-2030, -7105, 290), (874, 50, 7343)), 4, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0232 : BasePool := (.leaf ⟨((5311, -670, 5102),
    (-3298, 5185, 4114), (-3950, -5230, 3425)), 4, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0233 : BasePool := (.node gPool3p31_pool31_part_0231
    gPool3p31_pool31_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0234 : BasePool := (.node gPool3p31_pool31_part_0230
    gPool3p31_pool31_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0235 : BasePool := (.node gPool3p31_pool31_part_0227
    gPool3p31_pool31_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0236 : BasePool := (.leaf ⟨((4705, -3190, 4730), (-1738,
    -6641, -2750), (5434, 638, -4975)), 4, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0237 : BasePool := (.leaf ⟨((-3745, -4922, 4054), (1610,
    -5279, -4922), (6170, -1610, 3745)), 4, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0238 : BasePool := (.node gPool3p31_pool31_part_0236
    gPool3p31_pool31_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0239 : BasePool := (.leaf ⟨((4145, 5410, -2870), (-5950,
    2737, -3434), (-1450, 4234, 5887)), 4, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0240 : BasePool := (.leaf ⟨((-5665, 1126, 4618), (-4730,
    -625, -5650), (-470, -7282, 1199)), 4, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0241 : BasePool := (.node gPool3p31_pool31_part_0239
    gPool3p31_pool31_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0242 : BasePool := (.node gPool3p31_pool31_part_0238
    gPool3p31_pool31_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0243 : BasePool := (.leaf ⟨((-895, -7250, 1150), (670,
    1073,
    7286), (-7310, 986, 527)), 4, 6, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0244 : BasePool := (.leaf ⟨((4879, 3230, 4522), (3230,
    -6545, 1190), (4522, 1190, -5729)), 3, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0245 : BasePool := (.node gPool3p31_pool31_part_0243
    gPool3p31_pool31_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0246 : BasePool := (.leaf ⟨((2547, -6804, 1380), (-2700,
    -2325, -6480), (6396, 1728, -3285)), 0, 1, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0247 : BasePool := (.leaf ⟨((-1899, -5868, -4080),
    (-6732,
    51, 3060), (-2400, 4500, -5355)), 0, 4, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0248 : BasePool := (.node gPool3p31_pool31_part_0246
    gPool3p31_pool31_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0249 : BasePool := (.node gPool3p31_pool31_part_0245
    gPool3p31_pool31_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0250 : BasePool := (.node gPool3p31_pool31_part_0242
    gPool3p31_pool31_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0251 : BasePool := (.node gPool3p31_pool31_part_0235
    gPool3p31_pool31_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0252 : BasePool := (.node gPool3p31_pool31_part_0220
    gPool3p31_pool31_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0253 : BasePool := (.node gPool3p31_pool31_part_0189
    gPool3p31_pool31_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0254 : BasePool := (.node gPool3p31_pool31_part_0126
    gPool3p31_pool31_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0255 : BasePool := (.leaf ⟨((1825, -6770, -2350),
    (-7166, -1745, -538), (-62, 2410, -6991)), 2, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0256 : BasePool := (.leaf ⟨((4945, -2870, -4690),
    (-5306, -4145, -3058), (-1442, 5410, -4831)), 2, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0257 : BasePool := (.node gPool3p31_pool31_part_0255
    gPool3p31_pool31_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0258 : BasePool := (.leaf ⟨((-1615, -6862,
    -2234), (-1870, 2609, -6662), (6970, -890, -2305)), 2, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0259 : BasePool := (.leaf ⟨((-5375, -2674,
    -4318), (4270, 1025, -5950), (2750, -6818, 799)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0260 : BasePool := (.node gPool3p31_pool31_part_0258
    gPool3p31_pool31_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0261 : BasePool := (.node gPool3p31_pool31_part_0257
    gPool3p31_pool31_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0262 : BasePool := (.leaf ⟨((1615, 7106, 1258), (-1870,
    -833, 7106), (6970, -1870, 1615)), 3, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0263 : BasePool := (.leaf ⟨((2975,
    -1270, -6650), (-5950, 2975, -3230), (3230, 6650, 175)), 2, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0264 : BasePool := (.node gPool3p31_pool31_part_0262
    gPool3p31_pool31_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0265 : BasePool := (.leaf ⟨((-5249, -4118, -3190), (4930,
    -2465, -4930), (1682, -5626, 4495)), 2, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0266 : BasePool := (.leaf ⟨((2095, -4390, -5570), (-3890,
    4145, -4730), (5930, 4270, -1135)), 3, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0267 : BasePool := (.node gPool3p31_pool31_part_0265
    gPool3p31_pool31_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0268 : BasePool := (.node gPool3p31_pool31_part_0264
    gPool3p31_pool31_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0269 : BasePool := (.node gPool3p31_pool31_part_0261
    gPool3p31_pool31_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0270 : BasePool := (.leaf ⟨((1105, 4250, 5950), (-7250,
    -145, 1450), (950, -6050, 4145)), 3, 0, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0271 : BasePool := (.leaf ⟨((-6579, -3372, 180), (1428,
    -2421, 6840), (-3060, 6120, 2805)), 0, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0272 : BasePool := (.node gPool3p31_pool31_part_0270
    gPool3p31_pool31_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0273 : BasePool := (.leaf ⟨((-2805, -3960, 5580), (-6120,
    4149, -132), (-3060, -4668, -4851)), 0, 6, 18,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0274 : BasePool := (.leaf ⟨((-895, -7282, -926), (7310,
    -799, -782), (670, -1010, 7295)), 2, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0275 : BasePool := (.node gPool3p31_pool31_part_0273
    gPool3p31_pool31_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0276 : BasePool := (.node gPool3p31_pool31_part_0272
    gPool3p31_pool31_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0277 : BasePool := (.leaf ⟨((-5105, 1450, 5150), (4250,
    5423, 2686), (-3250, 4814, -4577)), 2, 6,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0278 : BasePool := (.leaf ⟨((-6161, -4030, -698), (2,
    -1265,
    7286), (-4090, 6070, 1055)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0279 : BasePool := (.node gPool3p31_pool31_part_0277
    gPool3p31_pool31_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0280 : BasePool := (.leaf ⟨((1105, 7250, -950), (2210,
    -1247, -6946), (-6970, 754, -2353)), 3, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0281 : BasePool := (.leaf ⟨((3695, 5878, 2546), (-5990,
    2129, 3778), (2270, -3950, 5825)), 3, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0282 : BasePool := (.node gPool3p31_pool31_part_0280
    gPool3p31_pool31_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0283 : BasePool := (.node gPool3p31_pool31_part_0279
    gPool3p31_pool31_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0284 : BasePool := (.node gPool3p31_pool31_part_0276
    gPool3p31_pool31_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0285 : BasePool := (.node gPool3p31_pool31_part_0269
    gPool3p31_pool31_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0286 : BasePool := (.leaf ⟨((5185, 5066, 1462), (-4570,
    3295, 4790), (2630, -4262,
    5441)), 3, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0287 : BasePool := (.leaf ⟨((145, 7250, 1450), (-3190,
    -1247, 6554), (6670, -754, 3103)),
    3, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0288 : BasePool := (.node gPool3p31_pool31_part_0286
    gPool3p31_pool31_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0289 : BasePool := (.leaf ⟨((-3247, 4046, 5270), (4930,
    -2465, 4930), (4454, 5678, -1615)),
    1, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0290 : BasePool := (.leaf ⟨((-65, -3470, -6530), (-2470,
    -6145, 3290), (-6970, 2210, -1105)), 1, 0,
    8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0291 : BasePool := (.node gPool3p31_pool31_part_0289
    gPool3p31_pool31_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0292 : BasePool := (.node gPool3p31_pool31_part_0288
    gPool3p31_pool31_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0293 : BasePool := (.leaf ⟨((-1105, -3290, 6530), (-2210,
    -6145, -3470), (6970, -2470,
    -65)), 3, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0294 : BasePool := (.leaf ⟨((-5643, -3480, 3276), (-4776,
    3915, -4068), (180, -5220,
    -5235)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0295 : BasePool := (.node gPool3p31_pool31_part_0293
    gPool3p31_pool31_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0296 : BasePool := (.leaf ⟨((3285, 5220, -4080), (4356,
    -5133, -3060), (-4992,
    -1044, -5355)), 0, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0297 : BasePool := (.leaf ⟨((-819, -7308, -780), (-5292,
    1131, -5040), (5100, 0,
    -5355)), 0, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0298 : BasePool := (.node gPool3p31_pool31_part_0296
    gPool3p31_pool31_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0299 : BasePool := (.node gPool3p31_pool31_part_0295
    gPool3p31_pool31_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0300 : BasePool := (.node gPool3p31_pool31_part_0292
    gPool3p31_pool31_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0301 : BasePool := (.leaf ⟨((2975, 1270, 6650), (5950,
    2975,
    -3230), (-3230, 6650, 175)), 3, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0302 : BasePool := (.leaf ⟨((1395, 1860, -7020), (5916,
    -4437, 0),
    (-4212, -5616, -2325)), 0, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0303 : BasePool := (.node gPool3p31_pool31_part_0301
    gPool3p31_pool31_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0304 : BasePool := (.leaf ⟨((5643, 4620, -1224), (-2676,
    1485,
    -6732), (-3960, 5580, 2805)), 0, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0305 : BasePool := (.leaf ⟨((405, -7308, -1056), (7380,
    435,
    -180),
    (240, -1044, 7317)), 0, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0306 : BasePool := (.node gPool3p31_pool31_part_0304
    gPool3p31_pool31_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0307 : BasePool := (.node gPool3p31_pool31_part_0303
    gPool3p31_pool31_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0308 : BasePool := (.leaf ⟨((-5839, 2198, -3970), (3850,
    -1025,
    -6230), (-2402, -6986, -335)), 1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0309 : BasePool := (.leaf ⟨((-1247, -7250, 754), (2210,
    -1105,
    -6970), (6946, -950, 2353)), 1, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0310 : BasePool := (.node gPool3p31_pool31_part_0308
    gPool3p31_pool31_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0311 : BasePool := (.leaf ⟨((7313, 134, 1090), (-1034,
    3313,
    6530), (-370, -6610, 3295)), 2, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0312 : BasePool := (.leaf ⟨((1105, -7310, 170), (-5378,
    -929, -4990),
    (4954, 622, -5455)), 2, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0313 : BasePool := (.node gPool3p31_pool31_part_0311
    gPool3p31_pool31_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0314 : BasePool := (.node gPool3p31_pool31_part_0310
    gPool3p31_pool31_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0315 : BasePool := (.node gPool3p31_pool31_part_0307
    gPool3p31_pool31_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0316 : BasePool := (.node gPool3p31_pool31_part_0300
    gPool3p31_pool31_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0317 : BasePool := (.node gPool3p31_pool31_part_0285
    gPool3p31_pool31_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0318 : BasePool := (.leaf ⟨((4367,
    1430, 5794), (3670, -6305, -1210), (4706, 3590, -4433)), 2, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0319 : BasePool := (.leaf ⟨((-3551, 5518,
    3410), (3410, 4895, -4370), (-5518, -526, -4895)), 2, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0320 : BasePool := (.node gPool3p31_pool31_part_0318
    gPool3p31_pool31_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0321 : BasePool := (.leaf ⟨((2591, -6110,
    -3262), (-6238, -545, -3934), (3010, 4130, -5345)), 3, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0322 : BasePool := (.leaf ⟨((145, 7366, -638),
    (6670, 145, 3190), (3190, -638, -6641)), 1, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0323 : BasePool := (.node gPool3p31_pool31_part_0321
    gPool3p31_pool31_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0324 : BasePool := (.node gPool3p31_pool31_part_0320
    gPool3p31_pool31_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0325 : BasePool := (.leaf ⟨((2975, -1666,
    -6562), (-5950, -4063, -1666), (-3230, 5950, -2975)), 1, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0326 : BasePool := (.leaf ⟨((3555, -3696,
    5328), (240, 6147, 4104), (-6480, -1800, 3075)), 0, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0327 : BasePool := (.node gPool3p31_pool31_part_0325
    gPool3p31_pool31_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0328 : BasePool := (.leaf ⟨((-1903, -4954,
    5150), (-5654, 4303, 2050), (-4370, -3410, -4895)), 1, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0329 : BasePool := (.leaf ⟨((-5185, 1094,
    5158), (170, 7265, -1370), (-5270, -842, -5119)), 2, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0330 : BasePool := (.node gPool3p31_pool31_part_0328
    gPool3p31_pool31_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0331 : BasePool := (.node gPool3p31_pool31_part_0327
    gPool3p31_pool31_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0332 : BasePool := (.node gPool3p31_pool31_part_0324
    gPool3p31_pool31_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0333 : BasePool := (.leaf ⟨((1105, -7198, -1286), (2210,
    -911, 6998), (-6970, -1430, 2015)), 3, 6, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0334 : BasePool := (.leaf ⟨((-4369, -2210, -5542), (5950,
    -1105, -4250), (442, -6970, 2431)), 3, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0335 : BasePool := (.node gPool3p31_pool31_part_0333
    gPool3p31_pool31_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0336 : BasePool := (.leaf ⟨((4495, 3190, -4930), (2590,
    4495, 5270), (5270, -4930, 1615)), 2, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0337 : BasePool := (.leaf ⟨((-6545, -290, -3430), (-1190,
    7105, 1670), (3230, 2030, -6335)), 2, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0338 : BasePool := (.node gPool3p31_pool31_part_0336
    gPool3p31_pool31_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0339 : BasePool := (.node gPool3p31_pool31_part_0335
    gPool3p31_pool31_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0340 : BasePool := (.leaf ⟨((5133, -1044, 5220), (3060,
    -5355, -4080), (4356, 4992, -3285)), 0, 4,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0341 : BasePool := (.leaf ⟨((3409, 70, -6562), (-3338,
    6385,
    -1666), (5650, 3730, 2975)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0342 : BasePool := (.node gPool3p31_pool31_part_0340
    gPool3p31_pool31_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0343 : BasePool := (.leaf ⟨((-3745, -290, -6370), (-5902,
    -2639, 3590), (-2414, 6902, 1105)), 3, 4, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0344 : BasePool := (.leaf ⟨((-7105, 1450, -1450), (-1450,
    145, 7250), (1450, 7250, 145)), 3, 0, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0345 : BasePool := (.node gPool3p31_pool31_part_0343
    gPool3p31_pool31_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0346 : BasePool := (.node gPool3p31_pool31_part_0342
    gPool3p31_pool31_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0347 : BasePool := (.node gPool3p31_pool31_part_0339
    gPool3p31_pool31_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0348 : BasePool := (.node gPool3p31_pool31_part_0332
    gPool3p31_pool31_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0349 : BasePool := (.leaf ⟨((-5235, -5220, 180), (4068,
    -3915, 4776), (-3276, 3480,
    5643)), 0, 3, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0350 : BasePool := (.leaf ⟨((-5249, 4118, 3190), (-4930,
    -2465, -4930), (-1682, -5626,
    4495)), 3, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0351 : BasePool := (.node gPool3p31_pool31_part_0349
    gPool3p31_pool31_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0352 : BasePool := (.leaf ⟨((2305, -6670, -2210), (6970,
    2465, -170), (890, -2030,
    7055)), 3, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0353 : BasePool := (.leaf ⟨((1855, 5510, 4570), (-6910,
    145,
    2630), (1870, -4930, 5185)), 3,
    0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0354 : BasePool := (.node gPool3p31_pool31_part_0352
    gPool3p31_pool31_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0355 : BasePool := (.node gPool3p31_pool31_part_0351
    gPool3p31_pool31_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0356 : BasePool := (.leaf ⟨((1855, -2650, -6650), (350,
    6895, -2650), (7150, 350,
    1855)), 3, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0357 : BasePool := (.leaf ⟨((-3425, -3950, -5230), (-230,
    -5825, 4550), (-6550, 2270,
    2575)), 2, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0358 : BasePool := (.node gPool3p31_pool31_part_0356
    gPool3p31_pool31_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0359 : BasePool := (.leaf ⟨((1855, -5510, -4570), (6910,
    145, 2630), (-1870, -4930,
    5185)), 2, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0360 : BasePool := (.leaf ⟨((-4851, -4668, 3060), (-132,
    4149, 6120), (-5580, 3960,
    -2805)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0361 : BasePool := (.node gPool3p31_pool31_part_0359
    gPool3p31_pool31_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0362 : BasePool := (.node gPool3p31_pool31_part_0358
    gPool3p31_pool31_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0363 : BasePool := (.node gPool3p31_pool31_part_0355
    gPool3p31_pool31_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0364 : BasePool := (.leaf ⟨((-6147, 504, 4080), (3960,
    -1245,
    6120), (1104, 7272, 765)), 0, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0365 : BasePool := (.leaf ⟨((-2975, -5270, 4250), (-5650,
    -625, -4730),
    (3730, -5150, -3775)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0366 : BasePool := (.node gPool3p31_pool31_part_0364
    gPool3p31_pool31_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0367 : BasePool := (.leaf ⟨((5455, -4990, -170), (3590,
    3745, 5270),
    (-3470, -3970, 5185)), 3, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0368 : BasePool := (.leaf ⟨((1899, 6732, -2400), (5868,
    -51,
    4500), (4080,
    -3060, -5355)), 0, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0369 : BasePool := (.node gPool3p31_pool31_part_0367
    gPool3p31_pool31_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0370 : BasePool := (.node gPool3p31_pool31_part_0366
    gPool3p31_pool31_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0371 : BasePool := (.leaf ⟨((-4437, 1584, 5700), (0,
    -7125,
    1980),
    (5916, 1188, 4275)), 0, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0372 : BasePool := (.leaf ⟨((-765, -408, -7344), (-3480,
    6525, 0), (6480,
    3456, -867)), 0, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0373 : BasePool := (.node gPool3p31_pool31_part_0371
    gPool3p31_pool31_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0374 : BasePool := (.leaf ⟨((3915, -5724, 2568), (-5220,
    -1293, 5076),
    (-3480, -4500, -4725)), 0, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0375 : BasePool := (.leaf ⟨((-5215, -4570, -2570), (3962,
    -5809, 2290),
    (-3434, 238, 6545)), 2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0376 : BasePool := (.node gPool3p31_pool31_part_0374
    gPool3p31_pool31_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0377 : BasePool := (.node gPool3p31_pool31_part_0373
    gPool3p31_pool31_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0378 : BasePool := (.node gPool3p31_pool31_part_0370
    gPool3p31_pool31_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0379 : BasePool := (.node gPool3p31_pool31_part_0363
    gPool3p31_pool31_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0380 : BasePool := (.node gPool3p31_pool31_part_0348
    gPool3p31_pool31_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0381 : BasePool := (.node gPool3p31_pool31_part_0317
    gPool3p31_pool31_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0382 : BasePool := (.leaf ⟨((4033, 1594, 5990), (4006,
    4783,
    -3970), (-4730, 5410, 1745)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0383 : BasePool := (.leaf ⟨((2305,
    6670, 2210), (4894, 145, -5542), (-5042, 3190, -4369)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0384 : BasePool := (.node gPool3p31_pool31_part_0382
    gPool3p31_pool31_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0385 : BasePool := (.leaf ⟨((-4927,
    -3514, -4250), (-4186, -1327, 5950), (-3590, 6370, -1105)), 2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0386 : BasePool := (.leaf ⟨((-4159,
    -238, -6110), (-5650, 2975, 3730), (2338, 6766, -1855)), 2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0387 : BasePool := (.node gPool3p31_pool31_part_0385
    gPool3p31_pool31_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0388 : BasePool := (.node gPool3p31_pool31_part_0384
    gPool3p31_pool31_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0389 : BasePool := (.leaf ⟨((-6463, -3466, -950), (-2666,
    3313, 6050), (-2410, 5630, -4145)), 2, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0390 : BasePool := (.leaf ⟨((-4655, 5746, -22), (1330,
    1105,
    7190), (5590, 4522, -1729)), 2, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0391 : BasePool := (.node gPool3p31_pool31_part_0389
    gPool3p31_pool31_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0392 : BasePool := (.leaf ⟨((2465, -5626, -4118), (6970,
    2095, 1310), (170, -4318, 6001)), 2, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0393 : BasePool := (.leaf ⟨((1105, -4250, -5950), (-3290,
    -5663, 3434), (-6530, 2134, -2737)), 2, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0394 : BasePool := (.node gPool3p31_pool31_part_0392
    gPool3p31_pool31_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0395 : BasePool := (.node gPool3p31_pool31_part_0391
    gPool3p31_pool31_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0396 : BasePool := (.node gPool3p31_pool31_part_0388
    gPool3p31_pool31_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0397 : BasePool := (.leaf ⟨((1105, -2942, -6694), (-2210,
    6319, -3142), (6970, 2470, 65)), 2, 6,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0398 : BasePool := (.leaf ⟨((2305, -5770, -4010), (-2806,
    -4625, 5042), (-6442, -50, -3631)), 3, 2, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0399 : BasePool := (.node gPool3p31_pool31_part_0397
    gPool3p31_pool31_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0400 : BasePool := (.leaf ⟨((-4561, 5698, 1190), (5390,
    4705, -1870), (-2198, -286, -7055)), 3, 4,
    1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0401 : BasePool := (.leaf ⟨((-2465, -3430, 6070), (-6902,
    2111, -1610), (-986, -6202, -3905)), 3, 4, 17,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0402 : BasePool := (.node gPool3p31_pool31_part_0400
    gPool3p31_pool31_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0403 : BasePool := (.node gPool3p31_pool31_part_0399
    gPool3p31_pool31_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0404 : BasePool := (.leaf ⟨((-2255, -6970, -1010),
    (-4310,
    527, 5986), (-5570, 2414,
    -4223)), 3, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0405 : BasePool := (.leaf ⟨((1135, -7126, 1618), (5930,
    1855, 4010), (-4270, 682, 5999)),
    3, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0406 : BasePool := (.node gPool3p31_pool31_part_0404
    gPool3p31_pool31_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0407 : BasePool := (.leaf ⟨((145, 6998, 2386), (-5510,
    -1489, 4702), (4930, -1870, 5185)),
    3, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0408 : BasePool := (.leaf ⟨((2575, 1454, 6778), (2270,
    6655,
    -2290), (-6550, 2878, 1871)), 3, 6,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0409 : BasePool := (.node gPool3p31_pool31_part_0407
    gPool3p31_pool31_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0410 : BasePool := (.node gPool3p31_pool31_part_0406
    gPool3p31_pool31_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0411 : BasePool := (.node gPool3p31_pool31_part_0403
    gPool3p31_pool31_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0412 : BasePool := (.node gPool3p31_pool31_part_0396
    gPool3p31_pool31_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0413 : BasePool := (.leaf ⟨((1105, 2942, 6694), (2210,
    6319,
    -3142),
    (-6970, 2470, 65)), 3, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0414 : BasePool := (.leaf ⟨((-4207, 5474, 2650), (-5774,
    -4607, 350), (1910,
    -1870, 6895)), 2, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0415 : BasePool := (.node gPool3p31_pool31_part_0413
    gPool3p31_pool31_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0416 : BasePool := (.leaf ⟨((7135, -530, -1870), (-230,
    -7295, 1190),
    (-1930, -1090, -7055)), 2, 0, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0417 : BasePool := (.leaf ⟨((-5983, 4306, 590), (-3694,
    -5567, 3170),
    (2290, 2270, 6655)), 3, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0418 : BasePool := (.node gPool3p31_pool31_part_0416
    gPool3p31_pool31_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0419 : BasePool := (.node gPool3p31_pool31_part_0415
    gPool3p31_pool31_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0420 : BasePool := (.leaf ⟨((-2465, -6902, 986), (-6670,
    2639,
    1798), (-2030, -290, -7105)), 2, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0421 : BasePool := (.leaf ⟨((5423, 986, 4930), (-4250,
    -2975, 5270),
    (2686, -6698, -1615)), 2, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0422 : BasePool := (.node gPool3p31_pool31_part_0420
    gPool3p31_pool31_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0423 : BasePool := (.leaf ⟨((6385, 3730, -70), (3670,
    -6305,
    -1210),
    (-670, 1010, -7295)), 2, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0424 : BasePool := (.leaf ⟨((6525, 0, 3480), (-576,
    -7293,
    1080), (3432,
    -1224, -6435)), 0, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0425 : BasePool := (.node gPool3p31_pool31_part_0423
    gPool3p31_pool31_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0426 : BasePool := (.node gPool3p31_pool31_part_0422
    gPool3p31_pool31_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0427 : BasePool := (.node gPool3p31_pool31_part_0419
    gPool3p31_pool31_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0428 : BasePool := (.leaf ⟨((1035, -7320, 180), (456,
    -117,
    -7380), (7308, 1044, 435)), 0, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0429 : BasePool := (.leaf ⟨((625, 1126, -7282), (-4730,
    5665, 470),
    (5650, 4618, 1199)), 2, 5, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0430 : BasePool := (.node gPool3p31_pool31_part_0428
    gPool3p31_pool31_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0431 : BasePool := (.leaf ⟨((2639, -6902, 290), (6670,
    2465,
    -2030),
    (1798, 986, 7105)), 3, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0432 : BasePool := (.leaf ⟨((1105, -7310, 170), (2414,
    527,
    6970), (-6902, -986,
    2465)), 2, 1, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0433 : BasePool := (.node gPool3p31_pool31_part_0431
    gPool3p31_pool31_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0434 : BasePool := (.node gPool3p31_pool31_part_0430
    gPool3p31_pool31_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0435 : BasePool := (.leaf ⟨((-5825, -3950, 2270), (-230,
    -3425, -6550),
    (4550, -5230, 2575)), 2, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0436 : BasePool := (.leaf ⟨((-4437, -1584, -5700), (0,
    -7125, 1980), (-5916,
    1188, 4275)), 0, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0437 : BasePool := (.node gPool3p31_pool31_part_0435
    gPool3p31_pool31_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0438 : BasePool := (.leaf ⟨((6415, 3430, -1330), (-3542,
    6481, -370), (994,
    958, 7265)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0439 : BasePool := (.leaf ⟨((5425, -3850, -3230), (4270,
    1025, 5950), (-2650, -6230,
    2975)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0440 : BasePool := (.node gPool3p31_pool31_part_0438
    gPool3p31_pool31_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0441 : BasePool := (.node gPool3p31_pool31_part_0437
    gPool3p31_pool31_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0442 : BasePool := (.node gPool3p31_pool31_part_0434
    gPool3p31_pool31_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0443 : BasePool := (.node gPool3p31_pool31_part_0427
    gPool3p31_pool31_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0444 : BasePool := (.node gPool3p31_pool31_part_0412
    gPool3p31_pool31_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0445 : BasePool := (.leaf ⟨((3295, -4570, -4790),
    (-370, 5215, -5230), (6610, 2570, 2095)), 3, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0446 : BasePool := (.leaf ⟨((3339, -6552, -780), (-6552,
    -3189, -1260), (780, 1260, -7245)), 0, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0447 : BasePool := (.node gPool3p31_pool31_part_0445
    gPool3p31_pool31_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0448 : BasePool := (.leaf ⟨((-4131, 5208, 3240), (408,
    4131, -6120), (-6120, -3240, -2595)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0449 : BasePool := (.leaf ⟨((-2805, 4248, -5364), (6120,
    -1035, -4020), (-3060, -5964, -3123)), 0, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0450 : BasePool := (.node gPool3p31_pool31_part_0448
    gPool3p31_pool31_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0451 : BasePool := (.node gPool3p31_pool31_part_0447
    gPool3p31_pool31_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0452 : BasePool := (.leaf ⟨((625, -5270,
    5150), (7174, 1615, 782), (-1682, 4930, 5249)), 2, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0453 : BasePool := (.leaf ⟨((6433, -3230, 1694),
    (-3410, -6545, 470), (1294, -1190, -7183)), 2, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0454 : BasePool := (.node gPool3p31_pool31_part_0452
    gPool3p31_pool31_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0455 : BasePool := (.leaf ⟨((3841, -5150, 3662),
    (6238, 3775, -1234), (-1010, 3730, 6305)), 2, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0456 : BasePool := (.leaf ⟨((-847, -1210, 7246), (70,
    -7295, -1210), (7346, -70, 847)), 2, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0457 : BasePool := (.node gPool3p31_pool31_part_0455
    gPool3p31_pool31_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0458 : BasePool := (.node gPool3p31_pool31_part_0454
    gPool3p31_pool31_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0459 : BasePool := (.node gPool3p31_pool31_part_0451
    gPool3p31_pool31_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0460 : BasePool := (.leaf ⟨((6671, 2822,
    -1490), (-2650, 2975, -6230), (-1778, 6154, 3695)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0461 : BasePool := (.leaf ⟨((-895, 7310, 670),
    (7282, 799, 1010), (926, 782, -7295)), 2, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0462 : BasePool := (.node gPool3p31_pool31_part_0460
    gPool3p31_pool31_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0463 : BasePool := (.leaf ⟨((-4321, -3422, -4930),
    (-2350, -4625, 5270), (-5522, 4646, 1615)), 3, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0464 : BasePool := (.leaf ⟨((-1343, -2326, -6890),
    (-2074, -6593, 2630), (-6970, 2410, 545)), 3, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0465 : BasePool := (.node gPool3p31_pool31_part_0463
    gPool3p31_pool31_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0466 : BasePool := (.node gPool3p31_pool31_part_0462
    gPool3p31_pool31_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0467 : BasePool := (.leaf ⟨((1105,
    1286, 7198), (6970, 2015, -1430), (-2210, 6998, -911)), 3, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0468 : BasePool := (.leaf ⟨((-3905, 1610,
    6070), (4510, -4255, 4030), (4370, 5830, 1265)), 3, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0469 : BasePool := (.node gPool3p31_pool31_part_0467
    gPool3p31_pool31_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0470 : BasePool := (.leaf ⟨((5665, -4370,
    -1870), (3214, 5665, -3502), (3502, 1870, 6239)), 2, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0471 : BasePool := (.leaf ⟨((3723, -6264, -1260),
    (-6120, -3915, 1380), (-1836, 348, -7155)), 0, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0472 : BasePool := (.node gPool3p31_pool31_part_0470
    gPool3p31_pool31_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0473 : BasePool := (.node gPool3p31_pool31_part_0469
    gPool3p31_pool31_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0474 : BasePool := (.node gPool3p31_pool31_part_0466
    gPool3p31_pool31_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0475 : BasePool := (.node gPool3p31_pool31_part_0459
    gPool3p31_pool31_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0476 : BasePool := (.leaf ⟨((5185, 3970, 3470), (3298,
    -6239, 2210), (4114, -2, -6145)), 2, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0477 : BasePool := (.leaf ⟨((2305, -6670, -2210), (-4894,
    145, -5542), (5042, 3190, -4369)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0478 : BasePool := (.node gPool3p31_pool31_part_0476
    gPool3p31_pool31_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0479 : BasePool := (.leaf ⟨((1855, 4010, -5930), (-682,
    -5999, -4270), (-7126, 1618, -1135)), 3, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0480 : BasePool := (.leaf ⟨((-4895, -106, 5542), (4730,
    3775, 4250), (-2890, 6358, -2431)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0481 : BasePool := (.node gPool3p31_pool31_part_0479
    gPool3p31_pool31_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0482 : BasePool := (.node gPool3p31_pool31_part_0478
    gPool3p31_pool31_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0483 : BasePool := (.leaf ⟨((1395, -4500, 5700), (7020,
    -651, -2232), (1860, 5832, 4149)), 0, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0484 : BasePool := (.leaf ⟨((-5711, -4250, -2002),
    (-4102,
    2975, 5386), (-2290, 5270, -4655)), 2, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0485 : BasePool := (.node gPool3p31_pool31_part_0483
    gPool3p31_pool31_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0486 : BasePool := (.leaf ⟨((1073, 986, -7250), (-7286,
    -527, -1150), (-670, 7310, 895)), 2, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0487 : BasePool := (.leaf ⟨((-3953, 6154, -1090), (5846,
    4097, 1930), (2210, 170, -7055)), 2, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0488 : BasePool := (.node gPool3p31_pool31_part_0486
    gPool3p31_pool31_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0489 : BasePool := (.node gPool3p31_pool31_part_0485
    gPool3p31_pool31_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0490 : BasePool := (.node gPool3p31_pool31_part_0482
    gPool3p31_pool31_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0491 : BasePool := (.leaf ⟨((-1615, -1630, 7030), (-782,
    7201, 1490), (-7174, -418, -1745)),
    2, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0492 : BasePool := (.leaf ⟨((6545, 1870, 2890), (-1190,
    7055, -1870), (-3230, 1190, 6545)), 4, 0,
    0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0493 : BasePool := (.node gPool3p31_pool31_part_0491
    gPool3p31_pool31_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0494 : BasePool := (.leaf ⟨((-1073, -7250, 986), (-5510,
    145, -4930), (4814, -1450, -5423)), 2,
    2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0495 : BasePool := (.leaf ⟨((-6001, -782, -4250), (4318,
    -799, -5950), (170, -7310, 1105)), 4, 4, 0,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0496 : BasePool := (.node gPool3p31_pool31_part_0494
    gPool3p31_pool31_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0497 : BasePool := (.node gPool3p31_pool31_part_0493
    gPool3p31_pool31_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0498 : BasePool := (.leaf ⟨((-2737, 3434, 5950), (1190,
    6545, -3230), (-6766, -238, -2975)),
    2, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0499 : BasePool := (.leaf ⟨((-7327, -986, -170), (170,
    -2465, 6970), (-986, 6902, 2465)), 4, 1, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0500 : BasePool := (.node gPool3p31_pool31_part_0498
    gPool3p31_pool31_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0501 : BasePool := (.leaf ⟨((5423, 4114, 2890), (-4930,
    5185, 1870), (-986, -3298, 6545)), 4, 1, 0,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0502 : BasePool := (.leaf ⟨((-1615, 4930, 5270), (-5678,
    2465, -4046), (-4454, -4930, 3247)), 3, 3, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0503 : BasePool := (.node gPool3p31_pool31_part_0501
    gPool3p31_pool31_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0504 : BasePool := (.node gPool3p31_pool31_part_0500
    gPool3p31_pool31_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0505 : BasePool := (.node gPool3p31_pool31_part_0497
    gPool3p31_pool31_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0506 : BasePool := (.node gPool3p31_pool31_part_0490
    gPool3p31_pool31_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0507 : BasePool := (.node gPool3p31_pool31_part_0475
    gPool3p31_pool31_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0508 : BasePool := (.node gPool3p31_pool31_part_0444
    gPool3p31_pool31_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0509 : BasePool := (.node gPool3p31_pool31_part_0381
    gPool3p31_pool31_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p31_pool31_part_0510 : BasePool := (.node gPool3p31_pool31_part_0254
    gPool3p31_pool31_part_0509)

/-- Generated certificate root. -/
noncomputable def pool31 : BasePool := gPool3p31_pool31_part_0510

theorem pool31_ok : poolValid 17 29 dirs17 dirs29 pool31 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
