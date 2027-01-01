/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p65 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool65` for the quad geo pool3p65 case. -/
noncomputable abbrev gPool3p65_pool65Part0000 : BasePool := (.leaf ⟨((-2465, -6070, 3430), (-986,
    3905, 6202), (-6902, 1610, -2111)), 3, 2, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0001 : BasePool := (.leaf ⟨((-5345, 4130, 3010), (-2030,
    -5713, 4234), (4690, 2234, 5263)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0002 : BasePool := (.node gPool3p65_pool65Part0000
    gPool3p65_pool65Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0003 : BasePool := (.leaf ⟨((-2815, -5770, 3670),
    (-2030, 4495, 5510), (-6530, 1090, -3295)), 2, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0004 : BasePool := (.leaf ⟨((405, -1056, -7308),
    (-240, -7317, 1044), (-7380, 180, -435)), 0, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0005 : BasePool := (.node gPool3p65_pool65Part0003
    gPool3p65_pool65Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0006 : BasePool := (.node gPool3p65_pool65Part0002
    gPool3p65_pool65Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0007 : BasePool := (.leaf ⟨((2975, 3230,
    5950), (2974, 5215, -4318), (-6082, 4130, 799)), 2, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0008 : BasePool := (.leaf ⟨((4145, -5542, -2606),
    (-2410, -4369, 5458), (-5630, -2210, -4255)), 2, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0009 : BasePool := (.node gPool3p65_pool65Part0007
    gPool3p65_pool65Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0010 : BasePool := (.leaf ⟨((545, 4454,
    5878), (-6970, -1615, 1870), (2410, -5678, 4079)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0011 : BasePool := (.leaf ⟨((1105, -4250,
    -5950), (-3590, 4927, -4186), (6370, 3514, -1327)), 2, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0012 : BasePool := (.node gPool3p65_pool65Part0010
    gPool3p65_pool65Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0013 : BasePool := (.node gPool3p65_pool65Part0009
    gPool3p65_pool65Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0014 : BasePool := (.node gPool3p65_pool65Part0006
    gPool3p65_pool65Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0015 : BasePool := (.leaf ⟨((895, 5446, 4922), (-5270,
    -2975, 4250), (5110, -4022, 3521)), 2, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0016 : BasePool := (.leaf ⟨((929, -7310, -622), (5378,
    1105,
    -4954), (4990, 170, 5455)), 3, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0017 : BasePool := (.node gPool3p65_pool65Part0015
    gPool3p65_pool65Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0018 : BasePool := (.leaf ⟨((-6335, 3230, -2030), (-3430,
    -6545, 290), (-1670, 1190, 7105)), 3, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0019 : BasePool := (.leaf ⟨((6145, -3950, -1150), (3950,
    5087, 3634), (-1150, -3634, 6337)), 2, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0020 : BasePool := (.node gPool3p65_pool65Part0018
    gPool3p65_pool65Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0021 : BasePool := (.node gPool3p65_pool65Part0017
    gPool3p65_pool65Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0022 : BasePool := (.leaf ⟨((-4879, -2470, 4978), (4522,
    -5615, 1646), (3230, 4130, 5215)), 2, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0023 : BasePool := (.leaf ⟨((-7245, 1260, 780), (1260,
    3189,
    6552), (780, 6552, -3339)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0024 : BasePool := (.node gPool3p65_pool65Part0022
    gPool3p65_pool65Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0025 : BasePool := (.leaf ⟨((3263, 4234, -5110), (4234,
    -5713, -2030), (-5110, -2030, -4945)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0026 : BasePool := (.leaf ⟨((-6895, -2642, -406), (-1310,
    4319, -5858), (2330, -5390, -4495)), 3, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0027 : BasePool := (.node gPool3p65_pool65Part0025
    gPool3p65_pool65Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0028 : BasePool := (.node gPool3p65_pool65Part0024
    gPool3p65_pool65Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0029 : BasePool := (.node gPool3p65_pool65Part0021
    gPool3p65_pool65Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0030 : BasePool := (.node gPool3p65_pool65Part0014
    gPool3p65_pool65Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0031 : BasePool := (.leaf ⟨((3425, -5378, 3746), (-3950,
    1679, 6022), (-5230, -4790,
    -2095)), 3, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0032 : BasePool := (.leaf ⟨((4655, 2290, 5270), (-2002,
    -5711, 4250), (5386, -4102,
    -2975)), 3, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0033 : BasePool := (.node gPool3p65_pool65Part0031
    gPool3p65_pool65Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0034 : BasePool := (.leaf ⟨((6545, -3010, -1670), (-3298,
    -6511, -1190), (-986,
    1798, -7105)), 2, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0035 : BasePool := (.leaf ⟨((1105, 5110, -5230), (-4522,
    -3679, -4550), (-5746,
    3878, 2575)), 2, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0036 : BasePool := (.node gPool3p65_pool65Part0034
    gPool3p65_pool65Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0037 : BasePool := (.node gPool3p65_pool65Part0033
    gPool3p65_pool65Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0038 : BasePool := (.leaf ⟨((-2575, -6602, 2114), (-4550,
    3311,
    4798), (-5230, 370, -5215)), 3, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0039 : BasePool := (.leaf ⟨((3915, 3480, 5220), (-2088,
    6525, -2784),
    (-5916, 0, 4437)), 0, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0040 : BasePool := (.node gPool3p65_pool65Part0038
    gPool3p65_pool65Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0041 : BasePool := (.leaf ⟨((4369, -442, 5950), (-5542,
    2431, 4250),
    (-2210, -6970, 1105)), 3, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0042 : BasePool := (.leaf ⟨((-1745, 5990, 3970), (1490,
    -3695, 6230), (7030,
    2270, -335)), 3, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0043 : BasePool := (.node gPool3p65_pool65Part0041
    gPool3p65_pool65Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0044 : BasePool := (.node gPool3p65_pool65Part0040
    gPool3p65_pool65Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0045 : BasePool := (.node gPool3p65_pool65Part0037
    gPool3p65_pool65Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0046 : BasePool := (.leaf ⟨((-4705, -1870, 5390), (4730,
    -5185, 2330), (3190, 4930, 4495)), 1, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0047 : BasePool := (.leaf ⟨((-5615, -4030, -2630), (2470,
    1055,
    -6890), (4130, -6110, 545)), 3, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0048 : BasePool := (.node gPool3p65_pool65Part0046
    gPool3p65_pool65Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0049 : BasePool := (.leaf ⟨((2691, -1512, -6720), (1512,
    -6909, 2160), (-6720, -2160, -2205)), 0, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0050 : BasePool := (.leaf ⟨((6699, 2268, 2160), (-3132,
    4851, 4620), (0, -5100, 5355)), 0, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0051 : BasePool := (.node gPool3p65_pool65Part0049
    gPool3p65_pool65Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0052 : BasePool := (.node gPool3p65_pool65Part0048
    gPool3p65_pool65Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0053 : BasePool := (.leaf ⟨((-6525, -3432, -576),
    (-3480, 6435, 1080), (0, 1224, -7293)), 0, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0054 : BasePool := (.leaf ⟨((-1245, 3960, -6120), (504,
    -6147, -4080), (-7272, -1104, 765)), 0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0055 : BasePool := (.node gPool3p65_pool65Part0053
    gPool3p65_pool65Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0056 : BasePool := (.leaf ⟨((2095, 2410, -6670), (7090,
    -545, 2030), (170, -6970, -2465)), 2, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0057 : BasePool := (.leaf ⟨((405, -1836, 7152), (3060,
    -6477,
    -1836), (6720, 3060, 405)), 0, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0058 : BasePool := (.node gPool3p65_pool65Part0056
    gPool3p65_pool65Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0059 : BasePool := (.node gPool3p65_pool65Part0055
    gPool3p65_pool65Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0060 : BasePool := (.node gPool3p65_pool65Part0052
    gPool3p65_pool65Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0061 : BasePool := (.node gPool3p65_pool65Part0045
    gPool3p65_pool65Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0062 : BasePool := (.node gPool3p65_pool65Part0030
    gPool3p65_pool65Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0063 : BasePool := (.leaf ⟨((405, 1836, -7152), (-3060,
    -6477, -1836), (-6720, 3060, 405)), 0, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0064 : BasePool := (.leaf ⟨((527,
    986, 7310), (-7286, -1073, 670), (1150, -7250, 895)), 1, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0065 : BasePool := (.node gPool3p65_pool65Part0063
    gPool3p65_pool65Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0066 : BasePool := (.leaf ⟨((3311,
    6398, 1670), (5410, -3695, 3430), (3802, -314, -6335)), 1, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0067 : BasePool := (.leaf ⟨((-1343, 7126,
    1450), (7174, 1057, 1450), (1190, 1670, -7105)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0068 : BasePool := (.node gPool3p65_pool65Part0066
    gPool3p65_pool65Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0069 : BasePool := (.node gPool3p65_pool65Part0065
    gPool3p65_pool65Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0070 : BasePool := (.leaf ⟨((2255,
    1010, -6970), (2578, -6929, -170), (-6554, -2378, -2465)), 1, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0071 : BasePool := (.leaf ⟨((2017, 6694,
    2410), (1094, -2767, 6770), (7030, -1490, -1745)), 1, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0072 : BasePool := (.node gPool3p65_pool65Part0070
    gPool3p65_pool65Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0073 : BasePool := (.leaf ⟨((-5185,
    -1870, -4930), (638, 6641, -3190), (5234, -2662, -4495)), 1, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0074 : BasePool := (.leaf ⟨((5887, -2066,
    3970), (4466, 3137, -4990), (-290, 6370, 3745)), 1, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0075 : BasePool := (.node gPool3p65_pool65Part0073
    gPool3p65_pool65Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0076 : BasePool := (.node gPool3p65_pool65Part0072
    gPool3p65_pool65Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0077 : BasePool := (.node gPool3p65_pool65Part0069
    gPool3p65_pool65Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0078 : BasePool := (.leaf ⟨((5455, -170, 4990), (790,
    7327,
    -614), (-4930, 986, 5423)), 1, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0079 : BasePool := (.leaf ⟨((-4655,
    -4418, -3674), (-4610, 49, 5782), (-3430, 5930, -2785)), 1, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0080 : BasePool := (.node gPool3p65_pool65Part0078
    gPool3p65_pool65Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0081 : BasePool := (.leaf ⟨((-6335, -722, -3746), (3230,
    -4879, -4522), (-2030, -5510, 4495)), 1, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0082 : BasePool := (.leaf ⟨((1025, -658, -7294), (-5950,
    -4369, -442), (-4270, 5930, -1135)), 1, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0083 : BasePool := (.node gPool3p65_pool65Part0081
    gPool3p65_pool65Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0084 : BasePool := (.node gPool3p65_pool65Part0080
    gPool3p65_pool65Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0085 : BasePool := (.leaf ⟨((145, -230, 7390), (-1450,
    7247,
    254), (-7250, -1454, 97)), 1, 6, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0086 : BasePool := (.leaf ⟨((-6305, -3590, -1430),
    (-1210,
    4433, -5794), (3670, -4706, -4367)), 1, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0087 : BasePool := (.node gPool3p65_pool65Part0085
    gPool3p65_pool65Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0088 : BasePool := (.leaf ⟨((2465, -898, 6914), (-4930,
    4961, 2402), (-4930, -5410, 1055)), 1, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0089 : BasePool := (.leaf ⟨((-895, 2690, -6830), (-6638,
    2641, 1910), (3134, 6362, 2095)), 2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0090 : BasePool := (.node gPool3p65_pool65Part0088
    gPool3p65_pool65Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0091 : BasePool := (.node gPool3p65_pool65Part0087
    gPool3p65_pool65Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0092 : BasePool := (.node gPool3p65_pool65Part0084
    gPool3p65_pool65Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0093 : BasePool := (.node gPool3p65_pool65Part0077
    gPool3p65_pool65Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0094 : BasePool := (.leaf ⟨((-97, 254, 7390), (-1454,
    -7247,
    230), (7250, -1450,
    145)), 2, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0095 : BasePool := (.leaf ⟨((-1489, -4702, -5510),
    (-1870,
    -5185, 4930), (-6998, 2386,
    -145)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0096 : BasePool := (.node gPool3p65_pool65Part0094
    gPool3p65_pool65Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0097 : BasePool := (.leaf ⟨((881, -2842, -6770), (70,
    -6815,
    2870), (-7342, -406,
    -785)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0098 : BasePool := (.leaf ⟨((-673, 4886, -5510), (6986,
    -1327, -2030), (-2330, -5390,
    -4495)), 2, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0099 : BasePool := (.node gPool3p65_pool65Part0097
    gPool3p65_pool65Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0100 : BasePool := (.node gPool3p65_pool65Part0096
    gPool3p65_pool65Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0101 : BasePool := (.leaf ⟨((-3073, 2486, 6250), (5786,
    -2527, 3850),
    (3430, 6490, -895)), 2, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0102 : BasePool := (.leaf ⟨((2129, -3778, -5990), (3950,
    5825, -2270), (5878,
    -2546, 3695)), 2, 1, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0103 : BasePool := (.node gPool3p65_pool65Part0101
    gPool3p65_pool65Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0104 : BasePool := (.leaf ⟨((2255, -6970, -1010), (-6554,
    -2465, 2378),
    (-2578, 170, -6929)), 2, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0105 : BasePool := (.leaf ⟨((-4577, -5150, -2686), (3250,
    -5105, 4250),
    (-4814, 1450, 5423)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0106 : BasePool := (.node gPool3p65_pool65Part0104
    gPool3p65_pool65Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0107 : BasePool := (.node gPool3p65_pool65Part0103
    gPool3p65_pool65Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0108 : BasePool := (.node gPool3p65_pool65Part0100
    gPool3p65_pool65Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0109 : BasePool := (.leaf ⟨((-1055, 370, 7310), (6574,
    3295, 782), (-3218, 6610, -799)), 2, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0110 : BasePool := (.leaf ⟨((-4319, -1310, 5858), (-2642,
    6895,
    -406), (-5390, -2330, -4495)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0111 : BasePool := (.node gPool3p65_pool65Part0109
    gPool3p65_pool65Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0112 : BasePool := (.leaf ⟨((-191, 5410, -5038), (6862,
    -1745, -2134), (-2750, -4730, -4975)), 2, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0113 : BasePool := (.leaf ⟨((3775, 3730, 5150), (1234,
    -6305, 3662), (6238, -1010, -3841)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0114 : BasePool := (.node gPool3p65_pool65Part0112
    gPool3p65_pool65Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0115 : BasePool := (.node gPool3p65_pool65Part0111
    gPool3p65_pool65Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0116 : BasePool := (.leaf ⟨((1615, -5270,
    -4930), (-7174, -625, -1682), (782, 5150, -5249)), 2, 2, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0117 : BasePool := (.leaf ⟨((-4097, -5510,
    -2746), (4250, -145, -6050), (4454, -4930, 3247)), 2, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0118 : BasePool := (.node gPool3p65_pool65Part0116
    gPool3p65_pool65Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0119 : BasePool := (.leaf ⟨((-2975,
    1270, 6650), (986, -7105, 1798), (6698, 1610, 2689)), 2, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0120 : BasePool := (.leaf ⟨((-7105, 1190,
    -1670), (-1450, 1343, 7126), (1450, 7174, -1057)), 2, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0121 : BasePool := (.node gPool3p65_pool65Part0119
    gPool3p65_pool65Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0122 : BasePool := (.node gPool3p65_pool65Part0118
    gPool3p65_pool65Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0123 : BasePool := (.node gPool3p65_pool65Part0115
    gPool3p65_pool65Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0124 : BasePool := (.node gPool3p65_pool65Part0108
    gPool3p65_pool65Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0125 : BasePool := (.node gPool3p65_pool65Part0093
    gPool3p65_pool65Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0126 : BasePool := (.node gPool3p65_pool65Part0062
    gPool3p65_pool65Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0127 : BasePool := (.leaf ⟨((-4465, -1798, 5614), (-4970,
    -2639, -4798), (3170, -6670,
    385)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0128 : BasePool := (.leaf ⟨((-4495, -5626, -1682), (1370,
    1055, -7190), (5710, -4682, 401)),
    2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0129 : BasePool := (.node gPool3p65_pool65Part0127
    gPool3p65_pool65Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0130 : BasePool := (.leaf ⟨((4145, 950, -6050), (-2410,
    -6463, -2666), (-5630, 3466,
    -3313)), 2, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0131 : BasePool := (.leaf ⟨((-3745, 4922, 4054), (-1610,
    -5279, 4922), (6170, 1610,
    3745)), 2, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0132 : BasePool := (.node gPool3p65_pool65Part0130
    gPool3p65_pool65Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0133 : BasePool := (.node gPool3p65_pool65Part0129
    gPool3p65_pool65Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0134 : BasePool := (.leaf ⟨((2255, 3374, -6182), (-1870,
    6545, 2890),
    (6790, 682, 2849)), 2, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0135 : BasePool := (.leaf ⟨((-545, -7022, -2254), (7090,
    -1121, 1778), (-2030,
    -2030, 6815)), 2, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0136 : BasePool := (.node gPool3p65_pool65Part0134
    gPool3p65_pool65Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0137 : BasePool := (.leaf ⟨((-2305, 2234, -6662), (6970,
    1615, -1870),
    (890, -6862, -2609)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0138 : BasePool := (.leaf ⟨((3263, 6634, 170), (-1066,
    337,
    7310), (6550,
    -3250, 1105)), 3, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0139 : BasePool := (.node gPool3p65_pool65Part0137
    gPool3p65_pool65Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0140 : BasePool := (.node gPool3p65_pool65Part0136
    gPool3p65_pool65Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0141 : BasePool := (.node gPool3p65_pool65Part0133
    gPool3p65_pool65Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0142 : BasePool := (.leaf ⟨((-5423, 986, 4930), (614,
    7327,
    -790), (-4990, -170, -5455)), 3, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0143 : BasePool := (.leaf ⟨((3023, 4114, -5350), (-4814,
    5423, 1450),
    (4730, 2890, 4895)), 3, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0144 : BasePool := (.node gPool3p65_pool65Part0142
    gPool3p65_pool65Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0145 : BasePool := (.leaf ⟨((-2737, 3634, -5830), (6766,
    2513, -1610),
    (1190, -5930, -4255)), 3, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0146 : BasePool := (.leaf ⟨((1025, -6230, -3850), (154,
    3905, -6278), (7322,
    790, 671)), 3, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0147 : BasePool := (.node gPool3p65_pool65Part0145
    gPool3p65_pool65Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0148 : BasePool := (.node gPool3p65_pool65Part0144
    gPool3p65_pool65Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0149 : BasePool := (.leaf ⟨((2639, 3298, -6070), (290,
    -6545, -3430),
    (-6902, 986, -2465)), 3, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0150 : BasePool := (.leaf ⟨((1793, -5174, 4970), (7174,
    1343, -1190), (-70,
    5110, 5345)), 3, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0151 : BasePool := (.node gPool3p65_pool65Part0149
    gPool3p65_pool65Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0152 : BasePool := (.leaf ⟨((-3023, 4814, -4730), (4114,
    5423, 2890), (5350,
    -1450, -4895)), 3, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0153 : BasePool := (.leaf ⟨((-5839, -2198, -3970),
    (-3850,
    -1025, 6230), (-2402,
    6986, -335)), 3, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0154 : BasePool := (.node gPool3p65_pool65Part0152
    gPool3p65_pool65Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0155 : BasePool := (.node gPool3p65_pool65Part0151
    gPool3p65_pool65Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0156 : BasePool := (.node gPool3p65_pool65Part0148
    gPool3p65_pool65Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0157 : BasePool := (.node gPool3p65_pool65Part0141
    gPool3p65_pool65Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0158 : BasePool := (.leaf ⟨((-2975, 50, -6770),
    (-238, -7391, 50), (-6766, 238, 2975)), 3, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0159 : BasePool := (.leaf ⟨((-3505, 4318, 4874), (-2690,
    -6001, 3382), (5930, -170, 4415)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0160 : BasePool := (.node gPool3p65_pool65Part0158
    gPool3p65_pool65Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0161 : BasePool := (.leaf ⟨((65, -1142, -7306), (-6970,
    2431, -442), (2470, 6890, -1055)), 3, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0162 : BasePool := (.leaf ⟨((145, -4930, -5510), (-6050,
    -3247,
    2746), (-4250, 4454, -4097)), 3, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0163 : BasePool := (.node gPool3p65_pool65Part0161
    gPool3p65_pool65Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0164 : BasePool := (.node gPool3p65_pool65Part0160
    gPool3p65_pool65Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0165 : BasePool := (.leaf ⟨((-4495, -5270, -2590),
    (-5510, 4913, -434), (2030, 1666, -6913)), 3, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0166 : BasePool := (.leaf ⟨((-6305, 1430, -3590),
    (-3670, -4367, 4706), (-1210, 5794, 4433)), 3, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0167 : BasePool := (.node gPool3p65_pool65Part0165
    gPool3p65_pool65Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0168 : BasePool := (.leaf ⟨((-2465, 5474,
    4318), (6670, 3185, -230), (-2030, 3818, -5999)), 3, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0169 : BasePool := (.leaf ⟨((4655, 2842, 4994),
    (-5510, 4031, 2842), (-1630, -5510, 4655)), 3, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0170 : BasePool := (.node gPool3p65_pool65Part0168
    gPool3p65_pool65Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0171 : BasePool := (.node gPool3p65_pool65Part0167
    gPool3p65_pool65Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0172 : BasePool := (.node gPool3p65_pool65Part0164
    gPool3p65_pool65Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0173 : BasePool := (.leaf ⟨((-6655, -1454, -2878),
    (-2270,
    -2575, 6550), (-2290, 6778, 1871)), 3, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0174 : BasePool := (.leaf ⟨((-545, 7022, 2254), (-7090,
    -1121, 1778), (2030, -2030, 6815)), 3, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0175 : BasePool := (.node gPool3p65_pool65Part0173
    gPool3p65_pool65Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0176 : BasePool := (.leaf ⟨((-2305, -2234, 6662), (-6970,
    1615, -1870), (-890, -6862, -2609)), 3, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0177 : BasePool := (.leaf ⟨((-7055, 170, -2210), (170,
    7393,
    26), (2210, -26, -7057)), 3, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0178 : BasePool := (.node gPool3p65_pool65Part0176
    gPool3p65_pool65Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0179 : BasePool := (.node gPool3p65_pool65Part0175
    gPool3p65_pool65Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0180 : BasePool := (.leaf ⟨((2465, 1234, -6862), (4930,
    -5455, 790), (-4930, -4838, -2641)), 3, 6, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0181 : BasePool := (.leaf ⟨((271, -22, -7390), (6550,
    3425,
    230), (3422, -6554, 145)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0182 : BasePool := (.node gPool3p65_pool65Part0180
    gPool3p65_pool65Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0183 : BasePool := (.leaf ⟨((3313, -3466, 5630), (-2666,
    -6463, -2410), (6050, -950, -4145)), 4, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0184 : BasePool := (.leaf ⟨((-5423, -5014, -370), (986,
    -527, -7310), (4930, -5410, 1055)), 4, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0185 : BasePool := (.node gPool3p65_pool65Part0183
    gPool3p65_pool65Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0186 : BasePool := (.node gPool3p65_pool65Part0182
    gPool3p65_pool65Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0187 : BasePool := (.node gPool3p65_pool65Part0179
    gPool3p65_pool65Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0188 : BasePool := (.node gPool3p65_pool65Part0172
    gPool3p65_pool65Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0189 : BasePool := (.node gPool3p65_pool65Part0157
    gPool3p65_pool65Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0190 : BasePool := (.leaf ⟨((-4495, -2030, -5510),
    (-3746,
    6335, 722), (4522,
    3230, -4879)), 4, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0191 : BasePool := (.leaf ⟨((-191, -5410, -5038), (-6862,
    -1745, 2134), (-2750,
    4730, -4975)), 4, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0192 : BasePool := (.node gPool3p65_pool65Part0190
    gPool3p65_pool65Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0193 : BasePool := (.leaf ⟨((-5215, -4130, -3230), (4318,
    -799, -5950),
    (2974, -6082, 2975)), 4, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0194 : BasePool := (.leaf ⟨((-2161, 1198, 6970), (2270,
    -6785, 1870), (6698,
    2686, 1615)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0195 : BasePool := (.node gPool3p65_pool65Part0193
    gPool3p65_pool65Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0196 : BasePool := (.node gPool3p65_pool65Part0192
    gPool3p65_pool65Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0197 : BasePool := (.leaf ⟨((-1711, -6902, -2030),
    (-6230,
    2465,
    -3130), (3598, 986, -6385)), 4, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0198 : BasePool := (.leaf ⟨((-4975, -2750, -4730),
    (-5038,
    -191, 5410),
    (-2134, 6862, -1745)), 4, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0199 : BasePool := (.node gPool3p65_pool65Part0197
    gPool3p65_pool65Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0200 : BasePool := (.leaf ⟨((2015, -3170, 6370), (-4718,
    -5551,
    -1270), (5326, -3718, -3535)), 4, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0201 : BasePool := (.leaf ⟨((2465, 4930, 4930), (2798,
    -5489,
    4090), (6386, 502, -3695)), 4, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0202 : BasePool := (.node gPool3p65_pool65Part0200
    gPool3p65_pool65Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0203 : BasePool := (.node gPool3p65_pool65Part0199
    gPool3p65_pool65Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0204 : BasePool := (.node gPool3p65_pool65Part0196
    gPool3p65_pool65Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0205 : BasePool := (.leaf ⟨((-2975, 50, 6770),
    (-238, -7391, -50), (6766, -238, 2975)), 4, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0206 : BasePool := (.leaf ⟨((-5345, -70, -5110), (-4970,
    1793, 5174), (1190, 7174, -1343)), 4, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0207 : BasePool := (.node gPool3p65_pool65Part0205
    gPool3p65_pool65Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0208 : BasePool := (.leaf ⟨((145, -5542, -4894),
    (-3190, 4369, -5042), (6670, 2210, -2305)), 4, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0209 : BasePool := (.leaf ⟨((-5215, -3962, -3434),
    (4570, -5809, -238), (-2570, -2290, 6545)), 4, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0210 : BasePool := (.node gPool3p65_pool65Part0208
    gPool3p65_pool65Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0211 : BasePool := (.node gPool3p65_pool65Part0207
    gPool3p65_pool65Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0212 : BasePool := (.leaf ⟨((-145, 4618,
    -5774), (3190, 5249, 4118), (6670, -2410, -2095)), 4, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0213 : BasePool := (.leaf ⟨((6785, -398, 2914),
    (-1870, -6239, 3502), (2270, -3950, -5825)), 4, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0214 : BasePool := (.node gPool3p65_pool65Part0212
    gPool3p65_pool65Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0215 : BasePool := (.leaf ⟨((1855, -2650,
    6650), (-5510, 3857, 3074), (-4570, -5726, -1007)), 4, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0216 : BasePool := (.leaf ⟨((-3535, -4334,
    -4838), (2030, 4495, -5510), (6170, -3962, -959)), 4, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0217 : BasePool := (.node gPool3p65_pool65Part0215
    gPool3p65_pool65Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0218 : BasePool := (.node gPool3p65_pool65Part0214
    gPool3p65_pool65Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0219 : BasePool := (.node gPool3p65_pool65Part0211
    gPool3p65_pool65Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0220 : BasePool := (.node gPool3p65_pool65Part0204
    gPool3p65_pool65Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0221 : BasePool := (.leaf ⟨((3775, -562, -6334), (5150,
    4591, 2662), (3730, -5770, 2735)), 4, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0222 : BasePool := (.leaf ⟨((-5185, -5258, 394), (-170,
    719,
    7358), (-5270, 5150, -625)), 4, 6, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0223 : BasePool := (.node gPool3p65_pool65Part0221
    gPool3p65_pool65Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0224 : BasePool := (.leaf ⟨((2465, 898, -6914), (4930,
    4961,
    2402), (4930, -5410, 1055)), 4, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0225 : BasePool := (.leaf ⟨((-2465, -6670, 2030), (6970,
    -2305, 890), (-170, 2210, 7055)), 4, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0226 : BasePool := (.node gPool3p65_pool65Part0224
    gPool3p65_pool65Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0227 : BasePool := (.node gPool3p65_pool65Part0223
    gPool3p65_pool65Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0228 : BasePool := (.leaf ⟨((-799, -4318, -5950), (4130,
    -5215, 3230), (-6082, -2974, 2975)), 1, 4, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0229 : BasePool := (.leaf ⟨((-7265, 170, 1370), (-502,
    6511,
    -3470), (-1286, -3502, -6385)), 4, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0230 : BasePool := (.node gPool3p65_pool65Part0228
    gPool3p65_pool65Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0231 : BasePool := (.leaf ⟨((-1343, -7126, -1450),
    (-7174,
    1057, 1450), (-1190, 1670, -7105)), 4, 4, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0232 : BasePool := (.leaf ⟨((2431, -6358, -2890), (-6970,
    -2015, -1430), (442, 3194, -6655)), 4, 4, 18,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0233 : BasePool := (.node gPool3p65_pool65Part0231
    gPool3p65_pool65Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0234 : BasePool := (.node gPool3p65_pool65Part0230
    gPool3p65_pool65Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0235 : BasePool := (.node gPool3p65_pool65Part0227
    gPool3p65_pool65Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0236 : BasePool := (.leaf ⟨((-7055, 2210, 170), (1090,
    3953,
    -6154), (-1930, -5846,
    -4097)), 4, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0237 : BasePool := (.leaf ⟨((-1615, -4454, -5678), (6970,
    545, -2410), (1870, -5878,
    4079)), 4, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0238 : BasePool := (.node gPool3p65_pool65Part0236
    gPool3p65_pool65Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0239 : BasePool := (.leaf ⟨((4145, -950, 6050), (2410,
    -6463, -2666), (5630, 3466,
    -3313)), 3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0240 : BasePool := (.leaf ⟨((-2305, 6670, -2210), (3470,
    3103, 5746), (6110, 754, -4097)),
    4, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0241 : BasePool := (.node gPool3p65_pool65Part0239
    gPool3p65_pool65Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0242 : BasePool := (.node gPool3p65_pool65Part0238
    gPool3p65_pool65Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0243 : BasePool := (.leaf ⟨((2801, -1618, 6650), (5950,
    -2975, -3230), (3382, 6574,
    175)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0244 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (7250,
    -1247, 754), (950, 6946, 2353)), 4,
    5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0245 : BasePool := (.node gPool3p65_pool65Part0243
    gPool3p65_pool65Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0246 : BasePool := (.leaf ⟨((4465, -5518, -2074), (5570,
    4801, -782), (1930, -1090, 7055)), 4,
    5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0247 : BasePool := (.leaf ⟨((5663, -2134, 4250), (3434,
    -2737, -5950), (3290, 6530, -1105)), 1, 4, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0248 : BasePool := (.node gPool3p65_pool65Part0246
    gPool3p65_pool65Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0249 : BasePool := (.node gPool3p65_pool65Part0245
    gPool3p65_pool65Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0250 : BasePool := (.node gPool3p65_pool65Part0242
    gPool3p65_pool65Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0251 : BasePool := (.node gPool3p65_pool65Part0235
    gPool3p65_pool65Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0252 : BasePool := (.node gPool3p65_pool65Part0220
    gPool3p65_pool65Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0253 : BasePool := (.node gPool3p65_pool65Part0189
    gPool3p65_pool65Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0254 : BasePool := (.node gPool3p65_pool65Part0126
    gPool3p65_pool65Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0255 : BasePool := (.leaf ⟨((4751, 2182, 5230),
    (3670, -6385, -670), (4318, 3026, -5185)), 4, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0256 : BasePool := (.leaf ⟨((-2465, 6670, -2030),
    (-6970, -2305, 890), (170, 2210, 7055)), 1, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0257 : BasePool := (.node gPool3p65_pool65Part0255
    gPool3p65_pool65Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0258 : BasePool := (.leaf ⟨((4495, 2030, 5510),
    (5770, -2815, -3670), (1090, 6530, -3295)), 4, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0259 : BasePool := (.leaf ⟨((5355, -3060, 4080),
    (1044, -5133, -5220), (4992, 4356, -3285)), 0, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0260 : BasePool := (.node gPool3p65_pool65Part0258
    gPool3p65_pool65Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0261 : BasePool := (.node gPool3p65_pool65Part0257
    gPool3p65_pool65Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0262 : BasePool := (.leaf ⟨((-5105,
    -5150, 1450), (3250, -4577, -4814), (4250, -2686, 5423)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0263 : BasePool := (.leaf ⟨((1105, -3590,
    6370), (-4250, 4927, 3514), (-5950, -4186, -1327)), 1, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0264 : BasePool := (.node gPool3p65_pool65Part0262
    gPool3p65_pool65Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0265 : BasePool := (.leaf ⟨((-401,
    4682, 5710), (7190, -1055, 1370), (1682, 5626, -4495)), 3, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0266 : BasePool := (.leaf ⟨((5455, -4990,
    -170), (622, 929, -7310), (4954, 5378, 1105)), 3, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0267 : BasePool := (.node gPool3p65_pool65Part0265
    gPool3p65_pool65Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0268 : BasePool := (.node gPool3p65_pool65Part0264
    gPool3p65_pool65Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0269 : BasePool := (.node gPool3p65_pool65Part0261
    gPool3p65_pool65Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0270 : BasePool := (.leaf ⟨((-6001, 1882, -3890), (4250,
    3775, -4730), (782, -6074, -4145)), 4, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0271 : BasePool := (.leaf ⟨((-6655, 3190, -470), (-2182,
    -5249, -4730), (-2374, -4118, 5665)), 4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0272 : BasePool := (.node gPool3p65_pool65Part0270
    gPool3p65_pool65Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0273 : BasePool := (.leaf ⟨((-2095, 1822, -6854), (3890,
    6271, 478), (5930, -3470, -2735)), 4, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0274 : BasePool := (.leaf ⟨((1855, 5510, -4570), (2650,
    3857, 5726), (6650, -3074, -1007)), 4, 5, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0275 : BasePool := (.node gPool3p65_pool65Part0273
    gPool3p65_pool65Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0276 : BasePool := (.node gPool3p65_pool65Part0272
    gPool3p65_pool65Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0277 : BasePool := (.leaf ⟨((-3295, 6574, -782), (370,
    1055,
    7310), (6610, 3218, -799)), 4, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0278 : BasePool := (.leaf ⟨((-1055, 3218, -6574), (-7310,
    -799, 782), (-370, 6610, 3295)), 4, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0279 : BasePool := (.node gPool3p65_pool65Part0277
    gPool3p65_pool65Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0280 : BasePool := (.leaf ⟨((-1951, -6782, 2210), (7090,
    -2095, -170), (782, 2074, 7055)), 3, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0281 : BasePool := (.leaf ⟨((5185, -3470, 3970), (-170,
    5455, 4990), (-5270, -3590, 3745)), 1, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0282 : BasePool := (.node gPool3p65_pool65Part0280
    gPool3p65_pool65Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0283 : BasePool := (.node gPool3p65_pool65Part0279
    gPool3p65_pool65Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0284 : BasePool := (.node gPool3p65_pool65Part0276
    gPool3p65_pool65Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0285 : BasePool := (.node gPool3p65_pool65Part0269
    gPool3p65_pool65Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0286 : BasePool := (.leaf ⟨((-4131, -408, 6120), (-5208,
    4131, -3240), (-3240, -6120,
    -2595)), 0, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0287 : BasePool := (.leaf ⟨((5729, 4522, 1190), (-3430,
    2785, 5930), (3178, -5146, 4255)),
    3, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0288 : BasePool := (.node gPool3p65_pool65Part0286
    gPool3p65_pool65Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0289 : BasePool := (.leaf ⟨((1825, 5942, 4006), (4250,
    2431,
    -5542), (-5770, 3670, -2815)),
    3, 5, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0290 : BasePool := (.leaf ⟨((145, -7250, 1450), (7390,
    97,
    -254), (230, 1454, 7247)), 1, 5, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0291 : BasePool := (.node gPool3p65_pool65Part0289
    gPool3p65_pool65Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0292 : BasePool := (.node gPool3p65_pool65Part0288
    gPool3p65_pool65Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0293 : BasePool := (.leaf ⟨((-5215, 3962, 3434), (-4570,
    -5809, -238), (2570, -2290, 6545)),
    1, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0294 : BasePool := (.leaf ⟨((2785, 5146, 4522), (-5930,
    4255, -1190), (-3430, -3178, 5729)), 1, 6,
    1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0295 : BasePool := (.node gPool3p65_pool65Part0293
    gPool3p65_pool65Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0296 : BasePool := (.leaf ⟨((-4255, 1610, -5830), (-5930,
    -2513, 3634), (-1190, 6766, 2737)), 1,
    6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0297 : BasePool := (.leaf ⟨((625, -7306, 958), (4730,
    1135,
    5570), (-5650, 142, 4769)), 3, 6, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0298 : BasePool := (.node gPool3p65_pool65Part0296
    gPool3p65_pool65Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0299 : BasePool := (.node gPool3p65_pool65Part0295
    gPool3p65_pool65Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0300 : BasePool := (.node gPool3p65_pool65Part0292
    gPool3p65_pool65Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0301 : BasePool := (.leaf ⟨((1855, 2650, -6650), (5510,
    3857, 3074), (4570, -5726,
    -1007)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0302 : BasePool := (.leaf ⟨((-1615, -2686, 6698), (-1870,
    6785, 2270), (-6970, -1198,
    -2161)), 1, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0303 : BasePool := (.node gPool3p65_pool65Part0301
    gPool3p65_pool65Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0304 : BasePool := (.leaf ⟨((-5185, 5258, -394), (170,
    719,
    7358), (5270, 5150,
    -625)), 1, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0305 : BasePool := (.leaf ⟨((145, 230, -7390), (1450,
    7247,
    254), (7250, -1454, 97)), 4,
    6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0306 : BasePool := (.node gPool3p65_pool65Part0304
    gPool3p65_pool65Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0307 : BasePool := (.node gPool3p65_pool65Part0303
    gPool3p65_pool65Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0308 : BasePool := (.leaf ⟨((-1745, -5990, -3970),
    (-1490,
    -3695, 6230), (-7030,
    2270, -335)), 2, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0309 : BasePool := (.leaf ⟨((6525, 0, 3480), (576, -7293,
    -1080), (3432, 1224,
    -6435)), 0, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0310 : BasePool := (.node gPool3p65_pool65Part0308
    gPool3p65_pool65Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0311 : BasePool := (.leaf ⟨((-7265, -170, -1370), (502,
    6511, -3470), (1286,
    -3502, -6385)), 1, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0312 : BasePool := (.leaf ⟨((-5215, 4130, 3230), (-4318,
    -799, -5950), (-2974,
    -6082, 2975)), 1, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0313 : BasePool := (.node gPool3p65_pool65Part0311
    gPool3p65_pool65Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0314 : BasePool := (.node gPool3p65_pool65Part0310
    gPool3p65_pool65Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0315 : BasePool := (.node gPool3p65_pool65Part0307
    gPool3p65_pool65Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0316 : BasePool := (.node gPool3p65_pool65Part0300
    gPool3p65_pool65Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0317 : BasePool := (.node gPool3p65_pool65Part0285
    gPool3p65_pool65Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0318 : BasePool := (.leaf ⟨((-4145, 4390,
    4270), (-6118, -3199, -2650), (274, -5018, 5425)), 1, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0319 : BasePool := (.leaf ⟨((-5423, 3886,
    3190), (4114, 6127, -470), (-2890, 1430, -6655)), 1, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0320 : BasePool := (.node gPool3p65_pool65Part0318
    gPool3p65_pool65Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0321 : BasePool := (.leaf ⟨((-3857,
    -3074, -5510), (2926, -6593, 1630), (-5590, -1330, 4655)), 1, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0322 : BasePool := (.leaf ⟨((3313,
    3466, -5630), (2666, -6463, -2410), (-6050, -950, -4145)), 1, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0323 : BasePool := (.node gPool3p65_pool65Part0321
    gPool3p65_pool65Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0324 : BasePool := (.node gPool3p65_pool65Part0320
    gPool3p65_pool65Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0325 : BasePool := (.leaf ⟨((3425, 1814, -6298), (230,
    -7135, -1930), (-6550, 698, -3361)), 1, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0326 : BasePool := (.leaf ⟨((1793, 5174, -4970), (-7174,
    1343, -1190), (70, 5110, 5345)), 2, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0327 : BasePool := (.node gPool3p65_pool65Part0325
    gPool3p65_pool65Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0328 : BasePool := (.leaf ⟨((1825, 5770, 4250), (4006,
    2815,
    -5542), (-5942, 3670, -2431)), 2, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0329 : BasePool := (.leaf ⟨((-3377, 2114, -6230), (-5614,
    -4577, 1490), (-3430, 5410, 3695)), 3, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0330 : BasePool := (.node gPool3p65_pool65Part0328
    gPool3p65_pool65Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0331 : BasePool := (.node gPool3p65_pool65Part0327
    gPool3p65_pool65Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0332 : BasePool := (.node gPool3p65_pool65Part0324
    gPool3p65_pool65Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0333 : BasePool := (.leaf ⟨((3313, 2666, -6050), (3466,
    -6463, -950), (-5630, -2410, -4145)), 3, 4,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0334 : BasePool := (.leaf ⟨((-2095, -4118, 5774), (2410,
    5249, 4618), (-6670, 3190, -145)), 3, 6, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0335 : BasePool := (.node gPool3p65_pool65Part0333
    gPool3p65_pool65Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0336 : BasePool := (.leaf ⟨((1105, 2414, -6902), (6370,
    -3745, -290), (-3590, -5902, -2639)), 3, 6,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0337 : BasePool := (.leaf ⟨((-607, 1450, -7226), (7370,
    145,
    -590), (26, -7250, -1457)), 4, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0338 : BasePool := (.node gPool3p65_pool65Part0336
    gPool3p65_pool65Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0339 : BasePool := (.node gPool3p65_pool65Part0335
    gPool3p65_pool65Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0340 : BasePool := (.leaf ⟨((-1217, 2030, -7006), (50,
    7105,
    2050), (7294, 290, -1183)), 4, 2, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0341 : BasePool := (.leaf ⟨((1745, -5990, 3970), (-4730,
    -4033, -4006), (5410, -1594, -4783)), 4, 6, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0342 : BasePool := (.node gPool3p65_pool65Part0340
    gPool3p65_pool65Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0343 : BasePool := (.leaf ⟨((4495, 2030, 5510), (5510,
    -3857, -3074), (2030, 5974, -3857)), 4, 6,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0344 : BasePool := (.leaf ⟨((6525, 0, -3480), (-576,
    -7293,
    -1080), (-3432, 1224, -6435)), 0, 1, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0345 : BasePool := (.node gPool3p65_pool65Part0343
    gPool3p65_pool65Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0346 : BasePool := (.node gPool3p65_pool65Part0342
    gPool3p65_pool65Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0347 : BasePool := (.node gPool3p65_pool65Part0339
    gPool3p65_pool65Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0348 : BasePool := (.node gPool3p65_pool65Part0332
    gPool3p65_pool65Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0349 : BasePool := (.leaf ⟨((5355, 3060, -4080), (-1044,
    -5133, -5220),
    (-4992, 4356, -3285)), 0, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0350 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 5859,
    -4512),
    (0, -4512,
    -5859)), 0, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0351 : BasePool := (.node gPool3p65_pool65Part0349
    gPool3p65_pool65Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0352 : BasePool := (.leaf ⟨((-4223, -986, -5990), (4486,
    -5423, -2270), (-4090,
    -4930, 3695)), 1, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0353 : BasePool := (.leaf ⟨((-2095, -6022, 3746), (4790,
    1679, 5378), (-5230, 3950,
    3425)), 1, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0354 : BasePool := (.node gPool3p65_pool65Part0352
    gPool3p65_pool65Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0355 : BasePool := (.node gPool3p65_pool65Part0351
    gPool3p65_pool65Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0356 : BasePool := (.leaf ⟨((6511, 3502, -170), (3298,
    -6239, -2210),
    (-1190, 1870, -7055)), 1, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0357 : BasePool := (.leaf ⟨((6699, -2268, -2160), (3132,
    4851, 4620), (0,
    -5100, 5355)), 0, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0358 : BasePool := (.node gPool3p65_pool65Part0356
    gPool3p65_pool65Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0359 : BasePool := (.leaf ⟨((-7055, -1190, 1870), (1462,
    2191, 6910),
    (-1666, 6962, -1855)), 1, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0360 : BasePool := (.leaf ⟨((-97, -254, -7390), (1454,
    -7247, 230), (-7250,
    -1450, 145)), 3, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0361 : BasePool := (.node gPool3p65_pool65Part0359
    gPool3p65_pool65Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0362 : BasePool := (.node gPool3p65_pool65Part0358
    gPool3p65_pool65Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0363 : BasePool := (.node gPool3p65_pool65Part0355
    gPool3p65_pool65Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0364 : BasePool := (.leaf ⟨((-175, 6574, -3382), (3230,
    -2975, -5950), (-6650, -1618, -2801)), 3, 6, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0365 : BasePool := (.leaf ⟨((4063, -1666, -5950), (4466,
    5713, 1450), (4270, -4390, 4145)), 4, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0366 : BasePool := (.node gPool3p65_pool65Part0364
    gPool3p65_pool65Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0367 : BasePool := (.leaf ⟨((-5777, 986, -4510), (-2486,
    5423, 4370), (3890, 4930, -3905)), 4, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0368 : BasePool := (.leaf ⟨((6655, -1430, 2890), (-2270,
    -6785,
    1870), (2290, -2570, -6545)), 1, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0369 : BasePool := (.node gPool3p65_pool65Part0367
    gPool3p65_pool65Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0370 : BasePool := (.node gPool3p65_pool65Part0366
    gPool3p65_pool65Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0371 : BasePool := (.leaf ⟨((-4655, 2290, -5270),
    (-5510, 145, 4930), (1630, 7030, 1615)), 1, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0372 : BasePool := (.leaf ⟨((-7105, -290, -2030), (-1190,
    6545, 3230), (1670, 3430, -6335)), 4, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0373 : BasePool := (.node gPool3p65_pool65Part0371
    gPool3p65_pool65Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0374 : BasePool := (.leaf ⟨((7105, -1670, 1190),
    (-2030, -6335, 3230), (290, -3430, -6545)), 2, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0375 : BasePool := (.leaf ⟨((-5235, -180, -5220),
    (3276, 5643, -3480), (4068, -4776, -3915)), 0, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0376 : BasePool := (.node gPool3p65_pool65Part0374
    gPool3p65_pool65Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0377 : BasePool := (.node gPool3p65_pool65Part0373
    gPool3p65_pool65Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0378 : BasePool := (.node gPool3p65_pool65Part0370
    gPool3p65_pool65Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0379 : BasePool := (.node gPool3p65_pool65Part0363
    gPool3p65_pool65Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0380 : BasePool := (.node gPool3p65_pool65Part0348
    gPool3p65_pool65Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0381 : BasePool := (.node gPool3p65_pool65Part0317
    gPool3p65_pool65Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0382 : BasePool := (.leaf ⟨((435, 7308, -1044), (7380,
    -405,
    240), (180, -1056, -7317)), 0, 6, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0383 : BasePool := (.leaf ⟨((435, -7308, 1044), (-7380,
    -405, 240), (-180, -1056, -7317)), 0, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0384 : BasePool := (.node gPool3p65_pool65Part0382
    gPool3p65_pool65Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0385 : BasePool := (.leaf ⟨((-65, 2470, -6970), (3470,
    -6145, -2210), (-6530, -3290, -1105)), 2, 0, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0386 : BasePool := (.leaf ⟨((1485, -2676, -6732), (4620,
    5643, -1224), (5580, -3960, 2805)), 0, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0387 : BasePool := (.node gPool3p65_pool65Part0385
    gPool3p65_pool65Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0388 : BasePool := (.node gPool3p65_pool65Part0384
    gPool3p65_pool65Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0389 : BasePool := (.leaf ⟨((-2975, -4250, -5270), (2282,
    -6049, 3590), (-6374, -182, 3745)), 1, 1,
    8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0390 : BasePool := (.leaf ⟨((1711, 3598, -6230), (2030,
    -6385, -3130), (-6902, -986, -2465)), 1, 1, 12,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0391 : BasePool := (.node gPool3p65_pool65Part0389
    gPool3p65_pool65Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0392 : BasePool := (.leaf ⟨((2015, 3170, -6370), (4718,
    -5551, -1270), (-5326, -3718, -3535)), 1, 1,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0393 : BasePool := (.leaf ⟨((2785, 3430, -5930), (-4522,
    5729, 1190), (5146, 3178, 4255)), 1, 1, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0394 : BasePool := (.node gPool3p65_pool65Part0392
    gPool3p65_pool65Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0395 : BasePool := (.node gPool3p65_pool65Part0391
    gPool3p65_pool65Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0396 : BasePool := (.node gPool3p65_pool65Part0388
    gPool3p65_pool65Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0397 : BasePool := (.leaf ⟨((3313, -2666, -6050), (-3466,
    -6463, 950), (-5630, 2410,
    -4145)), 1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0398 : BasePool := (.leaf ⟨((-2975, 5950, -3230), (-1618,
    2801, 6650), (6574, 3382,
    175)), 1, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0399 : BasePool := (.node gPool3p65_pool65Part0397
    gPool3p65_pool65Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0400 : BasePool := (.leaf ⟨((1841, 50, -7162), (-6562,
    2975,
    -1666), (2870, 6770,
    785)), 1, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0401 : BasePool := (.leaf ⟨((-1969, 3590, 6158), (2858,
    -5455, 4094), (6530, 3470, 65)), 1,
    2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0402 : BasePool := (.node gPool3p65_pool65Part0400
    gPool3p65_pool65Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0403 : BasePool := (.node gPool3p65_pool65Part0399
    gPool3p65_pool65Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0404 : BasePool := (.leaf ⟨((-4607, -3950, -4226), (4930,
    145, -5510), (3026, -6250,
    2543)), 1, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0405 : BasePool := (.leaf ⟨((-4625, -5270, 2350), (-4646,
    1615, -5522), (3422, -4930,
    -4321)), 1, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0406 : BasePool := (.node gPool3p65_pool65Part0404
    gPool3p65_pool65Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0407 : BasePool := (.leaf ⟨((7057, -2210, -26), (2210,
    7055,
    170), (-26, -170,
    7393)), 1, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0408 : BasePool := (.leaf ⟨((-3295, -1090, 6530), (-370,
    7313, 1034), (-6610, 134, -3313)),
    1, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0409 : BasePool := (.node gPool3p65_pool65Part0407
    gPool3p65_pool65Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0410 : BasePool := (.node gPool3p65_pool65Part0406
    gPool3p65_pool65Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0411 : BasePool := (.node gPool3p65_pool65Part0403
    gPool3p65_pool65Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0412 : BasePool := (.node gPool3p65_pool65Part0396
    gPool3p65_pool65Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0413 : BasePool := (.leaf ⟨((1055, -370, 7310), (-4930,
    5423, 986),
    (-5410, -5014, 527)), 1, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0414 : BasePool := (.leaf ⟨((-3185, 4186, -5198), (-230,
    -5825, -4550),
    (-6670, -1798, 2639)), 1, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0415 : BasePool := (.node gPool3p65_pool65Part0413
    gPool3p65_pool65Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0416 : BasePool := (.leaf ⟨((-145, -6250, 3950), (5510,
    2543, 4226),
    (-4930, 3026, 4607)), 1, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0417 : BasePool := (.leaf ⟨((1745, 5990, -3970), (4730,
    -4033, -4006),
    (-5410, -1594, -4783)), 1, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0418 : BasePool := (.node gPool3p65_pool65Part0416
    gPool3p65_pool65Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0419 : BasePool := (.node gPool3p65_pool65Part0415
    gPool3p65_pool65Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0420 : BasePool := (.leaf ⟨((-2849, -290, 6818), (1982,
    -7105, 526), (6530, 2030, 2815)), 2, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0421 : BasePool := (.leaf ⟨((2833, -6830, -106), (5230,
    2095,
    4790), (-4394, -1910, 5633)), 2, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0422 : BasePool := (.node gPool3p65_pool65Part0420
    gPool3p65_pool65Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0423 : BasePool := (.leaf ⟨((2609, 890, 6862), (-6662,
    2305,
    2234), (-1870, -6970, 1615)), 2, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0424 : BasePool := (.leaf ⟨((4561, -5390, 2198), (-5698,
    -4705, 286),
    (1190, -1870, -7055)), 2, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0425 : BasePool := (.node gPool3p65_pool65Part0423
    gPool3p65_pool65Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0426 : BasePool := (.node gPool3p65_pool65Part0422
    gPool3p65_pool65Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0427 : BasePool := (.node gPool3p65_pool65Part0419
    gPool3p65_pool65Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0428 : BasePool := (.leaf ⟨((-2767, 3950, -5606),
    (-6670, -145, 3190), (1594, 6250, 3617)), 2, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0429 : BasePool := (.leaf ⟨((2353, -950, -6946), (-6970,
    -1105, -2210), (-754, 7250, -1247)), 2, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0430 : BasePool := (.node gPool3p65_pool65Part0428
    gPool3p65_pool65Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0431 : BasePool := (.leaf ⟨((-4097, -2210, -5746),
    (-6110, 2305, 3470), (754, 6670, -3103)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0432 : BasePool := (.leaf ⟨((2785, -530, 6830), (814,
    -7295, -898), (6802, 1090, -2689)), 2, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0433 : BasePool := (.node gPool3p65_pool65Part0431
    gPool3p65_pool65Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0434 : BasePool := (.node gPool3p65_pool65Part0430
    gPool3p65_pool65Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0435 : BasePool := (.leaf ⟨((-6655, 3170,
    -590), (-2834, -5105, 4538), (1538, 4310, 5809)), 2, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0436 : BasePool := (.leaf ⟨((-2255, -4970,
    -4990), (106, 5215, -5242), (7042, -1670, -1519)), 2, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0437 : BasePool := (.node gPool3p65_pool65Part0435
    gPool3p65_pool65Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0438 : BasePool := (.leaf ⟨((-5551,
    -1270, -4718), (-3718, -3535, 5326), (-3170, 6370, 2015)), 2, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0439 : BasePool := (.leaf ⟨((-97,
    -1870, -7154), (-3010, 6545, -1670), (6754, 2890, -847)), 2, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0440 : BasePool := (.node gPool3p65_pool65Part0438
    gPool3p65_pool65Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0441 : BasePool := (.node gPool3p65_pool65Part0437
    gPool3p65_pool65Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0442 : BasePool := (.node gPool3p65_pool65Part0434
    gPool3p65_pool65Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0443 : BasePool := (.node gPool3p65_pool65Part0427
    gPool3p65_pool65Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0444 : BasePool := (.node gPool3p65_pool65Part0412
    gPool3p65_pool65Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0445 : BasePool := (.leaf ⟨((-1247, -6830, 2546), (7250,
    -895, 1150), (-754, 2690, 6847)),
    2, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0446 : BasePool := (.leaf ⟨((2095, 6670, -2410), (-5774,
    145, -4618), (-4118, 3190, 5249)), 2, 3,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0447 : BasePool := (.node gPool3p65_pool65Part0445
    gPool3p65_pool65Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0448 : BasePool := (.leaf ⟨((-6305, 3670, -1210), (-3046,
    -3295, 5878), (2378, 5510, 4321)), 2, 3,
    14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0449 : BasePool := (.leaf ⟨((1393, -6110, 3926), (7150,
    1855, 350), (-1274, 3730, 6257)), 2, 3, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0450 : BasePool := (.node gPool3p65_pool65Part0448
    gPool3p65_pool65Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0451 : BasePool := (.node gPool3p65_pool65Part0447
    gPool3p65_pool65Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0452 : BasePool := (.leaf ⟨((4145, -4270, 4390), (5950,
    4063, -1666), (-1450, 4466, 5713)),
    2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0453 : BasePool := (.leaf ⟨((-4625, 5626, -1282), (5770,
    4495, -1090), (-50, -1682, -7201)), 2, 5,
    12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0454 : BasePool := (.node gPool3p65_pool65Part0452
    gPool3p65_pool65Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0455 : BasePool := (.leaf ⟨((3775, 562, -6334), (-5150,
    4591, -2662), (3730, 5770, 2735)), 2, 5,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0456 : BasePool := (.leaf ⟨((-1615, 5678, -4454), (-1870,
    4079, 5878), (6970, 2410, 545)), 2, 6, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0457 : BasePool := (.node gPool3p65_pool65Part0455
    gPool3p65_pool65Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0458 : BasePool := (.node gPool3p65_pool65Part0454
    gPool3p65_pool65Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0459 : BasePool := (.node gPool3p65_pool65Part0451
    gPool3p65_pool65Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0460 : BasePool := (.leaf ⟨((-4223, 986, -5990), (-4486,
    -5423, 2270), (-4090, 4930,
    3695)), 3, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0461 : BasePool := (.leaf ⟨((2975, -4250, 5270), (6758,
    1519, -2590), (406, 5858, 4495)), 3,
    1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0462 : BasePool := (.node gPool3p65_pool65Part0460
    gPool3p65_pool65Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0463 : BasePool := (.leaf ⟨((-1871, -2878, 6550), (2290,
    -6655, -2270), (6778, 1454, 2575)),
    3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0464 : BasePool := (.leaf ⟨((4927, 4286, -3470), (-4814,
    1073, -5510), (-2690, 5930, 3505)), 3, 1,
    7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0465 : BasePool := (.node gPool3p65_pool65Part0463
    gPool3p65_pool65Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0466 : BasePool := (.node gPool3p65_pool65Part0462
    gPool3p65_pool65Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0467 : BasePool := (.leaf ⟨((1825, -2350, -6770), (-62,
    -6991, 2410), (-7166, -538,
    -1745)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0468 : BasePool := (.leaf ⟨((-3233, 5306, -4010), (-106,
    4417, 5930), (6650, 2650, -1855)),
    3, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0469 : BasePool := (.node gPool3p65_pool65Part0467
    gPool3p65_pool65Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0470 : BasePool := (.leaf ⟨((-5887, 4234, -1450), (-3034,
    -5537, -3850), (-3290, -2470,
    6145)), 3, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0471 : BasePool := (.leaf ⟨((-3311, -4798, -4550), (370,
    -5215, 5230), (-6602, 2114,
    2575)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0472 : BasePool := (.node gPool3p65_pool65Part0470
    gPool3p65_pool65Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0473 : BasePool := (.node gPool3p65_pool65Part0469
    gPool3p65_pool65Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0474 : BasePool := (.node gPool3p65_pool65Part0466
    gPool3p65_pool65Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0475 : BasePool := (.node gPool3p65_pool65Part0459
    gPool3p65_pool65Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0476 : BasePool := (.leaf ⟨((4591, -562, 5770), (5150,
    3775, -3730), (-2662, 6334, 2735)), 3, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0477 : BasePool := (.leaf ⟨((-4913, 3866, -3950), (5066,
    5263,
    -1150), (2210, -3470, -6145)), 3, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0478 : BasePool := (.node gPool3p65_pool65Part0476
    gPool3p65_pool65Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0479 : BasePool := (.leaf ⟨((-6655, -470, -3190), (2374,
    -5665, -4118), (-2182, -4730, 5249)), 3, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0480 : BasePool := (.leaf ⟨((3857, -2030, -5974), (6110,
    -545,
    4130), (-1574, -7090, 1393)), 3, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0481 : BasePool := (.node gPool3p65_pool65Part0479
    gPool3p65_pool65Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0482 : BasePool := (.node gPool3p65_pool65Part0478
    gPool3p65_pool65Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0483 : BasePool := (.leaf ⟨((2641, 2690, -6362),
    (-6638, -895, -3134), (-1910, 6830, 2095)), 3, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0484 : BasePool := (.leaf ⟨((-1055, -2470, -6890),
    (7306, 65, -1142), (442, -6970, 2431)), 3, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0485 : BasePool := (.node gPool3p65_pool65Part0483
    gPool3p65_pool65Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0486 : BasePool := (.leaf ⟨((-6593, -1330, -3074),
    (-1630, -4655, 5510), (-2926, 5590, 3857)), 3, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0487 : BasePool := (.leaf ⟨((6433, -2650, 2506), (2330,
    6895, 1310), (-2806, -350, 6833)), 3, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0488 : BasePool := (.node gPool3p65_pool65Part0486
    gPool3p65_pool65Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0489 : BasePool := (.node gPool3p65_pool65Part0485
    gPool3p65_pool65Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0490 : BasePool := (.node gPool3p65_pool65Part0482
    gPool3p65_pool65Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0491 : BasePool := (.leaf ⟨((3361, -6550,
    -698), (-6298, -3425, 1814), (-1930, -230, -7135)), 3, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0492 : BasePool := (.leaf ⟨((-191, -5410,
    5038), (-6862, -1745, -2134), (2750, -4730, -4975)), 3, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0493 : BasePool := (.node gPool3p65_pool65Part0491
    gPool3p65_pool65Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0494 : BasePool := (.leaf ⟨((-1247,
    -3190, -6554), (-4730, -4705, 3190), (-5546, 4730, -1247)), 3, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0495 : BasePool := (.leaf ⟨((-3247,
    -5270, 4046), (6250, -895, 3850), (-2254, 5110, 4847)), 3, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0496 : BasePool := (.node gPool3p65_pool65Part0494
    gPool3p65_pool65Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0497 : BasePool := (.node gPool3p65_pool65Part0493
    gPool3p65_pool65Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0498 : BasePool := (.leaf ⟨((-5185, 4930, -1870), (2386,
    -145, -6998), (-4702, -5510, -1489)), 3, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0499 : BasePool := (.leaf ⟨((671, 4510, 5822), (5822,
    -3905,
    2354), (4510, 4370, -3905)), 3, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0500 : BasePool := (.node gPool3p65_pool65Part0498
    gPool3p65_pool65Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0501 : BasePool := (.leaf ⟨((1615, 5270, 4930), (7174,
    -625,
    -1682), (-782, 5150, -5249)), 3, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0502 : BasePool := (.leaf ⟨((3247,
    -6250, 2254), (-5270, -895, 5110), (-4046, -3850, -4847)), 3, 3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0503 : BasePool := (.node gPool3p65_pool65Part0501
    gPool3p65_pool65Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0504 : BasePool := (.node gPool3p65_pool65Part0500
    gPool3p65_pool65Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0505 : BasePool := (.node gPool3p65_pool65Part0497
    gPool3p65_pool65Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0506 : BasePool := (.node gPool3p65_pool65Part0490
    gPool3p65_pool65Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0507 : BasePool := (.node gPool3p65_pool65Part0475
    gPool3p65_pool65Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0508 : BasePool := (.node gPool3p65_pool65Part0444
    gPool3p65_pool65Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0509 : BasePool := (.node gPool3p65_pool65Part0381
    gPool3p65_pool65Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p65_pool65Part0510 : BasePool := (.node gPool3p65_pool65Part0254
    gPool3p65_pool65Part0509)

/-- Generated certificate root. -/
noncomputable def pool65 : BasePool := gPool3p65_pool65Part0510

theorem pool65_ok : poolValid 17 29 dirs17 dirs29 pool65 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
