/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p19 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool19` for the quad geo pool6p19 case. -/
noncomputable abbrev gPool6p19_pool19Part0000 : BasePool := (.leaf ⟨((2835, 6030, -4890), (-2670,
    -4131, -6642), (-7290, 3858, 531)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0001 : BasePool := (.leaf ⟨((-7965, 354, 2178), (270,
    8253,
    -354), (-2190, -270, -7965)), 0, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0002 : BasePool := (.node gPool6p19_pool19Part0000
    gPool6p19_pool19Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0003 : BasePool := (.leaf ⟨((5085, 5046, 4122), (-5670,
    6003, -354), (-3210, -2610, 7155)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0004 : BasePool := (.leaf ⟨((-3555, 7158, 2106), (7290,
    2835,
    2670), (1590, 3006, -7533)), 0, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0005 : BasePool := (.node gPool6p19_pool19Part0003
    gPool6p19_pool19Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0006 : BasePool := (.node gPool6p19_pool19Part0002
    gPool6p19_pool19Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0007 : BasePool := (.leaf ⟨((45, -2946, -7722),
    (-8190, -1053, 354), (-1110, 7650, -2925)), 0, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0008 : BasePool := (.leaf ⟨((4365, 6990, 630), (6210,
    -3501, -4182), (-3270, 2682, -7101)), 0, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0009 : BasePool := (.node gPool6p19_pool19Part0007
    gPool6p19_pool19Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0010 : BasePool := (.leaf ⟨((4365, -2562, -6534),
    (6210, 4995, 2190), (3270, -6066, 4563)), 0, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0011 : BasePool := (.leaf ⟨((-5235, 6210, -1530), (6390,
    4995, -1590), (-270, -2190, -7965)), 0, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0012 : BasePool := (.node gPool6p19_pool19Part0010
    gPool6p19_pool19Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0013 : BasePool := (.node gPool6p19_pool19Part0009
    gPool6p19_pool19Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0014 : BasePool := (.node gPool6p19_pool19Part0006
    gPool6p19_pool19Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0015 : BasePool := (.leaf ⟨((-2425,
    -7900, 140), (-5300, 1735, 6100), (-5860, 1700, -5575)), 1, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0016 : BasePool := (.leaf ⟨((-3415, -2440,
    -7120), (6520, -4865, -1460), (-3760, -6220, 3935)), 1, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0017 : BasePool := (.node gPool6p19_pool19Part0015
    gPool6p19_pool19Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0018 : BasePool := (.leaf ⟨((-385,
    -7660, 3080), (-8020, -385, -1960), (1960, -3080, -7415)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0019 : BasePool := (.leaf ⟨((6265, 340,
    5380), (-1180, 8135, 860), (-5260, -1420, 6215)), 1, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0020 : BasePool := (.node gPool6p19_pool19Part0018
    gPool6p19_pool19Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0021 : BasePool := (.node gPool6p19_pool19Part0017
    gPool6p19_pool19Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0022 : BasePool := (.leaf ⟨((-5695, -1960, 5660), (1240,
    7255, 3760), (-5860, 3440, -4705)), 1, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0023 : BasePool := (.leaf ⟨((-7745, 1660, 2360), (-1540,
    -8095, 640), (2440, 160, 7895)), 2, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0024 : BasePool := (.node gPool6p19_pool19Part0022
    gPool6p19_pool19Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0025 : BasePool := (.leaf ⟨((6535, 4060, 3020), (4780,
    -3335, -5860), (-1660, 6380, -4985)), 2, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0026 : BasePool := (.leaf ⟨((-5575, 1700, 5860), (6100,
    1735, 5300), (-140, 7900, -2425)), 2, 0, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0027 : BasePool := (.node gPool6p19_pool19Part0025
    gPool6p19_pool19Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0028 : BasePool := (.node gPool6p19_pool19Part0024
    gPool6p19_pool19Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0029 : BasePool := (.node gPool6p19_pool19Part0021
    gPool6p19_pool19Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0030 : BasePool := (.node gPool6p19_pool19Part0014
    gPool6p19_pool19Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0031 : BasePool := (.leaf ⟨((-8225, -500, -640), (500,
    2015,
    -8000), (640, -8000, -1975)),
    2, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0032 : BasePool := (.leaf ⟨((7105, -3740, -1960), (-4060,
    -7105, -1160), (-1160, 1960, -7945)), 2,
    0, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0033 : BasePool := (.node gPool6p19_pool19Part0031
    gPool6p19_pool19Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0034 : BasePool := (.leaf ⟨((-2335, 3140, -7280), (6980,
    -2785, -3440), (-3760, -7120,
    -1865)), 2, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0035 : BasePool := (.leaf ⟨((4985, -6380, -1660), (-5860,
    -3335, -4780), (3020, 4060,
    -6535)), 3, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0036 : BasePool := (.node gPool6p19_pool19Part0034
    gPool6p19_pool19Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0037 : BasePool := (.node gPool6p19_pool19Part0033
    gPool6p19_pool19Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0038 : BasePool := (.leaf ⟨((-5335, 3520, 5240), (-4640,
    2465, -6380),
    (-4280, -7060, 385)), 3, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0039 : BasePool := (.leaf ⟨((6815, -1340, -4480), (-580,
    7615, -3160), (4640,
    2920, 6185)), 3, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0040 : BasePool := (.node gPool6p19_pool19Part0038
    gPool6p19_pool19Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0041 : BasePool := (.leaf ⟨((3655, -4540, 5860), (-2260,
    -6905, -3940),
    (7060, 140, -4295)), 3, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0042 : BasePool := (.leaf ⟨((-7615, -1340, -2920), (580,
    6815, -4640), (3160,
    -4480, -6185)), 3, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0043 : BasePool := (.node gPool6p19_pool19Part0041
    gPool6p19_pool19Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0044 : BasePool := (.node gPool6p19_pool19Part0040
    gPool6p19_pool19Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0045 : BasePool := (.node gPool6p19_pool19Part0037
    gPool6p19_pool19Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0046 : BasePool := (.leaf ⟨((5825, -200, 5860), (-5800,
    1015, 5800), (-860, -8200, 575)), 4, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0047 : BasePool := (.leaf ⟨((6215, -2540, -4820), (-2020,
    -7865,
    1540), (-5060, 20, -6535)), 4, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0048 : BasePool := (.node gPool6p19_pool19Part0046
    gPool6p19_pool19Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0049 : BasePool := (.leaf ⟨((3507, 7326, -1530), (5310,
    -1245,
    6210), (5274, -3618, -5235)), 0, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0050 : BasePool := (.leaf ⟨((5517, 3006, 5370), (-5970,
    4365, 3690),
    (-1494, -6342, 5085)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0051 : BasePool := (.node gPool6p19_pool19Part0049
    gPool6p19_pool19Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0052 : BasePool := (.node gPool6p19_pool19Part0048
    gPool6p19_pool19Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0053 : BasePool := (.leaf ⟨((4221, 1278, 6990), (-4722,
    -5571, 3870), (5310, -5970, -2115)), 0, 1, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0054 : BasePool := (.leaf ⟨((4995, -990, 6510), (-6558,
    -1485, 4806), (594, -8070, -1683)), 0, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0055 : BasePool := (.node gPool6p19_pool19Part0053
    gPool6p19_pool19Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0056 : BasePool := (.leaf ⟨((4365, 1110, -6930), (4698,
    -6525, 1914), (-5214, -4950, -4077)), 0, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0057 : BasePool := (.leaf ⟨((6147, -2250, 5046), (-2454,
    -7875, -522), (4950, -1110, -6525)), 0, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0058 : BasePool := (.node gPool6p19_pool19Part0056
    gPool6p19_pool19Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0059 : BasePool := (.node gPool6p19_pool19Part0055
    gPool6p19_pool19Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0060 : BasePool := (.node gPool6p19_pool19Part0052
    gPool6p19_pool19Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0061 : BasePool := (.node gPool6p19_pool19Part0045
    gPool6p19_pool19Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0062 : BasePool := (.node gPool6p19_pool19Part0030
    gPool6p19_pool19Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0063 : BasePool := (.leaf ⟨((-4563, 3270, 6066), (6534,
    4365, 2562), (-2190, 6210, -4995)), 0, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0064 : BasePool := (.leaf ⟨((5571, 3870, -4722), (5970,
    -2115, 5310), (1278, -6990, -4221)), 0, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0065 : BasePool := (.node gPool6p19_pool19Part0063
    gPool6p19_pool19Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0066 : BasePool := (.leaf ⟨((6045, 4410, 3510), (5382,
    -6045, -1674), (1674, 3510, -7293)), 0, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0067 : BasePool := (.leaf ⟨((2979, 3378, 6930), (4878,
    -6579, 1110), (5970, 3690, -4365)), 0, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0068 : BasePool := (.node gPool6p19_pool19Part0066
    gPool6p19_pool19Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0069 : BasePool := (.node gPool6p19_pool19Part0065
    gPool6p19_pool19Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0070 : BasePool := (.leaf ⟨((5139, -3702, 5310), (-2502,
    -7389, -2730), (5970, 90, -5715)), 0, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0071 : BasePool := (.leaf ⟨((5565, 4230, 4410), (2826,
    3507,
    -6930), (-5418, 6174, 915)), 0, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0072 : BasePool := (.node gPool6p19_pool19Part0070
    gPool6p19_pool19Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0073 : BasePool := (.leaf ⟨((-861, 3798, -7290), (2502,
    -6861, -3870), (-7830, -2610, -435)), 0, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0074 : BasePool := (.leaf ⟨((-7395, -90, 3690), (-3654,
    1347, -7290), (-522, -8154, -1245)), 0, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0075 : BasePool := (.node gPool6p19_pool19Part0073
    gPool6p19_pool19Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0076 : BasePool := (.node gPool6p19_pool19Part0072
    gPool6p19_pool19Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0077 : BasePool := (.node gPool6p19_pool19Part0069
    gPool6p19_pool19Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0078 : BasePool := (.leaf ⟨((-2643, -126, 7830), (-7650,
    -1725, -2610), (1674, -8082, 435)), 0, 4,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0079 : BasePool := (.leaf ⟨((-3, 8154, -1350), (-7830,
    -435,
    -2610), (-2646, 1278, 7725)), 0, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0080 : BasePool := (.node gPool6p19_pool19Part0078
    gPool6p19_pool19Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0081 : BasePool := (.leaf ⟨((2547, -2946, 7290), (-7470,
    1485, 3210), (-2454, -7578, -2205)), 0, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0082 : BasePool := (.leaf ⟨((-3507, 2826, -6930), (4230,
    -5565, -4410), (-6174, -5418, 915)), 0, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0083 : BasePool := (.node gPool6p19_pool19Part0081
    gPool6p19_pool19Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0084 : BasePool := (.node gPool6p19_pool19Part0080
    gPool6p19_pool19Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0085 : BasePool := (.leaf ⟨((-3501, 4518, 5970), (-7482,
    -2349, -2610), (270, -6510, 5085)), 0, 4,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0086 : BasePool := (.leaf ⟨((-4563, -6066, 3270), (2190,
    -4995, -6210), (6534, -2562, 4365)), 0, 4, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0087 : BasePool := (.node gPool6p19_pool19Part0085
    gPool6p19_pool19Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0088 : BasePool := (.leaf ⟨((2835, 2670, -7290), (3006,
    -7533, -1590), (-7158, -2106, -3555)), 0, 4,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0089 : BasePool := (.leaf ⟨((-7965, -1530, 1590), (-1914,
    1827, -7830), (1098, -7914, -2115)), 0, 4, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0090 : BasePool := (.node gPool6p19_pool19Part0088
    gPool6p19_pool19Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0091 : BasePool := (.node gPool6p19_pool19Part0087
    gPool6p19_pool19Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0092 : BasePool := (.node gPool6p19_pool19Part0084
    gPool6p19_pool19Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0093 : BasePool := (.node gPool6p19_pool19Part0077
    gPool6p19_pool19Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0094 : BasePool := (.leaf ⟨((-5085, -5670, -3210),
    (-5046,
    6003, -2610),
    (4122, 354, -7155)), 0, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0095 : BasePool := (.leaf ⟨((5235, -4050, -4950), (-6210,
    -4749, -2682),
    (-1530, 5418, -6051)), 0, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0096 : BasePool := (.node gPool6p19_pool19Part0094
    gPool6p19_pool19Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0097 : BasePool := (.leaf ⟨((5715, 1002, 5886), (3510,
    -7155,
    -2190), (4830, 4014, -5373)), 0, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0098 : BasePool := (.leaf ⟨((-5565, -6030, -990), (990,
    -2211, 7902),
    (-6030, 5202, 2211)), 0, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0099 : BasePool := (.node gPool6p19_pool19Part0097
    gPool6p19_pool19Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0100 : BasePool := (.node gPool6p19_pool19Part0096
    gPool6p19_pool19Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0101 : BasePool := (.leaf ⟨((-6045, -4698, -3114),
    (-3510,
    -435, 7470), (-4410, 6786, -1677)), 0, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0102 : BasePool := (.leaf ⟨((4365, 6534, 2562), (3270,
    -4563,
    6066), (6210, -2190, -4995)), 0, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0103 : BasePool := (.node gPool6p19_pool19Part0101
    gPool6p19_pool19Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0104 : BasePool := (.leaf ⟨((-7875, -1134, 2238), (1650,
    3213, 7434), (-1890, 7530, -2835)), 0, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0105 : BasePool := (.leaf ⟨((-5565, -2826, -5418),
    (-4230,
    -3507, 6174), (-4410, 6930, 915)), 0, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0106 : BasePool := (.node gPool6p19_pool19Part0104
    gPool6p19_pool19Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0107 : BasePool := (.node gPool6p19_pool19Part0103
    gPool6p19_pool19Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0108 : BasePool := (.node gPool6p19_pool19Part0100
    gPool6p19_pool19Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0109 : BasePool := (.leaf ⟨((-5085,
    2082, -6174), (-2610, 6525, 4350), (5970, 4626, -3357)), 0, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0110 : BasePool := (.leaf ⟨((7965, 270,
    2190), (2190, -1971, -7722), (270, 8022, -1971)), 0, 6, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0111 : BasePool := (.node gPool6p19_pool19Part0109
    gPool6p19_pool19Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0112 : BasePool := (.leaf ⟨((-435, 1674,
    -8082), (7830, 2643, 126), (2610, -7650, -1725)), 0, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0113 : BasePool := (.leaf ⟨((4995, -1974, 6282),
    (-6390, -3357, 4026), (1590, -7290, -3555)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0114 : BasePool := (.node gPool6p19_pool19Part0112
    gPool6p19_pool19Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0115 : BasePool := (.node gPool6p19_pool19Part0111
    gPool6p19_pool19Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0116 : BasePool := (.leaf ⟨((-5565,
    -5418, -2826), (4410, -915, -6930), (4230, -6174, 3507)), 0, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0117 : BasePool := (.leaf ⟨((7155,
    -1494, -3858), (-3210, -6867, -3294), (-2610, 4350, -6525)), 0, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0118 : BasePool := (.node gPool6p19_pool19Part0116
    gPool6p19_pool19Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0119 : BasePool := (.leaf ⟨((7801, 2668, 580), (-2260,
    7295,
    -3160), (-1532, 2824, 7615)), 1, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0120 : BasePool := (.leaf ⟨((-6049,
    368, -5620), (-4960, -4255, 5060), (-2668, 7076, 3335)), 1, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0121 : BasePool := (.node gPool6p19_pool19Part0119
    gPool6p19_pool19Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0122 : BasePool := (.node gPool6p19_pool19Part0118
    gPool6p19_pool19Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0123 : BasePool := (.node gPool6p19_pool19Part0115
    gPool6p19_pool19Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0124 : BasePool := (.node gPool6p19_pool19Part0108
    gPool6p19_pool19Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0125 : BasePool := (.node gPool6p19_pool19Part0093
    gPool6p19_pool19Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0126 : BasePool := (.node gPool6p19_pool19Part0062
    gPool6p19_pool19Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0127 : BasePool := (.leaf ⟨((6335, 4280, 3140), (4648,
    -2111, -6500), (-2564, 6748,
    -4025)), 1, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0128 : BasePool := (.leaf ⟨((-7169, -2792, -3020), (200,
    5825, -5860), (4108, -5156,
    -4985)), 1, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0129 : BasePool := (.node gPool6p19_pool19Part0127
    gPool6p19_pool19Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0130 : BasePool := (.leaf ⟨((-4735, -6280, 2540), (6152,
    -2689, 4820), (-2836,
    4652, 6215)), 1, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0131 : BasePool := (.leaf ⟨((-7895, 640, -2360), (-2048,
    -6089, 5200), (-1336, 5552,
    5975)), 1, 1, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0132 : BasePool := (.node gPool6p19_pool19Part0130
    gPool6p19_pool19Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0133 : BasePool := (.node gPool6p19_pool19Part0129
    gPool6p19_pool19Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0134 : BasePool := (.leaf ⟨((-263, -7580, -3284), (-1700,
    3265, -7400),
    (8084, 440, -1663)), 1, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0135 : BasePool := (.leaf ⟨((5887, -1160, -5684), (4120,
    -4865, 5260), (-4084,
    -6580, -2887)), 1, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0136 : BasePool := (.node gPool6p19_pool19Part0134
    gPool6p19_pool19Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0137 : BasePool := (.leaf ⟨((769, 8140, -1208), (692,
    1145,
    8156), (8200,
    -860, -575)), 1, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0138 : BasePool := (.leaf ⟨((-4991, -6440, -1388), (2488,
    -3455, 7084), (-6100, 3860,
    4025)), 1, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0139 : BasePool := (.node gPool6p19_pool19Part0137
    gPool6p19_pool19Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0140 : BasePool := (.node gPool6p19_pool19Part0136
    gPool6p19_pool19Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0141 : BasePool := (.node gPool6p19_pool19Part0133
    gPool6p19_pool19Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0142 : BasePool := (.leaf ⟨((-6713, -3500, 3316), (4820,
    -4735,
    4760), (-116, 5800, 5887)), 1, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0143 : BasePool := (.leaf ⟨((3745, -6092, 4144), (7340,
    2681, -2692),
    (640, 4900, 6625)), 1, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0144 : BasePool := (.node gPool6p19_pool19Part0142
    gPool6p19_pool19Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0145 : BasePool := (.leaf ⟨((-6815, -4292, -1856),
    (-2780,
    1081, 7708),
    (-3760, 6980, -2335)), 1, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0146 : BasePool := (.leaf ⟨((-5545, 2792, 5456), (4840,
    -2519, 6208), (3760,
    7360, 55)), 1, 5, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0147 : BasePool := (.node gPool6p19_pool19Part0145
    gPool6p19_pool19Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0148 : BasePool := (.node gPool6p19_pool19Part0144
    gPool6p19_pool19Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0149 : BasePool := (.leaf ⟨((-1505, -7556, 2992), (4060,
    -3335, -6380),
    (7040, 308, 4319)), 1, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0150 : BasePool := (.leaf ⟨((4025, 572, 7196), (-6500,
    3871,
    3328), (-3140,
    -7280, 2335)), 1, 5, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0151 : BasePool := (.node gPool6p19_pool19Part0149
    gPool6p19_pool19Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0152 : BasePool := (.leaf ⟨((7585, -2912, 1516), (3280,
    6559, -3812), (140,
    4100, 7175)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0153 : BasePool := (.leaf ⟨((-5335, 5240, -3520), (6280,
    4873, -2264), (640, -4136,
    -7127)), 1, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0154 : BasePool := (.node gPool6p19_pool19Part0152
    gPool6p19_pool19Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0155 : BasePool := (.node gPool6p19_pool19Part0151
    gPool6p19_pool19Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0156 : BasePool := (.node gPool6p19_pool19Part0148
    gPool6p19_pool19Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0157 : BasePool := (.node gPool6p19_pool19Part0141
    gPool6p19_pool19Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0158 : BasePool := (.leaf ⟨((-6185, -5120, 1960), (4480,
    -3017, 6256), (-3160, 5744, 5033)), 1, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0159 : BasePool := (.leaf ⟨((-6215, -4820, -2540),
    (-1420,
    5153, -6304), (5260, -4304, -4703)), 1, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0160 : BasePool := (.node gPool6p19_pool19Part0158
    gPool6p19_pool19Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0161 : BasePool := (.leaf ⟨((3935, -7120, 1460),
    (2720, -97, -7804), (6740, 4196, 2297)), 1, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0162 : BasePool := (.leaf ⟨((-5345, -5060, -3760), (5732,
    -1849, -5660), (2624, -6268, 4705)), 2, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0163 : BasePool := (.node gPool6p19_pool19Part0161
    gPool6p19_pool19Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0164 : BasePool := (.node gPool6p19_pool19Part0160
    gPool6p19_pool19Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0165 : BasePool := (.leaf ⟨((-4511, -5348,
    4400), (1540, 4345, 6860), (-6752, 4564, -1375)), 2, 1, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0166 : BasePool := (.leaf ⟨((-6535, 4820, 1540),
    (-3052, -5761, 5080), (4036, 3448, 6335)), 2, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0167 : BasePool := (.node gPool6p19_pool19Part0165
    gPool6p19_pool19Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0168 : BasePool := (.leaf ⟨((5569, 5992, -1180),
    (-4120, 4865, 5260), (4508, -2956, 6265)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0169 : BasePool := (.leaf ⟨((4417, 6856, 1340), (-3544,
    833, 7420), (6020, -4540, 3385)), 2, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0170 : BasePool := (.node gPool6p19_pool19Part0168
    gPool6p19_pool19Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0171 : BasePool := (.node gPool6p19_pool19Part0167
    gPool6p19_pool19Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0172 : BasePool := (.node gPool6p19_pool19Part0164
    gPool6p19_pool19Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0173 : BasePool := (.leaf ⟨((-2425,
    -7900, -140), (-7868, 2401, 800), (-724, 368, -8225)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0174 : BasePool := (.leaf ⟨((7777, 1936,
    -2020), (-2336, 7777, -1540), (1540, 2020, 7865)), 2, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0175 : BasePool := (.node gPool6p19_pool19Part0173
    gPool6p19_pool19Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0176 : BasePool := (.leaf ⟨((6215, 4820,
    -2540), (4652, -2689, 6280), (2836, -6152, -4735)), 2, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0177 : BasePool := (.leaf ⟨((-6199, 3968,
    3760), (-3200, 1975, -7360), (-4432, -6976, 55)), 2, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0178 : BasePool := (.node gPool6p19_pool19Part0176
    gPool6p19_pool19Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0179 : BasePool := (.node gPool6p19_pool19Part0175
    gPool6p19_pool19Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0180 : BasePool := (.leaf ⟨((7777, 1540, 2336), (-2020,
    7865, 1540), (-1936, -2020, 7777)), 2, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0181 : BasePool := (.leaf ⟨((6665, 4280, -2360), (-2360,
    6313, 4784), (4280, -3184, 6313)), 2, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0182 : BasePool := (.node gPool6p19_pool19Part0180
    gPool6p19_pool19Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0183 : BasePool := (.leaf ⟨((2815, 6964, -3448), (-7540,
    3335, 580), (1880, 2948, 7489)), 2, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0184 : BasePool := (.leaf ⟨((-4865, 6220, -2440), (-4340,
    -647, 7004), (5080, 5404, 3647)), 2, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0185 : BasePool := (.node gPool6p19_pool19Part0183
    gPool6p19_pool19Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0186 : BasePool := (.node gPool6p19_pool19Part0182
    gPool6p19_pool19Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0187 : BasePool := (.node gPool6p19_pool19Part0179
    gPool6p19_pool19Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0188 : BasePool := (.node gPool6p19_pool19Part0172
    gPool6p19_pool19Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0189 : BasePool := (.node gPool6p19_pool19Part0157
    gPool6p19_pool19Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0190 : BasePool := (.leaf ⟨((6665, -3448, -3464), (-4280,
    -1289, -6952), (2360, 7400,
    -2825)), 2, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0191 : BasePool := (.leaf ⟨((-5335, 4280, -4640), (-5960,
    -5417, 1856), (-2080, 4544,
    6583)), 2, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0192 : BasePool := (.node gPool6p19_pool19Part0190
    gPool6p19_pool19Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0193 : BasePool := (.leaf ⟨((-5695, -3352, -4964), (1240,
    -7361, 3548), (-5860,
    1700, 5575)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0194 : BasePool := (.leaf ⟨((7615, 3160, -580), (680,
    -127,
    8236), (3140, -7636,
    -377)), 2, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0195 : BasePool := (.node gPool6p19_pool19Part0193
    gPool6p19_pool19Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0196 : BasePool := (.node gPool6p19_pool19Part0192
    gPool6p19_pool19Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0197 : BasePool := (.leaf ⟨((2815, 6712, -3916), (-5720,
    4609, 3788),
    (5260, 1420, 6215)), 2, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0198 : BasePool := (.leaf ⟨((3745, -4688, 5684), (640,
    6559,
    4988), (-7340,
    -1820, 3335)), 2, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0199 : BasePool := (.node gPool6p19_pool19Part0197
    gPool6p19_pool19Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0200 : BasePool := (.leaf ⟨((-7255, -496, 3928), (-3760,
    -1705, -7160),
    (1240, -8072, 1271)), 2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0201 : BasePool := (.leaf ⟨((5215, 640, 6380), (6160,
    -2783,
    -4756), (1780,
    7756, -2233)), 2, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0202 : BasePool := (.node gPool6p19_pool19Part0200
    gPool6p19_pool19Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0203 : BasePool := (.node gPool6p19_pool19Part0199
    gPool6p19_pool19Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0204 : BasePool := (.node gPool6p19_pool19Part0196
    gPool6p19_pool19Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0205 : BasePool := (.leaf ⟨((4865, 6680, -140), (-5960,
    4417, 3644), (3020, -2044, 7417)), 2, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0206 : BasePool := (.leaf ⟨((5575, 1700, 5860), (3548,
    -7361,
    -1240), (4964, 3352, -5695)), 3, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0207 : BasePool := (.node gPool6p19_pool19Part0205
    gPool6p19_pool19Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0208 : BasePool := (.leaf ⟨((-6905, -3940, 2260), (-3548,
    2111, -7160), (2836, -6952, -3455)), 3, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0209 : BasePool := (.leaf ⟨((6265, -5380, 340), (-2212,
    -3041, -7360), (4916, 5488, -3745)), 3, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0210 : BasePool := (.node gPool6p19_pool19Part0208
    gPool6p19_pool19Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0211 : BasePool := (.node gPool6p19_pool19Part0207
    gPool6p19_pool19Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0212 : BasePool := (.leaf ⟨((-4705, -3440,
    -5860), (2272, 5921, -5300), (6404, -4628, -2425)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0213 : BasePool := (.leaf ⟨((-8201, -1000,
    232), (-232, 3625, 7424), (-1000, 7360, -3625)), 3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0214 : BasePool := (.node gPool6p19_pool19Part0212
    gPool6p19_pool19Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0215 : BasePool := (.leaf ⟨((4865, -6440,
    -1780), (-424, -2495, 7868), (-6668, -4540, -1799)), 3, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0216 : BasePool := (.leaf ⟨((-1247, 6380,
    5104), (8140, 1415, 220), (-704, 5060, -6497)), 3, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0217 : BasePool := (.node gPool6p19_pool19Part0215
    gPool6p19_pool19Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0218 : BasePool := (.node gPool6p19_pool19Part0214
    gPool6p19_pool19Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0219 : BasePool := (.node gPool6p19_pool19Part0211
    gPool6p19_pool19Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0220 : BasePool := (.node gPool6p19_pool19Part0204
    gPool6p19_pool19Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0221 : BasePool := (.leaf ⟨((7801, -580, 2668), (1532,
    7615,
    -2824), (-2260, 3160, 7295)), 3, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0222 : BasePool := (.leaf ⟨((-6049, 5620, 368), (-2668,
    -3335, 7076), (4960, 5060, 4255)), 3, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0223 : BasePool := (.node gPool6p19_pool19Part0221
    gPool6p19_pool19Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0224 : BasePool := (.leaf ⟨((3647, 5080, -5404), (-2440,
    -4865, -6220), (-7004, 4340, -647)), 3, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0225 : BasePool := (.leaf ⟨((-7105, 2140, -3640), (-3364,
    -7175, 2348), (-2552, 3500, 7039)), 3, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0226 : BasePool := (.node gPool6p19_pool19Part0224
    gPool6p19_pool19Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0227 : BasePool := (.node gPool6p19_pool19Part0223
    gPool6p19_pool19Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0228 : BasePool := (.leaf ⟨((6457, 4124, 3100), (3676,
    -193,
    -7400), (-3620, 7160, -1985)), 3, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0229 : BasePool := (.leaf ⟨((5641, 5912, 1240), (6040,
    -5545, -1040), (88, 1616, -8105)), 3, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0230 : BasePool := (.node gPool6p19_pool19Part0228
    gPool6p19_pool19Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0231 : BasePool := (.leaf ⟨((-1537, 3016, -7540), (7384,
    3713, -20), (3380, -6740, -3385)), 3, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0232 : BasePool := (.leaf ⟨((6185, 2176, -5032), (5440,
    -1495, 6040), (680, -7832, -2551)), 3, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0233 : BasePool := (.node gPool6p19_pool19Part0231
    gPool6p19_pool19Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0234 : BasePool := (.node gPool6p19_pool19Part0230
    gPool6p19_pool19Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0235 : BasePool := (.node gPool6p19_pool19Part0227
    gPool6p19_pool19Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0236 : BasePool := (.leaf ⟨((4865, -5288, -4084), (5080,
    6209, -1988), (4340, -1340, 6905)), 3, 5,
    3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0237 : BasePool := (.leaf ⟨((-5855, -4276, -3968), (4460,
    -6905, 860), (-3760, -1532, 7199)), 3, 5, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0238 : BasePool := (.node gPool6p19_pool19Part0236
    gPool6p19_pool19Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0239 : BasePool := (.leaf ⟨((-5215, -3860, 5120), (-4340,
    6983, 844), (-4720, -2156, -6433)), 3, 5,
    4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0240 : BasePool := (.leaf ⟨((-5545, -1616, 5912), (1040,
    -8105, -1240), (6040, -88, 5641)), 3, 5, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0241 : BasePool := (.node gPool6p19_pool19Part0239
    gPool6p19_pool19Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0242 : BasePool := (.node gPool6p19_pool19Part0238
    gPool6p19_pool19Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0243 : BasePool := (.leaf ⟨((8095, -412, -1616), (1660,
    2759, 7612), (160, -7780, 2785)), 3,
    5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0244 : BasePool := (.leaf ⟨((-1985, 5048, -6236), (5480,
    -3839, -4852), (-5860, -5300, -2425)), 3, 5,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0245 : BasePool := (.node gPool6p19_pool19Part0243
    gPool6p19_pool19Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0246 : BasePool := (.leaf ⟨((-5575, -4796, -3772), (5860,
    -2785, -5120), (1700, -6128, 5279)),
    3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0247 : BasePool := (.leaf ⟨((7105, 2552, 3364), (-3640,
    7039, 2348), (-2140, -3500, 7175)), 3, 6,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0248 : BasePool := (.node gPool6p19_pool19Part0246
    gPool6p19_pool19Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0249 : BasePool := (.node gPool6p19_pool19Part0245
    gPool6p19_pool19Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0250 : BasePool := (.node gPool6p19_pool19Part0242
    gPool6p19_pool19Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0251 : BasePool := (.node gPool6p19_pool19Part0235
    gPool6p19_pool19Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0252 : BasePool := (.node gPool6p19_pool19Part0220
    gPool6p19_pool19Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0253 : BasePool := (.node gPool6p19_pool19Part0189
    gPool6p19_pool19Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0254 : BasePool := (.node gPool6p19_pool19Part0126
    gPool6p19_pool19Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0255 : BasePool := (.leaf ⟨((4705, 2624, 6268),
    (-3760, -5345, 5060), (5660, -5732, -1849)), 3, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0256 : BasePool := (.leaf ⟨((-5575, -3548, 4964),
    (-1700, 7361, 3352), (-5860, 1240, -5695)), 3, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0257 : BasePool := (.node gPool6p19_pool19Part0255
    gPool6p19_pool19Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0258 : BasePool := (.leaf ⟨((-3335, -5860,
    4780), (-580, 5407, 6224), (-7540, 2176, -2593)), 3, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0259 : BasePool := (.leaf ⟨((-5215, 6160,
    -1780), (640, 2783, 7756), (6380, 4756, -2233)), 3, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0260 : BasePool := (.node gPool6p19_pool19Part0258
    gPool6p19_pool19Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0261 : BasePool := (.node gPool6p19_pool19Part0257
    gPool6p19_pool19Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0262 : BasePool := (.leaf ⟨((-8233, -344, 640), (-344,
    -4567, -6880), (640, -6880, 4535)), 4, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0263 : BasePool := (.leaf ⟨((-5951, -4168, -3940), (-200,
    5825, -5860), (5732, -4124, -4295)), 4, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0264 : BasePool := (.node gPool6p19_pool19Part0262
    gPool6p19_pool19Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0265 : BasePool := (.leaf ⟨((4865, -6680, -140), (-4568,
    -3199, -6100), (4876, 3668, -5575)), 4, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0266 : BasePool := (.leaf ⟨((4553, -6896, 160), (-5104,
    -3497, -5480), (4640, 2920, -6185)), 4, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0267 : BasePool := (.node gPool6p19_pool19Part0265
    gPool6p19_pool19Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0268 : BasePool := (.node gPool6p19_pool19Part0264
    gPool6p19_pool19Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0269 : BasePool := (.node gPool6p19_pool19Part0261
    gPool6p19_pool19Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0270 : BasePool := (.leaf ⟨((7945, -1960, 1160), (872,
    -1271, -8120), (2104, 7928, -1015)),
    4, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0271 : BasePool := (.leaf ⟨((-3745, -7340, 640), (-6092,
    2681, -4900), (4144, -2692, -6625)), 4, 4,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0272 : BasePool := (.node gPool6p19_pool19Part0270
    gPool6p19_pool19Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0273 : BasePool := (.leaf ⟨((-4159, -1688, 6940), (6040,
    3455, 4460), (-3812, 7316, -505)), 4, 4,
    19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0274 : BasePool := (.leaf ⟨((4255, 932, -7024), (-4540,
    6649, -1868), (5440, 4820, 3935)), 4, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0275 : BasePool := (.node gPool6p19_pool19Part0273
    gPool6p19_pool19Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0276 : BasePool := (.node gPool6p19_pool19Part0272
    gPool6p19_pool19Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0277 : BasePool := (.leaf ⟨((7615, -2428, -2104), (2180,
    -71, 7972), (-2360, -7900, 575)), 4, 5, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0278 : BasePool := (.leaf ⟨((-6815, 1616, 4388), (4640,
    1375, 6700), (580, 7988, -2041)), 4, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0279 : BasePool := (.node gPool6p19_pool19Part0277
    gPool6p19_pool19Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0280 : BasePool := (.leaf ⟨((3265, 4196, -6328), (6940,
    1145, 4340), (3080, -7028, -3071)), 4, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0281 : BasePool := (.leaf ⟨((-6335, 3140, 4280), (-5180,
    -5113, -3916), (1160, -5684, 5887)), 4, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0282 : BasePool := (.node gPool6p19_pool19Part0280
    gPool6p19_pool19Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0283 : BasePool := (.node gPool6p19_pool19Part0279
    gPool6p19_pool19Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0284 : BasePool := (.node gPool6p19_pool19Part0276
    gPool6p19_pool19Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0285 : BasePool := (.node gPool6p19_pool19Part0269
    gPool6p19_pool19Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0286 : BasePool := (.leaf ⟨((65, 280, 8260), (-8120,
    -1537,
    116), (1540, -8116,
    263)), 4, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0287 : BasePool := (.leaf ⟨((4735, -1000, -6700), (-680,
    8063, -1684), (6740, 1516, 4537)),
    4, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0288 : BasePool := (.node gPool6p19_pool19Part0286
    gPool6p19_pool19Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0289 : BasePool := (.leaf ⟨((-3455, 6104, -4372), (6440,
    -65, -5180), (-3860, -5572,
    -4729)), 4, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0290 : BasePool := (.leaf ⟨((6815, 1828, -4304), (-580,
    7879, 2428), (4640, -1700,
    6625)), 4, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0291 : BasePool := (.node gPool6p19_pool19Part0289
    gPool6p19_pool19Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0292 : BasePool := (.node gPool6p19_pool19Part0288
    gPool6p19_pool19Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0293 : BasePool := (.leaf ⟨((-435, -2610, 7830), (-2610,
    -7395, -2610),
    (7830, -2610, -435)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0294 : BasePool := (.leaf ⟨((2755, -7714, -1102), (5510,
    2755, -5510), (5510,
    1102, 6061)), 4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0295 : BasePool := (.node gPool6p19_pool19Part0293
    gPool6p19_pool19Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0296 : BasePool := (.leaf ⟨((-3335, 6380, 4060), (7540,
    2465, 2320), (580,
    4640, -6815)), 3, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0297 : BasePool := (.leaf ⟨((-855, -6840, -4560), (-456,
    4617, -6840), (8208, -456,
    -855)), 0, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0298 : BasePool := (.node gPool6p19_pool19Part0296
    gPool6p19_pool19Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0299 : BasePool := (.node gPool6p19_pool19Part0295
    gPool6p19_pool19Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0300 : BasePool := (.node gPool6p19_pool19Part0292
    gPool6p19_pool19Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0301 : BasePool := (.leaf ⟨((3591, 4788, 5700), (-6612,
    4959, 0),
    (-3420, -4560, 5985)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0302 : BasePool := (.leaf ⟨((-6525, 522, -5046), (-2610,
    -7395, 2610),
    (-4350, 3654, 6003)), 0, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0303 : BasePool := (.node gPool6p19_pool19Part0301
    gPool6p19_pool19Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0304 : BasePool := (.leaf ⟨((-1537, 8120, -116), (5800,
    1015, -5800),
    (-5684, -1160, -5887)), 2, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0305 : BasePool := (.leaf ⟨((6435, 2730, 4410), (-4830,
    5715, 3510), (-1890,
    -5310, 6045)), 0, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0306 : BasePool := (.node gPool6p19_pool19Part0304
    gPool6p19_pool19Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0307 : BasePool := (.node gPool6p19_pool19Part0303
    gPool6p19_pool19Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0308 : BasePool := (.leaf ⟨((-7353, -1596, -3420), (3420,
    -5985,
    -4560), (-1596, -5472, 5985)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0309 : BasePool := (.leaf ⟨((-3335, -6380, 4060), (-7540,
    2465,
    -2320), (580, -4640, -6815)), 1, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0310 : BasePool := (.node gPool6p19_pool19Part0308
    gPool6p19_pool19Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0311 : BasePool := (.leaf ⟨((-2465, -6380, -4640), (6380,
    1247, -5104), (4640, -5104, 4553)), 1, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0312 : BasePool := (.leaf ⟨((-7105, -3944, 1508), (-1160,
    -1015, -8120), (4060, -7192, 319)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0313 : BasePool := (.node gPool6p19_pool19Part0311
    gPool6p19_pool19Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0314 : BasePool := (.node gPool6p19_pool19Part0310
    gPool6p19_pool19Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0315 : BasePool := (.node gPool6p19_pool19Part0307
    gPool6p19_pool19Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0316 : BasePool := (.node gPool6p19_pool19Part0300
    gPool6p19_pool19Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0317 : BasePool := (.node gPool6p19_pool19Part0285
    gPool6p19_pool19Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0318 : BasePool := (.leaf ⟨((2115, -7290, -3270), (-5310,
    1245, -6210), (5970, 3690, -4365)), 0, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0319 : BasePool := (.leaf ⟨((1245, -5310, -6210), (-7290,
    2115, -3270), (3690, 5970, -4365)), 0, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0320 : BasePool := (.node gPool6p19_pool19Part0318
    gPool6p19_pool19Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0321 : BasePool := (.leaf ⟨((4995, 6390, -1590), (6210,
    -5235, -1530), (-2190, -270, -7965)), 0, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0322 : BasePool := (.leaf ⟨((-2755, 1102, 7714), (190,
    8189,
    -1102), (-7790, -190, -2755)), 4, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0323 : BasePool := (.node gPool6p19_pool19Part0321
    gPool6p19_pool19Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0324 : BasePool := (.node gPool6p19_pool19Part0320
    gPool6p19_pool19Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0325 : BasePool := (.leaf ⟨((7511, 3248, -1160), (-2320,
    6815, 4060), (2552, -3364, 7105)), 2, 1,
    9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0326 : BasePool := (.leaf ⟨((-2335, 3940, -6880), (1180,
    7265, 3760), (7840, 80, -2615)), 3, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0327 : BasePool := (.node gPool6p19_pool19Part0325
    gPool6p19_pool19Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0328 : BasePool := (.leaf ⟨((4995, 6510, -990), (-4890,
    2835, -6030), (-4410, 4230, 5565)), 0, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0329 : BasePool := (.leaf ⟨((5795, -3686, 4598), (-2090,
    -7315, -3230), (5510, 1102, -6061)), 3, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0330 : BasePool := (.node gPool6p19_pool19Part0328
    gPool6p19_pool19Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0331 : BasePool := (.node gPool6p19_pool19Part0327
    gPool6p19_pool19Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0332 : BasePool := (.node gPool6p19_pool19Part0324
    gPool6p19_pool19Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0333 : BasePool := (.leaf ⟨((-4579, -6878, 190), (-4750,
    3325, 5890), (-4978, 3154, -5795)),
    4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0334 : BasePool := (.leaf ⟨((2755, -5510, 5510), (190,
    -5795, -5890), (7790, 2090, -1805)), 2, 0, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0335 : BasePool := (.node gPool6p19_pool19Part0333
    gPool6p19_pool19Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0336 : BasePool := (.leaf ⟨((-915, -630, 8190), (-6930,
    -4365, -1110), (4410, -6990, -45)), 0, 0, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0337 : BasePool := (.leaf ⟨((1235, -2698, 7714), (8170,
    589,
    -1102), (-190, 7790, 2755)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0338 : BasePool := (.node gPool6p19_pool19Part0336
    gPool6p19_pool19Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0339 : BasePool := (.node gPool6p19_pool19Part0335
    gPool6p19_pool19Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0340 : BasePool := (.leaf ⟨((3325, 1862, -7334), (6650,
    -4541, 1862), (-3610, -6650, -3325)), 3, 5,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0341 : BasePool := (.leaf ⟨((2495, 5060, -6040), (-4540,
    -4255, -5440), (-6440, 4960, 1495)), 1, 0, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0342 : BasePool := (.node gPool6p19_pool19Part0340
    gPool6p19_pool19Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0343 : BasePool := (.leaf ⟨((-575, -860, 8200), (5860,
    -5825, -200), (5800, 5800, 1015)), 1, 0, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0344 : BasePool := (.leaf ⟨((-2465, -1040, -7820), (2320,
    7735, -1760), (7540, -2720, -2015)), 1, 0, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0345 : BasePool := (.node gPool6p19_pool19Part0343
    gPool6p19_pool19Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0346 : BasePool := (.node gPool6p19_pool19Part0342
    gPool6p19_pool19Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0347 : BasePool := (.node gPool6p19_pool19Part0339
    gPool6p19_pool19Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0348 : BasePool := (.node gPool6p19_pool19Part0332
    gPool6p19_pool19Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0349 : BasePool := (.leaf ⟨((-2615, 3760, 6880), (-80,
    -7265, 3940), (7840,
    1180, 2335)), 1, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0350 : BasePool := (.leaf ⟨((4735, -680, 6740), (-4760,
    -6185, 2720), (4820, -5440,
    -3935)), 2, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0351 : BasePool := (.node gPool6p19_pool19Part0349
    gPool6p19_pool19Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0352 : BasePool := (.leaf ⟨((-3385, -1340, -7420), (-20,
    8135, -1460), (7540,
    -580, -3335)), 3, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0353 : BasePool := (.leaf ⟨((3415, 7160, 2320), (-6920,
    1985, 4060), (2960, -3620,
    6815)), 3, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0354 : BasePool := (.node gPool6p19_pool19Part0352
    gPool6p19_pool19Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0355 : BasePool := (.node gPool6p19_pool19Part0351
    gPool6p19_pool19Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0356 : BasePool := (.leaf ⟨((-1347, 3654, -7290), (90,
    7395,
    3690), (8154,
    522, -1245)), 0, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0357 : BasePool := (.leaf ⟨((-6531, 270, -5058), (4050,
    5235, -4950), (3042, -6390,
    -4269)), 0, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0358 : BasePool := (.node gPool6p19_pool19Part0356
    gPool6p19_pool19Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0359 : BasePool := (.leaf ⟨((5565, -6030, -990), (4230,
    2835, 6510), (-4410,
    -4890, 4995)), 0, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0360 : BasePool := (.leaf ⟨((7725, -1890, 2250), (2250,
    7875, -1110), (-1890, 1650,
    7875)), 0, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0361 : BasePool := (.node gPool6p19_pool19Part0359
    gPool6p19_pool19Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0362 : BasePool := (.node gPool6p19_pool19Part0358
    gPool6p19_pool19Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0363 : BasePool := (.node gPool6p19_pool19Part0355
    gPool6p19_pool19Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0364 : BasePool := (.leaf ⟨((4995, 990, 6510), (4410,
    5565,
    -4230),
    (-4890, 6030, 2835)), 0, 0, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0365 : BasePool := (.leaf ⟨((-1485, -4950, 6450), (-4050,
    -5235, -4950),
    (7050, -4050, -1485)), 0, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0366 : BasePool := (.node gPool6p19_pool19Part0364
    gPool6p19_pool19Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0367 : BasePool := (.leaf ⟨((1485, 8070, -990), (8130,
    -1485, 90),
    (-90, -990, -8205)), 0, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0368 : BasePool := (.leaf ⟨((-2815, 1880, -7540), (7640,
    2135, -2320), (1420,
    -7760, -2465)), 1, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0369 : BasePool := (.node gPool6p19_pool19Part0367
    gPool6p19_pool19Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0370 : BasePool := (.node gPool6p19_pool19Part0366
    gPool6p19_pool19Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0371 : BasePool := (.leaf ⟨((5215, 1780, 6160), (-4340,
    -4865,
    5080), (4720, -6440, -2135)), 1, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0372 : BasePool := (.leaf ⟨((575, 7640, -3100), (2360,
    2825,
    7400),
    (7900, -1400, -1985)), 1, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0373 : BasePool := (.node gPool6p19_pool19Part0371
    gPool6p19_pool19Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0374 : BasePool := (.leaf ⟨((-7865, 1540, -2020), (20,
    -6535,
    -5060), (-2540, -4820, 6215)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0375 : BasePool := (.leaf ⟨((2615, 6320, -4640), (7760,
    -2785, 580),
    (-1120, -4540, -6815)), 2, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0376 : BasePool := (.node gPool6p19_pool19Part0374
    gPool6p19_pool19Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0377 : BasePool := (.node gPool6p19_pool19Part0373
    gPool6p19_pool19Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0378 : BasePool := (.node gPool6p19_pool19Part0370
    gPool6p19_pool19Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0379 : BasePool := (.node gPool6p19_pool19Part0363
    gPool6p19_pool19Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0380 : BasePool := (.node gPool6p19_pool19Part0348
    gPool6p19_pool19Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0381 : BasePool := (.node gPool6p19_pool19Part0317
    gPool6p19_pool19Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0382 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (-7760,
    -2135, 1880), (-1420, 7640, 2815)), 2, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0383 : BasePool := (.leaf ⟨((-3335, -5620, -5060), (4060,
    3335, -6380), (6380, -5060, 1415)), 3, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0384 : BasePool := (.node gPool6p19_pool19Part0382
    gPool6p19_pool19Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0385 : BasePool := (.leaf ⟨((2785, -3520, -6940), (-1760,
    -7465, 3080), (-7580, 440, -3265)), 4, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0386 : BasePool := (.leaf ⟨((5613, 2934, 5310), (2250,
    -7725, 1890), (5634, 162, -6045)), 0, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0387 : BasePool := (.node gPool6p19_pool19Part0385
    gPool6p19_pool19Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0388 : BasePool := (.node gPool6p19_pool19Part0384
    gPool6p19_pool19Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0389 : BasePool := (.leaf ⟨((2115, 3270, 7290), (666,
    -7587,
    3210), (7962, -234, -2205)), 0, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0390 : BasePool := (.leaf ⟨((2835, 7158, -3006), (7290,
    -3555, -1590), (-2670, -2106, -7533)), 0, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0391 : BasePool := (.node gPool6p19_pool19Part0389
    gPool6p19_pool19Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0392 : BasePool := (.leaf ⟨((-1485, -4950, -6450),
    (-8070,
    99, 1782), (-990, 6618, -4851)), 0, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0393 : BasePool := (.leaf ⟨((45, -8238, 666), (8190, -45,
    -1110), (1110, 666, 8163)), 0, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0394 : BasePool := (.node gPool6p19_pool19Part0392
    gPool6p19_pool19Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0395 : BasePool := (.node gPool6p19_pool19Part0391
    gPool6p19_pool19Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0396 : BasePool := (.node gPool6p19_pool19Part0388
    gPool6p19_pool19Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0397 : BasePool := (.leaf ⟨((435, 7830, -2610), (-3870,
    -2115, -6990), (-7290, 1590, 3555)), 0, 0,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0398 : BasePool := (.leaf ⟨((1485, -90, 8130), (990,
    8205,
    -90), (-8070, 990, 1485)), 0, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0399 : BasePool := (.node gPool6p19_pool19Part0397
    gPool6p19_pool19Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0400 : BasePool := (.leaf ⟨((-435, -7470, 3510), (-7830,
    1485, 2190), (-2610, -3210, -7155)), 0, 0, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0401 : BasePool := (.leaf ⟨((-7745, 1660, -2360), (-1540,
    -8095, -640), (-2440, -160, 7895)), 1, 0, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0402 : BasePool := (.node gPool6p19_pool19Part0400
    gPool6p19_pool19Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0403 : BasePool := (.node gPool6p19_pool19Part0399
    gPool6p19_pool19Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0404 : BasePool := (.leaf ⟨((7735, -800, 2800), (-800,
    -8225, -140), (2800, -140, -7775)),
    1, 0, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0405 : BasePool := (.leaf ⟨((1015, 5800, 5800), (200,
    5825,
    -5860), (-8200, 860, 575)), 1, 0, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0406 : BasePool := (.node gPool6p19_pool19Part0404
    gPool6p19_pool19Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0407 : BasePool := (.leaf ⟨((-1865, 7120, 3760), (3440,
    -2785, 6980), (7280, 3140, -2335)), 1, 0,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0408 : BasePool := (.leaf ⟨((-7585, -640, -3220), (2080,
    5335, -5960), (2540, -6280, -4735)), 1, 0, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0409 : BasePool := (.node gPool6p19_pool19Part0407
    gPool6p19_pool19Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0410 : BasePool := (.node gPool6p19_pool19Part0406
    gPool6p19_pool19Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0411 : BasePool := (.node gPool6p19_pool19Part0403
    gPool6p19_pool19Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0412 : BasePool := (.node gPool6p19_pool19Part0396
    gPool6p19_pool19Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0413 : BasePool := (.leaf ⟨((-575, -860, -8200), (5860,
    -5825, 200), (-5800,
    -5800, 1015)), 2, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0414 : BasePool := (.leaf ⟨((2615, 80, 7840), (-3760,
    7265,
    1180), (-6880, -3940,
    2335)), 2, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0415 : BasePool := (.node gPool6p19_pool19Part0413
    gPool6p19_pool19Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0416 : BasePool := (.leaf ⟨((-6665, 4840, 680), (4280,
    6335,
    -3140), (-2360, -2180,
    -7615)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0417 : BasePool := (.leaf ⟨((185, 1820, -8060), (7540,
    -3335, -580), (-3380, -7340,
    -1735)), 2, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0418 : BasePool := (.node gPool6p19_pool19Part0416
    gPool6p19_pool19Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0419 : BasePool := (.node gPool6p19_pool19Part0415
    gPool6p19_pool19Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0420 : BasePool := (.leaf ⟨((-1015, 6440, 5080), (-8120,
    -65, -1540),
    (-1160, -5180, 6335)), 2, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0421 : BasePool := (.leaf ⟨((2345, -7040, -3640), (-7840,
    -1505, -2140),
    (1160, 4060, -7105)), 3, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0422 : BasePool := (.node gPool6p19_pool19Part0420
    gPool6p19_pool19Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0423 : BasePool := (.leaf ⟨((185, 4780, 6740), (5660,
    -4985,
    3380),
    (6020, 4540, -3385)), 3, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0424 : BasePool := (.leaf ⟨((-3385, 4540, 6020), (3380,
    -4985, 5660), (6740,
    4780, 185)), 3, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0425 : BasePool := (.node gPool6p19_pool19Part0423
    gPool6p19_pool19Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0426 : BasePool := (.node gPool6p19_pool19Part0422
    gPool6p19_pool19Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0427 : BasePool := (.node gPool6p19_pool19Part0419
    gPool6p19_pool19Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0428 : BasePool := (.leaf ⟨((-7615, -2180, -2360),
    (-3140,
    6335, 4280), (680, 4840, -6665)), 4, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0429 : BasePool := (.leaf ⟨((-575, -8200, 860), (-5800,
    1015,
    5800), (-5860, -200, -5825)), 4, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0430 : BasePool := (.node gPool6p19_pool19Part0428
    gPool6p19_pool19Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0431 : BasePool := (.leaf ⟨((-385, -5240, -6380), (-4280,
    -5335, 4640), (-7060, 3520, -2465)), 4, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0432 : BasePool := (.leaf ⟨((4735, 5960, -3220), (6280,
    -5335,
    -640), (-2540, -2080, -7585)), 4, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0433 : BasePool := (.node gPool6p19_pool19Part0431
    gPool6p19_pool19Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0434 : BasePool := (.node gPool6p19_pool19Part0430
    gPool6p19_pool19Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0435 : BasePool := (.leaf ⟨((-7225, -1100, -3860),
    (2500, 4985, -6100), (3140, -6500, -4025)), 4, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0436 : BasePool := (.leaf ⟨((7875, -1650, -1890),
    (-1134, 3213, -7530), (2238, 7434, 2835)), 0, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0437 : BasePool := (.node gPool6p19_pool19Part0435
    gPool6p19_pool19Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0438 : BasePool := (.leaf ⟨((-861, -3798,
    -7290), (-2502, -6861, 3870), (-7830, 2610, -435)), 0, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0439 : BasePool := (.leaf ⟨((3789, 3402, 6510),
    (7098, 189, -4230), (-1890, 7530, -2835)), 0, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0440 : BasePool := (.node gPool6p19_pool19Part0438
    gPool6p19_pool19Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0441 : BasePool := (.node gPool6p19_pool19Part0437
    gPool6p19_pool19Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0442 : BasePool := (.node gPool6p19_pool19Part0434
    gPool6p19_pool19Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0443 : BasePool := (.node gPool6p19_pool19Part0427
    gPool6p19_pool19Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0444 : BasePool := (.node gPool6p19_pool19Part0412
    gPool6p19_pool19Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0445 : BasePool := (.leaf ⟨((4269, -6390, 3042), (4950,
    5235, 4050), (-5058, -270, 6531)), 0, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0446 : BasePool := (.leaf ⟨((-45, 4410, 6990), (-5802,
    -4995, 3114), (5886, -4890, 3123)), 0, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0447 : BasePool := (.node gPool6p19_pool19Part0445
    gPool6p19_pool19Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0448 : BasePool := (.leaf ⟨((-4365, -6210, -3270), (2562,
    -4995, 6066), (-6534, 2190, 4563)), 0, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0449 : BasePool := (.leaf ⟨((2205, -4590, -6510), (-1806,
    -6867, 4230), (-7758, 294, -2835)), 0, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0450 : BasePool := (.node gPool6p19_pool19Part0448
    gPool6p19_pool19Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0451 : BasePool := (.node gPool6p19_pool19Part0447
    gPool6p19_pool19Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0452 : BasePool := (.leaf ⟨((-1485, -4050, -7050), (8130,
    -819, -1242), (-90, -7158, 4131)), 0, 5,
    1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0453 : BasePool := (.leaf ⟨((-8205, -738, 666), (990,
    -5565,
    6030), (-90, 6066, 5613)), 0, 5, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0454 : BasePool := (.node gPool6p19_pool19Part0452
    gPool6p19_pool19Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0455 : BasePool := (.leaf ⟨((7395, -3006, 2142), (-2610,
    -867, 7794), (-2610, -7650, -1725)), 0, 5, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0456 : BasePool := (.leaf ⟨((-1725, 8082, 126), (2610,
    435,
    7830), (7650, 1674, -2643)), 0, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0457 : BasePool := (.node gPool6p19_pool19Part0455
    gPool6p19_pool19Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0458 : BasePool := (.node gPool6p19_pool19Part0454
    gPool6p19_pool19Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0459 : BasePool := (.node gPool6p19_pool19Part0451
    gPool6p19_pool19Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0460 : BasePool := (.leaf ⟨((2205, 1806, -7758), (-4590,
    6867, 294), (6510, 4230, 2835)), 0,
    6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0461 : BasePool := (.leaf ⟨((1485, 4050, -7050), (8130,
    -819, 1242), (-90, -7158, -4131)), 0, 6, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0462 : BasePool := (.node gPool6p19_pool19Part0460
    gPool6p19_pool19Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0463 : BasePool := (.leaf ⟨((-435, 2610, -7830), (3870,
    -6861, -2502), (-7290, -3798, -861)), 0, 6,
    4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0464 : BasePool := (.leaf ⟨((-4995, -1266, -6462), (-990,
    8163, -834), (6510, 270, -5085)), 0, 6, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0465 : BasePool := (.node gPool6p19_pool19Part0463
    gPool6p19_pool19Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0466 : BasePool := (.node gPool6p19_pool19Part0462
    gPool6p19_pool19Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0467 : BasePool := (.leaf ⟨((1245, 8046, 1422), (6210, 3,
    -5454), (-5310, 1890, -6045)), 0,
    6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0468 : BasePool := (.leaf ⟨((5085, -4122, 5046), (-3210,
    -7155, -2610), (5670, -354, -6003)), 0, 6, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0469 : BasePool := (.node gPool6p19_pool19Part0467
    gPool6p19_pool19Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0470 : BasePool := (.leaf ⟨((-1247, -8096, -1100), (5104,
    97, -6500), (6380, -1660, 4985)), 1, 1, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0471 : BasePool := (.leaf ⟨((-1601, -7868, 1960), (-6020,
    -185, -5660), (5432, -2524, -5695)), 1, 1, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0472 : BasePool := (.node gPool6p19_pool19Part0470
    gPool6p19_pool19Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0473 : BasePool := (.node gPool6p19_pool19Part0469
    gPool6p19_pool19Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0474 : BasePool := (.node gPool6p19_pool19Part0466
    gPool6p19_pool19Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0475 : BasePool := (.node gPool6p19_pool19Part0459
    gPool6p19_pool19Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0476 : BasePool := (.leaf ⟨((-2785, 6980, 3440), (-7580,
    -1607, -2876),
    (-1760, -4124, 6943)), 1, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0477 : BasePool := (.leaf ⟨((4865, 4340, -5080), (6220,
    -647, 5404), (2440,
    -7004, -3647)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0478 : BasePool := (.node gPool6p19_pool19Part0476
    gPool6p19_pool19Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0479 : BasePool := (.leaf ⟨((-185, 6292, 5356), (-3380,
    4831, -5792),
    (-7540, -2320, 2465)), 1, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0480 : BasePool := (.leaf ⟨((7265, 3200, 2300), (80,
    4703,
    -6796), (-3940,
    5996, 4103)), 1, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0481 : BasePool := (.node gPool6p19_pool19Part0479
    gPool6p19_pool19Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0482 : BasePool := (.node gPool6p19_pool19Part0478
    gPool6p19_pool19Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0483 : BasePool := (.leaf ⟨((-1375, 596, -8128), (8140,
    505,
    -1340),
    (400, -8228, -671)), 1, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0484 : BasePool := (.leaf ⟨((-185, -5660, -6020), (8260,
    -287, 16), (-220,
    -6016, 5663)), 1, 6, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0485 : BasePool := (.node gPool6p19_pool19Part0483
    gPool6p19_pool19Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0486 : BasePool := (.leaf ⟨((1495, -1568, -7976), (4960,
    6601, -368),
    (6440, -4720, 2135)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0487 : BasePool := (.leaf ⟨((-55, -6976, -4432), (-7360,
    -1975, 3200),
    (-3760, 3968, -6199)), 1, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0488 : BasePool := (.node gPool6p19_pool19Part0486
    gPool6p19_pool19Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0489 : BasePool := (.node gPool6p19_pool19Part0485
    gPool6p19_pool19Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0490 : BasePool := (.node gPool6p19_pool19Part0482
    gPool6p19_pool19Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0491 : BasePool := (.leaf ⟨((-263, 8116, -1540),
    (116, -1537, -8120), (-8260, -280, -65)), 2, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0492 : BasePool := (.leaf ⟨((-1375, 4640, 6700), (7216,
    -2465, 3188), (3788, 6380, -3641)), 2, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0493 : BasePool := (.node gPool6p19_pool19Part0491
    gPool6p19_pool19Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0494 : BasePool := (.leaf ⟨((-6815, 196, -4672), (4060,
    4345, -5740), (2320, -7028, -3679)), 2, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0495 : BasePool := (.leaf ⟨((-7415, -3080, -1960), (3640,
    -5897, -4504), (280, -4904, 6647)), 2, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0496 : BasePool := (.node gPool6p19_pool19Part0494
    gPool6p19_pool19Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0497 : BasePool := (.node gPool6p19_pool19Part0493
    gPool6p19_pool19Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0498 : BasePool := (.leaf ⟨((-7735, 1040,
    -2720), (-2800, -4777, 6136), (-800, 6664, 4823)), 2, 6, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0499 : BasePool := (.leaf ⟨((8225, -140, 800),
    (724, -2425, -7868), (368, 7900, -2401)), 3, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0500 : BasePool := (.node gPool6p19_pool19Part0498
    gPool6p19_pool19Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0501 : BasePool := (.leaf ⟨((5153, -4820, 4304),
    (-1420, -6215, -5260), (6304, 2540, -4703)), 3, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0502 : BasePool := (.leaf ⟨((4831, 3380, -5792),
    (-6292, -185, -5356), (-2320, 7540, 2465)), 3, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0503 : BasePool := (.node gPool6p19_pool19Part0501
    gPool6p19_pool19Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0504 : BasePool := (.node gPool6p19_pool19Part0500
    gPool6p19_pool19Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0505 : BasePool := (.node gPool6p19_pool19Part0497
    gPool6p19_pool19Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0506 : BasePool := (.node gPool6p19_pool19Part0490
    gPool6p19_pool19Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0507 : BasePool := (.node gPool6p19_pool19Part0475
    gPool6p19_pool19Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0508 : BasePool := (.node gPool6p19_pool19Part0444
    gPool6p19_pool19Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0509 : BasePool := (.node gPool6p19_pool19Part0381
    gPool6p19_pool19Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p19_pool19Part0510 : BasePool := (.node gPool6p19_pool19Part0254
    gPool6p19_pool19Part0509)

/-- Generated certificate root. -/
noncomputable def pool19 : BasePool := gPool6p19_pool19Part0510

theorem pool19_ok : poolValid 19 29 dirs19 dirs29 pool19 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
