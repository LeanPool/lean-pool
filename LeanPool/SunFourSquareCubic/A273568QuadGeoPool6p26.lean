/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p26 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool26` for the quad geo pool6p26 case. -/
noncomputable abbrev gPool6p26_pool26Part0000 : BasePool := (.leaf ⟨((-531, -6642, -4890), (-3858,
    -4131, 6030), (-7290, 2670, -2835)), 0, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0001 : BasePool := (.leaf ⟨((-3267, 3906, -6510), (-6510,
    2205, 4590), (3906, 6942, 2205)), 0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0002 : BasePool := (.node gPool6p26_pool26Part0000
    gPool6p26_pool26Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0003 : BasePool := (.leaf ⟨((5715, 2730, -5310), (5706,
    -333, 5970), (1758, -7794, -2115)), 0, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0004 : BasePool := (.leaf ⟨((-7101, -4182, -630), (2682,
    -3501, -6990), (3270, -6210, 4365)), 0, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0005 : BasePool := (.node gPool6p26_pool26Part0003
    gPool6p26_pool26Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0006 : BasePool := (.node gPool6p26_pool26Part0002
    gPool6p26_pool26Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0007 : BasePool := (.leaf ⟨((6003, -354,
    -5670), (-2610, 7155, -3210), (5046, 4122, 5085)), 0, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0008 : BasePool := (.leaf ⟨((915, -8190, 630),
    (-8190, -861, 702), (-630, -702, -8211)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0009 : BasePool := (.node gPool6p26_pool26Part0007
    gPool6p26_pool26Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0010 : BasePool := (.leaf ⟨((-45, 7218, -4026),
    (-6990, 2115, 3870), (4410, 3426, 6093)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0011 : BasePool := (.leaf ⟨((7155, 3858, 1494), (-2610,
    6525, -4350), (-3210, 3294, 6867)), 0, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0012 : BasePool := (.node gPool6p26_pool26Part0010
    gPool6p26_pool26Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0013 : BasePool := (.node gPool6p26_pool26Part0009
    gPool6p26_pool26Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0014 : BasePool := (.node gPool6p26_pool26Part0006
    gPool6p26_pool26Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0015 : BasePool := (.leaf ⟨((4365,
    6990, -630), (6210, -3501, 4182), (3270, -2682, -7101)), 0, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0016 : BasePool := (.leaf ⟨((-3885,
    -1782, 7074), (-7290, 1245, -3690), (-270, -7974, -2157)), 0, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0017 : BasePool := (.node gPool6p26_pool26Part0015
    gPool6p26_pool26Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0018 : BasePool := (.leaf ⟨((45, 7722, 2946), (-1110,
    2925,
    -7650), (-8190, -354, 1053)), 0, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0019 : BasePool := (.leaf ⟨((5235,
    6390, 270), (-4950, 4269, -5058), (-4050, 3042, 6531)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0020 : BasePool := (.node gPool6p26_pool26Part0018
    gPool6p26_pool26Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0021 : BasePool := (.node gPool6p26_pool26Part0017
    gPool6p26_pool26Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0022 : BasePool := (.leaf ⟨((-435, 4698, -6786), (3510,
    -6045, -4410), (-7470, -3114, -1677)), 0, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0023 : BasePool := (.leaf ⟨((-6435, -1890, 4830), (4830,
    621, 6678), (-1890, 8022, 621)), 0, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0024 : BasePool := (.node gPool6p26_pool26Part0022
    gPool6p26_pool26Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0025 : BasePool := (.leaf ⟨((2115, -7914, 1098), (-7830,
    -1827, 1914), (-1590, -1530, -7965)), 0, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0026 : BasePool := (.leaf ⟨((-2115, -5310, 5970), (-6990,
    4221, 1278), (-3870, -4722, -5571)), 0, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0027 : BasePool := (.node gPool6p26_pool26Part0025
    gPool6p26_pool26Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0028 : BasePool := (.node gPool6p26_pool26Part0024
    gPool6p26_pool26Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0029 : BasePool := (.node gPool6p26_pool26Part0021
    gPool6p26_pool26Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0030 : BasePool := (.node gPool6p26_pool26Part0014
    gPool6p26_pool26Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0031 : BasePool := (.leaf ⟨((-2835, -3006, 7158), (-2670,
    7533, 2106), (-7290, -1590,
    -3555)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0032 : BasePool := (.leaf ⟨((5235, -6210, 1530), (4050,
    4749, 5418), (-4950, -2682,
    6051)), 0, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0033 : BasePool := (.node gPool6p26_pool26Part0031
    gPool6p26_pool26Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0034 : BasePool := (.leaf ⟨((-5715, -90, 5970), (-2730,
    7389, -2502), (-5310,
    -3702, -5139)), 0, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0035 : BasePool := (.leaf ⟨((1245, -1422, 8046), (-5310,
    6045, 1890), (-6210,
    -5454, -3)), 0, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0036 : BasePool := (.node gPool6p26_pool26Part0034
    gPool6p26_pool26Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0037 : BasePool := (.node gPool6p26_pool26Part0033
    gPool6p26_pool26Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0038 : BasePool := (.leaf ⟨((2835, 7434, 2238), (7530,
    -3213, 1134),
    (1890, 1650, -7875)), 0, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0039 : BasePool := (.leaf ⟨((5235, 2502, -5886), (-6390,
    1725, -4950), (-270,
    7686, 3027)), 0, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0040 : BasePool := (.node gPool6p26_pool26Part0038
    gPool6p26_pool26Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0041 : BasePool := (.leaf ⟨((45, -7722, 2946), (1110,
    2925,
    7650), (-8190,
    354, 1053)), 0, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0042 : BasePool := (.leaf ⟨((-4537, -1516, 6740), (-1684,
    8063, 680), (-6700, -1000,
    -4735)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0043 : BasePool := (.node gPool6p26_pool26Part0041
    gPool6p26_pool26Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0044 : BasePool := (.node gPool6p26_pool26Part0040
    gPool6p26_pool26Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0045 : BasePool := (.node gPool6p26_pool26Part0037
    gPool6p26_pool26Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0046 : BasePool := (.leaf ⟨((3713, 3884, -6280), (7316,
    -2887,
    2540), (-1000, -6700, -4735)), 1, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0047 : BasePool := (.leaf ⟨((5129, -6328, 1400), (1400,
    2825, 7640),
    (-6328, -4504, 2825)), 1, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0048 : BasePool := (.node gPool6p26_pool26Part0046
    gPool6p26_pool26Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0049 : BasePool := (.leaf ⟨((-5063, -5684, 3220), (-5516,
    1537,
    -5960), (3500, -5800, -4735)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0050 : BasePool := (.leaf ⟨((4553, -6496, -2320), (3104,
    -553, 7640),
    (-6160, -5080, 2135)), 1, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0051 : BasePool := (.node gPool6p26_pool26Part0049
    gPool6p26_pool26Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0052 : BasePool := (.node gPool6p26_pool26Part0048
    gPool6p26_pool26Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0053 : BasePool := (.leaf ⟨((4183, 4144, 5800), (-3056,
    -5033, 5800), (6440, -5080, -1015)), 1, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0054 : BasePool := (.leaf ⟨((3415, 6520, 3760), (-4232,
    -1751,
    6880), (6224, -4768, 2615)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0055 : BasePool := (.node gPool6p26_pool26Part0053
    gPool6p26_pool26Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0056 : BasePool := (.leaf ⟨((-127, -8236, 680), (-7636,
    377,
    3140), (-3160, -580, -7615)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0057 : BasePool := (.leaf ⟨((-3199, 4568, -6100), (6680,
    4865, 140),
    (3668, -4876, -5575)), 1, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0058 : BasePool := (.node gPool6p26_pool26Part0056
    gPool6p26_pool26Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0059 : BasePool := (.node gPool6p26_pool26Part0055
    gPool6p26_pool26Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0060 : BasePool := (.node gPool6p26_pool26Part0052
    gPool6p26_pool26Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0061 : BasePool := (.node gPool6p26_pool26Part0045
    gPool6p26_pool26Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0062 : BasePool := (.node gPool6p26_pool26Part0030
    gPool6p26_pool26Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0063 : BasePool := (.leaf ⟨((4831,
    -4460, 5008), (5708, -505, -5956), (3520, 6940, 2785)), 1, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0064 : BasePool := (.leaf ⟨((-319, 6920,
    4508), (7192, -1985, 3556), (4060, 4060, -5945)), 1, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0065 : BasePool := (.node gPool6p26_pool26Part0063
    gPool6p26_pool26Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0066 : BasePool := (.leaf ⟨((-3335,
    -1460, 7420), (-5684, -4865, -3512), (4988, -6520, 959)), 1, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0067 : BasePool := (.leaf ⟨((5303, 6320,
    -496), (3760, -2615, 6880), (5104, -4640, -4553)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0068 : BasePool := (.node gPool6p26_pool26Part0066
    gPool6p26_pool26Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0069 : BasePool := (.node gPool6p26_pool26Part0065
    gPool6p26_pool26Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0070 : BasePool := (.leaf ⟨((-2311, -7900, -748), (4252,
    -575, -7064), (6700, -2360, 4225)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0071 : BasePool := (.leaf ⟨((4001, -7060, 1568), (-6668,
    -4295, -2324), (2800, -140, -7775)), 1, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0072 : BasePool := (.node gPool6p26_pool26Part0070
    gPool6p26_pool26Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0073 : BasePool := (.leaf ⟨((-4897, 6380, 1904), (-1460,
    -3335, 7420), (6496, 4060, 3103)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0074 : BasePool := (.leaf ⟨((4159, 6940, -1688), (3812,
    -505, 7316), (6040, -4460, -3455)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0075 : BasePool := (.node gPool6p26_pool26Part0073
    gPool6p26_pool26Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0076 : BasePool := (.node gPool6p26_pool26Part0072
    gPool6p26_pool26Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0077 : BasePool := (.node gPool6p26_pool26Part0069
    gPool6p26_pool26Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0078 : BasePool := (.leaf ⟨((-647, 6700, -4796), (7820,
    2015, 1760), (2596, -4400, -6497)), 1, 2,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0079 : BasePool := (.leaf ⟨((-991, -3520, 7412), (7888,
    -2465, -116), (2260, 7060, 3655)), 1, 2, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0080 : BasePool := (.node gPool6p26_pool26Part0078
    gPool6p26_pool26Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0081 : BasePool := (.leaf ⟨((-3199, 6680, 3668), (-4568,
    -4865, 4876), (6100, -140, 5575)), 1, 2, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0082 : BasePool := (.leaf ⟨((-6199, -3760, 3968), (-4432,
    -55, -6976), (3200, -7360, -1975)), 1, 2, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0083 : BasePool := (.node gPool6p26_pool26Part0081
    gPool6p26_pool26Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0084 : BasePool := (.node gPool6p26_pool26Part0080
    gPool6p26_pool26Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0085 : BasePool := (.leaf ⟨((-577, 8060, 1736), (-8060,
    -185, -1820), (-1736, -1820, 7873)),
    1, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0086 : BasePool := (.leaf ⟨((223, -7760, 2836), (-4640,
    -2465, -6380), (6836, -1420, -4423)), 1, 3,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0087 : BasePool := (.node gPool6p26_pool26Part0085
    gPool6p26_pool26Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0088 : BasePool := (.leaf ⟨((-5975, -2360, 5200), (-1336,
    7895, 2048), (-5552, 640, -6089)), 1,
    3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0089 : BasePool := (.leaf ⟨((1375, 8140, 400), (7636,
    -1145,
    -2948), (-2848, 860, -7711)), 1, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0090 : BasePool := (.node gPool6p26_pool26Part0088
    gPool6p26_pool26Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0091 : BasePool := (.node gPool6p26_pool26Part0087
    gPool6p26_pool26Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0092 : BasePool := (.node gPool6p26_pool26Part0084
    gPool6p26_pool26Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0093 : BasePool := (.node gPool6p26_pool26Part0077
    gPool6p26_pool26Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0094 : BasePool := (.leaf ⟨((-6847, -4540, -904), (2500,
    -4985, 6100),
    (-3896, 4780, 5503)), 1, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0095 : BasePool := (.leaf ⟨((-4705, -5860, 3440), (6404,
    -2425, 4628),
    (-2272, 5300, 5921)), 1, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0096 : BasePool := (.node gPool6p26_pool26Part0094
    gPool6p26_pool26Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0097 : BasePool := (.leaf ⟨((-2551, 6968, -3640), (-3640,
    2345,
    7040), (6968, 3776, 2345)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0098 : BasePool := (.leaf ⟨((-1975, 8000, -640), (-5312,
    -809, 6280),
    (6016, 1912, 5335)), 1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0099 : BasePool := (.node gPool6p26_pool26Part0097
    gPool6p26_pool26Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0100 : BasePool := (.node gPool6p26_pool26Part0096
    gPool6p26_pool26Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0101 : BasePool := (.leaf ⟨((1697, -6496, 4820), (-7504,
    -3103, -1540), (3020, -4060, -6535)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0102 : BasePool := (.leaf ⟨((4417, 2044, -6680), (-3644,
    7417,
    -140), (5960, 3020, 4865)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0103 : BasePool := (.node gPool6p26_pool26Part0101
    gPool6p26_pool26Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0104 : BasePool := (.leaf ⟨((4777, 6664, -1040), (-6136,
    4823,
    2720), (2800, -800, 7735)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0105 : BasePool := (.leaf ⟨((-2759, 7612, 1660), (7780,
    2785, 160),
    (-412, 1616, -8095)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0106 : BasePool := (.node gPool6p26_pool26Part0104
    gPool6p26_pool26Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0107 : BasePool := (.node gPool6p26_pool26Part0103
    gPool6p26_pool26Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0108 : BasePool := (.node gPool6p26_pool26Part0100
    gPool6p26_pool26Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0109 : BasePool := (.leaf ⟨((-7585, -3220, -640),
    (-3188, 7609, -500), (784, -212, -8225)), 1, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0110 : BasePool := (.leaf ⟨((-641, -5912, 5740), (-8200,
    1025, 140), (-812, -5684, -5945)), 1, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0111 : BasePool := (.node gPool6p26_pool26Part0109
    gPool6p26_pool26Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0112 : BasePool := (.leaf ⟨((-6239, -3248, -4340),
    (4480, -6815, -1340), (-3052, -3364, 6905)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0113 : BasePool := (.leaf ⟨((4417, 6844, -1400), (956,
    -2233, -7900), (-6920, 4060, -1985)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0114 : BasePool := (.node gPool6p26_pool26Part0112
    gPool6p26_pool26Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0115 : BasePool := (.node gPool6p26_pool26Part0111
    gPool6p26_pool26Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0116 : BasePool := (.leaf ⟨((-7127, -2264,
    3520), (-4136, 4873, -5240), (-640, -6280, -5335)), 1, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0117 : BasePool := (.leaf ⟨((8033, 1856, -580),
    (1744, -7967, -1340), (-860, 1180, -8135)), 1, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0118 : BasePool := (.node gPool6p26_pool26Part0116
    gPool6p26_pool26Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0119 : BasePool := (.leaf ⟨((-2687, 7816,
    -20), (6184, 2113, -5060), (-4780, -1660, -6535)), 1, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0120 : BasePool := (.leaf ⟨((-4735, -3220,
    5960), (-6548, 4039, -3020), (-1736, -6452, -4865)), 1, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0121 : BasePool := (.node gPool6p26_pool26Part0119
    gPool6p26_pool26Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0122 : BasePool := (.node gPool6p26_pool26Part0118
    gPool6p26_pool26Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0123 : BasePool := (.node gPool6p26_pool26Part0115
    gPool6p26_pool26Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0124 : BasePool := (.node gPool6p26_pool26Part0108
    gPool6p26_pool26Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0125 : BasePool := (.node gPool6p26_pool26Part0093
    gPool6p26_pool26Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0126 : BasePool := (.node gPool6p26_pool26Part0062
    gPool6p26_pool26Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0127 : BasePool := (.leaf ⟨((55, -8144, 1408), (8240,
    -55,
    -640), (640, 1408, 8119)), 1, 5,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0128 : BasePool := (.leaf ⟨((2785, 5860, -5120), (-4540,
    -3193, -6124), (-6320, 4876, 2143)), 1, 5, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0129 : BasePool := (.node gPool6p26_pool26Part0127
    gPool6p26_pool26Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0130 : BasePool := (.leaf ⟨((-1735, -580, 8060), (-1700,
    -8033, -944), (7900, -1856, 1567)), 1, 5,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0131 : BasePool := (.leaf ⟨((4985, -6556, 692), (4540,
    2785,
    -6320), (4780, 4192, 5281)), 1, 5, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0132 : BasePool := (.node gPool6p26_pool26Part0130
    gPool6p26_pool26Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0133 : BasePool := (.node gPool6p26_pool26Part0129
    gPool6p26_pool26Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0134 : BasePool := (.leaf ⟨((-6335, 5308, -56), (-2180,
    -2681, -7508), (-4840, -5740,
    3455)), 1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0135 : BasePool := (.leaf ⟨((-385, 3080, -7660), (-5240,
    -6017, -2156), (-6380, 4756,
    2233)), 1, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0136 : BasePool := (.node gPool6p26_pool26Part0134
    gPool6p26_pool26Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0137 : BasePool := (.leaf ⟨((7735, 2320, -1760), (-2800,
    4553, -6304), (-800,
    6496, 5047)), 1, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0138 : BasePool := (.leaf ⟨((2335, 3760, -6980), (-6880,
    4577, 164), (3940, 5764,
    4423)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0139 : BasePool := (.node gPool6p26_pool26Part0137
    gPool6p26_pool26Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0140 : BasePool := (.node gPool6p26_pool26Part0136
    gPool6p26_pool26Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0141 : BasePool := (.node gPool6p26_pool26Part0133
    gPool6p26_pool26Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0142 : BasePool := (.leaf ⟨((4025, -6748, 2564), (-6500,
    -2111,
    4648), (-3140, -4280, -6335)), 1, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0143 : BasePool := (.leaf ⟨((2785, -5120, 5860), (-6320,
    2143,
    4876), (-4540, -6124, -3193)), 1, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0144 : BasePool := (.node gPool6p26_pool26Part0142
    gPool6p26_pool26Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0145 : BasePool := (.leaf ⟨((-2425, 7868, -724), (-7900,
    -2401, 368), (140, 800, 8225)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0146 : BasePool := (.leaf ⟨((575, -5608, 6044), (-5800,
    4031,
    4292), (-5860, -4540, -3655)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0147 : BasePool := (.node gPool6p26_pool26Part0145
    gPool6p26_pool26Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0148 : BasePool := (.node gPool6p26_pool26Part0144
    gPool6p26_pool26Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0149 : BasePool := (.leaf ⟨((3415, 2320, -7160),
    (3760, -7337, -584), (-6520, -3016, -4087)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0150 : BasePool := (.leaf ⟨((3265, 5800, 4900),
    (-3080, 5887, -4916), (-6940, 116, 4487)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0151 : BasePool := (.node gPool6p26_pool26Part0149
    gPool6p26_pool26Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0152 : BasePool := (.leaf ⟨((-1145, -7028,
    -4196), (4340, 3071, -6328), (6940, -3080, 3265)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0153 : BasePool := (.leaf ⟨((4865, -6220,
    -2440), (4340, 647, 7004), (-5080, -5404, 3647)), 1, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0154 : BasePool := (.node gPool6p26_pool26Part0152
    gPool6p26_pool26Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0155 : BasePool := (.node gPool6p26_pool26Part0151
    gPool6p26_pool26Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0156 : BasePool := (.node gPool6p26_pool26Part0148
    gPool6p26_pool26Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0157 : BasePool := (.node gPool6p26_pool26Part0141
    gPool6p26_pool26Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0158 : BasePool := (.leaf ⟨((3487, 5216, -5380), (-7216,
    3937, -860), (2020, 5060, 6215)), 4, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0159 : BasePool := (.leaf ⟨((-2233, -7844, -1340), (6844,
    -1183, -4480), (4060, -2320, 6815)), 4, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0160 : BasePool := (.node gPool6p26_pool26Part0158
    gPool6p26_pool26Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0161 : BasePool := (.leaf ⟨((4105, -3160, 6440), (5992,
    -2569, -5080), (3944, 7192, 1015)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0162 : BasePool := (.leaf ⟨((-2345, 7040, -3640), (-5632,
    -4151, -4400), (-5576, 1232, 5975)), 4, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0163 : BasePool := (.node gPool6p26_pool26Part0161
    gPool6p26_pool26Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0164 : BasePool := (.node gPool6p26_pool26Part0160
    gPool6p26_pool26Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0165 : BasePool := (.leaf ⟨((4159, 3812, -6040), (-6940,
    505, -4460), (-1688, 7316, 3455)), 4, 1,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0166 : BasePool := (.leaf ⟨((-3593, 6776, 3080), (6776,
    4393, -1760), (-3080, 1760, -7465)), 4, 1, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0167 : BasePool := (.node gPool6p26_pool26Part0165
    gPool6p26_pool26Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0168 : BasePool := (.leaf ⟨((-5767, 844, 5860), (-5044,
    3583, -5480), (-3100, -7400, -1985)), 4, 1,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0169 : BasePool := (.leaf ⟨((3385, -7420, 1340), (4508,
    3169, 6160), (-6044, -1792, 5345)), 4, 1, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0170 : BasePool := (.node gPool6p26_pool26Part0168
    gPool6p26_pool26Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0171 : BasePool := (.node gPool6p26_pool26Part0167
    gPool6p26_pool26Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0172 : BasePool := (.node gPool6p26_pool26Part0164
    gPool6p26_pool26Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0173 : BasePool := (.leaf ⟨((-6983, -844, 4340), (-2156,
    -6433, -4720), (3860,
    -5120, 5215)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0174 : BasePool := (.leaf ⟨((-4031, 4292, -5800), (-4540,
    3655, 5860), (5608, 6044,
    575)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0175 : BasePool := (.node gPool6p26_pool26Part0173
    gPool6p26_pool26Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0176 : BasePool := (.leaf ⟨((-3455, 4460, -6040), (-428,
    6521, 5060), (7496, 2428,
    -2495)), 4, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0177 : BasePool := (.leaf ⟨((-5191, -4988, 4060), (-5180,
    6335, 1160), (-3812, -1816,
    -7105)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0178 : BasePool := (.node gPool6p26_pool26Part0176
    gPool6p26_pool26Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0179 : BasePool := (.node gPool6p26_pool26Part0175
    gPool6p26_pool26Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0180 : BasePool := (.leaf ⟨((-5951, -5368, -2020), (5240,
    -3905, -5060),
    (2332, -4924, 6215)), 4, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0181 : BasePool := (.leaf ⟨((-671, -8128, 1340), (-400,
    1375, 8140), (-8228,
    596, -505)), 4, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0182 : BasePool := (.node gPool6p26_pool26Part0180
    gPool6p26_pool26Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0183 : BasePool := (.leaf ⟨((-5545, 6040, -1040), (5912,
    5641, 1240), (1616,
    88, -8105)), 4, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0184 : BasePool := (.leaf ⟨((-1567, -7556, -2960), (7844,
    -2183, 1420), (-2080,
    -2540, 7585)), 4, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0185 : BasePool := (.node gPool6p26_pool26Part0183
    gPool6p26_pool26Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0186 : BasePool := (.node gPool6p26_pool26Part0182
    gPool6p26_pool26Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0187 : BasePool := (.node gPool6p26_pool26Part0179
    gPool6p26_pool26Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0188 : BasePool := (.node gPool6p26_pool26Part0172
    gPool6p26_pool26Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0189 : BasePool := (.node gPool6p26_pool26Part0157
    gPool6p26_pool26Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0190 : BasePool := (.leaf ⟨((6905, 3940,
    2260), (3548, -2111, -7160), (-2836, 6952, -3455)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0191 : BasePool := (.leaf ⟨((-4537, 5884,
    -3620), (6884, 3487, -2960), (-580, -4640, -6815)), 4, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0192 : BasePool := (.node gPool6p26_pool26Part0190
    gPool6p26_pool26Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0193 : BasePool := (.leaf ⟨((1865,
    7120, 3760), (7888, -841, -2320), (-1616, 4112, -6985)), 4, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0194 : BasePool := (.leaf ⟨((-2233, 4756,
    -6380), (7756, 2783, -640), (1780, -6160, -5215)), 4, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0195 : BasePool := (.node gPool6p26_pool26Part0193
    gPool6p26_pool26Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0196 : BasePool := (.node gPool6p26_pool26Part0192
    gPool6p26_pool26Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0197 : BasePool := (.leaf ⟨((-185, 6020, 5660), (-7868,
    1601, -1960), (-2524, -5432, 5695)), 4, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0198 : BasePool := (.leaf ⟨((3455, 6040, -4460), (1688,
    4159, 6940), (7316, -3812, 505)), 4, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0199 : BasePool := (.node gPool6p26_pool26Part0197
    gPool6p26_pool26Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0200 : BasePool := (.leaf ⟨((545, -7340, 3760), (6796,
    -1735, -4372), (4672, 3380, 5921)), 4, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0201 : BasePool := (.leaf ⟨((5047,
    1760, -6304), (800, 7735, 2800), (6496, -2320, 4553)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0202 : BasePool := (.node gPool6p26_pool26Part0200
    gPool6p26_pool26Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0203 : BasePool := (.node gPool6p26_pool26Part0199
    gPool6p26_pool26Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0204 : BasePool := (.node gPool6p26_pool26Part0196
    gPool6p26_pool26Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0205 : BasePool := (.leaf ⟨((-2695, 7660, 1540), (3244,
    -385, 7592), (7108, 3080, -2881)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0206 : BasePool := (.leaf ⟨((2401, -7900, 368), (7868,
    2425,
    724), (-800, 140, 8225)), 4, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0207 : BasePool := (.node gPool6p26_pool26Part0205
    gPool6p26_pool26Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0208 : BasePool := (.leaf ⟨((1799, 4540, -6668), (-7868,
    2495, -424), (1780, 6440, 4865)), 4, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0209 : BasePool := (.leaf ⟨((1375, -8140, -400), (-7636,
    -1145, -2948), (2848, 860, -7711)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0210 : BasePool := (.node gPool6p26_pool26Part0208
    gPool6p26_pool26Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0211 : BasePool := (.node gPool6p26_pool26Part0207
    gPool6p26_pool26Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0212 : BasePool := (.leaf ⟨((-2759, -7780, -412), (-7612,
    2785, -1616), (1660, -160, -8095)), 4, 2, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0213 : BasePool := (.leaf ⟨((-7417, -3020, 2044), (140,
    -4865, -6680), (3644, -5960, 4417)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0214 : BasePool := (.node gPool6p26_pool26Part0212
    gPool6p26_pool26Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0215 : BasePool := (.leaf ⟨((1079, 5440, -6128), (-8128,
    1495, -104), (1040, 6040, 5545)), 4, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0216 : BasePool := (.leaf ⟨((7039, 3500, 2552), (2348,
    -7175, 3364), (3640, -2140, -7105)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0217 : BasePool := (.node gPool6p26_pool26Part0215
    gPool6p26_pool26Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0218 : BasePool := (.node gPool6p26_pool26Part0214
    gPool6p26_pool26Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0219 : BasePool := (.node gPool6p26_pool26Part0211
    gPool6p26_pool26Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0220 : BasePool := (.node gPool6p26_pool26Part0204
    gPool6p26_pool26Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0221 : BasePool := (.leaf ⟨((3713, 1000, -7316), (-6280,
    4735, -2540), (3884, 6700,
    2887)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0222 : BasePool := (.leaf ⟨((-4417, -6920, -956), (-1400,
    1985, -7900), (6844, -4060,
    -2233)), 4, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0223 : BasePool := (.node gPool6p26_pool26Part0221
    gPool6p26_pool26Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0224 : BasePool := (.leaf ⟨((-4511, -1540, 6752), (-5348,
    -4345, -4564), (4400,
    -6860, 1375)), 4, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0225 : BasePool := (.leaf ⟨((3655, -7060, -2260), (-116,
    2465, -7888), (7412, 3520,
    991)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0226 : BasePool := (.node gPool6p26_pool26Part0224
    gPool6p26_pool26Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0227 : BasePool := (.node gPool6p26_pool26Part0223
    gPool6p26_pool26Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0228 : BasePool := (.leaf ⟨((3455, 5740, 4840), (-2156,
    -4345, 6692),
    (7192, -4060, -319)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0229 : BasePool := (.leaf ⟨((-5887, -3080, -4916), (5800,
    -3265, -4900),
    (-116, -6940, 4487)), 4, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0230 : BasePool := (.node gPool6p26_pool26Part0228
    gPool6p26_pool26Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0231 : BasePool := (.leaf ⟨((-4985, -4540, -4780), (6556,
    -2785,
    -4192), (692, -6320, 5281)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0232 : BasePool := (.leaf ⟨((3319, 7400, 1592), (7192,
    -3625, 1856),
    (2360, 640, -7895)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0233 : BasePool := (.node gPool6p26_pool26Part0231
    gPool6p26_pool26Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0234 : BasePool := (.node gPool6p26_pool26Part0230
    gPool6p26_pool26Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0235 : BasePool := (.node gPool6p26_pool26Part0227
    gPool6p26_pool26Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0236 : BasePool := (.leaf ⟨((-4295, -7060, 140),
    (364, -385, -8248), (7052, -4280, 511)), 4, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0237 : BasePool := (.leaf ⟨((4609, 6860, -88), (6412,
    -4345, -2884), (-2440, 1540, -7745)), 4, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0238 : BasePool := (.node gPool6p26_pool26Part0236
    gPool6p26_pool26Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0239 : BasePool := (.leaf ⟨((7337, 2320, 3016),
    (400, -6985, 4400), (3784, -3760, -6313)), 4, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0240 : BasePool := (.leaf ⟨((-503, 5960, -5704), (8200,
    -265, -1000), (-904, -5720, -5897)), 4, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0241 : BasePool := (.node gPool6p26_pool26Part0239
    gPool6p26_pool26Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0242 : BasePool := (.node gPool6p26_pool26Part0238
    gPool6p26_pool26Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0243 : BasePool := (.leaf ⟨((2111, -4280,
    6748), (-4648, -6335, -2564), (6500, -3140, -4025)), 4, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0244 : BasePool := (.leaf ⟨((7225, 3140,
    -2500), (-3196, 7615, 328), (2428, 680, 7871)), 4, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0245 : BasePool := (.node gPool6p26_pool26Part0243
    gPool6p26_pool26Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0246 : BasePool := (.leaf ⟨((-5063, -3220,
    5684), (3500, 4735, 5800), (-5516, 5960, -1537)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0247 : BasePool := (.leaf ⟨((-2617, -7820, 556),
    (-6380, 2465, 4640), (-4556, 1040, -6817)), 4, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0248 : BasePool := (.node gPool6p26_pool26Part0246
    gPool6p26_pool26Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0249 : BasePool := (.node gPool6p26_pool26Part0245
    gPool6p26_pool26Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0250 : BasePool := (.node gPool6p26_pool26Part0242
    gPool6p26_pool26Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0251 : BasePool := (.node gPool6p26_pool26Part0235
    gPool6p26_pool26Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0252 : BasePool := (.node gPool6p26_pool26Part0220
    gPool6p26_pool26Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0253 : BasePool := (.node gPool6p26_pool26Part0189
    gPool6p26_pool26Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0254 : BasePool := (.node gPool6p26_pool26Part0126
    gPool6p26_pool26Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0255 : BasePool := (.leaf ⟨((1111, 7280, 3752), (-7952,
    1865, -1264), (-1960, -3440, 7255)),
    4, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0256 : BasePool := (.leaf ⟨((6535, 5060, 20), (-4124,
    5345,
    -4768), (-2932, 3760, 6751)), 4, 3, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0257 : BasePool := (.node gPool6p26_pool26Part0255
    gPool6p26_pool26Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0258 : BasePool := (.leaf ⟨((-673, 8140, 1264), (6740,
    -185,
    4780), (4736, 1420, -6623)), 4, 3, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0259 : BasePool := (.leaf ⟨((5191, 5180, 3812), (-4988,
    6335, -1816), (-4060, -1160, 7105)), 4, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0260 : BasePool := (.node gPool6p26_pool26Part0258
    gPool6p26_pool26Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0261 : BasePool := (.node gPool6p26_pool26Part0257
    gPool6p26_pool26Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0262 : BasePool := (.leaf ⟨((5503, -4780, 3896), (6100,
    4985, -2500), (-904, 4540, 6847)), 4, 3,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0263 : BasePool := (.leaf ⟨((3961, 6380, 3452), (-7052,
    2465, 3536), (1700, -4640, 6625)), 4, 3, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0264 : BasePool := (.node gPool6p26_pool26Part0262
    gPool6p26_pool26Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0265 : BasePool := (.leaf ⟨((4487, 6940, -116), (-4900,
    3265, 5800), (4916, -3080, 5887)), 4, 3, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0266 : BasePool := (.leaf ⟨((2783, 6160, 4756), (-640,
    5215,
    -6380), (-7756, 1780, 2233)), 4, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0267 : BasePool := (.node gPool6p26_pool26Part0265
    gPool6p26_pool26Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0268 : BasePool := (.node gPool6p26_pool26Part0264
    gPool6p26_pool26Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0269 : BasePool := (.node gPool6p26_pool26Part0261
    gPool6p26_pool26Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0270 : BasePool := (.leaf ⟨((-991, 3520, -7412), (-7888,
    -2465, -116), (-2260, 7060, 3655)),
    4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0271 : BasePool := (.leaf ⟨((1375, 6860, 4400), (-4564,
    4345, -5348), (-6752, -1540, 4511)), 4, 3,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0272 : BasePool := (.node gPool6p26_pool26Part0270
    gPool6p26_pool26Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0273 : BasePool := (.leaf ⟨((185, 7540, -3380), (-5356,
    -2465, -5792), (-6292, 2320, 4831)), 4,
    3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0274 : BasePool := (.leaf ⟨((4159, -6940, 1688), (-3812,
    -505, 7316), (-6040, -4460, -3455)), 4, 3,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0275 : BasePool := (.node gPool6p26_pool26Part0273
    gPool6p26_pool26Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0276 : BasePool := (.node gPool6p26_pool26Part0272
    gPool6p26_pool26Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0277 : BasePool := (.leaf ⟨((4487, 4900, -4916), (-6940,
    3265, -3080), (116, 5800,
    5887)), 4, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0278 : BasePool := (.leaf ⟨((4409, 5860, -3812), (-388,
    4705, 6784), (6980, -3440, 2785)),
    4, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0279 : BasePool := (.node gPool6p26_pool26Part0277
    gPool6p26_pool26Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0280 : BasePool := (.leaf ⟨((1375, -6700, 4640), (7988,
    2041, 580), (-1616, 4388, 6815)),
    4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0281 : BasePool := (.leaf ⟨((7367, 2044, -3140), (-3556,
    1633, -7280), (-1180, 7840, 2335)), 4, 4,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0282 : BasePool := (.node gPool6p26_pool26Part0280
    gPool6p26_pool26Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0283 : BasePool := (.node gPool6p26_pool26Part0279
    gPool6p26_pool26Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0284 : BasePool := (.node gPool6p26_pool26Part0276
    gPool6p26_pool26Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0285 : BasePool := (.node gPool6p26_pool26Part0269
    gPool6p26_pool26Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0286 : BasePool := (.leaf ⟨((-4255, -5060, 4960), (-1628,
    6329, 5060),
    (-6896, 1628, -4255)), 4, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0287 : BasePool := (.leaf ⟨((-5951, -2332, 5240), (2020,
    6215, 5060),
    (-5368, 4924, -3905)), 4, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0288 : BasePool := (.node gPool6p26_pool26Part0286
    gPool6p26_pool26Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0289 : BasePool := (.leaf ⟨((-3265, -7580, -440), (-6628,
    3079,
    -3860), (3704, -1172, -7295)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0290 : BasePool := (.leaf ⟨((-2057, -4024, 6920), (-7624,
    -1193,
    -2960), (2440, -7120, -3415)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0291 : BasePool := (.node gPool6p26_pool26Part0289
    gPool6p26_pool26Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0292 : BasePool := (.node gPool6p26_pool26Part0288
    gPool6p26_pool26Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0293 : BasePool := (.leaf ⟨((4729, 1628, -6580),
    (-4060, 7105, -1160), (5428, 3896, 4865)), 4, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0294 : BasePool := (.leaf ⟨((-5663, -16, 6020), (-6016,
    -287, -5660), (220, -8260, 185)), 4, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0295 : BasePool := (.node gPool6p26_pool26Part0293
    gPool6p26_pool26Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0296 : BasePool := (.leaf ⟨((-3671, -5272, -5200),
    (7400, -2825, -2360), (-272, -5704, 5975)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0297 : BasePool := (.leaf ⟨((967, 7244, 3860), (-3244,
    -3233, 6880), (7540, -2320, 2465)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0298 : BasePool := (.node gPool6p26_pool26Part0296
    gPool6p26_pool26Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0299 : BasePool := (.node gPool6p26_pool26Part0295
    gPool6p26_pool26Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0300 : BasePool := (.node gPool6p26_pool26Part0292
    gPool6p26_pool26Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0301 : BasePool := (.leaf ⟨((-8063,
    -1816, 20), (1784, -7937, -1460), (340, -1420, 8135)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0302 : BasePool := (.leaf ⟨((-1823, 7364,
    -3280), (8036, 1927, -140), (640, -3220, -7585)), 4, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0303 : BasePool := (.node gPool6p26_pool26Part0301
    gPool6p26_pool26Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0304 : BasePool := (.leaf ⟨((1537,
    -8116, -280), (116, -263, 8260), (-8120, -1540, 65)), 4, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0305 : BasePool := (.leaf ⟨((1823, 5536,
    5860), (-7664, -673, 3020), (2500, -6100, 4985)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0306 : BasePool := (.node gPool6p26_pool26Part0304
    gPool6p26_pool26Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0307 : BasePool := (.node gPool6p26_pool26Part0303
    gPool6p26_pool26Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0308 : BasePool := (.leaf ⟨((3871, -3328, 6500), (7280,
    2335, -3140), (-572, 7196, 4025)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0309 : BasePool := (.leaf ⟨((1991,
    6412, -4820), (-6580, -1535, -4760), (-4588, 4984, 4735)), 4, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0310 : BasePool := (.node gPool6p26_pool26Part0308
    gPool6p26_pool26Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0311 : BasePool := (.leaf ⟨((7721, 2272, -1880), (1120,
    2615, 7760), (2728, -7504, 2135)), 4, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0312 : BasePool := (.leaf ⟨((4001, -6668, 2800), (-7060,
    -4295, -140), (1568, -2324, -7775)), 4, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0313 : BasePool := (.node gPool6p26_pool26Part0311
    gPool6p26_pool26Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0314 : BasePool := (.node gPool6p26_pool26Part0310
    gPool6p26_pool26Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0315 : BasePool := (.node gPool6p26_pool26Part0307
    gPool6p26_pool26Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0316 : BasePool := (.node gPool6p26_pool26Part0300
    gPool6p26_pool26Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0317 : BasePool := (.node gPool6p26_pool26Part0285
    gPool6p26_pool26Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0318 : BasePool := (.leaf ⟨((-6335, -4036, -3448), (1540,
    -6535, 4820), (-5080, 3052,
    5761)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0319 : BasePool := (.leaf ⟨((-65, 7364, 3752), (8260,
    185,
    -220), (-280, 3748, -7361)), 4,
    5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0320 : BasePool := (.node gPool6p26_pool26Part0318
    gPool6p26_pool26Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0321 : BasePool := (.leaf ⟨((2465, 5524, 5632), (7540,
    -3385, 20), (2320, 5132, -6049)), 4, 5,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0322 : BasePool := (.leaf ⟨((5335, 4280, 4640), (-5960,
    5417, 1856), (-2080, -4544, 6583)), 4, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0323 : BasePool := (.node gPool6p26_pool26Part0321
    gPool6p26_pool26Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0324 : BasePool := (.node gPool6p26_pool26Part0320
    gPool6p26_pool26Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0325 : BasePool := (.leaf ⟨((-2975, 4508, -6256), (2300,
    6919, 3892), (7360, -340, -3745)),
    4, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0326 : BasePool := (.leaf ⟨((3415, -7312, 1784), (2320,
    -841, -7888), (7160, 3760, 1705)), 4, 5,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0327 : BasePool := (.node gPool6p26_pool26Part0325
    gPool6p26_pool26Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0328 : BasePool := (.leaf ⟨((-3265, 6940, -3080), (-4900,
    -4487, -4916), (-5800, -116, 5887)),
    4, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0329 : BasePool := (.leaf ⟨((-1735, -1700, 7900), (-7900,
    -1343, -2024), (1700, -7976, -1343)), 4,
    5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0330 : BasePool := (.node gPool6p26_pool26Part0328
    gPool6p26_pool26Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0331 : BasePool := (.node gPool6p26_pool26Part0327
    gPool6p26_pool26Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0332 : BasePool := (.node gPool6p26_pool26Part0324
    gPool6p26_pool26Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0333 : BasePool := (.leaf ⟨((385, -8248, -364), (4280,
    511,
    -7052), (7060,
    140, 4295)), 4, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0334 : BasePool := (.leaf ⟨((185, 7540, -3380), (7540,
    -1537, -3016), (-3380, -3016,
    -6913)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0335 : BasePool := (.node gPool6p26_pool26Part0333
    gPool6p26_pool26Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0336 : BasePool := (.leaf ⟨((-2465, -7540, -2320),
    (-3860,
    -967, 7244), (-6880,
    3244, -3233)), 4, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0337 : BasePool := (.leaf ⟨((5335, -6280, -640), (5240,
    4873, -4136), (3520, 2264,
    7127)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0338 : BasePool := (.node gPool6p26_pool26Part0336
    gPool6p26_pool26Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0339 : BasePool := (.node gPool6p26_pool26Part0335
    gPool6p26_pool26Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0340 : BasePool := (.leaf ⟨((-6535, -1436, 4852), (1660,
    -8095, -160),
    (4780, 848, 6689)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0341 : BasePool := (.leaf ⟨((-2785, -1616, 7612), (-160,
    8095, 1660), (-7780,
    412, -2759)), 4, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0342 : BasePool := (.node gPool6p26_pool26Part0340
    gPool6p26_pool26Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0343 : BasePool := (.leaf ⟨((-185, -8260, -220), (-5660,
    287, -6016), (6020,
    16, -5663)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0344 : BasePool := (.leaf ⟨((-3935, -724, 7232), (-1460,
    8135, 20), (-7120, -1268,
    -4001)), 4, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0345 : BasePool := (.node gPool6p26_pool26Part0343
    gPool6p26_pool26Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0346 : BasePool := (.node gPool6p26_pool26Part0342
    gPool6p26_pool26Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0347 : BasePool := (.node gPool6p26_pool26Part0339
    gPool6p26_pool26Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0348 : BasePool := (.node gPool6p26_pool26Part0332
    gPool6p26_pool26Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0349 : BasePool := (.leaf ⟨((-4255, 7024, -932), (5440,
    3935, 4820), (4540, 1868, -6649)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0350 : BasePool := (.leaf ⟨((505, -5956, 5708), (6940,
    -2785,
    -3520), (4460, 5008, 4831)), 4, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0351 : BasePool := (.node gPool6p26_pool26Part0349
    gPool6p26_pool26Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0352 : BasePool := (.leaf ⟨((385, 7976, 2132), (1960,
    1985,
    -7780), (-8020, 868, -1799)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0353 : BasePool := (.leaf ⟨((2815, -6964, -3448), (7540,
    3335,
    -580), (1880, -2948, 7489)), 4, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0354 : BasePool := (.node gPool6p26_pool26Part0352
    gPool6p26_pool26Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0355 : BasePool := (.node gPool6p26_pool26Part0351
    gPool6p26_pool26Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0356 : BasePool := (.leaf ⟨((2135, -7640, 2320),
    (5080, -553, -6496), (6160, 3104, 4553)), 4, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0357 : BasePool := (.leaf ⟨((1985, -6920, 4060), (-1400,
    -4417, -6844), (7900, 956, -2233)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0358 : BasePool := (.node gPool6p26_pool26Part0356
    gPool6p26_pool26Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0359 : BasePool := (.leaf ⟨((-1145, 7028, 4196),
    (-4340, 3071, -6328), (-6940, -3080, 3265)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0360 : BasePool := (.leaf ⟨((-2615, -4768, 6224),
    (6880, 1751, 4232), (-3760, 6520, 3415)), 4, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0361 : BasePool := (.node gPool6p26_pool26Part0359
    gPool6p26_pool26Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0362 : BasePool := (.node gPool6p26_pool26Part0358
    gPool6p26_pool26Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0363 : BasePool := (.node gPool6p26_pool26Part0355
    gPool6p26_pool26Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0364 : BasePool := (.leaf ⟨((-65,
    -1540, 8120), (8260, 263, 116), (-280, 8116, 1537)), 4, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0365 : BasePool := (.leaf ⟨((65, -6440,
    -5180), (-3640, -4673, 5764), (-7420, 2236, -2873)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0366 : BasePool := (.node gPool6p26_pool26Part0364
    gPool6p26_pool26Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0367 : BasePool := (.leaf ⟨((-1535,
    4760, -6580), (-4760, -5953, -3196), (-6580, 3196, 3847)), 4, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0368 : BasePool := (.leaf ⟨((4345,
    5348, -4564), (-1540, -4511, -6752), (-6860, 4400, -1375)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0369 : BasePool := (.node gPool6p26_pool26Part0367
    gPool6p26_pool26Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0370 : BasePool := (.node gPool6p26_pool26Part0366
    gPool6p26_pool26Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0371 : BasePool := (.leaf ⟨((505, 8228, 596), (-1340,
    671,
    -8128), (-8140, 400, 1375)), 4, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0372 : BasePool := (.leaf ⟨((1235, 8170, 190), (7790,
    -1235,
    2470), (2470, -190, -7885)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0373 : BasePool := (.node gPool6p26_pool26Part0371
    gPool6p26_pool26Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0374 : BasePool := (.leaf ⟨((-1827, -6786, -4350),
    (-7830,
    435, 2610), (-1914, 4698, -6525)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0375 : BasePool := (.leaf ⟨((4161, 6840, -2052), (-6840,
    3135, -3420), (-2052, 3420, 7239)), 0, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0376 : BasePool := (.node gPool6p26_pool26Part0374
    gPool6p26_pool26Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0377 : BasePool := (.node gPool6p26_pool26Part0373
    gPool6p26_pool26Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0378 : BasePool := (.node gPool6p26_pool26Part0370
    gPool6p26_pool26Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0379 : BasePool := (.node gPool6p26_pool26Part0363
    gPool6p26_pool26Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0380 : BasePool := (.node gPool6p26_pool26Part0348
    gPool6p26_pool26Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0381 : BasePool := (.node gPool6p26_pool26Part0317
    gPool6p26_pool26Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0382 : BasePool := (.leaf ⟨((4161, -6840, 2052), (6840,
    3135, -3420), (2052,
    3420, 7239)), 0, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0383 : BasePool := (.leaf ⟨((2233, -6844, -4060), (-4756,
    2233, -6380), (6380, 4060,
    -3335)), 4, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0384 : BasePool := (.node gPool6p26_pool26Part0382
    gPool6p26_pool26Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0385 : BasePool := (.leaf ⟨((6815, 4060, 2320), (-3364,
    7105, -2552), (-3248,
    1160, 7511)), 4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0386 : BasePool := (.leaf ⟨((-2465, -7540, -2320), (116,
    -2465, 7888), (-7888, 2320,
    841)), 4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0387 : BasePool := (.node gPool6p26_pool26Part0385
    gPool6p26_pool26Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0388 : BasePool := (.node gPool6p26_pool26Part0384
    gPool6p26_pool26Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0389 : BasePool := (.leaf ⟨((-4365, -630, -6990), (-6930,
    -915, 4410),
    (-1110, 8190, -45)), 0, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0390 : BasePool := (.leaf ⟨((6061, -1102, 5510), (3230,
    7315, -2090), (-4598,
    3686, 5795)), 4, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0391 : BasePool := (.node gPool6p26_pool26Part0389
    gPool6p26_pool26Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0392 : BasePool := (.leaf ⟨((-1805, -5510, 5890), (6346,
    2755, 4522), (-4978,
    5510, 3629)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0393 : BasePool := (.leaf ⟨((3325, 3610, -6650), (-266,
    7315, 3838), (7562, -1330,
    3059)), 1, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0394 : BasePool := (.node gPool6p26_pool26Part0392
    gPool6p26_pool26Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0395 : BasePool := (.node gPool6p26_pool26Part0391
    gPool6p26_pool26Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0396 : BasePool := (.node gPool6p26_pool26Part0388
    gPool6p26_pool26Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0397 : BasePool := (.leaf ⟨((-3555, -1590, 7290), (6990,
    2115,
    3870), (-2610, 7830, 435)), 0, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0398 : BasePool := (.leaf ⟨((-3555, 1590, -7290), (-6990,
    2115, 3870),
    (2610, 7830, 435)), 0, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0399 : BasePool := (.node gPool6p26_pool26Part0397
    gPool6p26_pool26Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0400 : BasePool := (.leaf ⟨((2835, 7290, -2670), (-1890,
    3405, 7290),
    (7530, -1890, 2835)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0401 : BasePool := (.leaf ⟨((-7315, -1102, 3686), (3230,
    -6061, 4598), (2090,
    5510, 5795)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0402 : BasePool := (.node gPool6p26_pool26Part0400
    gPool6p26_pool26Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0403 : BasePool := (.node gPool6p26_pool26Part0399
    gPool6p26_pool26Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0404 : BasePool := (.leaf ⟨((3325, -3610, 6650), (266,
    7315,
    3838),
    (-7562, -1330, 3059)), 4, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0405 : BasePool := (.leaf ⟨((2465, -7760, 1420), (-2320,
    -2135, -7640),
    (7540, 1880, -2815)), 4, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0406 : BasePool := (.node gPool6p26_pool26Part0404
    gPool6p26_pool26Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0407 : BasePool := (.leaf ⟨((5825, -860, 5800), (-5860,
    -575, 5800),
    (-200, -8200, -1015)), 4, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0408 : BasePool := (.leaf ⟨((5335, 5960, -2080), (6280,
    -4735, 2540), (640,
    -3220, -7585)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0409 : BasePool := (.node gPool6p26_pool26Part0407
    gPool6p26_pool26Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0410 : BasePool := (.node gPool6p26_pool26Part0406
    gPool6p26_pool26Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0411 : BasePool := (.node gPool6p26_pool26Part0403
    gPool6p26_pool26Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0412 : BasePool := (.node gPool6p26_pool26Part0396
    gPool6p26_pool26Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0413 : BasePool := (.leaf ⟨((2335, -3940, -6880),
    (-1180, -7265, 3760), (-7840, -80, -2615)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0414 : BasePool := (.leaf ⟨((1735, 5300, -6100), (7900,
    -2425, 140), (-1700, -5860, -5575)), 4, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0415 : BasePool := (.node gPool6p26_pool26Part0413
    gPool6p26_pool26Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0416 : BasePool := (.leaf ⟨((-2015, 7820, 1760),
    (-7540, -2465, 2320), (2720, -1040, 7735)), 4, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0417 : BasePool := (.leaf ⟨((3335, -6380, 4060),
    (5860, 4985, 3020), (-4780, 1660, 6535)), 4, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0418 : BasePool := (.node gPool6p26_pool26Part0416
    gPool6p26_pool26Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0419 : BasePool := (.node gPool6p26_pool26Part0415
    gPool6p26_pool26Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0420 : BasePool := (.leaf ⟨((5945,
    -5740, 140), (-4060, -4345, -5740), (4060, 4060, -5945)), 1, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0421 : BasePool := (.leaf ⟨((1975, -3200,
    7360), (3200, 7265, 2300), (-7360, 2300, 2975)), 1, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0422 : BasePool := (.node gPool6p26_pool26Part0420
    gPool6p26_pool26Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0423 : BasePool := (.leaf ⟨((3335, 6380,
    -4060), (-5860, 4985, 3020), (4780, 1660, 6535)), 1, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0424 : BasePool := (.leaf ⟨((1505, 2140, 7840),
    (4060, -7105, 1160), (7040, 3640, -2345)), 4, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0425 : BasePool := (.node gPool6p26_pool26Part0423
    gPool6p26_pool26Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0426 : BasePool := (.node gPool6p26_pool26Part0422
    gPool6p26_pool26Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0427 : BasePool := (.node gPool6p26_pool26Part0419
    gPool6p26_pool26Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0428 : BasePool := (.leaf ⟨((-3027, 270, 7686), (-5886,
    5235, -2502), (-4950, -6390, -1725)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0429 : BasePool := (.leaf ⟨((4365, -6990, -630), (1110,
    -45,
    8190), (-6930, -4410, 915)), 0, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0430 : BasePool := (.node gPool6p26_pool26Part0428
    gPool6p26_pool26Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0431 : BasePool := (.leaf ⟨((2349, -1218, -7830), (-7218,
    -3699, -1590), (-3270, 7290, -2115)), 0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0432 : BasePool := (.leaf ⟨((-3555, -7290, 1590), (-4026,
    3357, 6390), (-6282, 1974, -4995)), 0, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0433 : BasePool := (.node gPool6p26_pool26Part0431
    gPool6p26_pool26Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0434 : BasePool := (.node gPool6p26_pool26Part0430
    gPool6p26_pool26Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0435 : BasePool := (.leaf ⟨((6867, -3294, 3210), (-4350,
    -6525, 2610), (1494, -3858, -7155)), 0, 1, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0436 : BasePool := (.leaf ⟨((-867, 2610, 7794), (3006,
    7395,
    -2142), (-7650, 2610, -1725)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0437 : BasePool := (.node gPool6p26_pool26Part0435
    gPool6p26_pool26Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0438 : BasePool := (.leaf ⟨((2547, -1350, 7746), (-5046,
    -6525, 522), (6030, -4890, -2835)), 0, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0439 : BasePool := (.leaf ⟨((-4995, 1590, 6390), (-6282,
    -3555, -4026), (1974, -7290, 3357)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0440 : BasePool := (.node gPool6p26_pool26Part0438
    gPool6p26_pool26Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0441 : BasePool := (.node gPool6p26_pool26Part0437
    gPool6p26_pool26Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0442 : BasePool := (.node gPool6p26_pool26Part0434
    gPool6p26_pool26Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0443 : BasePool := (.node gPool6p26_pool26Part0427
    gPool6p26_pool26Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0444 : BasePool := (.node gPool6p26_pool26Part0412
    gPool6p26_pool26Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0445 : BasePool := (.leaf ⟨((2541, -7830, 738), (3510,
    435,
    -7470), (7038,
    2610, 3459)), 0, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0446 : BasePool := (.leaf ⟨((1677, 4410, 6786), (-3114,
    -6045, 4698), (7470, -3510,
    435)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0447 : BasePool := (.node gPool6p26_pool26Part0445
    gPool6p26_pool26Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0448 : BasePool := (.leaf ⟨((2925, 1110, 7650), (2502,
    -7875, 186), (7314, 2250,
    -3123)), 0, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0449 : BasePool := (.leaf ⟨((-1053, -8190, -354), (-2946,
    45, 7722), (-7650, 1110,
    -2925)), 0, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0450 : BasePool := (.node gPool6p26_pool26Part0448
    gPool6p26_pool26Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0451 : BasePool := (.node gPool6p26_pool26Part0447
    gPool6p26_pool26Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0452 : BasePool := (.leaf ⟨((2925, -1110, 7650), (-2502,
    -7875, -186),
    (7314, -2250, -3123)), 0, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0453 : BasePool := (.leaf ⟨((-3789, 1890, -7098), (-6510,
    2835, 4230),
    (3402, 7530, 189)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0454 : BasePool := (.node gPool6p26_pool26Part0452
    gPool6p26_pool26Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0455 : BasePool := (.leaf ⟨((3213, 7530, -1134), (7434,
    -2835, 2238),
    (1650, -1890, -7875)), 0, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0456 : BasePool := (.leaf ⟨((6045, -5310, 1890), (1422,
    -1245, -8046),
    (5454, 6210, 3)), 0, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0457 : BasePool := (.node gPool6p26_pool26Part0455
    gPool6p26_pool26Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0458 : BasePool := (.node gPool6p26_pool26Part0454
    gPool6p26_pool26Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0459 : BasePool := (.node gPool6p26_pool26Part0451
    gPool6p26_pool26Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0460 : BasePool := (.leaf ⟨((-7965, 1590, -1530), (1098,
    -2115, -7914), (-1914, -7830, 1827)), 0, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0461 : BasePool := (.leaf ⟨((3123, 186, -7650), (2250,
    7875,
    1110), (7314, -2502, 2925)), 0, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0462 : BasePool := (.node gPool6p26_pool26Part0460
    gPool6p26_pool26Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0463 : BasePool := (.leaf ⟨((-1245, 6210, 5310), (-8046,
    3,
    -1890), (-1422, -5454, 6045)), 0, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0464 : BasePool := (.leaf ⟨((2205, -4590, 6510), (-1806,
    -6867,
    -4230), (7758, -294, -2835)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0465 : BasePool := (.node gPool6p26_pool26Part0463
    gPool6p26_pool26Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0466 : BasePool := (.node gPool6p26_pool26Part0462
    gPool6p26_pool26Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0467 : BasePool := (.leaf ⟨((45, 8190, 1110),
    (-2946, 1053, -7650), (-7722, -354, 2925)), 0, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0468 : BasePool := (.leaf ⟨((4365, -6990, 630), (-6210,
    -3501, 4182), (-3270, -2682, -7101)), 0, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0469 : BasePool := (.node gPool6p26_pool26Part0467
    gPool6p26_pool26Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0470 : BasePool := (.leaf ⟨((7155, -3858, -1494),
    (2610, 6525, -4350), (3210, 3294, 6867)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0471 : BasePool := (.leaf ⟨((1245, 1422, -8046), (5310,
    6045, 1890), (6210, -5454, -3)), 0, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0472 : BasePool := (.node gPool6p26_pool26Part0470
    gPool6p26_pool26Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0473 : BasePool := (.node gPool6p26_pool26Part0469
    gPool6p26_pool26Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0474 : BasePool := (.node gPool6p26_pool26Part0466
    gPool6p26_pool26Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0475 : BasePool := (.node gPool6p26_pool26Part0459
    gPool6p26_pool26Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0476 : BasePool := (.leaf ⟨((-3555, -6282, 4026), (1590,
    -4995, -6390), (7290, -1974, 3357)), 0, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0477 : BasePool := (.leaf ⟨((-4609, -6712, -1420), (5720,
    -2815, -5260), (3788, -3916, 6215)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0478 : BasePool := (.node gPool6p26_pool26Part0476
    gPool6p26_pool26Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0479 : BasePool := (.leaf ⟨((1823, -5536, -5860), (7664,
    -673, 3020), (-2500, -6100, 4985)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0480 : BasePool := (.leaf ⟨((-6047, -4196, 3760), (3196,
    -7097, -2780), (4640, -580, 6815)), 1, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0481 : BasePool := (.node gPool6p26_pool26Part0479
    gPool6p26_pool26Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0482 : BasePool := (.node gPool6p26_pool26Part0478
    gPool6p26_pool26Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0483 : BasePool := (.leaf ⟨((1735, 580, -8060), (7108,
    -4031, 1240), (-3844, -7192, -1345)), 1, 1,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0484 : BasePool := (.leaf ⟨((6215, -5380, 860), (-4292,
    -4031, 5800), (-3356, -4808, -5825)), 1, 1, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0485 : BasePool := (.node gPool6p26_pool26Part0483
    gPool6p26_pool26Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0486 : BasePool := (.leaf ⟨((71, 2180, -7972), (2428,
    7615,
    2104), (7900, -2360, -575)), 1, 2, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0487 : BasePool := (.leaf ⟨((1193, 8120, -976), (-200,
    1015,
    8200), (8176, -1160, 343)), 1, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0488 : BasePool := (.node gPool6p26_pool26Part0486
    gPool6p26_pool26Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0489 : BasePool := (.node gPool6p26_pool26Part0485
    gPool6p26_pool26Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0490 : BasePool := (.node gPool6p26_pool26Part0482
    gPool6p26_pool26Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0491 : BasePool := (.leaf ⟨((-7111, -3100, 2852), (2852,
    575, 7736), (-3100, 7640, 575)), 1,
    2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0492 : BasePool := (.leaf ⟨((-5953, -580, -5704), (5060,
    3335, -5620), (2696, -7540, -2047)), 1, 2,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0493 : BasePool := (.node gPool6p26_pool26Part0491
    gPool6p26_pool26Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0494 : BasePool := (.leaf ⟨((1799, -4540, 6668), (7868,
    2495, -424), (-1780, 6440, 4865)), 1, 3,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0495 : BasePool := (.leaf ⟨((-3455, -4460, 6040), (-7316,
    505, -3812), (1688, -6940, -4159)), 1, 3, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0496 : BasePool := (.node gPool6p26_pool26Part0494
    gPool6p26_pool26Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0497 : BasePool := (.node gPool6p26_pool26Part0493
    gPool6p26_pool26Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0498 : BasePool := (.leaf ⟨((-6601, -4960, 368), (-1568,
    1495, -7976), (4720, -6440,
    -2135)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0499 : BasePool := (.leaf ⟨((-4295, 7060, -140), (-364,
    -385, -8248), (-7052, -4280,
    511)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0500 : BasePool := (.node gPool6p26_pool26Part0498
    gPool6p26_pool26Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0501 : BasePool := (.leaf ⟨((3385, 7420, -1340), (-4508,
    3169, 6160), (6044, -1792,
    5345)), 1, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0502 : BasePool := (.leaf ⟨((-4105, 440, 7160), (-7048,
    1289, -4120), (-1336, -8152,
    -265)), 1, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0503 : BasePool := (.node gPool6p26_pool26Part0501
    gPool6p26_pool26Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0504 : BasePool := (.node gPool6p26_pool26Part0500
    gPool6p26_pool26Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0505 : BasePool := (.node gPool6p26_pool26Part0497
    gPool6p26_pool26Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0506 : BasePool := (.node gPool6p26_pool26Part0490
    gPool6p26_pool26Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0507 : BasePool := (.node gPool6p26_pool26Part0475
    gPool6p26_pool26Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0508 : BasePool := (.node gPool6p26_pool26Part0444
    gPool6p26_pool26Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0509 : BasePool := (.node gPool6p26_pool26Part0381
    gPool6p26_pool26Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26Part0510 : BasePool := (.node gPool6p26_pool26Part0254
    gPool6p26_pool26Part0509)

/-- Generated certificate root. -/
noncomputable def pool26 : BasePool := gPool6p26_pool26Part0510

theorem pool26_ok : poolValid 19 29 dirs19 dirs29 pool26 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
