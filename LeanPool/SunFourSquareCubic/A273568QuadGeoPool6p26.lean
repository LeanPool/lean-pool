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
noncomputable abbrev gPool6p26_pool26_part_0000 : BasePool := (.leaf ⟨((-531, -6642, -4890), (-3858,
    -4131, 6030), (-7290, 2670, -2835)), 0, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0001 : BasePool := (.leaf ⟨((-3267, 3906, -6510), (-6510,
    2205, 4590), (3906, 6942, 2205)), 0, 4, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0002 : BasePool := (.node gPool6p26_pool26_part_0000
    gPool6p26_pool26_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0003 : BasePool := (.leaf ⟨((5715, 2730, -5310), (5706,
    -333, 5970), (1758, -7794, -2115)), 0, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0004 : BasePool := (.leaf ⟨((-7101, -4182, -630), (2682,
    -3501, -6990), (3270, -6210, 4365)), 0, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0005 : BasePool := (.node gPool6p26_pool26_part_0003
    gPool6p26_pool26_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0006 : BasePool := (.node gPool6p26_pool26_part_0002
    gPool6p26_pool26_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0007 : BasePool := (.leaf ⟨((6003, -354,
    -5670), (-2610, 7155, -3210), (5046, 4122, 5085)), 0, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0008 : BasePool := (.leaf ⟨((915, -8190, 630),
    (-8190, -861, 702), (-630, -702, -8211)), 0, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0009 : BasePool := (.node gPool6p26_pool26_part_0007
    gPool6p26_pool26_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0010 : BasePool := (.leaf ⟨((-45, 7218, -4026),
    (-6990, 2115, 3870), (4410, 3426, 6093)), 0, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0011 : BasePool := (.leaf ⟨((7155, 3858, 1494), (-2610,
    6525, -4350), (-3210, 3294, 6867)), 0, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0012 : BasePool := (.node gPool6p26_pool26_part_0010
    gPool6p26_pool26_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0013 : BasePool := (.node gPool6p26_pool26_part_0009
    gPool6p26_pool26_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0014 : BasePool := (.node gPool6p26_pool26_part_0006
    gPool6p26_pool26_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0015 : BasePool := (.leaf ⟨((4365,
    6990, -630), (6210, -3501, 4182), (3270, -2682, -7101)), 0, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0016 : BasePool := (.leaf ⟨((-3885,
    -1782, 7074), (-7290, 1245, -3690), (-270, -7974, -2157)), 0, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0017 : BasePool := (.node gPool6p26_pool26_part_0015
    gPool6p26_pool26_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0018 : BasePool := (.leaf ⟨((45, 7722, 2946), (-1110,
    2925,
    -7650), (-8190, -354, 1053)), 0, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0019 : BasePool := (.leaf ⟨((5235,
    6390, 270), (-4950, 4269, -5058), (-4050, 3042, 6531)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0020 : BasePool := (.node gPool6p26_pool26_part_0018
    gPool6p26_pool26_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0021 : BasePool := (.node gPool6p26_pool26_part_0017
    gPool6p26_pool26_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0022 : BasePool := (.leaf ⟨((-435, 4698, -6786), (3510,
    -6045, -4410), (-7470, -3114, -1677)), 0, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0023 : BasePool := (.leaf ⟨((-6435, -1890, 4830), (4830,
    621, 6678), (-1890, 8022, 621)), 0, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0024 : BasePool := (.node gPool6p26_pool26_part_0022
    gPool6p26_pool26_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0025 : BasePool := (.leaf ⟨((2115, -7914, 1098), (-7830,
    -1827, 1914), (-1590, -1530, -7965)), 0, 5, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0026 : BasePool := (.leaf ⟨((-2115, -5310, 5970), (-6990,
    4221, 1278), (-3870, -4722, -5571)), 0, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0027 : BasePool := (.node gPool6p26_pool26_part_0025
    gPool6p26_pool26_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0028 : BasePool := (.node gPool6p26_pool26_part_0024
    gPool6p26_pool26_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0029 : BasePool := (.node gPool6p26_pool26_part_0021
    gPool6p26_pool26_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0030 : BasePool := (.node gPool6p26_pool26_part_0014
    gPool6p26_pool26_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0031 : BasePool := (.leaf ⟨((-2835, -3006, 7158), (-2670,
    7533, 2106), (-7290, -1590,
    -3555)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0032 : BasePool := (.leaf ⟨((5235, -6210, 1530), (4050,
    4749, 5418), (-4950, -2682,
    6051)), 0, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0033 : BasePool := (.node gPool6p26_pool26_part_0031
    gPool6p26_pool26_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0034 : BasePool := (.leaf ⟨((-5715, -90, 5970), (-2730,
    7389, -2502), (-5310,
    -3702, -5139)), 0, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0035 : BasePool := (.leaf ⟨((1245, -1422, 8046), (-5310,
    6045, 1890), (-6210,
    -5454, -3)), 0, 6, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0036 : BasePool := (.node gPool6p26_pool26_part_0034
    gPool6p26_pool26_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0037 : BasePool := (.node gPool6p26_pool26_part_0033
    gPool6p26_pool26_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0038 : BasePool := (.leaf ⟨((2835, 7434, 2238), (7530,
    -3213, 1134),
    (1890, 1650, -7875)), 0, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0039 : BasePool := (.leaf ⟨((5235, 2502, -5886), (-6390,
    1725, -4950), (-270,
    7686, 3027)), 0, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0040 : BasePool := (.node gPool6p26_pool26_part_0038
    gPool6p26_pool26_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0041 : BasePool := (.leaf ⟨((45, -7722, 2946), (1110,
    2925,
    7650), (-8190,
    354, 1053)), 0, 6, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0042 : BasePool := (.leaf ⟨((-4537, -1516, 6740), (-1684,
    8063, 680), (-6700, -1000,
    -4735)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0043 : BasePool := (.node gPool6p26_pool26_part_0041
    gPool6p26_pool26_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0044 : BasePool := (.node gPool6p26_pool26_part_0040
    gPool6p26_pool26_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0045 : BasePool := (.node gPool6p26_pool26_part_0037
    gPool6p26_pool26_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0046 : BasePool := (.leaf ⟨((3713, 3884, -6280), (7316,
    -2887,
    2540), (-1000, -6700, -4735)), 1, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0047 : BasePool := (.leaf ⟨((5129, -6328, 1400), (1400,
    2825, 7640),
    (-6328, -4504, 2825)), 1, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0048 : BasePool := (.node gPool6p26_pool26_part_0046
    gPool6p26_pool26_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0049 : BasePool := (.leaf ⟨((-5063, -5684, 3220), (-5516,
    1537,
    -5960), (3500, -5800, -4735)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0050 : BasePool := (.leaf ⟨((4553, -6496, -2320), (3104,
    -553, 7640),
    (-6160, -5080, 2135)), 1, 1, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0051 : BasePool := (.node gPool6p26_pool26_part_0049
    gPool6p26_pool26_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0052 : BasePool := (.node gPool6p26_pool26_part_0048
    gPool6p26_pool26_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0053 : BasePool := (.leaf ⟨((4183, 4144, 5800), (-3056,
    -5033, 5800), (6440, -5080, -1015)), 1, 1, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0054 : BasePool := (.leaf ⟨((3415, 6520, 3760), (-4232,
    -1751,
    6880), (6224, -4768, 2615)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0055 : BasePool := (.node gPool6p26_pool26_part_0053
    gPool6p26_pool26_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0056 : BasePool := (.leaf ⟨((-127, -8236, 680), (-7636,
    377,
    3140), (-3160, -580, -7615)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0057 : BasePool := (.leaf ⟨((-3199, 4568, -6100), (6680,
    4865, 140),
    (3668, -4876, -5575)), 1, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0058 : BasePool := (.node gPool6p26_pool26_part_0056
    gPool6p26_pool26_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0059 : BasePool := (.node gPool6p26_pool26_part_0055
    gPool6p26_pool26_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0060 : BasePool := (.node gPool6p26_pool26_part_0052
    gPool6p26_pool26_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0061 : BasePool := (.node gPool6p26_pool26_part_0045
    gPool6p26_pool26_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0062 : BasePool := (.node gPool6p26_pool26_part_0030
    gPool6p26_pool26_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0063 : BasePool := (.leaf ⟨((4831,
    -4460, 5008), (5708, -505, -5956), (3520, 6940, 2785)), 1, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0064 : BasePool := (.leaf ⟨((-319, 6920,
    4508), (7192, -1985, 3556), (4060, 4060, -5945)), 1, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0065 : BasePool := (.node gPool6p26_pool26_part_0063
    gPool6p26_pool26_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0066 : BasePool := (.leaf ⟨((-3335,
    -1460, 7420), (-5684, -4865, -3512), (4988, -6520, 959)), 1, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0067 : BasePool := (.leaf ⟨((5303, 6320,
    -496), (3760, -2615, 6880), (5104, -4640, -4553)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0068 : BasePool := (.node gPool6p26_pool26_part_0066
    gPool6p26_pool26_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0069 : BasePool := (.node gPool6p26_pool26_part_0065
    gPool6p26_pool26_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0070 : BasePool := (.leaf ⟨((-2311, -7900, -748), (4252,
    -575, -7064), (6700, -2360, 4225)), 1, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0071 : BasePool := (.leaf ⟨((4001, -7060, 1568), (-6668,
    -4295, -2324), (2800, -140, -7775)), 1, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0072 : BasePool := (.node gPool6p26_pool26_part_0070
    gPool6p26_pool26_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0073 : BasePool := (.leaf ⟨((-4897, 6380, 1904), (-1460,
    -3335, 7420), (6496, 4060, 3103)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0074 : BasePool := (.leaf ⟨((4159, 6940, -1688), (3812,
    -505, 7316), (6040, -4460, -3455)), 1, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0075 : BasePool := (.node gPool6p26_pool26_part_0073
    gPool6p26_pool26_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0076 : BasePool := (.node gPool6p26_pool26_part_0072
    gPool6p26_pool26_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0077 : BasePool := (.node gPool6p26_pool26_part_0069
    gPool6p26_pool26_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0078 : BasePool := (.leaf ⟨((-647, 6700, -4796), (7820,
    2015, 1760), (2596, -4400, -6497)), 1, 2,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0079 : BasePool := (.leaf ⟨((-991, -3520, 7412), (7888,
    -2465, -116), (2260, 7060, 3655)), 1, 2, 14,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0080 : BasePool := (.node gPool6p26_pool26_part_0078
    gPool6p26_pool26_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0081 : BasePool := (.leaf ⟨((-3199, 6680, 3668), (-4568,
    -4865, 4876), (6100, -140, 5575)), 1, 2, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0082 : BasePool := (.leaf ⟨((-6199, -3760, 3968), (-4432,
    -55, -6976), (3200, -7360, -1975)), 1, 2, 19,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0083 : BasePool := (.node gPool6p26_pool26_part_0081
    gPool6p26_pool26_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0084 : BasePool := (.node gPool6p26_pool26_part_0080
    gPool6p26_pool26_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0085 : BasePool := (.leaf ⟨((-577, 8060, 1736), (-8060,
    -185, -1820), (-1736, -1820, 7873)),
    1, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0086 : BasePool := (.leaf ⟨((223, -7760, 2836), (-4640,
    -2465, -6380), (6836, -1420, -4423)), 1, 3,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0087 : BasePool := (.node gPool6p26_pool26_part_0085
    gPool6p26_pool26_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0088 : BasePool := (.leaf ⟨((-5975, -2360, 5200), (-1336,
    7895, 2048), (-5552, 640, -6089)), 1,
    3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0089 : BasePool := (.leaf ⟨((1375, 8140, 400), (7636,
    -1145,
    -2948), (-2848, 860, -7711)), 1, 3, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0090 : BasePool := (.node gPool6p26_pool26_part_0088
    gPool6p26_pool26_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0091 : BasePool := (.node gPool6p26_pool26_part_0087
    gPool6p26_pool26_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0092 : BasePool := (.node gPool6p26_pool26_part_0084
    gPool6p26_pool26_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0093 : BasePool := (.node gPool6p26_pool26_part_0077
    gPool6p26_pool26_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0094 : BasePool := (.leaf ⟨((-6847, -4540, -904), (2500,
    -4985, 6100),
    (-3896, 4780, 5503)), 1, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0095 : BasePool := (.leaf ⟨((-4705, -5860, 3440), (6404,
    -2425, 4628),
    (-2272, 5300, 5921)), 1, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0096 : BasePool := (.node gPool6p26_pool26_part_0094
    gPool6p26_pool26_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0097 : BasePool := (.leaf ⟨((-2551, 6968, -3640), (-3640,
    2345,
    7040), (6968, 3776, 2345)), 1, 4, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0098 : BasePool := (.leaf ⟨((-1975, 8000, -640), (-5312,
    -809, 6280),
    (6016, 1912, 5335)), 1, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0099 : BasePool := (.node gPool6p26_pool26_part_0097
    gPool6p26_pool26_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0100 : BasePool := (.node gPool6p26_pool26_part_0096
    gPool6p26_pool26_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0101 : BasePool := (.leaf ⟨((1697, -6496, 4820), (-7504,
    -3103, -1540), (3020, -4060, -6535)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0102 : BasePool := (.leaf ⟨((4417, 2044, -6680), (-3644,
    7417,
    -140), (5960, 3020, 4865)), 1, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0103 : BasePool := (.node gPool6p26_pool26_part_0101
    gPool6p26_pool26_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0104 : BasePool := (.leaf ⟨((4777, 6664, -1040), (-6136,
    4823,
    2720), (2800, -800, 7735)), 1, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0105 : BasePool := (.leaf ⟨((-2759, 7612, 1660), (7780,
    2785, 160),
    (-412, 1616, -8095)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0106 : BasePool := (.node gPool6p26_pool26_part_0104
    gPool6p26_pool26_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0107 : BasePool := (.node gPool6p26_pool26_part_0103
    gPool6p26_pool26_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0108 : BasePool := (.node gPool6p26_pool26_part_0100
    gPool6p26_pool26_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0109 : BasePool := (.leaf ⟨((-7585, -3220, -640),
    (-3188, 7609, -500), (784, -212, -8225)), 1, 4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0110 : BasePool := (.leaf ⟨((-641, -5912, 5740), (-8200,
    1025, 140), (-812, -5684, -5945)), 1, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0111 : BasePool := (.node gPool6p26_pool26_part_0109
    gPool6p26_pool26_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0112 : BasePool := (.leaf ⟨((-6239, -3248, -4340),
    (4480, -6815, -1340), (-3052, -3364, 6905)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0113 : BasePool := (.leaf ⟨((4417, 6844, -1400), (956,
    -2233, -7900), (-6920, 4060, -1985)), 1, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0114 : BasePool := (.node gPool6p26_pool26_part_0112
    gPool6p26_pool26_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0115 : BasePool := (.node gPool6p26_pool26_part_0111
    gPool6p26_pool26_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0116 : BasePool := (.leaf ⟨((-7127, -2264,
    3520), (-4136, 4873, -5240), (-640, -6280, -5335)), 1, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0117 : BasePool := (.leaf ⟨((8033, 1856, -580),
    (1744, -7967, -1340), (-860, 1180, -8135)), 1, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0118 : BasePool := (.node gPool6p26_pool26_part_0116
    gPool6p26_pool26_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0119 : BasePool := (.leaf ⟨((-2687, 7816,
    -20), (6184, 2113, -5060), (-4780, -1660, -6535)), 1, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0120 : BasePool := (.leaf ⟨((-4735, -3220,
    5960), (-6548, 4039, -3020), (-1736, -6452, -4865)), 1, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0121 : BasePool := (.node gPool6p26_pool26_part_0119
    gPool6p26_pool26_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0122 : BasePool := (.node gPool6p26_pool26_part_0118
    gPool6p26_pool26_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0123 : BasePool := (.node gPool6p26_pool26_part_0115
    gPool6p26_pool26_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0124 : BasePool := (.node gPool6p26_pool26_part_0108
    gPool6p26_pool26_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0125 : BasePool := (.node gPool6p26_pool26_part_0093
    gPool6p26_pool26_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0126 : BasePool := (.node gPool6p26_pool26_part_0062
    gPool6p26_pool26_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0127 : BasePool := (.leaf ⟨((55, -8144, 1408), (8240,
    -55,
    -640), (640, 1408, 8119)), 1, 5,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0128 : BasePool := (.leaf ⟨((2785, 5860, -5120), (-4540,
    -3193, -6124), (-6320, 4876, 2143)), 1, 5, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0129 : BasePool := (.node gPool6p26_pool26_part_0127
    gPool6p26_pool26_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0130 : BasePool := (.leaf ⟨((-1735, -580, 8060), (-1700,
    -8033, -944), (7900, -1856, 1567)), 1, 5,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0131 : BasePool := (.leaf ⟨((4985, -6556, 692), (4540,
    2785,
    -6320), (4780, 4192, 5281)), 1, 5, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0132 : BasePool := (.node gPool6p26_pool26_part_0130
    gPool6p26_pool26_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0133 : BasePool := (.node gPool6p26_pool26_part_0129
    gPool6p26_pool26_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0134 : BasePool := (.leaf ⟨((-6335, 5308, -56), (-2180,
    -2681, -7508), (-4840, -5740,
    3455)), 1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0135 : BasePool := (.leaf ⟨((-385, 3080, -7660), (-5240,
    -6017, -2156), (-6380, 4756,
    2233)), 1, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0136 : BasePool := (.node gPool6p26_pool26_part_0134
    gPool6p26_pool26_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0137 : BasePool := (.leaf ⟨((7735, 2320, -1760), (-2800,
    4553, -6304), (-800,
    6496, 5047)), 1, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0138 : BasePool := (.leaf ⟨((2335, 3760, -6980), (-6880,
    4577, 164), (3940, 5764,
    4423)), 1, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0139 : BasePool := (.node gPool6p26_pool26_part_0137
    gPool6p26_pool26_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0140 : BasePool := (.node gPool6p26_pool26_part_0136
    gPool6p26_pool26_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0141 : BasePool := (.node gPool6p26_pool26_part_0133
    gPool6p26_pool26_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0142 : BasePool := (.leaf ⟨((4025, -6748, 2564), (-6500,
    -2111,
    4648), (-3140, -4280, -6335)), 1, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0143 : BasePool := (.leaf ⟨((2785, -5120, 5860), (-6320,
    2143,
    4876), (-4540, -6124, -3193)), 1, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0144 : BasePool := (.node gPool6p26_pool26_part_0142
    gPool6p26_pool26_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0145 : BasePool := (.leaf ⟨((-2425, 7868, -724), (-7900,
    -2401, 368), (140, 800, 8225)), 1, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0146 : BasePool := (.leaf ⟨((575, -5608, 6044), (-5800,
    4031,
    4292), (-5860, -4540, -3655)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0147 : BasePool := (.node gPool6p26_pool26_part_0145
    gPool6p26_pool26_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0148 : BasePool := (.node gPool6p26_pool26_part_0144
    gPool6p26_pool26_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0149 : BasePool := (.leaf ⟨((3415, 2320, -7160),
    (3760, -7337, -584), (-6520, -3016, -4087)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0150 : BasePool := (.leaf ⟨((3265, 5800, 4900),
    (-3080, 5887, -4916), (-6940, 116, 4487)), 1, 6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0151 : BasePool := (.node gPool6p26_pool26_part_0149
    gPool6p26_pool26_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0152 : BasePool := (.leaf ⟨((-1145, -7028,
    -4196), (4340, 3071, -6328), (6940, -3080, 3265)), 1, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0153 : BasePool := (.leaf ⟨((4865, -6220,
    -2440), (4340, 647, 7004), (-5080, -5404, 3647)), 1, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0154 : BasePool := (.node gPool6p26_pool26_part_0152
    gPool6p26_pool26_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0155 : BasePool := (.node gPool6p26_pool26_part_0151
    gPool6p26_pool26_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0156 : BasePool := (.node gPool6p26_pool26_part_0148
    gPool6p26_pool26_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0157 : BasePool := (.node gPool6p26_pool26_part_0141
    gPool6p26_pool26_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0158 : BasePool := (.leaf ⟨((3487, 5216, -5380), (-7216,
    3937, -860), (2020, 5060, 6215)), 4, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0159 : BasePool := (.leaf ⟨((-2233, -7844, -1340), (6844,
    -1183, -4480), (4060, -2320, 6815)), 4, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0160 : BasePool := (.node gPool6p26_pool26_part_0158
    gPool6p26_pool26_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0161 : BasePool := (.leaf ⟨((4105, -3160, 6440), (5992,
    -2569, -5080), (3944, 7192, 1015)), 4, 1, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0162 : BasePool := (.leaf ⟨((-2345, 7040, -3640), (-5632,
    -4151, -4400), (-5576, 1232, 5975)), 4, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0163 : BasePool := (.node gPool6p26_pool26_part_0161
    gPool6p26_pool26_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0164 : BasePool := (.node gPool6p26_pool26_part_0160
    gPool6p26_pool26_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0165 : BasePool := (.leaf ⟨((4159, 3812, -6040), (-6940,
    505, -4460), (-1688, 7316, 3455)), 4, 1,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0166 : BasePool := (.leaf ⟨((-3593, 6776, 3080), (6776,
    4393, -1760), (-3080, 1760, -7465)), 4, 1, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0167 : BasePool := (.node gPool6p26_pool26_part_0165
    gPool6p26_pool26_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0168 : BasePool := (.leaf ⟨((-5767, 844, 5860), (-5044,
    3583, -5480), (-3100, -7400, -1985)), 4, 1,
    9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0169 : BasePool := (.leaf ⟨((3385, -7420, 1340), (4508,
    3169, 6160), (-6044, -1792, 5345)), 4, 1, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0170 : BasePool := (.node gPool6p26_pool26_part_0168
    gPool6p26_pool26_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0171 : BasePool := (.node gPool6p26_pool26_part_0167
    gPool6p26_pool26_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0172 : BasePool := (.node gPool6p26_pool26_part_0164
    gPool6p26_pool26_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0173 : BasePool := (.leaf ⟨((-6983, -844, 4340), (-2156,
    -6433, -4720), (3860,
    -5120, 5215)), 4, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0174 : BasePool := (.leaf ⟨((-4031, 4292, -5800), (-4540,
    3655, 5860), (5608, 6044,
    575)), 4, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0175 : BasePool := (.node gPool6p26_pool26_part_0173
    gPool6p26_pool26_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0176 : BasePool := (.leaf ⟨((-3455, 4460, -6040), (-428,
    6521, 5060), (7496, 2428,
    -2495)), 4, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0177 : BasePool := (.leaf ⟨((-5191, -4988, 4060), (-5180,
    6335, 1160), (-3812, -1816,
    -7105)), 4, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0178 : BasePool := (.node gPool6p26_pool26_part_0176
    gPool6p26_pool26_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0179 : BasePool := (.node gPool6p26_pool26_part_0175
    gPool6p26_pool26_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0180 : BasePool := (.leaf ⟨((-5951, -5368, -2020), (5240,
    -3905, -5060),
    (2332, -4924, 6215)), 4, 1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0181 : BasePool := (.leaf ⟨((-671, -8128, 1340), (-400,
    1375, 8140), (-8228,
    596, -505)), 4, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0182 : BasePool := (.node gPool6p26_pool26_part_0180
    gPool6p26_pool26_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0183 : BasePool := (.leaf ⟨((-5545, 6040, -1040), (5912,
    5641, 1240), (1616,
    88, -8105)), 4, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0184 : BasePool := (.leaf ⟨((-1567, -7556, -2960), (7844,
    -2183, 1420), (-2080,
    -2540, 7585)), 4, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0185 : BasePool := (.node gPool6p26_pool26_part_0183
    gPool6p26_pool26_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0186 : BasePool := (.node gPool6p26_pool26_part_0182
    gPool6p26_pool26_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0187 : BasePool := (.node gPool6p26_pool26_part_0179
    gPool6p26_pool26_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0188 : BasePool := (.node gPool6p26_pool26_part_0172
    gPool6p26_pool26_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0189 : BasePool := (.node gPool6p26_pool26_part_0157
    gPool6p26_pool26_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0190 : BasePool := (.leaf ⟨((6905, 3940,
    2260), (3548, -2111, -7160), (-2836, 6952, -3455)), 4, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0191 : BasePool := (.leaf ⟨((-4537, 5884,
    -3620), (6884, 3487, -2960), (-580, -4640, -6815)), 4, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0192 : BasePool := (.node gPool6p26_pool26_part_0190
    gPool6p26_pool26_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0193 : BasePool := (.leaf ⟨((1865,
    7120, 3760), (7888, -841, -2320), (-1616, 4112, -6985)), 4, 1, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0194 : BasePool := (.leaf ⟨((-2233, 4756,
    -6380), (7756, 2783, -640), (1780, -6160, -5215)), 4, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0195 : BasePool := (.node gPool6p26_pool26_part_0193
    gPool6p26_pool26_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0196 : BasePool := (.node gPool6p26_pool26_part_0192
    gPool6p26_pool26_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0197 : BasePool := (.leaf ⟨((-185, 6020, 5660), (-7868,
    1601, -1960), (-2524, -5432, 5695)), 4, 1, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0198 : BasePool := (.leaf ⟨((3455, 6040, -4460), (1688,
    4159, 6940), (7316, -3812, 505)), 4, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0199 : BasePool := (.node gPool6p26_pool26_part_0197
    gPool6p26_pool26_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0200 : BasePool := (.leaf ⟨((545, -7340, 3760), (6796,
    -1735, -4372), (4672, 3380, 5921)), 4, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0201 : BasePool := (.leaf ⟨((5047,
    1760, -6304), (800, 7735, 2800), (6496, -2320, 4553)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0202 : BasePool := (.node gPool6p26_pool26_part_0200
    gPool6p26_pool26_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0203 : BasePool := (.node gPool6p26_pool26_part_0199
    gPool6p26_pool26_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0204 : BasePool := (.node gPool6p26_pool26_part_0196
    gPool6p26_pool26_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0205 : BasePool := (.leaf ⟨((-2695, 7660, 1540), (3244,
    -385, 7592), (7108, 3080, -2881)), 4, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0206 : BasePool := (.leaf ⟨((2401, -7900, 368), (7868,
    2425,
    724), (-800, 140, 8225)), 4, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0207 : BasePool := (.node gPool6p26_pool26_part_0205
    gPool6p26_pool26_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0208 : BasePool := (.leaf ⟨((1799, 4540, -6668), (-7868,
    2495, -424), (1780, 6440, 4865)), 4, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0209 : BasePool := (.leaf ⟨((1375, -8140, -400), (-7636,
    -1145, -2948), (2848, 860, -7711)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0210 : BasePool := (.node gPool6p26_pool26_part_0208
    gPool6p26_pool26_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0211 : BasePool := (.node gPool6p26_pool26_part_0207
    gPool6p26_pool26_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0212 : BasePool := (.leaf ⟨((-2759, -7780, -412), (-7612,
    2785, -1616), (1660, -160, -8095)), 4, 2, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0213 : BasePool := (.leaf ⟨((-7417, -3020, 2044), (140,
    -4865, -6680), (3644, -5960, 4417)), 4, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0214 : BasePool := (.node gPool6p26_pool26_part_0212
    gPool6p26_pool26_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0215 : BasePool := (.leaf ⟨((1079, 5440, -6128), (-8128,
    1495, -104), (1040, 6040, 5545)), 4, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0216 : BasePool := (.leaf ⟨((7039, 3500, 2552), (2348,
    -7175, 3364), (3640, -2140, -7105)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0217 : BasePool := (.node gPool6p26_pool26_part_0215
    gPool6p26_pool26_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0218 : BasePool := (.node gPool6p26_pool26_part_0214
    gPool6p26_pool26_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0219 : BasePool := (.node gPool6p26_pool26_part_0211
    gPool6p26_pool26_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0220 : BasePool := (.node gPool6p26_pool26_part_0204
    gPool6p26_pool26_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0221 : BasePool := (.leaf ⟨((3713, 1000, -7316), (-6280,
    4735, -2540), (3884, 6700,
    2887)), 4, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0222 : BasePool := (.leaf ⟨((-4417, -6920, -956), (-1400,
    1985, -7900), (6844, -4060,
    -2233)), 4, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0223 : BasePool := (.node gPool6p26_pool26_part_0221
    gPool6p26_pool26_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0224 : BasePool := (.leaf ⟨((-4511, -1540, 6752), (-5348,
    -4345, -4564), (4400,
    -6860, 1375)), 4, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0225 : BasePool := (.leaf ⟨((3655, -7060, -2260), (-116,
    2465, -7888), (7412, 3520,
    991)), 4, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0226 : BasePool := (.node gPool6p26_pool26_part_0224
    gPool6p26_pool26_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0227 : BasePool := (.node gPool6p26_pool26_part_0223
    gPool6p26_pool26_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0228 : BasePool := (.leaf ⟨((3455, 5740, 4840), (-2156,
    -4345, 6692),
    (7192, -4060, -319)), 4, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0229 : BasePool := (.leaf ⟨((-5887, -3080, -4916), (5800,
    -3265, -4900),
    (-116, -6940, 4487)), 4, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0230 : BasePool := (.node gPool6p26_pool26_part_0228
    gPool6p26_pool26_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0231 : BasePool := (.leaf ⟨((-4985, -4540, -4780), (6556,
    -2785,
    -4192), (692, -6320, 5281)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0232 : BasePool := (.leaf ⟨((3319, 7400, 1592), (7192,
    -3625, 1856),
    (2360, 640, -7895)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0233 : BasePool := (.node gPool6p26_pool26_part_0231
    gPool6p26_pool26_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0234 : BasePool := (.node gPool6p26_pool26_part_0230
    gPool6p26_pool26_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0235 : BasePool := (.node gPool6p26_pool26_part_0227
    gPool6p26_pool26_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0236 : BasePool := (.leaf ⟨((-4295, -7060, 140),
    (364, -385, -8248), (7052, -4280, 511)), 4, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0237 : BasePool := (.leaf ⟨((4609, 6860, -88), (6412,
    -4345, -2884), (-2440, 1540, -7745)), 4, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0238 : BasePool := (.node gPool6p26_pool26_part_0236
    gPool6p26_pool26_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0239 : BasePool := (.leaf ⟨((7337, 2320, 3016),
    (400, -6985, 4400), (3784, -3760, -6313)), 4, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0240 : BasePool := (.leaf ⟨((-503, 5960, -5704), (8200,
    -265, -1000), (-904, -5720, -5897)), 4, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0241 : BasePool := (.node gPool6p26_pool26_part_0239
    gPool6p26_pool26_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0242 : BasePool := (.node gPool6p26_pool26_part_0238
    gPool6p26_pool26_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0243 : BasePool := (.leaf ⟨((2111, -4280,
    6748), (-4648, -6335, -2564), (6500, -3140, -4025)), 4, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0244 : BasePool := (.leaf ⟨((7225, 3140,
    -2500), (-3196, 7615, 328), (2428, 680, 7871)), 4, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0245 : BasePool := (.node gPool6p26_pool26_part_0243
    gPool6p26_pool26_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0246 : BasePool := (.leaf ⟨((-5063, -3220,
    5684), (3500, 4735, 5800), (-5516, 5960, -1537)), 4, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0247 : BasePool := (.leaf ⟨((-2617, -7820, 556),
    (-6380, 2465, 4640), (-4556, 1040, -6817)), 4, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0248 : BasePool := (.node gPool6p26_pool26_part_0246
    gPool6p26_pool26_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0249 : BasePool := (.node gPool6p26_pool26_part_0245
    gPool6p26_pool26_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0250 : BasePool := (.node gPool6p26_pool26_part_0242
    gPool6p26_pool26_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0251 : BasePool := (.node gPool6p26_pool26_part_0235
    gPool6p26_pool26_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0252 : BasePool := (.node gPool6p26_pool26_part_0220
    gPool6p26_pool26_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0253 : BasePool := (.node gPool6p26_pool26_part_0189
    gPool6p26_pool26_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0254 : BasePool := (.node gPool6p26_pool26_part_0126
    gPool6p26_pool26_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0255 : BasePool := (.leaf ⟨((1111, 7280, 3752), (-7952,
    1865, -1264), (-1960, -3440, 7255)),
    4, 3, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0256 : BasePool := (.leaf ⟨((6535, 5060, 20), (-4124,
    5345,
    -4768), (-2932, 3760, 6751)), 4, 3, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0257 : BasePool := (.node gPool6p26_pool26_part_0255
    gPool6p26_pool26_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0258 : BasePool := (.leaf ⟨((-673, 8140, 1264), (6740,
    -185,
    4780), (4736, 1420, -6623)), 4, 3, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0259 : BasePool := (.leaf ⟨((5191, 5180, 3812), (-4988,
    6335, -1816), (-4060, -1160, 7105)), 4, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0260 : BasePool := (.node gPool6p26_pool26_part_0258
    gPool6p26_pool26_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0261 : BasePool := (.node gPool6p26_pool26_part_0257
    gPool6p26_pool26_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0262 : BasePool := (.leaf ⟨((5503, -4780, 3896), (6100,
    4985, -2500), (-904, 4540, 6847)), 4, 3,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0263 : BasePool := (.leaf ⟨((3961, 6380, 3452), (-7052,
    2465, 3536), (1700, -4640, 6625)), 4, 3, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0264 : BasePool := (.node gPool6p26_pool26_part_0262
    gPool6p26_pool26_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0265 : BasePool := (.leaf ⟨((4487, 6940, -116), (-4900,
    3265, 5800), (4916, -3080, 5887)), 4, 3, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0266 : BasePool := (.leaf ⟨((2783, 6160, 4756), (-640,
    5215,
    -6380), (-7756, 1780, 2233)), 4, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0267 : BasePool := (.node gPool6p26_pool26_part_0265
    gPool6p26_pool26_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0268 : BasePool := (.node gPool6p26_pool26_part_0264
    gPool6p26_pool26_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0269 : BasePool := (.node gPool6p26_pool26_part_0261
    gPool6p26_pool26_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0270 : BasePool := (.leaf ⟨((-991, 3520, -7412), (-7888,
    -2465, -116), (-2260, 7060, 3655)),
    4, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0271 : BasePool := (.leaf ⟨((1375, 6860, 4400), (-4564,
    4345, -5348), (-6752, -1540, 4511)), 4, 3,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0272 : BasePool := (.node gPool6p26_pool26_part_0270
    gPool6p26_pool26_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0273 : BasePool := (.leaf ⟨((185, 7540, -3380), (-5356,
    -2465, -5792), (-6292, 2320, 4831)), 4,
    3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0274 : BasePool := (.leaf ⟨((4159, -6940, 1688), (-3812,
    -505, 7316), (-6040, -4460, -3455)), 4, 3,
    16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0275 : BasePool := (.node gPool6p26_pool26_part_0273
    gPool6p26_pool26_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0276 : BasePool := (.node gPool6p26_pool26_part_0272
    gPool6p26_pool26_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0277 : BasePool := (.leaf ⟨((4487, 4900, -4916), (-6940,
    3265, -3080), (116, 5800,
    5887)), 4, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0278 : BasePool := (.leaf ⟨((4409, 5860, -3812), (-388,
    4705, 6784), (6980, -3440, 2785)),
    4, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0279 : BasePool := (.node gPool6p26_pool26_part_0277
    gPool6p26_pool26_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0280 : BasePool := (.leaf ⟨((1375, -6700, 4640), (7988,
    2041, 580), (-1616, 4388, 6815)),
    4, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0281 : BasePool := (.leaf ⟨((7367, 2044, -3140), (-3556,
    1633, -7280), (-1180, 7840, 2335)), 4, 4,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0282 : BasePool := (.node gPool6p26_pool26_part_0280
    gPool6p26_pool26_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0283 : BasePool := (.node gPool6p26_pool26_part_0279
    gPool6p26_pool26_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0284 : BasePool := (.node gPool6p26_pool26_part_0276
    gPool6p26_pool26_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0285 : BasePool := (.node gPool6p26_pool26_part_0269
    gPool6p26_pool26_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0286 : BasePool := (.leaf ⟨((-4255, -5060, 4960), (-1628,
    6329, 5060),
    (-6896, 1628, -4255)), 4, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0287 : BasePool := (.leaf ⟨((-5951, -2332, 5240), (2020,
    6215, 5060),
    (-5368, 4924, -3905)), 4, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0288 : BasePool := (.node gPool6p26_pool26_part_0286
    gPool6p26_pool26_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0289 : BasePool := (.leaf ⟨((-3265, -7580, -440), (-6628,
    3079,
    -3860), (3704, -1172, -7295)), 4, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0290 : BasePool := (.leaf ⟨((-2057, -4024, 6920), (-7624,
    -1193,
    -2960), (2440, -7120, -3415)), 4, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0291 : BasePool := (.node gPool6p26_pool26_part_0289
    gPool6p26_pool26_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0292 : BasePool := (.node gPool6p26_pool26_part_0288
    gPool6p26_pool26_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0293 : BasePool := (.leaf ⟨((4729, 1628, -6580),
    (-4060, 7105, -1160), (5428, 3896, 4865)), 4, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0294 : BasePool := (.leaf ⟨((-5663, -16, 6020), (-6016,
    -287, -5660), (220, -8260, 185)), 4, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0295 : BasePool := (.node gPool6p26_pool26_part_0293
    gPool6p26_pool26_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0296 : BasePool := (.leaf ⟨((-3671, -5272, -5200),
    (7400, -2825, -2360), (-272, -5704, 5975)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0297 : BasePool := (.leaf ⟨((967, 7244, 3860), (-3244,
    -3233, 6880), (7540, -2320, 2465)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0298 : BasePool := (.node gPool6p26_pool26_part_0296
    gPool6p26_pool26_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0299 : BasePool := (.node gPool6p26_pool26_part_0295
    gPool6p26_pool26_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0300 : BasePool := (.node gPool6p26_pool26_part_0292
    gPool6p26_pool26_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0301 : BasePool := (.leaf ⟨((-8063,
    -1816, 20), (1784, -7937, -1460), (340, -1420, 8135)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0302 : BasePool := (.leaf ⟨((-1823, 7364,
    -3280), (8036, 1927, -140), (640, -3220, -7585)), 4, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0303 : BasePool := (.node gPool6p26_pool26_part_0301
    gPool6p26_pool26_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0304 : BasePool := (.leaf ⟨((1537,
    -8116, -280), (116, -263, 8260), (-8120, -1540, 65)), 4, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0305 : BasePool := (.leaf ⟨((1823, 5536,
    5860), (-7664, -673, 3020), (2500, -6100, 4985)), 4, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0306 : BasePool := (.node gPool6p26_pool26_part_0304
    gPool6p26_pool26_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0307 : BasePool := (.node gPool6p26_pool26_part_0303
    gPool6p26_pool26_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0308 : BasePool := (.leaf ⟨((3871, -3328, 6500), (7280,
    2335, -3140), (-572, 7196, 4025)), 4, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0309 : BasePool := (.leaf ⟨((1991,
    6412, -4820), (-6580, -1535, -4760), (-4588, 4984, 4735)), 4, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0310 : BasePool := (.node gPool6p26_pool26_part_0308
    gPool6p26_pool26_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0311 : BasePool := (.leaf ⟨((7721, 2272, -1880), (1120,
    2615, 7760), (2728, -7504, 2135)), 4, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0312 : BasePool := (.leaf ⟨((4001, -6668, 2800), (-7060,
    -4295, -140), (1568, -2324, -7775)), 4, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0313 : BasePool := (.node gPool6p26_pool26_part_0311
    gPool6p26_pool26_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0314 : BasePool := (.node gPool6p26_pool26_part_0310
    gPool6p26_pool26_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0315 : BasePool := (.node gPool6p26_pool26_part_0307
    gPool6p26_pool26_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0316 : BasePool := (.node gPool6p26_pool26_part_0300
    gPool6p26_pool26_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0317 : BasePool := (.node gPool6p26_pool26_part_0285
    gPool6p26_pool26_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0318 : BasePool := (.leaf ⟨((-6335, -4036, -3448), (1540,
    -6535, 4820), (-5080, 3052,
    5761)), 4, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0319 : BasePool := (.leaf ⟨((-65, 7364, 3752), (8260,
    185,
    -220), (-280, 3748, -7361)), 4,
    5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0320 : BasePool := (.node gPool6p26_pool26_part_0318
    gPool6p26_pool26_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0321 : BasePool := (.leaf ⟨((2465, 5524, 5632), (7540,
    -3385, 20), (2320, 5132, -6049)), 4, 5,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0322 : BasePool := (.leaf ⟨((5335, 4280, 4640), (-5960,
    5417, 1856), (-2080, -4544, 6583)), 4, 5, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0323 : BasePool := (.node gPool6p26_pool26_part_0321
    gPool6p26_pool26_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0324 : BasePool := (.node gPool6p26_pool26_part_0320
    gPool6p26_pool26_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0325 : BasePool := (.leaf ⟨((-2975, 4508, -6256), (2300,
    6919, 3892), (7360, -340, -3745)),
    4, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0326 : BasePool := (.leaf ⟨((3415, -7312, 1784), (2320,
    -841, -7888), (7160, 3760, 1705)), 4, 5,
    13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0327 : BasePool := (.node gPool6p26_pool26_part_0325
    gPool6p26_pool26_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0328 : BasePool := (.leaf ⟨((-3265, 6940, -3080), (-4900,
    -4487, -4916), (-5800, -116, 5887)),
    4, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0329 : BasePool := (.leaf ⟨((-1735, -1700, 7900), (-7900,
    -1343, -2024), (1700, -7976, -1343)), 4,
    5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0330 : BasePool := (.node gPool6p26_pool26_part_0328
    gPool6p26_pool26_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0331 : BasePool := (.node gPool6p26_pool26_part_0327
    gPool6p26_pool26_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0332 : BasePool := (.node gPool6p26_pool26_part_0324
    gPool6p26_pool26_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0333 : BasePool := (.leaf ⟨((385, -8248, -364), (4280,
    511,
    -7052), (7060,
    140, 4295)), 4, 5, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0334 : BasePool := (.leaf ⟨((185, 7540, -3380), (7540,
    -1537, -3016), (-3380, -3016,
    -6913)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0335 : BasePool := (.node gPool6p26_pool26_part_0333
    gPool6p26_pool26_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0336 : BasePool := (.leaf ⟨((-2465, -7540, -2320),
    (-3860,
    -967, 7244), (-6880,
    3244, -3233)), 4, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0337 : BasePool := (.leaf ⟨((5335, -6280, -640), (5240,
    4873, -4136), (3520, 2264,
    7127)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0338 : BasePool := (.node gPool6p26_pool26_part_0336
    gPool6p26_pool26_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0339 : BasePool := (.node gPool6p26_pool26_part_0335
    gPool6p26_pool26_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0340 : BasePool := (.leaf ⟨((-6535, -1436, 4852), (1660,
    -8095, -160),
    (4780, 848, 6689)), 4, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0341 : BasePool := (.leaf ⟨((-2785, -1616, 7612), (-160,
    8095, 1660), (-7780,
    412, -2759)), 4, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0342 : BasePool := (.node gPool6p26_pool26_part_0340
    gPool6p26_pool26_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0343 : BasePool := (.leaf ⟨((-185, -8260, -220), (-5660,
    287, -6016), (6020,
    16, -5663)), 4, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0344 : BasePool := (.leaf ⟨((-3935, -724, 7232), (-1460,
    8135, 20), (-7120, -1268,
    -4001)), 4, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0345 : BasePool := (.node gPool6p26_pool26_part_0343
    gPool6p26_pool26_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0346 : BasePool := (.node gPool6p26_pool26_part_0342
    gPool6p26_pool26_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0347 : BasePool := (.node gPool6p26_pool26_part_0339
    gPool6p26_pool26_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0348 : BasePool := (.node gPool6p26_pool26_part_0332
    gPool6p26_pool26_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0349 : BasePool := (.leaf ⟨((-4255, 7024, -932), (5440,
    3935, 4820), (4540, 1868, -6649)), 4, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0350 : BasePool := (.leaf ⟨((505, -5956, 5708), (6940,
    -2785,
    -3520), (4460, 5008, 4831)), 4, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0351 : BasePool := (.node gPool6p26_pool26_part_0349
    gPool6p26_pool26_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0352 : BasePool := (.leaf ⟨((385, 7976, 2132), (1960,
    1985,
    -7780), (-8020, 868, -1799)), 4, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0353 : BasePool := (.leaf ⟨((2815, -6964, -3448), (7540,
    3335,
    -580), (1880, -2948, 7489)), 4, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0354 : BasePool := (.node gPool6p26_pool26_part_0352
    gPool6p26_pool26_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0355 : BasePool := (.node gPool6p26_pool26_part_0351
    gPool6p26_pool26_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0356 : BasePool := (.leaf ⟨((2135, -7640, 2320),
    (5080, -553, -6496), (6160, 3104, 4553)), 4, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0357 : BasePool := (.leaf ⟨((1985, -6920, 4060), (-1400,
    -4417, -6844), (7900, 956, -2233)), 4, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0358 : BasePool := (.node gPool6p26_pool26_part_0356
    gPool6p26_pool26_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0359 : BasePool := (.leaf ⟨((-1145, 7028, 4196),
    (-4340, 3071, -6328), (-6940, -3080, 3265)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0360 : BasePool := (.leaf ⟨((-2615, -4768, 6224),
    (6880, 1751, 4232), (-3760, 6520, 3415)), 4, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0361 : BasePool := (.node gPool6p26_pool26_part_0359
    gPool6p26_pool26_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0362 : BasePool := (.node gPool6p26_pool26_part_0358
    gPool6p26_pool26_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0363 : BasePool := (.node gPool6p26_pool26_part_0355
    gPool6p26_pool26_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0364 : BasePool := (.leaf ⟨((-65,
    -1540, 8120), (8260, 263, 116), (-280, 8116, 1537)), 4, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0365 : BasePool := (.leaf ⟨((65, -6440,
    -5180), (-3640, -4673, 5764), (-7420, 2236, -2873)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0366 : BasePool := (.node gPool6p26_pool26_part_0364
    gPool6p26_pool26_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0367 : BasePool := (.leaf ⟨((-1535,
    4760, -6580), (-4760, -5953, -3196), (-6580, 3196, 3847)), 4, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0368 : BasePool := (.leaf ⟨((4345,
    5348, -4564), (-1540, -4511, -6752), (-6860, 4400, -1375)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0369 : BasePool := (.node gPool6p26_pool26_part_0367
    gPool6p26_pool26_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0370 : BasePool := (.node gPool6p26_pool26_part_0366
    gPool6p26_pool26_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0371 : BasePool := (.leaf ⟨((505, 8228, 596), (-1340,
    671,
    -8128), (-8140, 400, 1375)), 4, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0372 : BasePool := (.leaf ⟨((1235, 8170, 190), (7790,
    -1235,
    2470), (2470, -190, -7885)), 4, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0373 : BasePool := (.node gPool6p26_pool26_part_0371
    gPool6p26_pool26_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0374 : BasePool := (.leaf ⟨((-1827, -6786, -4350),
    (-7830,
    435, 2610), (-1914, 4698, -6525)), 0, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0375 : BasePool := (.leaf ⟨((4161, 6840, -2052), (-6840,
    3135, -3420), (-2052, 3420, 7239)), 0, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0376 : BasePool := (.node gPool6p26_pool26_part_0374
    gPool6p26_pool26_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0377 : BasePool := (.node gPool6p26_pool26_part_0373
    gPool6p26_pool26_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0378 : BasePool := (.node gPool6p26_pool26_part_0370
    gPool6p26_pool26_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0379 : BasePool := (.node gPool6p26_pool26_part_0363
    gPool6p26_pool26_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0380 : BasePool := (.node gPool6p26_pool26_part_0348
    gPool6p26_pool26_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0381 : BasePool := (.node gPool6p26_pool26_part_0317
    gPool6p26_pool26_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0382 : BasePool := (.leaf ⟨((4161, -6840, 2052), (6840,
    3135, -3420), (2052,
    3420, 7239)), 0, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0383 : BasePool := (.leaf ⟨((2233, -6844, -4060), (-4756,
    2233, -6380), (6380, 4060,
    -3335)), 4, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0384 : BasePool := (.node gPool6p26_pool26_part_0382
    gPool6p26_pool26_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0385 : BasePool := (.leaf ⟨((6815, 4060, 2320), (-3364,
    7105, -2552), (-3248,
    1160, 7511)), 4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0386 : BasePool := (.leaf ⟨((-2465, -7540, -2320), (116,
    -2465, 7888), (-7888, 2320,
    841)), 4, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0387 : BasePool := (.node gPool6p26_pool26_part_0385
    gPool6p26_pool26_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0388 : BasePool := (.node gPool6p26_pool26_part_0384
    gPool6p26_pool26_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0389 : BasePool := (.leaf ⟨((-4365, -630, -6990), (-6930,
    -915, 4410),
    (-1110, 8190, -45)), 0, 0, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0390 : BasePool := (.leaf ⟨((6061, -1102, 5510), (3230,
    7315, -2090), (-4598,
    3686, 5795)), 4, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0391 : BasePool := (.node gPool6p26_pool26_part_0389
    gPool6p26_pool26_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0392 : BasePool := (.leaf ⟨((-1805, -5510, 5890), (6346,
    2755, 4522), (-4978,
    5510, 3629)), 1, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0393 : BasePool := (.leaf ⟨((3325, 3610, -6650), (-266,
    7315, 3838), (7562, -1330,
    3059)), 1, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0394 : BasePool := (.node gPool6p26_pool26_part_0392
    gPool6p26_pool26_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0395 : BasePool := (.node gPool6p26_pool26_part_0391
    gPool6p26_pool26_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0396 : BasePool := (.node gPool6p26_pool26_part_0388
    gPool6p26_pool26_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0397 : BasePool := (.leaf ⟨((-3555, -1590, 7290), (6990,
    2115,
    3870), (-2610, 7830, 435)), 0, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0398 : BasePool := (.leaf ⟨((-3555, 1590, -7290), (-6990,
    2115, 3870),
    (2610, 7830, 435)), 0, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0399 : BasePool := (.node gPool6p26_pool26_part_0397
    gPool6p26_pool26_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0400 : BasePool := (.leaf ⟨((2835, 7290, -2670), (-1890,
    3405, 7290),
    (7530, -1890, 2835)), 0, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0401 : BasePool := (.leaf ⟨((-7315, -1102, 3686), (3230,
    -6061, 4598), (2090,
    5510, 5795)), 1, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0402 : BasePool := (.node gPool6p26_pool26_part_0400
    gPool6p26_pool26_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0403 : BasePool := (.node gPool6p26_pool26_part_0399
    gPool6p26_pool26_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0404 : BasePool := (.leaf ⟨((3325, -3610, 6650), (266,
    7315,
    3838),
    (-7562, -1330, 3059)), 4, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0405 : BasePool := (.leaf ⟨((2465, -7760, 1420), (-2320,
    -2135, -7640),
    (7540, 1880, -2815)), 4, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0406 : BasePool := (.node gPool6p26_pool26_part_0404
    gPool6p26_pool26_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0407 : BasePool := (.leaf ⟨((5825, -860, 5800), (-5860,
    -575, 5800),
    (-200, -8200, -1015)), 4, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0408 : BasePool := (.leaf ⟨((5335, 5960, -2080), (6280,
    -4735, 2540), (640,
    -3220, -7585)), 4, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0409 : BasePool := (.node gPool6p26_pool26_part_0407
    gPool6p26_pool26_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0410 : BasePool := (.node gPool6p26_pool26_part_0406
    gPool6p26_pool26_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0411 : BasePool := (.node gPool6p26_pool26_part_0403
    gPool6p26_pool26_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0412 : BasePool := (.node gPool6p26_pool26_part_0396
    gPool6p26_pool26_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0413 : BasePool := (.leaf ⟨((2335, -3940, -6880),
    (-1180, -7265, 3760), (-7840, -80, -2615)), 4, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0414 : BasePool := (.leaf ⟨((1735, 5300, -6100), (7900,
    -2425, 140), (-1700, -5860, -5575)), 4, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0415 : BasePool := (.node gPool6p26_pool26_part_0413
    gPool6p26_pool26_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0416 : BasePool := (.leaf ⟨((-2015, 7820, 1760),
    (-7540, -2465, 2320), (2720, -1040, 7735)), 4, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0417 : BasePool := (.leaf ⟨((3335, -6380, 4060),
    (5860, 4985, 3020), (-4780, 1660, 6535)), 4, 0, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0418 : BasePool := (.node gPool6p26_pool26_part_0416
    gPool6p26_pool26_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0419 : BasePool := (.node gPool6p26_pool26_part_0415
    gPool6p26_pool26_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0420 : BasePool := (.leaf ⟨((5945,
    -5740, 140), (-4060, -4345, -5740), (4060, 4060, -5945)), 1, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0421 : BasePool := (.leaf ⟨((1975, -3200,
    7360), (3200, 7265, 2300), (-7360, 2300, 2975)), 1, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0422 : BasePool := (.node gPool6p26_pool26_part_0420
    gPool6p26_pool26_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0423 : BasePool := (.leaf ⟨((3335, 6380,
    -4060), (-5860, 4985, 3020), (4780, 1660, 6535)), 1, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0424 : BasePool := (.leaf ⟨((1505, 2140, 7840),
    (4060, -7105, 1160), (7040, 3640, -2345)), 4, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0425 : BasePool := (.node gPool6p26_pool26_part_0423
    gPool6p26_pool26_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0426 : BasePool := (.node gPool6p26_pool26_part_0422
    gPool6p26_pool26_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0427 : BasePool := (.node gPool6p26_pool26_part_0419
    gPool6p26_pool26_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0428 : BasePool := (.leaf ⟨((-3027, 270, 7686), (-5886,
    5235, -2502), (-4950, -6390, -1725)), 0, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0429 : BasePool := (.leaf ⟨((4365, -6990, -630), (1110,
    -45,
    8190), (-6930, -4410, 915)), 0, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0430 : BasePool := (.node gPool6p26_pool26_part_0428
    gPool6p26_pool26_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0431 : BasePool := (.leaf ⟨((2349, -1218, -7830), (-7218,
    -3699, -1590), (-3270, 7290, -2115)), 0, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0432 : BasePool := (.leaf ⟨((-3555, -7290, 1590), (-4026,
    3357, 6390), (-6282, 1974, -4995)), 0, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0433 : BasePool := (.node gPool6p26_pool26_part_0431
    gPool6p26_pool26_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0434 : BasePool := (.node gPool6p26_pool26_part_0430
    gPool6p26_pool26_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0435 : BasePool := (.leaf ⟨((6867, -3294, 3210), (-4350,
    -6525, 2610), (1494, -3858, -7155)), 0, 1, 15,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0436 : BasePool := (.leaf ⟨((-867, 2610, 7794), (3006,
    7395,
    -2142), (-7650, 2610, -1725)), 0, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0437 : BasePool := (.node gPool6p26_pool26_part_0435
    gPool6p26_pool26_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0438 : BasePool := (.leaf ⟨((2547, -1350, 7746), (-5046,
    -6525, 522), (6030, -4890, -2835)), 0, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0439 : BasePool := (.leaf ⟨((-4995, 1590, 6390), (-6282,
    -3555, -4026), (1974, -7290, 3357)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0440 : BasePool := (.node gPool6p26_pool26_part_0438
    gPool6p26_pool26_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0441 : BasePool := (.node gPool6p26_pool26_part_0437
    gPool6p26_pool26_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0442 : BasePool := (.node gPool6p26_pool26_part_0434
    gPool6p26_pool26_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0443 : BasePool := (.node gPool6p26_pool26_part_0427
    gPool6p26_pool26_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0444 : BasePool := (.node gPool6p26_pool26_part_0412
    gPool6p26_pool26_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0445 : BasePool := (.leaf ⟨((2541, -7830, 738), (3510,
    435,
    -7470), (7038,
    2610, 3459)), 0, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0446 : BasePool := (.leaf ⟨((1677, 4410, 6786), (-3114,
    -6045, 4698), (7470, -3510,
    435)), 0, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0447 : BasePool := (.node gPool6p26_pool26_part_0445
    gPool6p26_pool26_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0448 : BasePool := (.leaf ⟨((2925, 1110, 7650), (2502,
    -7875, 186), (7314, 2250,
    -3123)), 0, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0449 : BasePool := (.leaf ⟨((-1053, -8190, -354), (-2946,
    45, 7722), (-7650, 1110,
    -2925)), 0, 2, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0450 : BasePool := (.node gPool6p26_pool26_part_0448
    gPool6p26_pool26_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0451 : BasePool := (.node gPool6p26_pool26_part_0447
    gPool6p26_pool26_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0452 : BasePool := (.leaf ⟨((2925, -1110, 7650), (-2502,
    -7875, -186),
    (7314, -2250, -3123)), 0, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0453 : BasePool := (.leaf ⟨((-3789, 1890, -7098), (-6510,
    2835, 4230),
    (3402, 7530, 189)), 0, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0454 : BasePool := (.node gPool6p26_pool26_part_0452
    gPool6p26_pool26_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0455 : BasePool := (.leaf ⟨((3213, 7530, -1134), (7434,
    -2835, 2238),
    (1650, -1890, -7875)), 0, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0456 : BasePool := (.leaf ⟨((6045, -5310, 1890), (1422,
    -1245, -8046),
    (5454, 6210, 3)), 0, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0457 : BasePool := (.node gPool6p26_pool26_part_0455
    gPool6p26_pool26_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0458 : BasePool := (.node gPool6p26_pool26_part_0454
    gPool6p26_pool26_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0459 : BasePool := (.node gPool6p26_pool26_part_0451
    gPool6p26_pool26_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0460 : BasePool := (.leaf ⟨((-7965, 1590, -1530), (1098,
    -2115, -7914), (-1914, -7830, 1827)), 0, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0461 : BasePool := (.leaf ⟨((3123, 186, -7650), (2250,
    7875,
    1110), (7314, -2502, 2925)), 0, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0462 : BasePool := (.node gPool6p26_pool26_part_0460
    gPool6p26_pool26_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0463 : BasePool := (.leaf ⟨((-1245, 6210, 5310), (-8046,
    3,
    -1890), (-1422, -5454, 6045)), 0, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0464 : BasePool := (.leaf ⟨((2205, -4590, 6510), (-1806,
    -6867,
    -4230), (7758, -294, -2835)), 0, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0465 : BasePool := (.node gPool6p26_pool26_part_0463
    gPool6p26_pool26_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0466 : BasePool := (.node gPool6p26_pool26_part_0462
    gPool6p26_pool26_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0467 : BasePool := (.leaf ⟨((45, 8190, 1110),
    (-2946, 1053, -7650), (-7722, -354, 2925)), 0, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0468 : BasePool := (.leaf ⟨((4365, -6990, 630), (-6210,
    -3501, 4182), (-3270, -2682, -7101)), 0, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0469 : BasePool := (.node gPool6p26_pool26_part_0467
    gPool6p26_pool26_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0470 : BasePool := (.leaf ⟨((7155, -3858, -1494),
    (2610, 6525, -4350), (3210, 3294, 6867)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0471 : BasePool := (.leaf ⟨((1245, 1422, -8046), (5310,
    6045, 1890), (6210, -5454, -3)), 0, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0472 : BasePool := (.node gPool6p26_pool26_part_0470
    gPool6p26_pool26_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0473 : BasePool := (.node gPool6p26_pool26_part_0469
    gPool6p26_pool26_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0474 : BasePool := (.node gPool6p26_pool26_part_0466
    gPool6p26_pool26_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0475 : BasePool := (.node gPool6p26_pool26_part_0459
    gPool6p26_pool26_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0476 : BasePool := (.leaf ⟨((-3555, -6282, 4026), (1590,
    -4995, -6390), (7290, -1974, 3357)), 0, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0477 : BasePool := (.leaf ⟨((-4609, -6712, -1420), (5720,
    -2815, -5260), (3788, -3916, 6215)), 1, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0478 : BasePool := (.node gPool6p26_pool26_part_0476
    gPool6p26_pool26_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0479 : BasePool := (.leaf ⟨((1823, -5536, -5860), (7664,
    -673, 3020), (-2500, -6100, 4985)), 1, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0480 : BasePool := (.leaf ⟨((-6047, -4196, 3760), (3196,
    -7097, -2780), (4640, -580, 6815)), 1, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0481 : BasePool := (.node gPool6p26_pool26_part_0479
    gPool6p26_pool26_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0482 : BasePool := (.node gPool6p26_pool26_part_0478
    gPool6p26_pool26_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0483 : BasePool := (.leaf ⟨((1735, 580, -8060), (7108,
    -4031, 1240), (-3844, -7192, -1345)), 1, 1,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0484 : BasePool := (.leaf ⟨((6215, -5380, 860), (-4292,
    -4031, 5800), (-3356, -4808, -5825)), 1, 1, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0485 : BasePool := (.node gPool6p26_pool26_part_0483
    gPool6p26_pool26_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0486 : BasePool := (.leaf ⟨((71, 2180, -7972), (2428,
    7615,
    2104), (7900, -2360, -575)), 1, 2, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0487 : BasePool := (.leaf ⟨((1193, 8120, -976), (-200,
    1015,
    8200), (8176, -1160, 343)), 1, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0488 : BasePool := (.node gPool6p26_pool26_part_0486
    gPool6p26_pool26_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0489 : BasePool := (.node gPool6p26_pool26_part_0485
    gPool6p26_pool26_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0490 : BasePool := (.node gPool6p26_pool26_part_0482
    gPool6p26_pool26_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0491 : BasePool := (.leaf ⟨((-7111, -3100, 2852), (2852,
    575, 7736), (-3100, 7640, 575)), 1,
    2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0492 : BasePool := (.leaf ⟨((-5953, -580, -5704), (5060,
    3335, -5620), (2696, -7540, -2047)), 1, 2,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0493 : BasePool := (.node gPool6p26_pool26_part_0491
    gPool6p26_pool26_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0494 : BasePool := (.leaf ⟨((1799, -4540, 6668), (7868,
    2495, -424), (-1780, 6440, 4865)), 1, 3,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0495 : BasePool := (.leaf ⟨((-3455, -4460, 6040), (-7316,
    505, -3812), (1688, -6940, -4159)), 1, 3, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0496 : BasePool := (.node gPool6p26_pool26_part_0494
    gPool6p26_pool26_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0497 : BasePool := (.node gPool6p26_pool26_part_0493
    gPool6p26_pool26_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0498 : BasePool := (.leaf ⟨((-6601, -4960, 368), (-1568,
    1495, -7976), (4720, -6440,
    -2135)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0499 : BasePool := (.leaf ⟨((-4295, 7060, -140), (-364,
    -385, -8248), (-7052, -4280,
    511)), 1, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0500 : BasePool := (.node gPool6p26_pool26_part_0498
    gPool6p26_pool26_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0501 : BasePool := (.leaf ⟨((3385, 7420, -1340), (-4508,
    3169, 6160), (6044, -1792,
    5345)), 1, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0502 : BasePool := (.leaf ⟨((-4105, 440, 7160), (-7048,
    1289, -4120), (-1336, -8152,
    -265)), 1, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0503 : BasePool := (.node gPool6p26_pool26_part_0501
    gPool6p26_pool26_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0504 : BasePool := (.node gPool6p26_pool26_part_0500
    gPool6p26_pool26_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0505 : BasePool := (.node gPool6p26_pool26_part_0497
    gPool6p26_pool26_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0506 : BasePool := (.node gPool6p26_pool26_part_0490
    gPool6p26_pool26_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0507 : BasePool := (.node gPool6p26_pool26_part_0475
    gPool6p26_pool26_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0508 : BasePool := (.node gPool6p26_pool26_part_0444
    gPool6p26_pool26_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0509 : BasePool := (.node gPool6p26_pool26_part_0381
    gPool6p26_pool26_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p26_pool26_part_0510 : BasePool := (.node gPool6p26_pool26_part_0254
    gPool6p26_pool26_part_0509)

/-- Generated certificate root. -/
noncomputable def pool26 : BasePool := gPool6p26_pool26_part_0510

theorem pool26_ok : poolValid 19 29 dirs19 dirs29 pool26 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
