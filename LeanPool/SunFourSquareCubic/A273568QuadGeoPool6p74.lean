/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p74 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool74` for the quad geo pool6p74 case. -/
noncomputable abbrev gPool6p74_pool74_part_0000 : BasePool := (.leaf ⟨((-575, 1124, -8168), (860,
    -8135, -1180), (-8200, -932, 449)), 3, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0001 : BasePool := (.leaf ⟨((1827, -4350, 6786), (6786,
    -2925,
    -3702), (4350, 6390, 2925)), 0, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0002 : BasePool := (.node gPool6p74_pool74_part_0000
    gPool6p74_pool74_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0003 : BasePool := (.leaf ⟨((4865, -4120, 5260), (5992,
    5569,
    -1180), (-2956, 4508, 6265)), 2, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0004 : BasePool := (.leaf ⟨((-5825, -4568, -3676),
    (-5800,
    5249,
    2668), (860, 4460, -6905)), 2, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0005 : BasePool := (.node gPool6p74_pool74_part_0003
    gPool6p74_pool74_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0006 : BasePool := (.node gPool6p74_pool74_part_0002
    gPool6p74_pool74_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0007 : BasePool := (.leaf ⟨((-2551, -680, 7832), (5032,
    6185, 2176), (-6040, 5440, -1495)), 3, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0008 : BasePool := (.leaf ⟨((-1985, -7192, 3556), (6920,
    319,
    4508), (-4060, 4060, 5945)), 3, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0009 : BasePool := (.node gPool6p74_pool74_part_0007
    gPool6p74_pool74_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0010 : BasePool := (.leaf ⟨((-8225, -724, -368), (-140,
    -2425,
    7900), (-800, 7868, 2401)), 3, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0011 : BasePool := (.leaf ⟨((-7295, 3704, -1172), (440,
    3265, 7580),
    (3860, 6628, -3079)), 3, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0012 : BasePool := (.node gPool6p74_pool74_part_0010
    gPool6p74_pool74_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0013 : BasePool := (.node gPool6p74_pool74_part_0009
    gPool6p74_pool74_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0014 : BasePool := (.node gPool6p74_pool74_part_0006
    gPool6p74_pool74_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0015 : BasePool := (.leaf ⟨((7585, -140, -3280),
    (-1420, -7585, -2960), (-2960, 3280, -6985)), 2, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0016 : BasePool := (.leaf ⟨((-7175, 2572, -3196),
    (-3500, -479, 7472), (2140, 7840, 1505)), 2, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0017 : BasePool := (.node gPool6p74_pool74_part_0015
    gPool6p74_pool74_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0018 : BasePool := (.leaf ⟨((4865, -2440, 6220),
    (6520, 3415, -3760), (-1460, 7120, 3935)), 2, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0019 : BasePool := (.leaf ⟨((-5215, -3860, 5120),
    (-6380, 2465, -4640), (640, -6880, -4535)), 3, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0020 : BasePool := (.node gPool6p74_pool74_part_0018
    gPool6p74_pool74_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0021 : BasePool := (.node gPool6p74_pool74_part_0017
    gPool6p74_pool74_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0022 : BasePool := (.leaf ⟨((-7423,
    3380, 1336), (-1100, -4985, 6500), (3464, 5660, 4927)), 2, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0023 : BasePool := (.leaf ⟨((5729, -5860,
    1072), (2428, 3655, 7004), (-5440, -4540, 4255)), 2, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0024 : BasePool := (.node gPool6p74_pool74_part_0022
    gPool6p74_pool74_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0025 : BasePool := (.leaf ⟨((-4995,
    -594, -6558), (6510, -1683, -4806), (-990, -8070, 1485)), 0, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0026 : BasePool := (.leaf ⟨((1145, -692,
    8156), (-8140, 769, 1208), (-860, -8200, -575)), 3, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0027 : BasePool := (.node gPool6p74_pool74_part_0025
    gPool6p74_pool74_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0028 : BasePool := (.node gPool6p74_pool74_part_0024
    gPool6p74_pool74_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0029 : BasePool := (.node gPool6p74_pool74_part_0021
    gPool6p74_pool74_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0030 : BasePool := (.node gPool6p74_pool74_part_0014
    gPool6p74_pool74_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0031 : BasePool := (.leaf ⟨((1501, -8018, -1330), (7790,
    1805, -2090), (2318, -874, 7885)), 2, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0032 : BasePool := (.leaf ⟨((1501, 8018, 1330), (-7790,
    1805, -2090), (-2318, -874, 7885)), 3, 1, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0033 : BasePool := (.node gPool6p74_pool74_part_0031
    gPool6p74_pool74_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0034 : BasePool := (.leaf ⟨((6335, 2180, 4840), (3140,
    -7615, -680), (4280, 2360, -6665)), 2, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0035 : BasePool := (.leaf ⟨((-3501, -4182, 6210), (2682,
    -7101, -3270), (6990, 630, 4365)), 0, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0036 : BasePool := (.node gPool6p74_pool74_part_0034
    gPool6p74_pool74_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0037 : BasePool := (.node gPool6p74_pool74_part_0033
    gPool6p74_pool74_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0038 : BasePool := (.leaf ⟨((7265, -1180, 3760), (-2428,
    4871, 6220), (-3104, -6572, 3935)), 2, 1, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0039 : BasePool := (.leaf ⟨((2111, -4648, -6500), (4280,
    6335, -3140), (6748, -2564, 4025)), 2, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0040 : BasePool := (.node gPool6p74_pool74_part_0038
    gPool6p74_pool74_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0041 : BasePool := (.leaf ⟨((-4345, 6860, 1540), (6412,
    4609, -2440), (-2884, -88, -7745)), 2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0042 : BasePool := (.leaf ⟨((2335, 3940, -6880), (-6980,
    4423, 164), (3760, 5764, 4577)), 2, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0043 : BasePool := (.node gPool6p74_pool74_part_0041
    gPool6p74_pool74_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0044 : BasePool := (.node gPool6p74_pool74_part_0040
    gPool6p74_pool74_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0045 : BasePool := (.node gPool6p74_pool74_part_0037
    gPool6p74_pool74_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0046 : BasePool := (.leaf ⟨((-4735, 6740, -680), (6700,
    4537, -1684), (-1000, -1516, -8063)), 2, 5,
    6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0047 : BasePool := (.leaf ⟨((3935, 1868, 7024), (-4820,
    6649, 932), (-5440, -4540, 4255)), 2, 5, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0048 : BasePool := (.node gPool6p74_pool74_part_0046
    gPool6p74_pool74_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0049 : BasePool := (.leaf ⟨((1015, 2104, 7928), (-1160,
    7945, -1960), (-8120, -872, 1271)), 2, 6,
    11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0050 : BasePool := (.leaf ⟨((-4553, -496, 6880), (5104,
    5303, 3760), (-4640, 6320, -2615)), 3, 4, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0051 : BasePool := (.node gPool6p74_pool74_part_0049
    gPool6p74_pool74_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0052 : BasePool := (.node gPool6p74_pool74_part_0048
    gPool6p74_pool74_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0053 : BasePool := (.leaf ⟨((-3455, -7192, -2156), (4840,
    -319, -6692), (5740, -4060,
    4345)), 3, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0054 : BasePool := (.leaf ⟨((-7175, -2572, 3196), (3500,
    -479, 7472), (-2140, 7840, 1505)),
    3, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0055 : BasePool := (.node gPool6p74_pool74_part_0053
    gPool6p74_pool74_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0056 : BasePool := (.leaf ⟨((-7315, 3686, 1102), (2090,
    5795, -5510), (-3230, -4598,
    -6061)), 2, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0057 : BasePool := (.leaf ⟨((-1805, -3002, -7486), (5510,
    -6061, 1102), (-5890, -4750,
    3325)), 2, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0058 : BasePool := (.node gPool6p74_pool74_part_0056
    gPool6p74_pool74_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0059 : BasePool := (.node gPool6p74_pool74_part_0055
    gPool6p74_pool74_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0060 : BasePool := (.node gPool6p74_pool74_part_0052
    gPool6p74_pool74_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0061 : BasePool := (.node gPool6p74_pool74_part_0045
    gPool6p74_pool74_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0062 : BasePool := (.node gPool6p74_pool74_part_0030
    gPool6p74_pool74_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0063 : BasePool := (.leaf ⟨((-7225, -2500, -3140),
    (1100, 4985, -6500), (3860, -6100, -4025)), 2, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0064 : BasePool := (.leaf ⟨((-5565, 990, -6030),
    (-6030, -2211, 5202), (-990, 7902, 2211)), 0, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0065 : BasePool := (.node gPool6p74_pool74_part_0063
    gPool6p74_pool74_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0066 : BasePool := (.leaf ⟨((2205, 6942, 3906),
    (-4590, -2205, 6510), (6510, -3906, 3267)), 0, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0067 : BasePool := (.leaf ⟨((6535, -1436, -4852),
    (-1660, -8095, 160), (-4780, 848, -6689)), 2, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0068 : BasePool := (.node gPool6p74_pool74_part_0066
    gPool6p74_pool74_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0069 : BasePool := (.node gPool6p74_pool74_part_0065
    gPool6p74_pool74_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0070 : BasePool := (.leaf ⟨((2335,
    -3940, 6880), (6980, 4423, 164), (-3760, 5764, 4577)), 3, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0071 : BasePool := (.leaf ⟨((4225, 3944,
    5908), (-3640, 7105, -2140), (-6100, -1508, 5369)), 3, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0072 : BasePool := (.node gPool6p74_pool74_part_0070
    gPool6p74_pool74_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0073 : BasePool := (.leaf ⟨((-5545,
    6128, -104), (-1040, -1079, -8128), (-6040, -5440, 1495)), 2, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0074 : BasePool := (.leaf ⟨((-3415,
    7312, 1784), (-2320, 841, -7888), (-7160, -3760, 1705)), 3, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0075 : BasePool := (.node gPool6p74_pool74_part_0073
    gPool6p74_pool74_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0076 : BasePool := (.node gPool6p74_pool74_part_0072
    gPool6p74_pool74_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0077 : BasePool := (.node gPool6p74_pool74_part_0069
    gPool6p74_pool74_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0078 : BasePool := (.leaf ⟨((3459, -7470, -738), (-2610,
    -435, -7830), (7038, 3510, -2541)), 0, 2, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0079 : BasePool := (.leaf ⟨((-6531, -2142, 4590), (2142,
    5619, 5670), (-4590, 5670, -3885)), 0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0080 : BasePool := (.node gPool6p74_pool74_part_0078
    gPool6p74_pool74_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0081 : BasePool := (.leaf ⟨((-2115, 3270, -7290), (-666,
    -7587, -3210), (-7962, -234, 2205)), 0, 4, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0082 : BasePool := (.leaf ⟨((819, -1242, 8130), (-7158,
    -4131, 90), (4050, -7050, -1485)), 0, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0083 : BasePool := (.node gPool6p74_pool74_part_0081
    gPool6p74_pool74_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0084 : BasePool := (.node gPool6p74_pool74_part_0080
    gPool6p74_pool74_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0085 : BasePool := (.leaf ⟨((621, -6678, -4830), (-8022,
    621, -1890), (1890, 4830, -6435)), 0, 4,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0086 : BasePool := (.leaf ⟨((-3265, -5800, -4900),
    (-7400,
    3625, 640), (1700, 4640, -6625)), 1, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0087 : BasePool := (.node gPool6p74_pool74_part_0085
    gPool6p74_pool74_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0088 : BasePool := (.leaf ⟨((-3265, 5800, 4900), (7400,
    3625, 640), (-1700, 4640, -6625)), 4, 0, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0089 : BasePool := (.leaf ⟨((3405, 4698, 5886), (7290,
    -435,
    -3870), (-1890, 6786, -4323)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0090 : BasePool := (.node gPool6p74_pool74_part_0088
    gPool6p74_pool74_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0091 : BasePool := (.node gPool6p74_pool74_part_0087
    gPool6p74_pool74_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0092 : BasePool := (.node gPool6p74_pool74_part_0084
    gPool6p74_pool74_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0093 : BasePool := (.node gPool6p74_pool74_part_0077
    gPool6p74_pool74_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0094 : BasePool := (.leaf ⟨((-4995, 594, 6558), (-6510,
    -1683, -4806), (990, -8070,
    1485)), 0, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0095 : BasePool := (.leaf ⟨((5249, -2668, -5800), (-4780,
    3335, -5860), (4232, 7076,
    575)), 1, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0096 : BasePool := (.node gPool6p74_pool74_part_0094
    gPool6p74_pool74_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0097 : BasePool := (.leaf ⟨((4927, -3464, -5660), (-1336,
    -7423, 3380), (-6500,
    -1100, -4985)), 1, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0098 : BasePool := (.leaf ⟨((2519, -6208, -4840), (7360,
    55,
    3760), (-2792, -5456,
    5545)), 1, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0099 : BasePool := (.node gPool6p74_pool74_part_0097
    gPool6p74_pool74_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0100 : BasePool := (.node gPool6p74_pool74_part_0096
    gPool6p74_pool74_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0101 : BasePool := (.leaf ⟨((967, -6644, -4820), (5356,
    -3167, 5440),
    (-6220, -3760, 3935)), 1, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0102 : BasePool := (.leaf ⟨((-1343, -2024, 7900), (7976,
    1343, 1700),
    (-1700, 7900, 1735)), 1, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0103 : BasePool := (.node gPool6p74_pool74_part_0101
    gPool6p74_pool74_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0104 : BasePool := (.leaf ⟨((4873, -4136, -5240), (-2264,
    -7127,
    3520), (-6280, -640, -5335)), 1, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0105 : BasePool := (.leaf ⟨((7615, -2360, -2180), (2104,
    -575,
    7972), (-2428, -7900, 71)), 1, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0106 : BasePool := (.node gPool6p74_pool74_part_0104
    gPool6p74_pool74_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0107 : BasePool := (.node gPool6p74_pool74_part_0103
    gPool6p74_pool74_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0108 : BasePool := (.node gPool6p74_pool74_part_0100
    gPool6p74_pool74_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0109 : BasePool := (.leaf ⟨((4255, 4540, 5440),
    (7004, -3655, -2428), (1072, 5860, -5729)), 1, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0110 : BasePool := (.leaf ⟨((-4343, -4760, 5176),
    (-5800, -1015, -5800), (3976, -6680, -2807)), 1, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0111 : BasePool := (.node gPool6p74_pool74_part_0109
    gPool6p74_pool74_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0112 : BasePool := (.leaf ⟨((-3679, -2320,
    7028), (4672, -6815, 196), (5740, 4060, 4345)), 1, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0113 : BasePool := (.leaf ⟨((-2759, -7340, -2612),
    (-6388, 545, 5216), (-4460, 3760, -5855)), 1, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0114 : BasePool := (.node gPool6p74_pool74_part_0112
    gPool6p74_pool74_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0115 : BasePool := (.node gPool6p74_pool74_part_0111
    gPool6p74_pool74_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0116 : BasePool := (.leaf ⟨((7687,
    -2516, -1700), (2516, 2687, 7400), (-1700, -7400, 3265)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0117 : BasePool := (.leaf ⟨((-5879,
    -1928, -5480), (-2440, 7895, -160), (5272, 1504, -6185)), 1, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0118 : BasePool := (.node gPool6p74_pool74_part_0116
    gPool6p74_pool74_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0119 : BasePool := (.leaf ⟨((-1985, 7780, 1960), (868,
    -1799, 8020), (7976, 2132, -385)), 1, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0120 : BasePool := (.leaf ⟨((-4295,
    -140, 7060), (-7052, 511, -4280), (-364, -8248, -385)), 1, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0121 : BasePool := (.node gPool6p74_pool74_part_0119
    gPool6p74_pool74_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0122 : BasePool := (.node gPool6p74_pool74_part_0118
    gPool6p74_pool74_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0123 : BasePool := (.node gPool6p74_pool74_part_0115
    gPool6p74_pool74_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0124 : BasePool := (.node gPool6p74_pool74_part_0108
    gPool6p74_pool74_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0125 : BasePool := (.node gPool6p74_pool74_part_0093
    gPool6p74_pool74_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0126 : BasePool := (.node gPool6p74_pool74_part_0062
    gPool6p74_pool74_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0127 : BasePool := (.leaf ⟨((-3937, 5216, 5060), (-7216,
    -3487, -2020), (860, -5380,
    6215)), 1, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0128 : BasePool := (.leaf ⟨((503, -5704, 5960), (-904,
    5897,
    5720), (-8200, -1000, -265)),
    1, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0129 : BasePool := (.node gPool6p74_pool74_part_0127
    gPool6p74_pool74_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0130 : BasePool := (.leaf ⟨((-4985, -3020, 5860), (-4108,
    7169, 200), (-5156, -2792,
    -5825)), 1, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0131 : BasePool := (.leaf ⟨((5249, -2668, 5800), (-4460,
    -6905, 860), (4568, -3676,
    -5825)), 2, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0132 : BasePool := (.node gPool6p74_pool74_part_0130
    gPool6p74_pool74_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0133 : BasePool := (.node gPool6p74_pool74_part_0129
    gPool6p74_pool74_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0134 : BasePool := (.leaf ⟨((1145, -6940, -4340), (5572,
    3871, -4720),
    (5996, -2272, 5215)), 2, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0135 : BasePool := (.leaf ⟨((-4567, 344, 6880), (344,
    -8233,
    640), (6880,
    640, 4535)), 2, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0136 : BasePool := (.node gPool6p74_pool74_part_0134
    gPool6p74_pool74_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0137 : BasePool := (.leaf ⟨((-5767, -3100, 5044), (5860,
    -1985, 5480), (-844,
    7400, 3583)), 2, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0138 : BasePool := (.leaf ⟨((3487, 5380, 5216), (-2020,
    6215, -5060), (-7216, 860,
    3937)), 2, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0139 : BasePool := (.node gPool6p74_pool74_part_0137
    gPool6p74_pool74_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0140 : BasePool := (.node gPool6p74_pool74_part_0136
    gPool6p74_pool74_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0141 : BasePool := (.node gPool6p74_pool74_part_0133
    gPool6p74_pool74_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0142 : BasePool := (.leaf ⟨((4639, 1120, -6748), (3248,
    6815,
    3364), (6020, -4540, 3385)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0143 : BasePool := (.leaf ⟨((-2687, -20, -7816), (-4780,
    -6535, 1660),
    (-6184, 5060, 2113)), 2, 2, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0144 : BasePool := (.node gPool6p74_pool74_part_0142
    gPool6p74_pool74_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0145 : BasePool := (.leaf ⟨((-6089, 5200, 2048), (-5552,
    -5975,
    -1336), (640, -2360, 7895)), 2, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0146 : BasePool := (.leaf ⟨((-3103, -6496, 4060), (7504,
    -1697,
    3020), (-1540, 4820, 6535)), 2, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0147 : BasePool := (.node gPool6p74_pool74_part_0145
    gPool6p74_pool74_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0148 : BasePool := (.node gPool6p74_pool74_part_0144
    gPool6p74_pool74_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0149 : BasePool := (.leaf ⟨((-1439, -5648, -5860),
    (-6880, -2335, 3940), (-4348, 5564, -4295)), 2, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0150 : BasePool := (.leaf ⟨((343, 976, -8200), (-8176,
    1193, -200), (1160, 8120, 1015)), 2, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0151 : BasePool := (.node gPool6p74_pool74_part_0149
    gPool6p74_pool74_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0152 : BasePool := (.leaf ⟨((2785, 7648, 1436), (-7120,
    1889, 3748), (3140, -2500, 7225)), 2, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0153 : BasePool := (.leaf ⟨((4025, -7084, -1388), (-3860,
    -3455,
    6440), (-6100, -2488, -4991)), 2, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0154 : BasePool := (.node gPool6p74_pool74_part_0152
    gPool6p74_pool74_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0155 : BasePool := (.node gPool6p74_pool74_part_0151
    gPool6p74_pool74_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0156 : BasePool := (.node gPool6p74_pool74_part_0148
    gPool6p74_pool74_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0157 : BasePool := (.node gPool6p74_pool74_part_0141
    gPool6p74_pool74_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0158 : BasePool := (.leaf ⟨((-5825,
    -2792, 5156), (-200, -7169, -4108), (5860, -3020, 4985)), 2, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0159 : BasePool := (.leaf ⟨((1705, 496,
    8072), (3760, 7255, -1240), (-7160, 3928, 1271)), 2, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0160 : BasePool := (.node gPool6p74_pool74_part_0158
    gPool6p74_pool74_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0161 : BasePool := (.leaf ⟨((1193, 4024,
    -7120), (-7624, -2057, -2440), (-2960, 6920, 3415)), 3, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0162 : BasePool := (.leaf ⟨((1375, 3500,
    7360), (-308, 7481, -3500), (-8144, 308, 1375)), 3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0163 : BasePool := (.node gPool6p74_pool74_part_0161
    gPool6p74_pool74_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0164 : BasePool := (.node gPool6p74_pool74_part_0160
    gPool6p74_pool74_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0165 : BasePool := (.leaf ⟨((1609,
    -4288, 6880), (8000, 1975, -640), (-1312, 6784, 4535)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0166 : BasePool := (.leaf ⟨((-2815, 7540,
    1880), (-6964, -3335, 2948), (3448, -580, 7489)), 3, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0167 : BasePool := (.node gPool6p74_pool74_part_0165
    gPool6p74_pool74_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0168 : BasePool := (.leaf ⟨((7073, -3200,
    -2836), (-3760, -7265, -1180), (-2036, 2300, -7673)), 3, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0169 : BasePool := (.leaf ⟨((967, 4820,
    -6644), (-6220, -3935, -3760), (-5356, 5440, 3167)), 3, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0170 : BasePool := (.node gPool6p74_pool74_part_0168
    gPool6p74_pool74_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0171 : BasePool := (.node gPool6p74_pool74_part_0167
    gPool6p74_pool74_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0172 : BasePool := (.node gPool6p74_pool74_part_0164
    gPool6p74_pool74_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0173 : BasePool := (.leaf ⟨((4729, -6580, -1628), (-5428,
    -4865, 3896), (-4060, -1160, -7105)), 3, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0174 : BasePool := (.leaf ⟨((5033, 3160, 5744), (-1960,
    -6185, 5120), (6256, -4480, -3017)), 3, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0175 : BasePool := (.node gPool6p74_pool74_part_0173
    gPool6p74_pool74_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0176 : BasePool := (.leaf ⟨((5897, -5720, -904), (-1000,
    265, -8200), (5704, 5960, -503)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0177 : BasePool := (.leaf ⟨((-2233, 4060, -6844), (-7900,
    -1985, 1400), (-956, 6920, 4417)), 3, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0178 : BasePool := (.node gPool6p74_pool74_part_0176
    gPool6p74_pool74_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0179 : BasePool := (.node gPool6p74_pool74_part_0175
    gPool6p74_pool74_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0180 : BasePool := (.leaf ⟨((1375, 308, -8144), (3500,
    -7481, 308), (-7360, -3500, -1375)), 3, 6,
    5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0181 : BasePool := (.leaf ⟨((5345, -2624, 5732), (-3760,
    4705, 5660), (-5060, -6268, 1849)), 3, 6, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0182 : BasePool := (.node gPool6p74_pool74_part_0180
    gPool6p74_pool74_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0183 : BasePool := (.leaf ⟨((3415, -4336, -6152), (2960,
    6985, -3280), (6920, -848, 4439)), 3, 6,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0184 : BasePool := (.leaf ⟨((7295, -3884, -88), (-3860,
    -7225, -1100), (440, 1012, -8191)), 3, 6, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0185 : BasePool := (.node gPool6p74_pool74_part_0183
    gPool6p74_pool74_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0186 : BasePool := (.node gPool6p74_pool74_part_0182
    gPool6p74_pool74_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0187 : BasePool := (.node gPool6p74_pool74_part_0179
    gPool6p74_pool74_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0188 : BasePool := (.node gPool6p74_pool74_part_0172
    gPool6p74_pool74_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0189 : BasePool := (.node gPool6p74_pool74_part_0157
    gPool6p74_pool74_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0190 : BasePool := (.leaf ⟨((8095, -640, -1540), (1232,
    -2849,
    7660), (-1124, -7732, -2695)), 4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0191 : BasePool := (.leaf ⟨((-7351, -368, 3760), (-1040,
    8105,
    -1240), (-3632, -1576, -7255)), 4, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0192 : BasePool := (.node gPool6p74_pool74_part_0190
    gPool6p74_pool74_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0193 : BasePool := (.leaf ⟨((4577, -164, 6880), (5764,
    -4423, -3940), (3760, 6980, -2335)), 4, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0194 : BasePool := (.leaf ⟨((-4439, 848, 6920), (-3280,
    6985,
    -2960), (-6152, -4336, -3415)), 4, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0195 : BasePool := (.node gPool6p74_pool74_part_0193
    gPool6p74_pool74_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0196 : BasePool := (.node gPool6p74_pool74_part_0192
    gPool6p74_pool74_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0197 : BasePool := (.leaf ⟨((-6569, 2408, 4400),
    (280, 7415, -3640), (-5008, -2744, -5975)), 4, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0198 : BasePool := (.leaf ⟨((-6713, 4820, 116), (3500,
    4735, 5800), (3316, 4760, -5887)), 4, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0199 : BasePool := (.node gPool6p74_pool74_part_0197
    gPool6p74_pool74_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0200 : BasePool := (.leaf ⟨((7673, -2300, -2036), (1180,
    7265, -3760), (2836, 3200, 7073)), 4, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0201 : BasePool := (.leaf ⟨((-6751, 3760, 2932), (-4768,
    -5345,
    -4124), (20, -5060, 6535)), 4, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0202 : BasePool := (.node gPool6p74_pool74_part_0200
    gPool6p74_pool74_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0203 : BasePool := (.node gPool6p74_pool74_part_0199
    gPool6p74_pool74_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0204 : BasePool := (.node gPool6p74_pool74_part_0196
    gPool6p74_pool74_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0205 : BasePool := (.leaf ⟨((-55, 7360, 3760),
    (-6976, 1975, -3968), (-4432, -3200, 6199)), 4, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0206 : BasePool := (.leaf ⟨((-3415, -2960, -6920),
    (4336, -6985, 848), (-6152, -3280, 4439)), 4, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0207 : BasePool := (.node gPool6p74_pool74_part_0205
    gPool6p74_pool74_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0208 : BasePool := (.leaf ⟨((-1015, -1160,
    -8120), (-2104, 7945, -872), (7928, 1960, -1271)), 4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0209 : BasePool := (.leaf ⟨((2689, 4820, 6152),
    (-4652, 6215, -2836), (-6280, -2540, 4735)), 4, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0210 : BasePool := (.node gPool6p74_pool74_part_0208
    gPool6p74_pool74_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0211 : BasePool := (.node gPool6p74_pool74_part_0207
    gPool6p74_pool74_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0212 : BasePool := (.leaf ⟨((-7777,
    1936, 2020), (-2336, -7777, -1540), (1540, -2020, 7865)), 4, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0213 : BasePool := (.leaf ⟨((-1799, 2132,
    -7780), (-8020, 385, 1960), (868, 7976, 1985)), 4, 4, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0214 : BasePool := (.node gPool6p74_pool74_part_0212
    gPool6p74_pool74_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0215 : BasePool := (.leaf ⟨((-2783, -4756,
    -6160), (-7756, 2233, 1780), (640, 6380, -5215)), 4, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0216 : BasePool := (.leaf ⟨((-2785, 7780, 160),
    (-580, -377, 8236), (7760, 2764, 673)), 4, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0217 : BasePool := (.node gPool6p74_pool74_part_0215
    gPool6p74_pool74_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0218 : BasePool := (.node gPool6p74_pool74_part_0214
    gPool6p74_pool74_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0219 : BasePool := (.node gPool6p74_pool74_part_0211
    gPool6p74_pool74_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0220 : BasePool := (.node gPool6p74_pool74_part_0204
    gPool6p74_pool74_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0221 : BasePool := (.leaf ⟨((5215, -16, -6412), (640,
    8225,
    500), (6380, -812, 5191)), 4, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0222 : BasePool := (.leaf ⟨((2815,
    1880, -7540), (5720, 4927, 3364), (5260, -6364, 377)), 4, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0223 : BasePool := (.node gPool6p74_pool74_part_0221
    gPool6p74_pool74_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0224 : BasePool := (.leaf ⟨((-505,
    6940, 4460), (8140, 1145, -860), (-1340, 4340, -6905)), 3, 0, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0225 : BasePool := (.leaf ⟨((2495, -4540,
    -6440), (-7868, -1799, -1780), (-424, 6668, -4865)), 2, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0226 : BasePool := (.node gPool6p74_pool74_part_0224
    gPool6p74_pool74_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0227 : BasePool := (.node gPool6p74_pool74_part_0223
    gPool6p74_pool74_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0228 : BasePool := (.leaf ⟨((6583, -4544, -2080), (-1856,
    -5417, 5960), (-4640, -4280, -5335)), 2, 4, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0229 : BasePool := (.leaf ⟨((-377, 5564, 6100), (-3364,
    5473, -5200), (-7540, -2720, 2015)), 3, 1, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0230 : BasePool := (.node gPool6p74_pool74_part_0228
    gPool6p74_pool74_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0231 : BasePool := (.leaf ⟨((-2695, 7108, -3244), (-1540,
    2881, 7592), (7660, 3080, 385)), 3, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0232 : BasePool := (.leaf ⟨((-2115, -3270, 7290), (666,
    -7587, -3210), (7962, -234, 2205)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0233 : BasePool := (.node gPool6p74_pool74_part_0231
    gPool6p74_pool74_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0234 : BasePool := (.node gPool6p74_pool74_part_0230
    gPool6p74_pool74_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0235 : BasePool := (.node gPool6p74_pool74_part_0227
    gPool6p74_pool74_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0236 : BasePool := (.leaf ⟨((-6599, 868, 4900), (1540,
    8095,
    640), (-4732, 1424, -6625)), 1, 1, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0237 : BasePool := (.leaf ⟨((-1799, -332, -8060), (5740,
    -5855, -1040), (-5668, -5824, 1505)), 1, 1, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0238 : BasePool := (.node gPool6p74_pool74_part_0236
    gPool6p74_pool74_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0239 : BasePool := (.leaf ⟨((-5695, -1960, 5660), (5432,
    1601, 6020), (-2524, 7868, 185)), 1, 1, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0240 : BasePool := (.leaf ⟨((1975, -8000, -640), (4288,
    1609, -6880), (6784, 1312, 4535)), 2, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0241 : BasePool := (.node gPool6p74_pool74_part_0239
    gPool6p74_pool74_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0242 : BasePool := (.node gPool6p74_pool74_part_0238
    gPool6p74_pool74_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0243 : BasePool := (.leaf ⟨((3583, 5044, 5480), (-844,
    -5767, 5860), (7400, -3100, -1985)), 2, 1,
    6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0244 : BasePool := (.leaf ⟨((-6185, 1960, 5120), (-3160,
    5033, -5744), (-4480, -6256, -3017)), 2, 6, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0245 : BasePool := (.node gPool6p74_pool74_part_0243
    gPool6p74_pool74_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0246 : BasePool := (.leaf ⟨((1375, -308, 8144), (-3500,
    -7481, 308), (7360, -3500, -1375)), 2, 6, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0247 : BasePool := (.leaf ⟨((-1985, -1400, -7900), (1960,
    7807, -1876), (7780, -2324, -1543)), 2, 6, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0248 : BasePool := (.node gPool6p74_pool74_part_0246
    gPool6p74_pool74_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0249 : BasePool := (.node gPool6p74_pool74_part_0245
    gPool6p74_pool74_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0250 : BasePool := (.node gPool6p74_pool74_part_0242
    gPool6p74_pool74_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0251 : BasePool := (.node gPool6p74_pool74_part_0235
    gPool6p74_pool74_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0252 : BasePool := (.node gPool6p74_pool74_part_0220
    gPool6p74_pool74_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0253 : BasePool := (.node gPool6p74_pool74_part_0189
    gPool6p74_pool74_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0254 : BasePool := (.node gPool6p74_pool74_part_0126
    gPool6p74_pool74_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0255 : BasePool := (.leaf ⟨((-6185, -1960, -5120),
    (3160, 5033, -5744), (4480, -6256, -3017)), 3, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0256 : BasePool := (.leaf ⟨((6313, -3184, 4280),
    (-4784, -6313, 2360), (2360, -4280, -6665)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0257 : BasePool := (.node gPool6p74_pool74_part_0255
    gPool6p74_pool74_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0258 : BasePool := (.leaf ⟨((-6599, -868,
    -4900), (-1540, 8095, 640), (4732, 1424, -6625)), 4, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0259 : BasePool := (.leaf ⟨((-5695, 1960, -5660),
    (-5432, 1601, 6020), (2524, 7868, 185)), 4, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0260 : BasePool := (.node gPool6p74_pool74_part_0258
    gPool6p74_pool74_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0261 : BasePool := (.node gPool6p74_pool74_part_0257
    gPool6p74_pool74_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0262 : BasePool := (.leaf ⟨((7295, 3884,
    88), (3860, -7225, -1100), (-440, 1012, -8191)), 2, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0263 : BasePool := (.leaf ⟨((-5369, 6092, -1540),
    (6220, 4865, -2440), (-892, -2744, -7745)), 4, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0264 : BasePool := (.node gPool6p74_pool74_part_0262
    gPool6p74_pool74_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0265 : BasePool := (.leaf ⟨((-589, 2698, 7790),
    (-8170, -1235, -190), (1102, -7714, 2755)), 3, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0266 : BasePool := (.leaf ⟨((7725, -2646, 1278), (1350,
    3, -8154), (2610, 7830, 435)), 0, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0267 : BasePool := (.node gPool6p74_pool74_part_0265
    gPool6p74_pool74_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0268 : BasePool := (.node gPool6p74_pool74_part_0264
    gPool6p74_pool74_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0269 : BasePool := (.node gPool6p74_pool74_part_0261
    gPool6p74_pool74_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0270 : BasePool := (.leaf ⟨((-4509, -5862,
    3690), (6138, -1341, 5370), (-3210, 5670, 5085)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0271 : BasePool := (.leaf ⟨((-2689, -3352,
    7060), (3160, -7295, -2260), (7148, 1964, 3655)), 2, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0272 : BasePool := (.node gPool6p74_pool74_part_0270
    gPool6p74_pool74_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0273 : BasePool := (.leaf ⟨((3625, 1000,
    -7360), (-7192, 2519, -3200), (1856, 7808, 1975)), 2, 1, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0274 : BasePool := (.leaf ⟨((-3103, -4060,
    6496), (7420, -3335, 1460), (1904, 6380, 4897)), 2, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0275 : BasePool := (.node gPool6p74_pool74_part_0273
    gPool6p74_pool74_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0276 : BasePool := (.node gPool6p74_pool74_part_0272
    gPool6p74_pool74_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0277 : BasePool := (.leaf ⟨((-1985,
    4060, 6920), (3556, -5945, 4508), (7192, 4060, -319)), 2, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0278 : BasePool := (.leaf ⟨((967, 7540,
    -3244), (-3860, -2465, -6880), (-7244, 2320, 3233)), 2, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0279 : BasePool := (.node gPool6p74_pool74_part_0277
    gPool6p74_pool74_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0280 : BasePool := (.leaf ⟨((4823,
    800, 6664), (2720, -7735, -1040), (6136, 2800, -4777)), 2, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0281 : BasePool := (.leaf ⟨((1537, 7540,
    -3016), (-3380, 3385, 6740), (7384, -20, 3713)), 2, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0282 : BasePool := (.node gPool6p74_pool74_part_0280
    gPool6p74_pool74_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0283 : BasePool := (.node gPool6p74_pool74_part_0279
    gPool6p74_pool74_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0284 : BasePool := (.node gPool6p74_pool74_part_0276
    gPool6p74_pool74_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0285 : BasePool := (.node gPool6p74_pool74_part_0269
    gPool6p74_pool74_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0286 : BasePool := (.leaf ⟨((-4577, -164, -6880), (-5764,
    -4423, 3940), (-3760, 6980, 2335)), 2, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0287 : BasePool := (.leaf ⟨((-2401, 7868, -800), (-7900,
    -2425, -140), (-368, 724, 8225)), 2, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0288 : BasePool := (.node gPool6p74_pool74_part_0286
    gPool6p74_pool74_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0289 : BasePool := (.leaf ⟨((-5887, 4916, -3080), (116,
    4487, 6940), (5800, 4900, -3265)), 2, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0290 : BasePool := (.leaf ⟨((-5281, -4192, 4780), (-6320,
    2785, -4540), (692, -6556, -4985)), 2, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0291 : BasePool := (.node gPool6p74_pool74_part_0289
    gPool6p74_pool74_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0292 : BasePool := (.node gPool6p74_pool74_part_0288
    gPool6p74_pool74_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0293 : BasePool := (.leaf ⟨((-6215, -860, -5380), (-5060,
    3937, 5216), (2020, 7216, -3487)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0294 : BasePool := (.leaf ⟨((-575, -1124, 8168), (-860,
    -8135, -1180), (8200, -932, 449)), 2, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0295 : BasePool := (.node gPool6p74_pool74_part_0293
    gPool6p74_pool74_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0296 : BasePool := (.leaf ⟨((-6751, 2932, -3760), (20,
    6535,
    5060), (4768, 4124, -5345)), 3, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0297 : BasePool := (.leaf ⟨((7945, 1160, 1960), (-2104,
    1015, 7928), (872, -8120, 1271)), 3, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0298 : BasePool := (.node gPool6p74_pool74_part_0296
    gPool6p74_pool74_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0299 : BasePool := (.node gPool6p74_pool74_part_0295
    gPool6p74_pool74_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0300 : BasePool := (.node gPool6p74_pool74_part_0292
    gPool6p74_pool74_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0301 : BasePool := (.leaf ⟨((-7511, 1160, -3248), (-3448,
    -2345, 7136), (80, 7840, 2615)), 3, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0302 : BasePool := (.leaf ⟨((-6089, -640, -5552), (2048,
    -7895, -1336), (-5200, -2360, 5975)), 3, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0303 : BasePool := (.node gPool6p74_pool74_part_0301
    gPool6p74_pool74_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0304 : BasePool := (.leaf ⟨((-1697, -5200, 6196), (8000,
    -2015, 500), (1196, 6100, 5447)), 3, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0305 : BasePool := (.leaf ⟨((3041, 5380, -5488), (2212,
    -6265, -4916), (-7360, 340, -3745)), 3, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0306 : BasePool := (.node gPool6p74_pool74_part_0304
    gPool6p74_pool74_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0307 : BasePool := (.node gPool6p74_pool74_part_0303
    gPool6p74_pool74_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0308 : BasePool := (.leaf ⟨((8233, 680, 256), (680,
    -6185,
    -5440), (-256, 5440, -6217)), 3, 3, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0309 : BasePool := (.leaf ⟨((4865, -140, 6680), (4876,
    -5575, -3668), (4568, 6100, -3199)), 3, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0310 : BasePool := (.node gPool6p74_pool74_part_0308
    gPool6p74_pool74_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0311 : BasePool := (.leaf ⟨((-4991, 1388, -6440), (-6100,
    -4025, 3860), (-2488, 7084, 3455)), 3, 4, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0312 : BasePool := (.leaf ⟨((1415, 2068, -7876), (6380,
    -5249, -232), (-5060, -6040, -2495)), 3, 5, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0313 : BasePool := (.node gPool6p74_pool74_part_0311
    gPool6p74_pool74_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0314 : BasePool := (.node gPool6p74_pool74_part_0310
    gPool6p74_pool74_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0315 : BasePool := (.node gPool6p74_pool74_part_0307
    gPool6p74_pool74_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0316 : BasePool := (.node gPool6p74_pool74_part_0300
    gPool6p74_pool74_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0317 : BasePool := (.node gPool6p74_pool74_part_0285
    gPool6p74_pool74_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0318 : BasePool := (.leaf ⟨((-6815, 1856, -4292), (-2960,
    -7585,
    1420), (-3620, 2708, 6919)), 3, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0319 : BasePool := (.leaf ⟨((1015, 3944, 7192), (-6440,
    -4105, 3160),
    (5080, -5992, 2569)), 3, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0320 : BasePool := (.node gPool6p74_pool74_part_0318
    gPool6p74_pool74_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0321 : BasePool := (.leaf ⟨((-6905, -2836, -3548), (2260,
    3455,
    -7160), (3940, -6952, -2111)), 3, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0322 : BasePool := (.leaf ⟨((5335, -6208, 1144), (3520,
    4169,
    6208), (-5240, -3520, 5335)), 3, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0323 : BasePool := (.node gPool6p74_pool74_part_0321
    gPool6p74_pool74_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0324 : BasePool := (.node gPool6p74_pool74_part_0320
    gPool6p74_pool74_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0325 : BasePool := (.leaf ⟨((-7895, -1504, -1928),
    (160, 6185, -5480), (2440, -5272, -5879)), 3, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0326 : BasePool := (.leaf ⟨((-4553, 496, -6880), (-5104,
    5303, 3760), (4640, 6320, -2615)), 2, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0327 : BasePool := (.node gPool6p74_pool74_part_0325
    gPool6p74_pool74_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0328 : BasePool := (.leaf ⟨((-3455, 7192, 2156),
    (-4840, -319, -6692), (-5740, -4060, 4345)), 2, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0329 : BasePool := (.leaf ⟨((-8225, 724, 368), (140,
    -2425, 7900), (800, 7868, 2401)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0330 : BasePool := (.node gPool6p74_pool74_part_0328
    gPool6p74_pool74_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0331 : BasePool := (.node gPool6p74_pool74_part_0327
    gPool6p74_pool74_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0332 : BasePool := (.node gPool6p74_pool74_part_0324
    gPool6p74_pool74_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0333 : BasePool := (.leaf ⟨((2111, 4648,
    6500), (-4280, 6335, -3140), (-6748, -2564, 4025)), 3, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0334 : BasePool := (.leaf ⟨((-4345, -6860,
    -1540), (-6412, 4609, -2440), (2884, -88, -7745)), 3, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0335 : BasePool := (.node gPool6p74_pool74_part_0333
    gPool6p74_pool74_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0336 : BasePool := (.leaf ⟨((4865, 4120,
    -5260), (-5992, 5569, -1180), (2956, 4508, 6265)), 3, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0337 : BasePool := (.leaf ⟨((-4735, -6740, 680),
    (-6700, 4537, -1684), (1000, -1516, -8063)), 3, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0338 : BasePool := (.node gPool6p74_pool74_part_0336
    gPool6p74_pool74_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0339 : BasePool := (.node gPool6p74_pool74_part_0335
    gPool6p74_pool74_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0340 : BasePool := (.leaf ⟨((3935,
    -1868, -7024), (4820, 6649, 932), (5440, -4540, 4255)), 3, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0341 : BasePool := (.leaf ⟨((1015, -2104,
    -7928), (1160, 7945, -1960), (8120, -872, 1271)), 3, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0342 : BasePool := (.node gPool6p74_pool74_part_0340
    gPool6p74_pool74_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0343 : BasePool := (.leaf ⟨((-7315,
    -3686, -1102), (-2090, 5795, -5510), (3230, -4598, -6061)), 3, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0344 : BasePool := (.leaf ⟨((-5565,
    -990, 6030), (6030, -2211, 5202), (990, 7902, 2211)), 0, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0345 : BasePool := (.node gPool6p74_pool74_part_0343
    gPool6p74_pool74_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0346 : BasePool := (.node gPool6p74_pool74_part_0342
    gPool6p74_pool74_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0347 : BasePool := (.node gPool6p74_pool74_part_0339
    gPool6p74_pool74_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0348 : BasePool := (.node gPool6p74_pool74_part_0332
    gPool6p74_pool74_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0349 : BasePool := (.leaf ⟨((2205, -6942, -3906), (4590,
    -2205, 6510), (-6510, -3906, 3267)), 0, 5, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0350 : BasePool := (.leaf ⟨((4225, -3944, -5908), (3640,
    7105, -2140), (6100, -1508, 5369)), 2, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0351 : BasePool := (.node gPool6p74_pool74_part_0349
    gPool6p74_pool74_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0352 : BasePool := (.leaf ⟨((6535, 1436, 4852), (1660,
    -8095, 160), (4780, 848, -6689)), 3, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0353 : BasePool := (.leaf ⟨((-3415, -7312, -1784), (2320,
    841, -7888), (7160, -3760, 1705)), 2, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0354 : BasePool := (.node gPool6p74_pool74_part_0352
    gPool6p74_pool74_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0355 : BasePool := (.node gPool6p74_pool74_part_0351
    gPool6p74_pool74_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0356 : BasePool := (.leaf ⟨((-5545, -6128, 104), (1040,
    -1079, -8128), (6040, -5440, 1495)), 3, 6,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0357 : BasePool := (.leaf ⟨((1827, 4350, -6786), (-6786,
    -2925, -3702), (-4350, 6390, 2925)), 0, 3, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0358 : BasePool := (.node gPool6p74_pool74_part_0356
    gPool6p74_pool74_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0359 : BasePool := (.leaf ⟨((-2551, 680, -7832), (-5032,
    6185, 2176), (6040, 5440, -1495)), 2, 3,
    12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0360 : BasePool := (.leaf ⟨((-1985, 7192, -3556), (-6920,
    319, 4508), (4060, 4060, 5945)), 2, 6, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0361 : BasePool := (.node gPool6p74_pool74_part_0359
    gPool6p74_pool74_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0362 : BasePool := (.node gPool6p74_pool74_part_0358
    gPool6p74_pool74_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0363 : BasePool := (.node gPool6p74_pool74_part_0355
    gPool6p74_pool74_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0364 : BasePool := (.leaf ⟨((-7295, -3704, 1172), (-440,
    3265, 7580), (-3860, 6628,
    -3079)), 2, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0365 : BasePool := (.leaf ⟨((-5825, 4568, 3676), (5800,
    5249, 2668), (-860, 4460, -6905)),
    3, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0366 : BasePool := (.node gPool6p74_pool74_part_0364
    gPool6p74_pool74_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0367 : BasePool := (.leaf ⟨((7585, 140, 3280), (1420,
    -7585,
    -2960), (2960, 3280, -6985)),
    3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0368 : BasePool := (.leaf ⟨((-5215, 3860, -5120), (6380,
    2465, -4640), (-640, -6880, -4535)), 2,
    0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0369 : BasePool := (.node gPool6p74_pool74_part_0367
    gPool6p74_pool74_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0370 : BasePool := (.node gPool6p74_pool74_part_0366
    gPool6p74_pool74_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0371 : BasePool := (.leaf ⟨((-7423, -3380, -1336), (1100,
    -4985, 6500), (-3464, 5660,
    4927)), 3, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0372 : BasePool := (.leaf ⟨((5729, 5860, -1072), (-2428,
    3655, 7004), (5440, -4540, 4255)),
    3, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0373 : BasePool := (.node gPool6p74_pool74_part_0371
    gPool6p74_pool74_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0374 : BasePool := (.leaf ⟨((1145, 692, -8156), (8140,
    769,
    1208), (860, -8200, -575)), 2,
    6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0375 : BasePool := (.leaf ⟨((819, 1242, -8130), (7158,
    -4131, 90), (-4050, -7050, -1485)), 0, 1, 3,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0376 : BasePool := (.node gPool6p74_pool74_part_0374
    gPool6p74_pool74_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0377 : BasePool := (.node gPool6p74_pool74_part_0373
    gPool6p74_pool74_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0378 : BasePool := (.node gPool6p74_pool74_part_0370
    gPool6p74_pool74_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0379 : BasePool := (.node gPool6p74_pool74_part_0363
    gPool6p74_pool74_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0380 : BasePool := (.node gPool6p74_pool74_part_0348
    gPool6p74_pool74_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0381 : BasePool := (.node gPool6p74_pool74_part_0317
    gPool6p74_pool74_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0382 : BasePool := (.leaf ⟨((-6531, 2142, -4590), (-2142,
    5619, 5670), (4590, 5670, -3885)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0383 : BasePool := (.leaf ⟨((621, 6678, 4830), (8022,
    621,
    -1890), (-1890, 4830, -6435)), 0, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0384 : BasePool := (.node gPool6p74_pool74_part_0382
    gPool6p74_pool74_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0385 : BasePool := (.leaf ⟨((3459, 7470, 738), (2610,
    -435,
    -7830), (-7038, 3510, -2541)), 0, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0386 : BasePool := (.leaf ⟨((3405, -4698, -5886), (-7290,
    -435,
    -3870), (1890, 6786, -4323)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0387 : BasePool := (.node gPool6p74_pool74_part_0385
    gPool6p74_pool74_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0388 : BasePool := (.node gPool6p74_pool74_part_0384
    gPool6p74_pool74_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0389 : BasePool := (.leaf ⟨((-7777, -1936, -2020),
    (2336, -7777, -1540), (-1540, -2020, 7865)), 1, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0390 : BasePool := (.leaf ⟨((-1799, -2132, 7780),
    (8020, 385, 1960), (-868, 7976, 1985)), 1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0391 : BasePool := (.node gPool6p74_pool74_part_0389
    gPool6p74_pool74_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0392 : BasePool := (.leaf ⟨((-2783, 4756, 6160),
    (7756, 2233, 1780), (-640, 6380, -5215)), 1, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0393 : BasePool := (.leaf ⟨((-6751, -3760, -2932), (4768,
    -5345, -4124), (-20, -5060, 6535)), 1, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0394 : BasePool := (.node gPool6p74_pool74_part_0392
    gPool6p74_pool74_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0395 : BasePool := (.node gPool6p74_pool74_part_0391
    gPool6p74_pool74_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0396 : BasePool := (.node gPool6p74_pool74_part_0388
    gPool6p74_pool74_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0397 : BasePool := (.leaf ⟨((-55,
    -7360, -3760), (6976, 1975, -3968), (4432, -3200, 6199)), 1, 3, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0398 : BasePool := (.leaf ⟨((7673, 2300,
    2036), (-1180, 7265, -3760), (-2836, 3200, 7073)), 1, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0399 : BasePool := (.node gPool6p74_pool74_part_0397
    gPool6p74_pool74_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0400 : BasePool := (.leaf ⟨((-6713,
    -4820, -116), (-3500, 4735, 5800), (-3316, 4760, -5887)), 1, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0401 : BasePool := (.leaf ⟨((-3415, 2960,
    6920), (-4336, -6985, 848), (6152, -3280, 4439)), 1, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0402 : BasePool := (.node gPool6p74_pool74_part_0400
    gPool6p74_pool74_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0403 : BasePool := (.node gPool6p74_pool74_part_0399
    gPool6p74_pool74_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0404 : BasePool := (.leaf ⟨((2689, -4820, -6152), (4652,
    6215, -2836), (6280, -2540, 4735)), 1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0405 : BasePool := (.leaf ⟨((-1015, 1160, 8120), (2104,
    7945, -872), (-7928, 1960, -1271)), 1, 3, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0406 : BasePool := (.node gPool6p74_pool74_part_0404
    gPool6p74_pool74_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0407 : BasePool := (.leaf ⟨((-4439, -848, -6920), (3280,
    6985, -2960), (6152, -4336, -3415)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0408 : BasePool := (.leaf ⟨((-6569, -2408, -4400), (-280,
    7415, -3640), (5008, -2744, -5975)), 1, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0409 : BasePool := (.node gPool6p74_pool74_part_0407
    gPool6p74_pool74_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0410 : BasePool := (.node gPool6p74_pool74_part_0406
    gPool6p74_pool74_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0411 : BasePool := (.node gPool6p74_pool74_part_0403
    gPool6p74_pool74_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0412 : BasePool := (.node gPool6p74_pool74_part_0396
    gPool6p74_pool74_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0413 : BasePool := (.leaf ⟨((8095, 640, 1540), (-1232,
    -2849, 7660), (1124, -7732,
    -2695)), 1, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0414 : BasePool := (.leaf ⟨((-7351, 368, -3760), (1040,
    8105, -1240), (3632, -1576,
    -7255)), 1, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0415 : BasePool := (.node gPool6p74_pool74_part_0413
    gPool6p74_pool74_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0416 : BasePool := (.leaf ⟨((4577, 164, -6880), (-5764,
    -4423, -3940), (-3760,
    6980, -2335)), 1, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0417 : BasePool := (.leaf ⟨((2815, -1880, 7540), (-5720,
    4927, 3364), (-5260, -6364,
    377)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0418 : BasePool := (.node gPool6p74_pool74_part_0416
    gPool6p74_pool74_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0419 : BasePool := (.node gPool6p74_pool74_part_0415
    gPool6p74_pool74_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0420 : BasePool := (.leaf ⟨((5215, 16, 6412), (-640,
    8225,
    500), (-6380,
    -812, 5191)), 1, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0421 : BasePool := (.leaf ⟨((-2785, -7780, -160), (580,
    -377, 8236), (-7760, 2764,
    673)), 1, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0422 : BasePool := (.node gPool6p74_pool74_part_0420
    gPool6p74_pool74_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0423 : BasePool := (.leaf ⟨((7073, 3200, 2836), (3760,
    -7265, -1180), (2036, 2300,
    -7673)), 2, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0424 : BasePool := (.leaf ⟨((-2815, -7540, -1880), (6964,
    -3335, 2948), (-3448, -580,
    7489)), 2, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0425 : BasePool := (.node gPool6p74_pool74_part_0423
    gPool6p74_pool74_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0426 : BasePool := (.node gPool6p74_pool74_part_0422
    gPool6p74_pool74_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0427 : BasePool := (.node gPool6p74_pool74_part_0419
    gPool6p74_pool74_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0428 : BasePool := (.leaf ⟨((5033, -3160, -5744), (1960,
    -6185,
    5120), (-6256, -4480, -3017)), 2, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0429 : BasePool := (.leaf ⟨((4729, 6580, 1628), (5428,
    -4865, 3896),
    (4060, -1160, -7105)), 2, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0430 : BasePool := (.node gPool6p74_pool74_part_0428
    gPool6p74_pool74_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0431 : BasePool := (.leaf ⟨((5897, 5720, 904), (1000,
    265,
    -8200),
    (-5704, 5960, -503)), 2, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0432 : BasePool := (.leaf ⟨((-2233, -4060, 6844), (7900,
    -1985, 1400), (956,
    6920, 4417)), 2, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0433 : BasePool := (.node gPool6p74_pool74_part_0431
    gPool6p74_pool74_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0434 : BasePool := (.node gPool6p74_pool74_part_0430
    gPool6p74_pool74_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0435 : BasePool := (.leaf ⟨((1609, 4288, -6880), (-8000,
    1975,
    -640), (1312, 6784, 4535)), 2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0436 : BasePool := (.leaf ⟨((1375, -3500, -7360), (308,
    7481, -3500),
    (8144, 308, 1375)), 2, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0437 : BasePool := (.node gPool6p74_pool74_part_0435
    gPool6p74_pool74_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0438 : BasePool := (.leaf ⟨((1193, -4024, 7120), (7624,
    -2057, -2440),
    (2960, 6920, 3415)), 2, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0439 : BasePool := (.leaf ⟨((5345, 2624, -5732), (3760,
    4705, 5660), (5060,
    -6268, 1849)), 2, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0440 : BasePool := (.node gPool6p74_pool74_part_0438
    gPool6p74_pool74_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0441 : BasePool := (.node gPool6p74_pool74_part_0437
    gPool6p74_pool74_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0442 : BasePool := (.node gPool6p74_pool74_part_0434
    gPool6p74_pool74_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0443 : BasePool := (.node gPool6p74_pool74_part_0427
    gPool6p74_pool74_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0444 : BasePool := (.node gPool6p74_pool74_part_0412
    gPool6p74_pool74_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0445 : BasePool := (.leaf ⟨((3415, 4336,
    6152), (-2960, 6985, -3280), (-6920, -848, 4439)), 2, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0446 : BasePool := (.leaf ⟨((-1439, 5648,
    5860), (6880, -2335, 3940), (4348, 5564, -4295)), 3, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0447 : BasePool := (.node gPool6p74_pool74_part_0445
    gPool6p74_pool74_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0448 : BasePool := (.leaf ⟨((-3103, 6496,
    -4060), (-7504, -1697, 3020), (1540, 4820, 6535)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0449 : BasePool := (.leaf ⟨((343, -976, 8200),
    (8176, 1193, -200), (-1160, 8120, 1015)), 3, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0450 : BasePool := (.node gPool6p74_pool74_part_0448
    gPool6p74_pool74_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0451 : BasePool := (.node gPool6p74_pool74_part_0447
    gPool6p74_pool74_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0452 : BasePool := (.leaf ⟨((4639,
    -1120, 6748), (-3248, 6815, 3364), (-6020, -4540, 3385)), 3, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0453 : BasePool := (.leaf ⟨((-5767, 3100,
    -5044), (-5860, -1985, 5480), (844, 7400, 3583)), 3, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0454 : BasePool := (.node gPool6p74_pool74_part_0452
    gPool6p74_pool74_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0455 : BasePool := (.leaf ⟨((3487, -5380,
    -5216), (2020, 6215, -5060), (7216, 860, 3937)), 3, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0456 : BasePool := (.leaf ⟨((-6089, -5200, -2048),
    (5552, -5975, -1336), (-640, -2360, 7895)), 3, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0457 : BasePool := (.node gPool6p74_pool74_part_0455
    gPool6p74_pool74_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0458 : BasePool := (.node gPool6p74_pool74_part_0454
    gPool6p74_pool74_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0459 : BasePool := (.node gPool6p74_pool74_part_0451
    gPool6p74_pool74_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0460 : BasePool := (.leaf ⟨((-2687, 20, 7816), (4780,
    -6535,
    1660), (6184, 5060, 2113)), 3, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0461 : BasePool := (.leaf ⟨((1145,
    6940, 4340), (-5572, 3871, -4720), (-5996, -2272, 5215)), 3, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0462 : BasePool := (.node gPool6p74_pool74_part_0460
    gPool6p74_pool74_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0463 : BasePool := (.leaf ⟨((5249, 2668, -5800), (4460,
    -6905, 860), (-4568, -3676, -5825)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0464 : BasePool := (.leaf ⟨((-4567, -344, -6880), (-344,
    -8233, 640), (-6880, 640, 4535)), 3, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0465 : BasePool := (.node gPool6p74_pool74_part_0463
    gPool6p74_pool74_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0466 : BasePool := (.node gPool6p74_pool74_part_0462
    gPool6p74_pool74_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0467 : BasePool := (.leaf ⟨((4025, 7084, 1388), (3860,
    -3455, 6440), (6100, -2488, -4991)), 3, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0468 : BasePool := (.leaf ⟨((2785, -7648, -1436), (7120,
    1889, 3748), (-3140, -2500, 7225)), 3, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0469 : BasePool := (.node gPool6p74_pool74_part_0467
    gPool6p74_pool74_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0470 : BasePool := (.leaf ⟨((1705, -496, -8072), (-3760,
    7255, -1240), (7160, 3928, 1271)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0471 : BasePool := (.leaf ⟨((-5825, 2792, -5156), (200,
    -7169, -4108), (-5860, -3020, 4985)), 3, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0472 : BasePool := (.node gPool6p74_pool74_part_0470
    gPool6p74_pool74_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0473 : BasePool := (.node gPool6p74_pool74_part_0469
    gPool6p74_pool74_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0474 : BasePool := (.node gPool6p74_pool74_part_0466
    gPool6p74_pool74_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0475 : BasePool := (.node gPool6p74_pool74_part_0459
    gPool6p74_pool74_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0476 : BasePool := (.leaf ⟨((-1985, -7780, -1960), (-868,
    -1799, 8020), (-7976, 2132,
    -385)), 4, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0477 : BasePool := (.leaf ⟨((-5879, 1928, 5480), (2440,
    7895, -160), (-5272, 1504, -6185)),
    4, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0478 : BasePool := (.node gPool6p74_pool74_part_0476
    gPool6p74_pool74_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0479 : BasePool := (.leaf ⟨((7687, 2516, 1700), (-2516,
    2687, 7400), (1700, -7400, 3265)),
    4, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0480 : BasePool := (.leaf ⟨((503, 5704, -5960), (904,
    5897,
    5720), (8200, -1000, -265)), 4, 1, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0481 : BasePool := (.node gPool6p74_pool74_part_0479
    gPool6p74_pool74_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0482 : BasePool := (.node gPool6p74_pool74_part_0478
    gPool6p74_pool74_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0483 : BasePool := (.leaf ⟨((-4295, 140, -7060), (7052,
    511,
    -4280), (364, -8248, -385)), 4,
    1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0484 : BasePool := (.leaf ⟨((-3937, -5216, -5060), (7216,
    -3487, -2020), (-860, -5380, 6215)), 4, 1,
    16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0485 : BasePool := (.node gPool6p74_pool74_part_0483
    gPool6p74_pool74_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0486 : BasePool := (.leaf ⟨((-4985, 3020, -5860), (4108,
    7169, 200), (5156, -2792, -5825)), 4,
    1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0487 : BasePool := (.leaf ⟨((-4343, 4760, -5176), (5800,
    -1015, -5800), (-3976, -6680, -2807)), 4, 3,
    6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0488 : BasePool := (.node gPool6p74_pool74_part_0486
    gPool6p74_pool74_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0489 : BasePool := (.node gPool6p74_pool74_part_0485
    gPool6p74_pool74_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0490 : BasePool := (.node gPool6p74_pool74_part_0482
    gPool6p74_pool74_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0491 : BasePool := (.leaf ⟨((4255, -4540, -5440), (-7004,
    -3655, -2428), (-1072,
    5860, -5729)), 4, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0492 : BasePool := (.leaf ⟨((7615, 2360, 2180), (-2104,
    -575, 7972), (2428, -7900,
    71)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0493 : BasePool := (.node gPool6p74_pool74_part_0491
    gPool6p74_pool74_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0494 : BasePool := (.leaf ⟨((-3679, 2320, -7028), (-4672,
    -6815, 196), (-5740, 4060,
    4345)), 4, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0495 : BasePool := (.leaf ⟨((-2759, 7340, 2612), (6388,
    545,
    5216), (4460, 3760, -5855)), 4,
    3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0496 : BasePool := (.node gPool6p74_pool74_part_0494
    gPool6p74_pool74_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0497 : BasePool := (.node gPool6p74_pool74_part_0493
    gPool6p74_pool74_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0498 : BasePool := (.leaf ⟨((4927, 3464, 5660), (1336,
    -7423, 3380), (6500, -1100,
    -4985)), 4, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0499 : BasePool := (.leaf ⟨((5249, 2668, 5800), (4780,
    3335,
    -5860), (-4232, 7076, 575)),
    4, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0500 : BasePool := (.node gPool6p74_pool74_part_0498
    gPool6p74_pool74_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0501 : BasePool := (.leaf ⟨((2519, 6208, 4840), (-7360,
    55,
    3760), (2792, -5456, 5545)), 4,
    4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0502 : BasePool := (.leaf ⟨((967, 6644, 4820), (-5356,
    -3167, 5440), (6220, -3760, 3935)), 4, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0503 : BasePool := (.node gPool6p74_pool74_part_0501
    gPool6p74_pool74_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0504 : BasePool := (.node gPool6p74_pool74_part_0500
    gPool6p74_pool74_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0505 : BasePool := (.node gPool6p74_pool74_part_0497
    gPool6p74_pool74_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0506 : BasePool := (.node gPool6p74_pool74_part_0490
    gPool6p74_pool74_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0507 : BasePool := (.node gPool6p74_pool74_part_0475
    gPool6p74_pool74_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0508 : BasePool := (.node gPool6p74_pool74_part_0444
    gPool6p74_pool74_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0509 : BasePool := (.node gPool6p74_pool74_part_0381
    gPool6p74_pool74_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p74_pool74_part_0510 : BasePool := (.node gPool6p74_pool74_part_0254
    gPool6p74_pool74_part_0509)

/-- Generated certificate root. -/
noncomputable def pool74 : BasePool := gPool6p74_pool74_part_0510

theorem pool74_ok : poolValid 19 29 dirs19 dirs29 pool74 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
