/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p77 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool77` for the quad geo pool6p77 case. -/
noncomputable abbrev gPool6p77_pool77_part_0000 : BasePool := (.leaf ⟨((-2695, 5828, 5204), (-3740,
    3871, -6272), (-6860, -4400, 1375)), 1, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0001 : BasePool := (.leaf ⟨((2825, -5704, -5272), (2360,
    5975, -5200), (7400, 272, 3671)), 1, 5, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0002 : BasePool := (.node gPool6p77_pool77_part_0000
    gPool6p77_pool77_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0003 : BasePool := (.leaf ⟨((-6905, -3716, -2612), (3940,
    -7265, -80), (-2260, -1312, 7841)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0004 : BasePool := (.leaf ⟨((1865, -3760, -7120), (-7120,
    -4183, 344), (-3760, 6056, -4183)), 1, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0005 : BasePool := (.node gPool6p77_pool77_part_0003
    gPool6p77_pool77_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0006 : BasePool := (.node gPool6p77_pool77_part_0002
    gPool6p77_pool77_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0007 : BasePool := (.leaf ⟨((-1015, -2488,
    -7816), (-8120, -809, 1312), (-1160, 7840, -2345)), 1, 6, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0008 : BasePool := (.leaf ⟨((7105, -1160,
    -4060), (-472, 7679, -3020), (4196, 2828, 6535)), 2, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0009 : BasePool := (.node gPool6p77_pool77_part_0007
    gPool6p77_pool77_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0010 : BasePool := (.leaf ⟨((8057, 476,
    1780), (-1124, -5057, 6440), (1460, -6520, -4865)), 2, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0011 : BasePool := (.leaf ⟨((-1079, 8128, 1040),
    (-5440, -1495, 6040), (6128, 104, 5545)), 2, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0012 : BasePool := (.node gPool6p77_pool77_part_0010
    gPool6p77_pool77_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0013 : BasePool := (.node gPool6p77_pool77_part_0009
    gPool6p77_pool77_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0014 : BasePool := (.node gPool6p77_pool77_part_0006
    gPool6p77_pool77_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0015 : BasePool := (.leaf ⟨((-5897, 4504, -3640), (-4904,
    -6647, -280), (-3080, 1960, 7415)), 2, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0016 : BasePool := (.leaf ⟨((4183, -6440, 3056), (5800,
    1015, -5800), (4144, 5080, 5033)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0017 : BasePool := (.node gPool6p77_pool77_part_0015
    gPool6p77_pool77_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0018 : BasePool := (.leaf ⟨((4193, -7024, 1180), (5824,
    2593, -5260), (4100, 3500, 6265)), 2, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0019 : BasePool := (.leaf ⟨((2401,
    -368, -7900), (800, 8225, -140), (7868, -724, 2425)), 2, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0020 : BasePool := (.node gPool6p77_pool77_part_0018
    gPool6p77_pool77_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0021 : BasePool := (.node gPool6p77_pool77_part_0017
    gPool6p77_pool77_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0022 : BasePool := (.leaf ⟨((-6815, 1120, -4540), (-3248,
    4639, 6020), (3364, 6748, -3385)), 2, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0023 : BasePool := (.leaf ⟨((-5945, 4060, -4060), (-3332,
    -7199, -2320), (-4676, -32, 6815)), 2, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0024 : BasePool := (.node gPool6p77_pool77_part_0022
    gPool6p77_pool77_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0025 : BasePool := (.leaf ⟨((2785, -6980, 3440), (3812,
    4409, 5860), (-6784, -388, 4705)), 2, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0026 : BasePool := (.leaf ⟨((1975, -5312, -6016), (-8000,
    -809, -1912), (640, 6280, -5335)), 2, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0027 : BasePool := (.node gPool6p77_pool77_part_0025
    gPool6p77_pool77_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0028 : BasePool := (.node gPool6p77_pool77_part_0024
    gPool6p77_pool77_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0029 : BasePool := (.node gPool6p77_pool77_part_0021
    gPool6p77_pool77_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0030 : BasePool := (.node gPool6p77_pool77_part_0014
    gPool6p77_pool77_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0031 : BasePool := (.leaf ⟨((575, -5608, -6044), (-5800,
    4031, -4292), (5860, 4540, -3655)),
    2, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0032 : BasePool := (.leaf ⟨((2335, -6980, -3760), (3940,
    4423, -5764), (6880, -164, 4577)), 2, 6,
    4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0033 : BasePool := (.node gPool6p77_pool77_part_0031
    gPool6p77_pool77_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0034 : BasePool := (.leaf ⟨((6313, -3016, -4400), (-3784,
    -7337, -400), (-3760, 2320, -6985)), 3,
    1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0035 : BasePool := (.leaf ⟨((6727, -1564, 4540), (2564,
    7777, -1120), (-4060, 2320, 6815)), 3, 1, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0036 : BasePool := (.node gPool6p77_pool77_part_0034
    gPool6p77_pool77_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0037 : BasePool := (.node gPool6p77_pool77_part_0033
    gPool6p77_pool77_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0038 : BasePool := (.leaf ⟨((-5215, 1780, -6160), (-1172,
    -8071, -1340), (-6304, 28, 5345)),
    3, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0039 : BasePool := (.leaf ⟨((-7745, -1660, -2360),
    (-2876,
    4985, 5932), (232, 6380, -5249)), 3, 2,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0040 : BasePool := (.node gPool6p77_pool77_part_0038
    gPool6p77_pool77_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0041 : BasePool := (.leaf ⟨((-5191, -6380, 812), (6412,
    -5215, 16), (500, 640, 8225)), 3, 2, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0042 : BasePool := (.leaf ⟨((6905, -4340, 1340), (4084,
    4865, -5288), (1988, 5080, 6209)), 3, 2, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0043 : BasePool := (.node gPool6p77_pool77_part_0041
    gPool6p77_pool77_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0044 : BasePool := (.node gPool6p77_pool77_part_0040
    gPool6p77_pool77_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0045 : BasePool := (.node gPool6p77_pool77_part_0037
    gPool6p77_pool77_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0046 : BasePool := (.leaf ⟨((6199, -3760, -3968), (-4432,
    55, -6976), (3200, 7360, -1975)),
    3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0047 : BasePool := (.leaf ⟨((5825, -860, -5800), (-3356,
    6215, -4292), (4808, 5380, 4031)), 3, 3,
    9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0048 : BasePool := (.node gPool6p77_pool77_part_0046
    gPool6p77_pool77_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0049 : BasePool := (.leaf ⟨((-6457, -2180, 4676), (1540,
    6335, 5080), (-4924, 4840, -4543)), 3, 3,
    18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0050 : BasePool := (.leaf ⟨((6535, 20, -5060), (2932,
    -6751,
    3760), (-4124, -4768, -5345)), 3, 4, 8,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0051 : BasePool := (.node gPool6p77_pool77_part_0049
    gPool6p77_pool77_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0052 : BasePool := (.node gPool6p77_pool77_part_0048
    gPool6p77_pool77_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0053 : BasePool := (.leaf ⟨((3031, -3808, -6680), (2720,
    -6185, 4760), (-7192, -3944,
    -1015)), 3, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0054 : BasePool := (.leaf ⟨((8225, -500, -640), (-212,
    -7609, 3220), (-784, -3188,
    -7585)), 3, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0055 : BasePool := (.node gPool6p77_pool77_part_0053
    gPool6p77_pool77_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0056 : BasePool := (.leaf ⟨((6335, -5180, 1160), (-4988,
    -5191, 4060), (-1816,
    -3812, -7105)), 3, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0057 : BasePool := (.leaf ⟨((7673, 2836, -1180), (2036,
    -7073, -3760), (-2300,
    3200, -7265)), 3, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0058 : BasePool := (.node gPool6p77_pool77_part_0056
    gPool6p77_pool77_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0059 : BasePool := (.node gPool6p77_pool77_part_0055
    gPool6p77_pool77_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0060 : BasePool := (.node gPool6p77_pool77_part_0052
    gPool6p77_pool77_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0061 : BasePool := (.node gPool6p77_pool77_part_0045
    gPool6p77_pool77_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0062 : BasePool := (.node gPool6p77_pool77_part_0030
    gPool6p77_pool77_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0063 : BasePool := (.leaf ⟨((3385, -6748,
    3364), (6020, 4639, 3248), (-4540, 1120, 6815)), 3, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0064 : BasePool := (.leaf ⟨((-7175, -388, 4084),
    (4100, -959, 7112), (140, 8200, 1025)), 3, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0065 : BasePool := (.node gPool6p77_pool77_part_0063
    gPool6p77_pool77_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0066 : BasePool := (.leaf ⟨((-8225, 500, -640),
    (812, 5191, -6380), (16, -6412, -5215)), 4, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0067 : BasePool := (.leaf ⟨((-7673, -2164, 2180), (-2764,
    7423, -2360), (-1340, -2920, -7615)), 4, 1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0068 : BasePool := (.node gPool6p77_pool77_part_0066
    gPool6p77_pool77_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0069 : BasePool := (.node gPool6p77_pool77_part_0065
    gPool6p77_pool77_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0070 : BasePool := (.leaf ⟨((-7489, -1880,
    -2948), (3448, -2815, -6964), (580, -7540, 3335)), 4, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0071 : BasePool := (.leaf ⟨((6433, 5120, -844),
    (-4720, 5215, -4340), (-2156, 3860, 6983)), 4, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0072 : BasePool := (.node gPool6p77_pool77_part_0070
    gPool6p77_pool77_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0073 : BasePool := (.leaf ⟨((-3905, 7160,
    1340), (904, 1985, -7972), (-7228, -3620, -1721)), 4, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0074 : BasePool := (.leaf ⟨((-545, 8240, -340),
    (3616, 545, 7412), (7412, 340, -3641)), 4, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0075 : BasePool := (.node gPool6p77_pool77_part_0073
    gPool6p77_pool77_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0076 : BasePool := (.node gPool6p77_pool77_part_0072
    gPool6p77_pool77_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0077 : BasePool := (.node gPool6p77_pool77_part_0069
    gPool6p77_pool77_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0078 : BasePool := (.leaf ⟨((-6583,
    -4640, -1856), (2080, -5335, 5960), (-4544, 4280, 5417)), 4, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0079 : BasePool := (.leaf ⟨((4417,
    -5656, 4100), (-4456, -6017, -3500), (5380, -340, -6265)), 4, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0080 : BasePool := (.node gPool6p77_pool77_part_0078
    gPool6p77_pool77_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0081 : BasePool := (.leaf ⟨((5153, -4304, -4820), (6304,
    4703, 2540), (1420, -5260, 6215)), 4, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0082 : BasePool := (.leaf ⟨((4865, 424, -6668), (-6440,
    2495, -4540), (1780, 7868, 1799)), 4, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0083 : BasePool := (.node gPool6p77_pool77_part_0081
    gPool6p77_pool77_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0084 : BasePool := (.node gPool6p77_pool77_part_0080
    gPool6p77_pool77_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0085 : BasePool := (.leaf ⟨((1985, -7400, 3100), (-5480,
    -3583, -5044), (5860, -844, -5767)), 4, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0086 : BasePool := (.leaf ⟨((-7895, 2048, -1336), (-640,
    -6089, -5552), (-2360, -5200, 5975)), 4, 5, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0087 : BasePool := (.node gPool6p77_pool77_part_0085
    gPool6p77_pool77_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0088 : BasePool := (.leaf ⟨((4865, -6452, -1736), (3020,
    4039, -6548), (5960, 3220, 4735)), 4, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0089 : BasePool := (.leaf ⟨((7865, 2044, -1508), (-1540,
    -65, -8120), (-2020, 8008, 319)), 4, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0090 : BasePool := (.node gPool6p77_pool77_part_0088
    gPool6p77_pool77_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0091 : BasePool := (.node gPool6p77_pool77_part_0087
    gPool6p77_pool77_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0092 : BasePool := (.node gPool6p77_pool77_part_0084
    gPool6p77_pool77_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0093 : BasePool := (.node gPool6p77_pool77_part_0077
    gPool6p77_pool77_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0094 : BasePool := (.leaf ⟨((-1375, 2848, 7636), (-400,
    7711, -2948), (-8140, -860,
    -1145)), 4, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0095 : BasePool := (.leaf ⟨((1235, 8170, 190), (-2698,
    589,
    -7790), (-7714, 1102, 2755)),
    4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0096 : BasePool := (.node gPool6p77_pool77_part_0094
    gPool6p77_pool77_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0097 : BasePool := (.leaf ⟨((-3905, 7160, -1340), (-5240,
    -1705, 6160), (5060, 3760,
    5345)), 3, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0098 : BasePool := (.leaf ⟨((-5855, -3760, -4460), (1040,
    5545, -6040), (5740, -4840,
    -3455)), 3, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0099 : BasePool := (.node gPool6p77_pool77_part_0097
    gPool6p77_pool77_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0100 : BasePool := (.node gPool6p77_pool77_part_0096
    gPool6p77_pool77_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0101 : BasePool := (.leaf ⟨((185, 1820, -8060), (-7228,
    -3871, -1040),
    (-4004, 7072, 1505)), 2, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0102 : BasePool := (.leaf ⟨((2111, -6748, -4280), (-6500,
    -4025, 3140),
    (-4648, 2564, -6335)), 2, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0103 : BasePool := (.node gPool6p77_pool77_part_0101
    gPool6p77_pool77_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0104 : BasePool := (.leaf ⟨((-7241, 2912, 2720), (-2720,
    -7735,
    1040), (2912, 16, 7735)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0105 : BasePool := (.leaf ⟨((1975, 3200, -7360), (3968,
    6199, 3760),
    (6976, -4432, -55)), 4, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0106 : BasePool := (.node gPool6p77_pool77_part_0104
    gPool6p77_pool77_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0107 : BasePool := (.node gPool6p77_pool77_part_0103
    gPool6p77_pool77_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0108 : BasePool := (.node gPool6p77_pool77_part_0100
    gPool6p77_pool77_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0109 : BasePool := (.leaf ⟨((6265, -5380, -340),
    (-2212, -3041, 7360), (-4916, -5488, -3745)), 4, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0110 : BasePool := (.leaf ⟨((1505, -7040, 4060),
    (-2992, -4319, -6380), (7556, -308, -3335)), 4, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0111 : BasePool := (.node gPool6p77_pool77_part_0109
    gPool6p77_pool77_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0112 : BasePool := (.leaf ⟨((-7415, 2408,
    2744), (280, 6569, -5008), (-3640, -4400, -5975)), 4, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0113 : BasePool := (.leaf ⟨((6265, -5380, -340),
    (-4100, -4417, -5656), (3500, 4456, -6017)), 4, 5, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0114 : BasePool := (.node gPool6p77_pool77_part_0112
    gPool6p77_pool77_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0115 : BasePool := (.node gPool6p77_pool77_part_0111
    gPool6p77_pool77_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0116 : BasePool := (.leaf ⟨((6525,
    -4722, 1854), (-2610, -5715, -5370), (4350, 3654, -6003)), 0, 5, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0117 : BasePool := (.leaf ⟨((-3935,
    -5440, 4820), (2720, -6185, -4760), (6740, -680, 4735)), 4, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0118 : BasePool := (.node gPool6p77_pool77_part_0116
    gPool6p77_pool77_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0119 : BasePool := (.leaf ⟨((7155,
    4014, 1002), (2190, -5373, 5886), (3510, -4830, -5715)), 0, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0120 : BasePool := (.leaf ⟨((5235, 4950,
    4050), (-6390, 4269, 3042), (-270, -5058, 6531)), 0, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0121 : BasePool := (.node gPool6p77_pool77_part_0119
    gPool6p77_pool77_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0122 : BasePool := (.node gPool6p77_pool77_part_0118
    gPool6p77_pool77_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0123 : BasePool := (.node gPool6p77_pool77_part_0115
    gPool6p77_pool77_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0124 : BasePool := (.node gPool6p77_pool77_part_0108
    gPool6p77_pool77_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0125 : BasePool := (.node gPool6p77_pool77_part_0093
    gPool6p77_pool77_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0126 : BasePool := (.node gPool6p77_pool77_part_0062
    gPool6p77_pool77_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0127 : BasePool := (.leaf ⟨((5161, 4648, -4480), (-6440,
    4105, -3160), (448, 5464, 6185)),
    2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0128 : BasePool := (.leaf ⟨((-5663, 6016, -220), (-16,
    287,
    8260), (6020, 5660, -185)), 2, 1, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0129 : BasePool := (.node gPool6p77_pool77_part_0127
    gPool6p77_pool77_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0130 : BasePool := (.leaf ⟨((-4001, 7120, 1268), (-7232,
    -3935, -724), (-20, -1460, 8135)), 2, 3,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0131 : BasePool := (.leaf ⟨((7679, -472, -3020), (-1160,
    7105, -4060), (2828, 4196, 6535)), 2, 4, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0132 : BasePool := (.node gPool6p77_pool77_part_0130
    gPool6p77_pool77_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0133 : BasePool := (.node gPool6p77_pool77_part_0129
    gPool6p77_pool77_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0134 : BasePool := (.leaf ⟨((-6209, -1988, -5080),
    (-1340,
    -6905, 4340), (-5288, 4084,
    4865)), 2, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0135 : BasePool := (.leaf ⟨((-7105, -1960, -3740),
    (-2552,
    -3839, 6860), (-3364, 7052,
    2695)), 2, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0136 : BasePool := (.node gPool6p77_pool77_part_0134
    gPool6p77_pool77_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0137 : BasePool := (.leaf ⟨((1705, -1784, -7888), (7160,
    -3415, 2320), (-3760,
    -7312, 841)), 2, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0138 : BasePool := (.leaf ⟨((-3385, 3380, -6740), (-7540,
    -1537, 3016), (-20, 7384,
    3713)), 2, 6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0139 : BasePool := (.node gPool6p77_pool77_part_0137
    gPool6p77_pool77_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0140 : BasePool := (.node gPool6p77_pool77_part_0136
    gPool6p77_pool77_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0141 : BasePool := (.node gPool6p77_pool77_part_0133
    gPool6p77_pool77_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0142 : BasePool := (.leaf ⟨((-7511, -2320, -2552), (3152,
    -2135,
    -7336), (1400, -7640, 2825)), 3, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0143 : BasePool := (.leaf ⟨((6313, -3184, -4280), (-4784,
    -6313,
    -2360), (-2360, 4280, -6665)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0144 : BasePool := (.node gPool6p77_pool77_part_0142
    gPool6p77_pool77_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0145 : BasePool := (.leaf ⟨((7225, -2500, -3140), (-2428,
    -7871, 680), (-3196, 328, -7615)), 3, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0146 : BasePool := (.leaf ⟨((7039, 2348, 3640), (3500,
    -7175,
    -2140), (2552, 3364, -7105)), 3, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0147 : BasePool := (.node gPool6p77_pool77_part_0145
    gPool6p77_pool77_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0148 : BasePool := (.node gPool6p77_pool77_part_0144
    gPool6p77_pool77_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0149 : BasePool := (.leaf ⟨((-5215, 4720, 4340),
    (2272, -3871, 6940), (5996, 5572, 1145)), 3, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0150 : BasePool := (.leaf ⟨((-7615, 2920, 1340), (1432,
    -1, 8140), (2876, 7732, -505)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0151 : BasePool := (.node gPool6p77_pool77_part_0149
    gPool6p77_pool77_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0152 : BasePool := (.leaf ⟨((7895, -2360, -640), (-1592,
    -3319, -7400), (1856, 7192, -3625)), 3, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0153 : BasePool := (.leaf ⟨((5855, -4460, 3760), (2612,
    -2759,
    -7340), (5216, 6388, -545)), 4, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0154 : BasePool := (.node gPool6p77_pool77_part_0152
    gPool6p77_pool77_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0155 : BasePool := (.node gPool6p77_pool77_part_0151
    gPool6p77_pool77_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0156 : BasePool := (.node gPool6p77_pool77_part_0148
    gPool6p77_pool77_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0157 : BasePool := (.node gPool6p77_pool77_part_0141
    gPool6p77_pool77_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0158 : BasePool := (.leaf ⟨((-7687,
    1420, -2684), (3020, 2815, -7160), (-316, -7640, -3137)), 4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0159 : BasePool := (.leaf ⟨((6905, 3940,
    2260), (-3716, 7265, -1312), (-2612, 80, 7841)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0160 : BasePool := (.node gPool6p77_pool77_part_0158
    gPool6p77_pool77_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0161 : BasePool := (.leaf ⟨((-4537, 6740,
    1516), (6700, 4735, -1000), (-1684, 680, -8063)), 2, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0162 : BasePool := (.leaf ⟨((-1271, 872, -8120),
    (-1960, 7945, 1160), (7928, 2104, -1015)), 3, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0163 : BasePool := (.node gPool6p77_pool77_part_0161
    gPool6p77_pool77_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0164 : BasePool := (.node gPool6p77_pool77_part_0160
    gPool6p77_pool77_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0165 : BasePool := (.leaf ⟨((-599, 8240,
    232), (-3632, -55, -7424), (-7400, -640, 3625)), 3, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0166 : BasePool := (.leaf ⟨((2975, -2300, 7360),
    (-2300, 7265, 3200), (-7360, -3200, 1975)), 4, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0167 : BasePool := (.node gPool6p77_pool77_part_0165
    gPool6p77_pool77_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0168 : BasePool := (.leaf ⟨((-6045, -4410,
    -3510), (-3114, -1677, 7470), (-4698, 6786, -435)), 0, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0169 : BasePool := (.leaf ⟨((4995, 5478,
    3654), (6390, -2925, -4350), (-1590, 5454, -6003)), 0, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0170 : BasePool := (.node gPool6p77_pool77_part_0168
    gPool6p77_pool77_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0171 : BasePool := (.node gPool6p77_pool77_part_0167
    gPool6p77_pool77_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0172 : BasePool := (.node gPool6p77_pool77_part_0164
    gPool6p77_pool77_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0173 : BasePool := (.leaf ⟨((-1505, -6416, 4988), (7040,
    1505, 4060), (-4060, 4988, 5191)), 2, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0174 : BasePool := (.leaf ⟨((-1415, -220, 8140), (4708,
    6719, 1000), (-6644, 4808, -1025)), 3, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0175 : BasePool := (.node gPool6p77_pool77_part_0173
    gPool6p77_pool77_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0176 : BasePool := (.leaf ⟨((2825, 3464, 6952), (2360,
    6665,
    -4280), (-7400, 3448, 1289)), 2, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0177 : BasePool := (.leaf ⟨((-2465, -6880, -3860), (7888,
    -2209, -1100), (-116, -4012, 7225)), 3, 4, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0178 : BasePool := (.node gPool6p77_pool77_part_0176
    gPool6p77_pool77_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0179 : BasePool := (.node gPool6p77_pool77_part_0175
    gPool6p77_pool77_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0180 : BasePool := (.leaf ⟨((-2465, -7060, 3520), (-7540,
    3193, 1124), (-2320, -2876, -7393)), 3, 5, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0181 : BasePool := (.leaf ⟨((991, 6100, -5488), (-6412,
    4025, 3316), (5120, 3860, 5215)), 2, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0182 : BasePool := (.node gPool6p77_pool77_part_0180
    gPool6p77_pool77_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0183 : BasePool := (.leaf ⟨((7801, 2668, -580), (-2260,
    7295, 3160), (1532, -2824, 7615)), 2, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0184 : BasePool := (.leaf ⟨((6985, -2960, -3280), (400,
    -5687, 5984), (-4400, -5216, -4663)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0185 : BasePool := (.node gPool6p77_pool77_part_0183
    gPool6p77_pool77_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0186 : BasePool := (.node gPool6p77_pool77_part_0182
    gPool6p77_pool77_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0187 : BasePool := (.node gPool6p77_pool77_part_0179
    gPool6p77_pool77_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0188 : BasePool := (.node gPool6p77_pool77_part_0172
    gPool6p77_pool77_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0189 : BasePool := (.node gPool6p77_pool77_part_0157
    gPool6p77_pool77_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0190 : BasePool := (.leaf ⟨((-1345, -8060, -1240), (3844,
    -1735, 7108),
    (-7192, 580, 4031)), 3, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0191 : BasePool := (.leaf ⟨((-959, 3512, 7420), (6520,
    4865,
    -1460), (-4988,
    5684, -3335)), 3, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0192 : BasePool := (.node gPool6p77_pool77_part_0190
    gPool6p77_pool77_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0193 : BasePool := (.leaf ⟨((3335, -4988, -5684), (1820,
    6559, -4688),
    (7340, 640, 3745)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0194 : BasePool := (.leaf ⟨((65, 280, -8260), (3752,
    -7361,
    -220), (-7364,
    -3748, -185)), 3, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0195 : BasePool := (.node gPool6p77_pool77_part_0193
    gPool6p77_pool77_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0196 : BasePool := (.node gPool6p77_pool77_part_0192
    gPool6p77_pool77_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0197 : BasePool := (.leaf ⟨((-5335, -4280, -4640),
    (-5240,
    -385,
    6380), (-3520, 7060, -2465)), 4, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0198 : BasePool := (.leaf ⟨((-5663, -16, -6020), (-6016,
    -287, 5660),
    (-220, 8260, 185)), 3, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0199 : BasePool := (.node gPool6p77_pool77_part_0197
    gPool6p77_pool77_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0200 : BasePool := (.leaf ⟨((6335, -3140, 4280), (5180,
    5113, -3916),
    (-1160, 5684, 5887)), 3, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0201 : BasePool := (.leaf ⟨((2015, -2720, 7540), (-7312,
    -3809, 580), (3284,
    -6812, -3335)), 4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0202 : BasePool := (.node gPool6p77_pool77_part_0200
    gPool6p77_pool77_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0203 : BasePool := (.node gPool6p77_pool77_part_0199
    gPool6p77_pool77_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0204 : BasePool := (.node gPool6p77_pool77_part_0196
    gPool6p77_pool77_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0205 : BasePool := (.leaf ⟨((1735, -8060, -580), (3844,
    1345, -7192), (7108, 1240, 4031)), 2, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0206 : BasePool := (.leaf ⟨((-3335, 6380, 4060), (7532,
    3199,
    1160), (-676, 4168, -7105)), 3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0207 : BasePool := (.node gPool6p77_pool77_part_0205
    gPool6p77_pool77_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0208 : BasePool := (.leaf ⟨((-4985, 5660, 3380), (4780,
    185,
    6740), (4540, 6020, -3385)), 4, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0209 : BasePool := (.leaf ⟨((-1025, -1000, -8140),
    (-8200,
    265, 1000),
    (140, 8200, -1025)), 4, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0210 : BasePool := (.node gPool6p77_pool77_part_0208
    gPool6p77_pool77_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0211 : BasePool := (.node gPool6p77_pool77_part_0207
    gPool6p77_pool77_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0212 : BasePool := (.leaf ⟨((7745, -1540, 2440), (2884,
    4345,
    -6412), (-88, 6860, 4609)), 2, 3, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0213 : BasePool := (.leaf ⟨((4831, 6292, -2320), (-3380,
    -185, -7540),
    (-5792, 5356, 2465)), 2, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0214 : BasePool := (.node gPool6p77_pool77_part_0212
    gPool6p77_pool77_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0215 : BasePool := (.leaf ⟨((6185, -3808, -3944), (-2720,
    3031,
    -7192), (4760, 6680, 1015)), 2, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0216 : BasePool := (.leaf ⟨((-7105, 1960, 3740), (2552,
    -3839, 6860),
    (3364, 7052, 2695)), 3, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0217 : BasePool := (.node gPool6p77_pool77_part_0215
    gPool6p77_pool77_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0218 : BasePool := (.node gPool6p77_pool77_part_0214
    gPool6p77_pool77_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0219 : BasePool := (.node gPool6p77_pool77_part_0211
    gPool6p77_pool77_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0220 : BasePool := (.node gPool6p77_pool77_part_0204
    gPool6p77_pool77_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0221 : BasePool := (.leaf ⟨((-7585, -2960,
    -1420), (1856, -6815, 4292), (-2708, 3620, 6919)), 3, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0222 : BasePool := (.leaf ⟨((6215, 5260, -1420),
    (2540, -4703, -6304), (-4820, 4304, -5153)), 3, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0223 : BasePool := (.node gPool6p77_pool77_part_0221
    gPool6p77_pool77_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0224 : BasePool := (.leaf ⟨((7105, 3944,
    -1508), (1960, -5695, -5660), (-3740, 4508, -5831)), 3, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0225 : BasePool := (.leaf ⟨((5345, 6160,
    -1340), (-1792, 3169, 7420), (6044, -4508, 3385)), 4, 1, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0226 : BasePool := (.node gPool6p77_pool77_part_0224
    gPool6p77_pool77_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0227 : BasePool := (.node gPool6p77_pool77_part_0223
    gPool6p77_pool77_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0228 : BasePool := (.leaf ⟨((6215, -2540, -4820), (-2836,
    4735, -6152), (4652, 6280, 2689)), 4, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0229 : BasePool := (.leaf ⟨((-2135, -4720, 6440), (7760,
    343, 2824), (-1880, 6776, 4343)), 4, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0230 : BasePool := (.node gPool6p77_pool77_part_0228
    gPool6p77_pool77_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0231 : BasePool := (.leaf ⟨((-5715, 5370, 2610), (3510,
    99,
    7482), (4830, 6282, -2349)), 0, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0232 : BasePool := (.leaf ⟨((-5715,
    -5370, -2610), (-3510, 99, 7482), (-4830, 6282, -2349)), 0, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0233 : BasePool := (.node gPool6p77_pool77_part_0231
    gPool6p77_pool77_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0234 : BasePool := (.node gPool6p77_pool77_part_0230
    gPool6p77_pool77_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0235 : BasePool := (.node gPool6p77_pool77_part_0227
    gPool6p77_pool77_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0236 : BasePool := (.leaf ⟨((1601, -5432, 6020), (1960,
    -5695, -5660), (7868, 2524, 185)), 3, 1, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0237 : BasePool := (.leaf ⟨((-4735, 6712, -916), (680,
    -641,
    -8212), (-6740, -4780, -185)), 3, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0238 : BasePool := (.node gPool6p77_pool77_part_0236
    gPool6p77_pool77_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0239 : BasePool := (.leaf ⟨((6049, 20, -5632), (-5132,
    -3385, -5524), (-2320, 7540, -2465)), 4, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0240 : BasePool := (.leaf ⟨((-1975, -7808, -1856), (3200,
    -2519, 7192), (-7360, 1000, 3625)), 4, 6, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0241 : BasePool := (.node gPool6p77_pool77_part_0239
    gPool6p77_pool77_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0242 : BasePool := (.node gPool6p77_pool77_part_0238
    gPool6p77_pool77_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0243 : BasePool := (.leaf ⟨((-4509, -5862, -3690), (6138,
    -1341, -5370), (3210, -5670, 5085)), 0, 1, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0244 : BasePool := (.leaf ⟨((841, 2320, 7888), (-7888,
    2465,
    116), (-2320, -7540, 2465)), 1, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0245 : BasePool := (.node gPool6p77_pool77_part_0243
    gPool6p77_pool77_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0246 : BasePool := (.leaf ⟨((7277, -3686, 1330), (3914,
    6973, -2090), (-190, 2470, 7885)), 4, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0247 : BasePool := (.leaf ⟨((2495, 6040, 5060), (6440,
    1495,
    -4960), (-4540, 5440, -4255)), 3, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0248 : BasePool := (.node gPool6p77_pool77_part_0246
    gPool6p77_pool77_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0249 : BasePool := (.node gPool6p77_pool77_part_0245
    gPool6p77_pool77_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0250 : BasePool := (.node gPool6p77_pool77_part_0242
    gPool6p77_pool77_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0251 : BasePool := (.node gPool6p77_pool77_part_0235
    gPool6p77_pool77_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0252 : BasePool := (.node gPool6p77_pool77_part_0220
    gPool6p77_pool77_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0253 : BasePool := (.node gPool6p77_pool77_part_0189
    gPool6p77_pool77_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0254 : BasePool := (.node gPool6p77_pool77_part_0126
    gPool6p77_pool77_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0255 : BasePool := (.leaf ⟨((1183, 6844, 4480), (-7844,
    2233,
    -1340), (-2320, -4060, 6815)), 1, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0256 : BasePool := (.leaf ⟨((2569, 5992, 5080), (3160,
    4105,
    -6440),
    (-7192, 3944, -1015)), 1, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0257 : BasePool := (.node gPool6p77_pool77_part_0255
    gPool6p77_pool77_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0258 : BasePool := (.leaf ⟨((-6217, -256, -5440), (256,
    8233,
    -680), (5440, -680, -6185)), 1, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0259 : BasePool := (.leaf ⟨((2593, 5260, 5824), (3500,
    -6265, 4100),
    (7024, 1180, -4193)), 1, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0260 : BasePool := (.node gPool6p77_pool77_part_0258
    gPool6p77_pool77_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0261 : BasePool := (.node gPool6p77_pool77_part_0257
    gPool6p77_pool77_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0262 : BasePool := (.leaf ⟨((-2887, -6580, -4084),
    (-5260,
    4865, -4120), (5684, 1160, -5887)), 1, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0263 : BasePool := (.leaf ⟨((-647, -4340, -7004), (6220,
    -4865,
    2440), (-5404, -5080, 3647)), 1, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0264 : BasePool := (.node gPool6p77_pool77_part_0262
    gPool6p77_pool77_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0265 : BasePool := (.leaf ⟨((6265, 340, 5380), (4916,
    -3745,
    -5488), (2212, 7360, -3041)), 1, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0266 : BasePool := (.leaf ⟨((479, -2572, -7840), (-3500,
    -7175,
    2140), (-7472, 3196, -1505)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0267 : BasePool := (.node gPool6p77_pool77_part_0265
    gPool6p77_pool77_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0268 : BasePool := (.node gPool6p77_pool77_part_0264
    gPool6p77_pool77_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0269 : BasePool := (.node gPool6p77_pool77_part_0261
    gPool6p77_pool77_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0270 : BasePool := (.leaf ⟨((-7415, 1960,
    -3080), (-280, 6647, 4904), (3640, 4504, -5897)), 1, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0271 : BasePool := (.leaf ⟨((-6535, -4780,
    -1660), (-20, -2687, 7816), (-5060, 6184, 2113)), 1, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0272 : BasePool := (.node gPool6p77_pool77_part_0270
    gPool6p77_pool77_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0273 : BasePool := (.leaf ⟨((-7255,
    -3928, -496), (-1240, 1271, 8072), (-3760, 7160, -1705)), 1, 6, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0274 : BasePool := (.leaf ⟨((7199, 1532,
    3760), (860, 6905, -4460), (-3968, 4276, 5855)), 2, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0275 : BasePool := (.node gPool6p77_pool77_part_0273
    gPool6p77_pool77_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0276 : BasePool := (.node gPool6p77_pool77_part_0272
    gPool6p77_pool77_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0277 : BasePool := (.leaf ⟨((4729,
    4372, 5180), (3860, 3455, -6440), (-5572, 6104, -65)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0278 : BasePool := (.leaf ⟨((-3335, -6380,
    -4060), (-7532, 3199, 1160), (676, 4168, -7105)), 2, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0279 : BasePool := (.node gPool6p77_pool77_part_0277
    gPool6p77_pool77_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0280 : BasePool := (.leaf ⟨((-2759,
    -7340, 2612), (-6388, 545, -5216), (4460, -3760, -5855)), 2, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0281 : BasePool := (.leaf ⟨((7865, 2444,
    -692), (-2540, 7585, -2080), (20, 2192, 7969)), 2, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0282 : BasePool := (.node gPool6p77_pool77_part_0280
    gPool6p77_pool77_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0283 : BasePool := (.node gPool6p77_pool77_part_0279
    gPool6p77_pool77_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0284 : BasePool := (.node gPool6p77_pool77_part_0276
    gPool6p77_pool77_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0285 : BasePool := (.node gPool6p77_pool77_part_0269
    gPool6p77_pool77_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0286 : BasePool := (.leaf ⟨((-7255, 1960, 3440), (3752,
    1111, 7280), (1264, 7952, -1865)), 3, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0287 : BasePool := (.leaf ⟨((4553, 5104, 4640), (496,
    5303,
    -6320), (-6880, 3760, 2615)), 3, 1, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0288 : BasePool := (.node gPool6p77_pool77_part_0286
    gPool6p77_pool77_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0289 : BasePool := (.leaf ⟨((-3193, -1124, -7540), (2876,
    7393, -2320), (7060, -3520, -2465)), 3, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0290 : BasePool := (.leaf ⟨((457, 2576, 7840), (8176,
    -1207,
    -80), (1120, 7760, -2615)), 3, 1, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0291 : BasePool := (.node gPool6p77_pool77_part_0289
    gPool6p77_pool77_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0292 : BasePool := (.node gPool6p77_pool77_part_0288
    gPool6p77_pool77_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0293 : BasePool := (.leaf ⟨((4087, 7160, -584), (-6520,
    3415, -3760), (-3016, 2320, 7337)), 3, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0294 : BasePool := (.leaf ⟨((-7241, 2720, -2912), (2912,
    7735, -16), (2720, -1040, -7735)), 3, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0295 : BasePool := (.node gPool6p77_pool77_part_0293
    gPool6p77_pool77_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0296 : BasePool := (.leaf ⟨((-3713, -1000, -7316),
    (-6280,
    4735, 2540), (3884, 6700, -2887)), 3, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0297 : BasePool := (.leaf ⟨((511, -8248, -140), (4280,
    385,
    -7060), (7052, 364, 4295)), 3, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0298 : BasePool := (.node gPool6p77_pool77_part_0296
    gPool6p77_pool77_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0299 : BasePool := (.node gPool6p77_pool77_part_0295
    gPool6p77_pool77_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0300 : BasePool := (.node gPool6p77_pool77_part_0292
    gPool6p77_pool77_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0301 : BasePool := (.leaf ⟨((-4279, 3472, -6160), (6160,
    -1705, -5240), (-3472, -7304, -1705)), 3,
    4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0302 : BasePool := (.leaf ⟨((-7519, 2092, 2720), (3380,
    3385, 6740), (592, 7244, -3935)), 3, 4, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0303 : BasePool := (.node gPool6p77_pool77_part_0301
    gPool6p77_pool77_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0304 : BasePool := (.leaf ⟨((2689, 7148, 3160), (7060,
    -3655, 2260), (3352, 1964, -7295)), 3, 4, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0305 : BasePool := (.leaf ⟨((-2975, 2576, -7268), (7360,
    -1375, -3500), (-2300, -7732, -1799)), 3, 6, 7,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0306 : BasePool := (.node gPool6p77_pool77_part_0304
    gPool6p77_pool77_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0307 : BasePool := (.node gPool6p77_pool77_part_0303
    gPool6p77_pool77_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0308 : BasePool := (.leaf ⟨((-3655, -7412, 116), (2260,
    -991, 7888), (-7060, 3520, 2465)),
    3, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0309 : BasePool := (.leaf ⟨((-1735, -5300, -6100), (6100,
    3233, -4544), (5300, -5456, 3233)), 3, 6,
    10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0310 : BasePool := (.node gPool6p77_pool77_part_0308
    gPool6p77_pool77_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0311 : BasePool := (.leaf ⟨((7105, 1508, -3944), (-2140,
    -5369, -5908), (-3640, 6100, -4225)),
    3, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0312 : BasePool := (.leaf ⟨((7865, -2444, 692), (2540,
    7585,
    -2080), (-20, 2192, 7969)), 3, 6, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0313 : BasePool := (.node gPool6p77_pool77_part_0311
    gPool6p77_pool77_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0314 : BasePool := (.node gPool6p77_pool77_part_0310
    gPool6p77_pool77_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0315 : BasePool := (.node gPool6p77_pool77_part_0307
    gPool6p77_pool77_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0316 : BasePool := (.node gPool6p77_pool77_part_0300
    gPool6p77_pool77_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0317 : BasePool := (.node gPool6p77_pool77_part_0285
    gPool6p77_pool77_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0318 : BasePool := (.leaf ⟨((2041, 7988, -580), (-6700,
    1375,
    -4640), (-4388, 1616, 6815)), 4, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0319 : BasePool := (.leaf ⟨((-4423, 2836, -6380), (6836,
    223, -4640),
    (-1420, -7760, -2465)), 4, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0320 : BasePool := (.node gPool6p77_pool77_part_0318
    gPool6p77_pool77_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0321 : BasePool := (.leaf ⟨((1849, 5732, 5660), (5060,
    -5345, 3760),
    (6268, 2624, -4705)), 4, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0322 : BasePool := (.leaf ⟨((-7871, -2428, 680), (-2500,
    7225, -3140), (328,
    -3196, -7615)), 4, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0323 : BasePool := (.node gPool6p77_pool77_part_0321
    gPool6p77_pool77_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0324 : BasePool := (.node gPool6p77_pool77_part_0320
    gPool6p77_pool77_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0325 : BasePool := (.leaf ⟨((2681, 5740, 5308), (-7508,
    3455, 56),
    (-2180, -4840, 6335)), 4, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0326 : BasePool := (.leaf ⟨((-4927, -5720, 3364), (-1880,
    -2815, -7540),
    (6364, -5260, 377)), 4, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0327 : BasePool := (.node gPool6p77_pool77_part_0325
    gPool6p77_pool77_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0328 : BasePool := (.leaf ⟨((4673, 3640, 5764), (6440,
    -65,
    -5180),
    (-2236, 7420, -2873)), 4, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0329 : BasePool := (.leaf ⟨((-8135, 860, -1180), (1124,
    -575, -8168),
    (-932, -8200, 449)), 4, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0330 : BasePool := (.node gPool6p77_pool77_part_0328
    gPool6p77_pool77_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0331 : BasePool := (.node gPool6p77_pool77_part_0327
    gPool6p77_pool77_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0332 : BasePool := (.node gPool6p77_pool77_part_0324
    gPool6p77_pool77_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0333 : BasePool := (.leaf ⟨((4865, 2440, 6220),
    (2744, -7745, 892), (6092, 1540, -5369)), 4, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0334 : BasePool := (.leaf ⟨((-385, 1960, 8020), (-7976,
    1985, -868), (-2132, -7780, 1799)), 4, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0335 : BasePool := (.node gPool6p77_pool77_part_0333
    gPool6p77_pool77_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0336 : BasePool := (.leaf ⟨((3935, 3760, 6220),
    (-3104, 7265, -2428), (-6572, -1180, 4871)), 4, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0337 : BasePool := (.leaf ⟨((223, 4640, 6836), (-7760,
    2465, -1420), (-2836, -6380, 4423)), 4, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0338 : BasePool := (.node gPool6p77_pool77_part_0336
    gPool6p77_pool77_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0339 : BasePool := (.node gPool6p77_pool77_part_0335
    gPool6p77_pool77_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0340 : BasePool := (.leaf ⟨((-6359, -4288,
    3080), (-5120, 6185, -1960), (-1288, -3416, -7415)), 4, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0341 : BasePool := (.leaf ⟨((2825, -3464,
    6952), (-2360, 6665, 4280), (-7400, -3448, 1289)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0342 : BasePool := (.node gPool6p77_pool77_part_0340
    gPool6p77_pool77_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0343 : BasePool := (.leaf ⟨((-3655,
    -1964, -7148), (2260, 7295, -3160), (7060, -3352, -2689)), 4, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0344 : BasePool := (.leaf ⟨((-2615, 80,
    -7840), (7760, 1207, -2576), (1120, -8176, -457)), 4, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0345 : BasePool := (.node gPool6p77_pool77_part_0343
    gPool6p77_pool77_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0346 : BasePool := (.node gPool6p77_pool77_part_0342
    gPool6p77_pool77_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0347 : BasePool := (.node gPool6p77_pool77_part_0339
    gPool6p77_pool77_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0348 : BasePool := (.node gPool6p77_pool77_part_0332
    gPool6p77_pool77_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0349 : BasePool := (.leaf ⟨((1705, 7304, -3472), (5240,
    1705, 6160), (6160, -3472, -4279)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0350 : BasePool := (.leaf ⟨((4255, -4960, 5060), (-5440,
    1495, 6040), (-4540, -6440, -2495)), 4, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0351 : BasePool := (.node gPool6p77_pool77_part_0349
    gPool6p77_pool77_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0352 : BasePool := (.leaf ⟨((4423, -6236, -3140), (-764,
    -4127, 7120), (-6940, -3520, -2785)), 1, 1, 2,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0353 : BasePool := (.leaf ⟨((-5129, -6440, -728), (728,
    -1495, 8096), (-6440, 4960, 1495)), 1, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0354 : BasePool := (.node gPool6p77_pool77_part_0352
    gPool6p77_pool77_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0355 : BasePool := (.node gPool6p77_pool77_part_0351
    gPool6p77_pool77_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0356 : BasePool := (.leaf ⟨((3193, -1124, 7540), (-2876,
    7393, 2320), (-7060, -3520, 2465)), 1, 4,
    12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0357 : BasePool := (.leaf ⟨((-2057, 2440, -7624), (6920,
    -3415, -2960), (-4024, -7120, -1193)), 2, 3, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0358 : BasePool := (.node gPool6p77_pool77_part_0356
    gPool6p77_pool77_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0359 : BasePool := (.leaf ⟨((-6359, -5120, -1288), (4288,
    -6185, 3416), (-3080, 1960, 7415)), 2, 3,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0360 : BasePool := (.leaf ⟨((-7745, 1660, 2360), (1028,
    -4729, 6700), (2696, 6572, 4225)), 2, 4, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0361 : BasePool := (.node gPool6p77_pool77_part_0359
    gPool6p77_pool77_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0362 : BasePool := (.node gPool6p77_pool77_part_0358
    gPool6p77_pool77_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0363 : BasePool := (.node gPool6p77_pool77_part_0355
    gPool6p77_pool77_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0364 : BasePool := (.leaf ⟨((-5047, -800, -6496), (1760,
    7735, -2320), (6304, -2800,
    -4553)), 3, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0365 : BasePool := (.leaf ⟨((7393, 2876, 2320), (1124,
    3193,
    -7540), (-3520, 7060, 2465)),
    3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0366 : BasePool := (.node gPool6p77_pool77_part_0364
    gPool6p77_pool77_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0367 : BasePool := (.leaf ⟨((4831, -5008, -4460), (3520,
    -2785, 6940), (-5708, -5956, 505)),
    3, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0368 : BasePool := (.leaf ⟨((-6457, 3676, 3620), (-4124,
    -193, -7160), (-3100, -7400, 1985)), 3, 4,
    10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0369 : BasePool := (.node gPool6p77_pool77_part_0367
    gPool6p77_pool77_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0370 : BasePool := (.node gPool6p77_pool77_part_0366
    gPool6p77_pool77_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0371 : BasePool := (.leaf ⟨((-7801, 2332, 1420), (-580,
    2785, -7760), (-2668, -7424,
    -2465)), 4, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0372 : BasePool := (.leaf ⟨((-5281, -5708, 2800), (-6100,
    5575, -140), (-1792, -2156,
    -7775)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0373 : BasePool := (.node gPool6p77_pool77_part_0371
    gPool6p77_pool77_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0374 : BasePool := (.leaf ⟨((6185, -5480, 160), (5272,
    5879,
    -2440), (1504, 1928,
    7895)), 4, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0375 : BasePool := (.leaf ⟨((-3625, 4640, -5800), (-7424,
    -2465, 2668), (-232, 6380,
    5249)), 1, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0376 : BasePool := (.node gPool6p77_pool77_part_0374
    gPool6p77_pool77_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0377 : BasePool := (.node gPool6p77_pool77_part_0373
    gPool6p77_pool77_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0378 : BasePool := (.node gPool6p77_pool77_part_0370
    gPool6p77_pool77_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0379 : BasePool := (.node gPool6p77_pool77_part_0363
    gPool6p77_pool77_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0380 : BasePool := (.node gPool6p77_pool77_part_0348
    gPool6p77_pool77_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0381 : BasePool := (.node gPool6p77_pool77_part_0317
    gPool6p77_pool77_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0382 : BasePool := (.leaf ⟨((-2335, -6880,
    3940), (-5648, -1439, -5860), (5564, -4348, -4295)), 2, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0383 : BasePool := (.leaf ⟨((1111, -3752,
    7280), (-1960, -7255, -3440), (7952, -1264, -1865)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0384 : BasePool := (.node gPool6p77_pool77_part_0382
    gPool6p77_pool77_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0385 : BasePool := (.leaf ⟨((-2519,
    7592, 2080), (-5720, -265, -5960), (-5408, -3256, 5335)), 3, 4, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0386 : BasePool := (.leaf ⟨((2143, 5120,
    -6124), (-6320, -2785, -4540), (-4876, 5860, 3193)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0387 : BasePool := (.node gPool6p77_pool77_part_0385
    gPool6p77_pool77_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0388 : BasePool := (.node gPool6p77_pool77_part_0384
    gPool6p77_pool77_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0389 : BasePool := (.leaf ⟨((-1663, 3416, 7340), (-4984,
    -6337, 1820), (6380, -4060, 3335)), 1, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0390 : BasePool := (.leaf ⟨((-809, 2488, 7840), (8120,
    -1015, 1160), (1312, 7816, -2345)), 1, 1, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0391 : BasePool := (.node gPool6p77_pool77_part_0389
    gPool6p77_pool77_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0392 : BasePool := (.leaf ⟨((-2233, 6844, 4060), (-7844,
    -1183, -2320), (-1340, -4480, 6815)), 4, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0393 : BasePool := (.leaf ⟨((-7111, 2852, -3100), (3100,
    -575, -7640), (-2852, -7736, -575)), 1, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0394 : BasePool := (.node gPool6p77_pool77_part_0392
    gPool6p77_pool77_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0395 : BasePool := (.node gPool6p77_pool77_part_0391
    gPool6p77_pool77_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0396 : BasePool := (.node gPool6p77_pool77_part_0388
    gPool6p77_pool77_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0397 : BasePool := (.leaf ⟨((2887, -7316, -2540), (-3884,
    -3713, 6280), (-6700, -1000, -4735)), 1,
    4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0398 : BasePool := (.leaf ⟨((-193, 4124, 7160), (3676,
    6457,
    -3620), (-7400, 3100, -1985)), 1, 4, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0399 : BasePool := (.node gPool6p77_pool77_part_0397
    gPool6p77_pool77_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0400 : BasePool := (.leaf ⟨((-673, -1964, 8000), (6964,
    -4423, -500), (4400, 6700, 2015)), 3, 1, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0401 : BasePool := (.leaf ⟨((8095, -1660, -160), (1436,
    6535, 4852), (-848, -4780, 6689)), 4, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0402 : BasePool := (.node gPool6p77_pool77_part_0400
    gPool6p77_pool77_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0403 : BasePool := (.node gPool6p77_pool77_part_0399
    gPool6p77_pool77_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0404 : BasePool := (.leaf ⟨((2113, -6184, 5060), (7816,
    2687, 20), (-1660, 4780, 6535)), 4, 4, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0405 : BasePool := (.leaf ⟨((-1495, -5440, 6040), (8128,
    -1079, 1040), (104, 6128, 5545)), 2, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0406 : BasePool := (.node gPool6p77_pool77_part_0404
    gPool6p77_pool77_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0407 : BasePool := (.leaf ⟨((-1961, -4952, 6320), (5800,
    3625, 4640), (-5552, 5536, 2615)), 2, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0408 : BasePool := (.leaf ⟨((-2111, 6952, 3940), (-7160,
    -3455, 2260), (3548, -2836, 6905)), 1, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0409 : BasePool := (.node gPool6p77_pool77_part_0407
    gPool6p77_pool77_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0410 : BasePool := (.node gPool6p77_pool77_part_0406
    gPool6p77_pool77_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0411 : BasePool := (.node gPool6p77_pool77_part_0403
    gPool6p77_pool77_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0412 : BasePool := (.node gPool6p77_pool77_part_0396
    gPool6p77_pool77_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0413 : BasePool := (.leaf ⟨((7801, 2668, 580), (1420,
    -2465,
    -7760), (-2332, 7424,
    -2785)), 1, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0414 : BasePool := (.leaf ⟨((-2617, 6380, 4556), (-7820,
    -2465, -1040), (556, -4640,
    6817)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0415 : BasePool := (.node gPool6p77_pool77_part_0413
    gPool6p77_pool77_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0416 : BasePool := (.leaf ⟨((1505, -2140, -7840), (8068,
    1351, 1180), (976, -7868,
    2335)), 1, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0417 : BasePool := (.leaf ⟨((809, -1312, 8120), (7840,
    -2345, -1160), (2488, 7816, 1015)),
    1, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0418 : BasePool := (.node gPool6p77_pool77_part_0416
    gPool6p77_pool77_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0419 : BasePool := (.node gPool6p77_pool77_part_0415
    gPool6p77_pool77_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0420 : BasePool := (.leaf ⟨((-1975, -6976, 3968), (7360,
    55,
    3760), (-3200, 4432,
    6199)), 1, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0421 : BasePool := (.leaf ⟨((6185, 5120, 1960), (4288,
    -6359, 3080), (3416, -1288, -7415)),
    2, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0422 : BasePool := (.node gPool6p77_pool77_part_0420
    gPool6p77_pool77_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0423 : BasePool := (.leaf ⟨((2849, 7732, -640), (-7660,
    2695, -1540), (-1232, 1124, 8095)),
    3, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0424 : BasePool := (.leaf ⟨((-575, -8200, -860), (-8168,
    449, 1180), (-1124, 932, -8135)), 3, 4, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0425 : BasePool := (.node gPool6p77_pool77_part_0423
    gPool6p77_pool77_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0426 : BasePool := (.node gPool6p77_pool77_part_0422
    gPool6p77_pool77_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0427 : BasePool := (.node gPool6p77_pool77_part_0419
    gPool6p77_pool77_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0428 : BasePool := (.leaf ⟨((-6815, -4060, -2320), (4540,
    -6727, -1564), (-1120,
    -2564, 7777)), 4, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0429 : BasePool := (.leaf ⟨((2615, -3248, -7136), (-80,
    7511, -3448), (7840, 1160,
    2345)), 4, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0430 : BasePool := (.node gPool6p77_pool77_part_0428
    gPool6p77_pool77_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0431 : BasePool := (.leaf ⟨((6435, 2730, 4410), (-1386,
    7677, -2730), (-4998, 1386,
    6435)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0432 : BasePool := (.leaf ⟨((2615, 6320, 4640), (-5552,
    -1961, 5800), (5536, -4952, 3625)),
    1, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0433 : BasePool := (.node gPool6p77_pool77_part_0431
    gPool6p77_pool77_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0434 : BasePool := (.node gPool6p77_pool77_part_0430
    gPool6p77_pool77_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0435 : BasePool := (.leaf ⟨((2041, 580, -7988), (4388,
    6815,
    1616), (6700, -4640,
    1375)), 1, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0436 : BasePool := (.leaf ⟨((841, -2320, -7888), (7888,
    2465, 116), (2320, -7540, 2465)), 4,
    3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0437 : BasePool := (.node gPool6p77_pool77_part_0435
    gPool6p77_pool77_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0438 : BasePool := (.leaf ⟨((7585, -2540, 2080), (-3220,
    -4735, 5960), (-640, -6280, -5335)),
    1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0439 : BasePool := (.leaf ⟨((-7965, 270, -2190), (354,
    8253,
    -270), (2178, -354, -7965)), 0, 4, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0440 : BasePool := (.node gPool6p77_pool77_part_0438
    gPool6p77_pool77_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0441 : BasePool := (.node gPool6p77_pool77_part_0437
    gPool6p77_pool77_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0442 : BasePool := (.node gPool6p77_pool77_part_0434
    gPool6p77_pool77_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0443 : BasePool := (.node gPool6p77_pool77_part_0427
    gPool6p77_pool77_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0444 : BasePool := (.node gPool6p77_pool77_part_0412
    gPool6p77_pool77_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0445 : BasePool := (.leaf ⟨((1849, -5732, -5660), (-5060,
    -5345,
    3760), (-6268, 2624, -4705)), 1, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0446 : BasePool := (.leaf ⟨((7865, -2020, -1540), (-1508,
    319,
    -8120), (2044, 8008, -65)), 1, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0447 : BasePool := (.node gPool6p77_pool77_part_0445
    gPool6p77_pool77_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0448 : BasePool := (.leaf ⟨((-575, 5800, -5860), (-5608,
    4031,
    4540), (6044, 4292, 3655)), 2, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0449 : BasePool := (.leaf ⟨((-7967, -1340, -1744), (1180,
    -8135, 860),
    (-1856, 580, 8033)), 2, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0450 : BasePool := (.node gPool6p77_pool77_part_0448
    gPool6p77_pool77_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0451 : BasePool := (.node gPool6p77_pool77_part_0447
    gPool6p77_pool77_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0452 : BasePool := (.leaf ⟨((-3839, 2552, -6860), (-1960,
    7105, 3740), (7052, 3364, -2695)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0453 : BasePool := (.leaf ⟨((-2815, 1420, 7640), (-6028,
    4729,
    -3100), (-4904, -6628, -575)), 3, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0454 : BasePool := (.node gPool6p77_pool77_part_0452
    gPool6p77_pool77_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0455 : BasePool := (.leaf ⟨((-8119, 1408, 640), (640,
    -55,
    8240), (1408, 8144, -55)), 4, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0456 : BasePool := (.leaf ⟨((-4423, -164, -6980), (5764,
    4577, -3760),
    (3940, -6880, -2335)), 4, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0457 : BasePool := (.node gPool6p77_pool77_part_0455
    gPool6p77_pool77_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0458 : BasePool := (.node gPool6p77_pool77_part_0454
    gPool6p77_pool77_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0459 : BasePool := (.node gPool6p77_pool77_part_0451
    gPool6p77_pool77_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0460 : BasePool := (.leaf ⟨((-6815, -2320, -4060),
    (-32, 7199, -4060), (4676, -3332, -5945)), 4, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0461 : BasePool := (.leaf ⟨((-2311, 748, 7900), (6700,
    -4225, 2360), (4252, 7064, 575)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0462 : BasePool := (.node gPool6p77_pool77_part_0460
    gPool6p77_pool77_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0463 : BasePool := (.leaf ⟨((3, -8046, 1890), (-6210,
    1245, 5310), (-5454, -1422, -6045)), 0, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0464 : BasePool := (.leaf ⟨((6185, 5480, -160), (-5272,
    5879,
    -2440), (-1504, 1928, 7895)), 1, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0465 : BasePool := (.node gPool6p77_pool77_part_0463
    gPool6p77_pool77_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0466 : BasePool := (.node gPool6p77_pool77_part_0462
    gPool6p77_pool77_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0467 : BasePool := (.leaf ⟨((7199, 3332, -2320),
    (4060, -5945, 4060), (-32, -4676, -6815)), 1, 1, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0468 : BasePool := (.leaf ⟨((4553, -496, -6880), (5104,
    -5303, 3760), (-4640, -6320, -2615)), 1, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0469 : BasePool := (.node gPool6p77_pool77_part_0467
    gPool6p77_pool77_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0470 : BasePool := (.leaf ⟨((-2615, 6880, 3760),
    (4768, -1751, 6520), (6224, 4232, -3415)), 1, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0471 : BasePool := (.leaf ⟨((265, -7592, 3256), (-5720,
    -2519, -5408), (5960, -2080, -5335)), 1, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0472 : BasePool := (.node gPool6p77_pool77_part_0470
    gPool6p77_pool77_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0473 : BasePool := (.node gPool6p77_pool77_part_0469
    gPool6p77_pool77_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0474 : BasePool := (.node gPool6p77_pool77_part_0466
    gPool6p77_pool77_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0475 : BasePool := (.node gPool6p77_pool77_part_0459
    gPool6p77_pool77_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0476 : BasePool := (.leaf ⟨((185, 1420, 8140), (5132,
    -6401,
    1000), (6476, 5032, -1025)), 4, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0477 : BasePool := (.leaf ⟨((-959,
    7112, 4100), (-8200, -1025, -140), (388, -4084, 7175)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0478 : BasePool := (.node gPool6p77_pool77_part_0476
    gPool6p77_pool77_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0479 : BasePool := (.leaf ⟨((-7465, 3080, 1760), (-2552,
    -7511, 2320), (2464, 1552, 7735)), 1, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0480 : BasePool := (.leaf ⟨((-4279, -3472, -6160),
    (-6160,
    -1705, 5240), (-3472, 7304, -1705)), 1, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0481 : BasePool := (.node gPool6p77_pool77_part_0479
    gPool6p77_pool77_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0482 : BasePool := (.node gPool6p77_pool77_part_0478
    gPool6p77_pool77_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0483 : BasePool := (.leaf ⟨((-4183, 6056, -3760), (-344,
    4183, 7120), (7120, 3760, -1865)), 1, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0484 : BasePool := (.leaf ⟨((-7489, 1880, 2948), (-3448,
    -2815, -6964), (-580, -7540, 3335)), 1, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0485 : BasePool := (.node gPool6p77_pool77_part_0483
    gPool6p77_pool77_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0486 : BasePool := (.leaf ⟨((4673, -3640, -5764), (-6440,
    -65, -5180), (2236, 7420, -2873)), 1, 3, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0487 : BasePool := (.leaf ⟨((-287, 6016, -5660), (16,
    -5663,
    -6020), (-8260, -220, 185)), 1, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0488 : BasePool := (.node gPool6p77_pool77_part_0486
    gPool6p77_pool77_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0489 : BasePool := (.node gPool6p77_pool77_part_0485
    gPool6p77_pool77_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0490 : BasePool := (.node gPool6p77_pool77_part_0482
    gPool6p77_pool77_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0491 : BasePool := (.leaf ⟨((6913, 3016, -3380), (3016,
    1537, 7540), (3380, -7540, 185)), 1,
    4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0492 : BasePool := (.leaf ⟨((-457, 2576, -7840), (8176,
    1207, -80), (1120, -7760, -2615)), 1, 4, 14,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0493 : BasePool := (.node gPool6p77_pool77_part_0491
    gPool6p77_pool77_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0494 : BasePool := (.leaf ⟨((-2041, 4388, -6700), (580,
    -6815, -4640), (-7988, -1616, 1375)), 1, 4,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0495 : BasePool := (.leaf ⟨((-3655, 7004, -2428), (4540,
    4255, 5440), (5860, 1072, -5729)), 1, 5, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0496 : BasePool := (.node gPool6p77_pool77_part_0494
    gPool6p77_pool77_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0497 : BasePool := (.node gPool6p77_pool77_part_0493
    gPool6p77_pool77_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0498 : BasePool := (.leaf ⟨((-3385, 5132, -5524), (20,
    -6049, -5632), (-7540, -2320, 2465)),
    1, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0499 : BasePool := (.leaf ⟨((1537, -8120, 116), (280,
    -65,
    -8260), (8116, 1540, 263)), 2, 2, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0500 : BasePool := (.node gPool6p77_pool77_part_0498
    gPool6p77_pool77_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0501 : BasePool := (.leaf ⟨((8183, 200, 1144), (-1160,
    1015,
    8120), (56, -8200, 1033)), 2, 2, 19,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0502 : BasePool := (.leaf ⟨((7673, -2764, -1340), (2164,
    7423, -2920), (2180, 2360, 7615)), 2, 4, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0503 : BasePool := (.node gPool6p77_pool77_part_0501
    gPool6p77_pool77_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0504 : BasePool := (.node gPool6p77_pool77_part_0500
    gPool6p77_pool77_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0505 : BasePool := (.node gPool6p77_pool77_part_0497
    gPool6p77_pool77_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0506 : BasePool := (.node gPool6p77_pool77_part_0490
    gPool6p77_pool77_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0507 : BasePool := (.node gPool6p77_pool77_part_0475
    gPool6p77_pool77_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0508 : BasePool := (.node gPool6p77_pool77_part_0444
    gPool6p77_pool77_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0509 : BasePool := (.node gPool6p77_pool77_part_0381
    gPool6p77_pool77_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p77_pool77_part_0510 : BasePool := (.node gPool6p77_pool77_part_0254
    gPool6p77_pool77_part_0509)

/-- Generated certificate root. -/
noncomputable def pool77 : BasePool := gPool6p77_pool77_part_0510

theorem pool77_ok : poolValid 19 29 dirs19 dirs29 pool77 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
