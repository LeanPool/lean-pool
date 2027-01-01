/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p80 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool80` for the quad geo pool6p80 case. -/
noncomputable abbrev gPool6p80_pool80_part_0000 : BasePool := (.leaf ⟨((2135, -2728, -7504), (-1880,
    -7721, 2272), (-7760, 1120, -2615)), 1, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0001 : BasePool := (.leaf ⟨((6215, -1420, -5260), (-4820,
    -5153, -4304), (-2540, 6304, -4703)), 1, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0002 : BasePool := (.node gPool6p80_pool80_part_0000
    gPool6p80_pool80_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0003 : BasePool := (.leaf ⟨((2785, -6128, -4796),
    (5120, 5279, -3772), (5860, -1700, 5575)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0004 : BasePool := (.leaf ⟨((1975, -3200, -7360),
    (-7808, -2519, -1000), (-1856, 7192, -3625)), 2, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0005 : BasePool := (.node gPool6p80_pool80_part_0003
    gPool6p80_pool80_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0006 : BasePool := (.node gPool6p80_pool80_part_0002
    gPool6p80_pool80_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0007 : BasePool := (.leaf ⟨((319,
    -6920, 4508), (7192, -1985, -3556), (4060, 4060, 5945)), 2, 3, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0008 : BasePool := (.leaf ⟨((-4927, 6500,
    1336), (-5660, -4985, 3380), (3464, 1100, 7423)), 2, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0009 : BasePool := (.node gPool6p80_pool80_part_0007
    gPool6p80_pool80_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0010 : BasePool := (.leaf ⟨((7895, -640,
    -2360), (-1856, 3625, -7192), (1592, 7400, 3319)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0011 : BasePool := (.leaf ⟨((1375, 4564, 6752),
    (6860, -4345, 1540), (4400, 5348, -4511)), 2, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0012 : BasePool := (.node gPool6p80_pool80_part_0010
    gPool6p80_pool80_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0013 : BasePool := (.node gPool6p80_pool80_part_0009
    gPool6p80_pool80_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0014 : BasePool := (.node gPool6p80_pool80_part_0006
    gPool6p80_pool80_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0015 : BasePool := (.leaf ⟨((3641, -7412, 340), (-340,
    -545,
    -8240), (7412, 3616, -545)), 4, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0016 : BasePool := (.leaf ⟨((3041,
    5488, 5380), (7360, -3745, -340), (2212, 4916, -6265)), 4, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0017 : BasePool := (.node gPool6p80_pool80_part_0015
    gPool6p80_pool80_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0018 : BasePool := (.leaf ⟨((4823,
    6664, -800), (6136, -4777, -2800), (-2720, 1040, -7735)), 4, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0019 : BasePool := (.leaf ⟨((-319,
    -8120, -1508), (2408, -1535, 7756), (-7900, -140, 2425)), 4, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0020 : BasePool := (.node gPool6p80_pool80_part_0018
    gPool6p80_pool80_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0021 : BasePool := (.node gPool6p80_pool80_part_0017
    gPool6p80_pool80_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0022 : BasePool := (.leaf ⟨((-5335, 640, 6280), (-6016,
    1975, -5312), (-1912, -8000, -809)), 4, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0023 : BasePool := (.leaf ⟨((-4985, 6380, -1660), (1100,
    -1247, -8096), (-6500, -5104, -97)), 4, 5, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0024 : BasePool := (.node gPool6p80_pool80_part_0022
    gPool6p80_pool80_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0025 : BasePool := (.leaf ⟨((-3625, -5288, -5216), (5800,
    -5641, 1688), (-4640, -2920, 6185)), 4, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0026 : BasePool := (.leaf ⟨((-599, -8240, -232), (3632,
    -55,
    -7424), (7400, -640, 3625)), 2, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0027 : BasePool := (.node gPool6p80_pool80_part_0025
    gPool6p80_pool80_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0028 : BasePool := (.node gPool6p80_pool80_part_0024
    gPool6p80_pool80_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0029 : BasePool := (.node gPool6p80_pool80_part_0021
    gPool6p80_pool80_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0030 : BasePool := (.node gPool6p80_pool80_part_0014
    gPool6p80_pool80_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0031 : BasePool := (.leaf ⟨((-1351, -7868, 2140), (-1180,
    2335, 7840), (-8068, 976,
    -1505)), 4, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0032 : BasePool := (.leaf ⟨((1799, -6668, 4540), (1780,
    4865, 6440), (-7868, -424, 2495)),
    4, 1, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0033 : BasePool := (.node gPool6p80_pool80_part_0031
    gPool6p80_pool80_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0034 : BasePool := (.leaf ⟨((5729, 1072, 5860), (-5440,
    4255, 4540), (-2428, -7004,
    3655)), 4, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0035 : BasePool := (.leaf ⟨((-5855, -1312, 5684), (1040,
    -8159, -812), (5740, 140, 5945)),
    4, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0036 : BasePool := (.node gPool6p80_pool80_part_0034
    gPool6p80_pool80_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0037 : BasePool := (.node gPool6p80_pool80_part_0033
    gPool6p80_pool80_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0038 : BasePool := (.leaf ⟨((-7519, -3380, 592), (-2092,
    3385, -7244), (2720, -6740,
    -3935)), 4, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0039 : BasePool := (.leaf ⟨((-3335, 6964, -2948), (-7540,
    -2815, 1880), (580, 3448,
    7489)), 1, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0040 : BasePool := (.node gPool6p80_pool80_part_0038
    gPool6p80_pool80_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0041 : BasePool := (.leaf ⟨((7105, 4060, 1160), (-4196,
    6535, 2828), (472, -3020,
    7679)), 2, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0042 : BasePool := (.leaf ⟨((6535, -5060, 20), (4124,
    5345,
    4768), (-2932, -3760, 6751)),
    2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0043 : BasePool := (.node gPool6p80_pool80_part_0041
    gPool6p80_pool80_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0044 : BasePool := (.node gPool6p80_pool80_part_0040
    gPool6p80_pool80_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0045 : BasePool := (.node gPool6p80_pool80_part_0037
    gPool6p80_pool80_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0046 : BasePool := (.leaf ⟨((-7101, -4050, 1218), (-2190,
    1485, -7830),
    (3618, -7050, -2349)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0047 : BasePool := (.leaf ⟨((-6457, 2180, -4676), (-1540,
    6335, 5080),
    (4924, 4840, -4543)), 2, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0048 : BasePool := (.node gPool6p80_pool80_part_0046
    gPool6p80_pool80_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0049 : BasePool := (.leaf ⟨((-7417, 3020, 2044), (-140,
    -4865, 6680),
    (3644, 5960, 4417)), 2, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0050 : BasePool := (.leaf ⟨((6265, -340, -5380), (-4916,
    -3745, -5488),
    (-2212, 7360, -3041)), 4, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0051 : BasePool := (.node gPool6p80_pool80_part_0049
    gPool6p80_pool80_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0052 : BasePool := (.node gPool6p80_pool80_part_0048
    gPool6p80_pool80_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0053 : BasePool := (.leaf ⟨((1823, 2500, -7664), (5860,
    4985, 3020), (5536, -6100, -673)), 4, 3, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0054 : BasePool := (.leaf ⟨((-8095, -1424, 868), (-640,
    6625,
    4900), (-1540, 4732, -6599)), 4, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0055 : BasePool := (.node gPool6p80_pool80_part_0053
    gPool6p80_pool80_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0056 : BasePool := (.leaf ⟨((6665, -2360, -4280), (4280,
    6313,
    3184), (2360, -4784, 6313)), 4, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0057 : BasePool := (.leaf ⟨((-2345, 7840, -1160), (-1312,
    809, 8120),
    (7816, 2488, 1015)), 1, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0058 : BasePool := (.node gPool6p80_pool80_part_0056
    gPool6p80_pool80_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0059 : BasePool := (.node gPool6p80_pool80_part_0055
    gPool6p80_pool80_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0060 : BasePool := (.node gPool6p80_pool80_part_0052
    gPool6p80_pool80_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0061 : BasePool := (.node gPool6p80_pool80_part_0045
    gPool6p80_pool80_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0062 : BasePool := (.node gPool6p80_pool80_part_0030
    gPool6p80_pool80_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0063 : BasePool := (.leaf ⟨((7105,
    3740, -1960), (-1508, 5831, 5660), (3944, -4508, 5695)), 4, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0064 : BasePool := (.leaf ⟨((-6905, 4340,
    1340), (4084, 4865, 5288), (1988, 5080, -6209)), 4, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0065 : BasePool := (.node gPool6p80_pool80_part_0063
    gPool6p80_pool80_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0066 : BasePool := (.leaf ⟨((-3455, -7084,
    -2488), (-3860, 4025, -6100), (6440, -1388, -4991)), 4, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0067 : BasePool := (.leaf ⟨((-4735, 916,
    6712), (6740, -185, 4780), (680, 8212, -641)), 4, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0068 : BasePool := (.node gPool6p80_pool80_part_0066
    gPool6p80_pool80_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0069 : BasePool := (.node gPool6p80_pool80_part_0065
    gPool6p80_pool80_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0070 : BasePool := (.leaf ⟨((-3415,
    -1784, 7312), (7160, 1705, 3760), (-2320, 7888, 841)), 4, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0071 : BasePool := (.leaf ⟨((2465, -5632,
    -5524), (-2320, -6049, 5132), (-7540, 20, -3385)), 1, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0072 : BasePool := (.node gPool6p80_pool80_part_0070
    gPool6p80_pool80_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0073 : BasePool := (.leaf ⟨((-1505,
    5824, 5668), (1040, 5855, -5740), (-8060, -332, -1799)), 1, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0074 : BasePool := (.leaf ⟨((959, -7420,
    -3512), (4988, 3335, -5684), (6520, -1460, 4865)), 2, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0075 : BasePool := (.node gPool6p80_pool80_part_0073
    gPool6p80_pool80_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0076 : BasePool := (.node gPool6p80_pool80_part_0072
    gPool6p80_pool80_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0077 : BasePool := (.node gPool6p80_pool80_part_0069
    gPool6p80_pool80_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0078 : BasePool := (.leaf ⟨((967, 5356, -6220), (-6644,
    -3167, -3760), (-4820, 5440, 3935)), 2, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0079 : BasePool := (.leaf ⟨((1823, -5860, 5536), (2500,
    -4985, -6100), (7664, 3020, 673)), 2, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0080 : BasePool := (.node gPool6p80_pool80_part_0078
    gPool6p80_pool80_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0081 : BasePool := (.leaf ⟨((-4985, 1660, 6380), (-3020,
    6535, -4060), (-5860, -4780, -3335)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0082 : BasePool := (.leaf ⟨((2681, -5740, -5308), (7508,
    3455, 56), (2180, -4840, 6335)), 1, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0083 : BasePool := (.node gPool6p80_pool80_part_0081
    gPool6p80_pool80_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0084 : BasePool := (.node gPool6p80_pool80_part_0080
    gPool6p80_pool80_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0085 : BasePool := (.leaf ⟨((-2519, -5720, -5408), (7592,
    -265, -3256), (2080, -5960, 5335)), 1, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0086 : BasePool := (.leaf ⟨((2465, -7540, -2320), (-5524,
    -3385, 5132), (-5632, 20, -6049)), 1, 3, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0087 : BasePool := (.node gPool6p80_pool80_part_0085
    gPool6p80_pool80_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0088 : BasePool := (.leaf ⟨((1025, -5032, 6476), (-1000,
    6401, 5132), (-8140, -1420, 185)), 1, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0089 : BasePool := (.leaf ⟨((-641, 5740, 5912), (-812,
    -5945, 5684), (8200, -140, 1025)), 2, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0090 : BasePool := (.node gPool6p80_pool80_part_0088
    gPool6p80_pool80_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0091 : BasePool := (.node gPool6p80_pool80_part_0087
    gPool6p80_pool80_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0092 : BasePool := (.node gPool6p80_pool80_part_0084
    gPool6p80_pool80_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0093 : BasePool := (.node gPool6p80_pool80_part_0077
    gPool6p80_pool80_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0094 : BasePool := (.leaf ⟨((6199, 3760, 3968), (4432,
    55,
    -6976), (-3200, 7360,
    -1975)), 2, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0095 : BasePool := (.leaf ⟨((6185, 4640, 2920), (160,
    -4553,
    6896), (5480, -5104,
    -3497)), 2, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0096 : BasePool := (.node gPool6p80_pool80_part_0094
    gPool6p80_pool80_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0097 : BasePool := (.leaf ⟨((1375, -7360, 3500), (8144,
    1375, -308), (-308, 3500,
    7481)), 4, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0098 : BasePool := (.leaf ⟨((-647, 7820, -2596), (-6700,
    -2015, -4400), (-4796, 1760,
    6497)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0099 : BasePool := (.node gPool6p80_pool80_part_0097
    gPool6p80_pool80_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0100 : BasePool := (.node gPool6p80_pool80_part_0096
    gPool6p80_pool80_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0101 : BasePool := (.leaf ⟨((1927, -3220, 7364), (-140,
    -7585, -3280),
    (8036, 640, -1823)), 4, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0102 : BasePool := (.leaf ⟨((3385, -5524, 5132), (7540,
    2465, -2320), (20,
    5632, 6049)), 4, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0103 : BasePool := (.node gPool6p80_pool80_part_0101
    gPool6p80_pool80_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0104 : BasePool := (.leaf ⟨((-2695, 6860, 3740), (-5204,
    1375, -6272),
    (-5828, -4400, 3871)), 1, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0105 : BasePool := (.leaf ⟨((-5369, -6100, 1508), (-5908,
    4225, -3944),
    (2140, -3640, -7105)), 4, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0106 : BasePool := (.node gPool6p80_pool80_part_0104
    gPool6p80_pool80_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0107 : BasePool := (.node gPool6p80_pool80_part_0103
    gPool6p80_pool80_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0108 : BasePool := (.node gPool6p80_pool80_part_0100
    gPool6p80_pool80_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0109 : BasePool := (.leaf ⟨((5191, -6380, -812),
    (-812, 385, -8216), (6380, 5240, -385)), 1, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0110 : BasePool := (.leaf ⟨((-4735, -4588, -4984), (4820,
    1991, -6412), (4760, -6580, 1535)), 1, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0111 : BasePool := (.node gPool6p80_pool80_part_0109
    gPool6p80_pool80_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0112 : BasePool := (.leaf ⟨((3625, -4640, -5800),
    (-5216, -6185, 1688), (-5288, 2920, -5641)), 2, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0113 : BasePool := (.leaf ⟨((-4705, -3440, 5860),
    (2272, 5921, 5300), (-6404, 4628, -2425)), 4, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0114 : BasePool := (.node gPool6p80_pool80_part_0112
    gPool6p80_pool80_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0115 : BasePool := (.node gPool6p80_pool80_part_0111
    gPool6p80_pool80_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0116 : BasePool := (.leaf ⟨((-2615,
    4640, 6320), (6880, 4553, -496), (-3760, 5104, -5303)), 4, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0117 : BasePool := (.leaf ⟨((1289, -7048,
    -4120), (440, -4105, 7160), (-8152, -1336, -265)), 1, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0118 : BasePool := (.node gPool6p80_pool80_part_0116
    gPool6p80_pool80_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0119 : BasePool := (.leaf ⟨((-7361,
    -3548, 1240), (-1700, 5575, 5860), (-3352, 4964, -5695)), 1, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0120 : BasePool := (.leaf ⟨((4039,
    -6548, -3020), (-3220, -4735, 5960), (-6452, -1736, -4865)), 1, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0121 : BasePool := (.node gPool6p80_pool80_part_0119
    gPool6p80_pool80_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0122 : BasePool := (.node gPool6p80_pool80_part_0118
    gPool6p80_pool80_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0123 : BasePool := (.node gPool6p80_pool80_part_0115
    gPool6p80_pool80_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0124 : BasePool := (.node gPool6p80_pool80_part_0108
    gPool6p80_pool80_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0125 : BasePool := (.node gPool6p80_pool80_part_0093
    gPool6p80_pool80_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0126 : BasePool := (.node gPool6p80_pool80_part_0062
    gPool6p80_pool80_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0127 : BasePool := (.leaf ⟨((-6089, -5552, 640), (5200,
    -5975, -2360), (2048, -1336,
    7895)), 1, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0128 : BasePool := (.leaf ⟨((-1823, -7664, 2500), (5536,
    673, 6100), (-5860, 3020, 4985)),
    1, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0129 : BasePool := (.node gPool6p80_pool80_part_0127
    gPool6p80_pool80_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0130 : BasePool := (.leaf ⟨((1537, 3016, 7540), (3016,
    6913,
    -3380), (-7540, 3380, 185)),
    1, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0131 : BasePool := (.leaf ⟨((3679, 5740, 4672), (-7028,
    4345, 196), (-2320, -4060, 6815)), 1, 2,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0132 : BasePool := (.node gPool6p80_pool80_part_0130
    gPool6p80_pool80_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0133 : BasePool := (.node gPool6p80_pool80_part_0129
    gPool6p80_pool80_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0134 : BasePool := (.leaf ⟨((-6815, -2960, -3620), (1856,
    -7585, 2708), (-4292, 1420,
    6919)), 1, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0135 : BasePool := (.leaf ⟨((-2233, 1340, 7844), (-4060,
    6815, -2320), (-6844, -4480,
    -1183)), 1, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0136 : BasePool := (.node gPool6p80_pool80_part_0134
    gPool6p80_pool80_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0137 : BasePool := (.leaf ⟨((1025, 4808, 6644), (-1000,
    6719, -4708), (-8140,
    -220, 1415)), 1, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0138 : BasePool := (.leaf ⟨((-8095, -868, 1424), (1540,
    -6599, 4732), (640, 4900,
    6625)), 1, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0139 : BasePool := (.node gPool6p80_pool80_part_0137
    gPool6p80_pool80_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0140 : BasePool := (.node gPool6p80_pool80_part_0136
    gPool6p80_pool80_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0141 : BasePool := (.node gPool6p80_pool80_part_0133
    gPool6p80_pool80_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0142 : BasePool := (.leaf ⟨((-2759, -4460, -6388),
    (-2612,
    -5855,
    5216), (-7340, 3760, 545)), 2, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0143 : BasePool := (.leaf ⟨((3713, -6280, -3884), (1000,
    4735, -6700),
    (7316, 2540, 2887)), 2, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0144 : BasePool := (.node gPool6p80_pool80_part_0142
    gPool6p80_pool80_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0145 : BasePool := (.leaf ⟨((319, -8120, 1508), (-8008,
    65,
    2044),
    (-2020, -1540, -7865)), 2, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0146 : BasePool := (.leaf ⟨((-2335, -3760, -6980),
    (-6880,
    4577, -164),
    (3940, 5764, -4423)), 2, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0147 : BasePool := (.node gPool6p80_pool80_part_0145
    gPool6p80_pool80_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0148 : BasePool := (.node gPool6p80_pool80_part_0144
    gPool6p80_pool80_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0149 : BasePool := (.leaf ⟨((7865, 1508, 2044), (2020,
    319,
    -8008), (-1540, 8120, -65)), 2, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0150 : BasePool := (.leaf ⟨((2785, 6556, -4192), (-4540,
    4985, 4780),
    (6320, 692, 5281)), 2, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0151 : BasePool := (.node gPool6p80_pool80_part_0149
    gPool6p80_pool80_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0152 : BasePool := (.leaf ⟨((-7615, -2428, 2104), (2180,
    71,
    7972),
    (-2360, 7900, 575)), 2, 6, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0153 : BasePool := (.leaf ⟨((-185, 8140, -1420), (-6740,
    673, 4736), (4780,
    1264, 6623)), 2, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0154 : BasePool := (.node gPool6p80_pool80_part_0152
    gPool6p80_pool80_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0155 : BasePool := (.node gPool6p80_pool80_part_0151
    gPool6p80_pool80_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0156 : BasePool := (.node gPool6p80_pool80_part_0148
    gPool6p80_pool80_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0157 : BasePool := (.node gPool6p80_pool80_part_0141
    gPool6p80_pool80_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0158 : BasePool := (.leaf ⟨((-7225, -3860, -1100),
    (-116, 2465, -7888), (4012, -6880, -2209)), 4, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0159 : BasePool := (.leaf ⟨((7361, 1240, -3548),
    (-3352, 5695, -4964), (1700, 5860, 5575)), 4, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0160 : BasePool := (.node gPool6p80_pool80_part_0158
    gPool6p80_pool80_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0161 : BasePool := (.leaf ⟨((1735, -7108,
    -3844), (580, 4031, -7192), (8060, 1240, 1345)), 4, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0162 : BasePool := (.leaf ⟨((-6215, -5380, 860),
    (2020, -3487, -7216), (5060, -5216, 3937)), 4, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0163 : BasePool := (.node gPool6p80_pool80_part_0161
    gPool6p80_pool80_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0164 : BasePool := (.node gPool6p80_pool80_part_0160
    gPool6p80_pool80_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0165 : BasePool := (.leaf ⟨((1705,
    -7304, 3472), (-5240, 1705, 6160), (-6160, -3472, -4279)), 1, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0166 : BasePool := (.leaf ⟨((5729,
    -5440, 2428), (-1072, -4255, -7004), (5860, 4540, -3655)), 2, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0167 : BasePool := (.node gPool6p80_pool80_part_0165
    gPool6p80_pool80_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0168 : BasePool := (.leaf ⟨((2465, 3860, 6880), (-116,
    7225,
    -4012), (-7888, 1100, 2209)), 2, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0169 : BasePool := (.leaf ⟨((3455, -3860, -6440), (-4372,
    4729, -5180), (6104, 5572, -65)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0170 : BasePool := (.node gPool6p80_pool80_part_0168
    gPool6p80_pool80_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0171 : BasePool := (.node gPool6p80_pool80_part_0167
    gPool6p80_pool80_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0172 : BasePool := (.node gPool6p80_pool80_part_0164
    gPool6p80_pool80_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0173 : BasePool := (.leaf ⟨((2465, 3536, 7052), (-4640,
    6625, -1700), (-6380, -3452, 3961)), 1, 6,
    15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0174 : BasePool := (.leaf ⟨((-6313, -3760, 3784), (4400,
    -6985, 400), (3016, 2320, 7337)), 2, 3, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0175 : BasePool := (.node gPool6p80_pool80_part_0173
    gPool6p80_pool80_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0176 : BasePool := (.leaf ⟨((-71, 7900, 2428), (-7972,
    575,
    -2104), (-2180, -2360, 7615)), 1, 3, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0177 : BasePool := (.leaf ⟨((-5695, 4508, 3944), (-5660,
    -5831, -1508), (1960, -3740, 7105)), 1, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0178 : BasePool := (.node gPool6p80_pool80_part_0176
    gPool6p80_pool80_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0179 : BasePool := (.node gPool6p80_pool80_part_0175
    gPool6p80_pool80_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0180 : BasePool := (.leaf ⟨((5879, -3928, -4280), (-5800,
    -3625, -4640), (328, 6304, -5335)), 2, 1,
    10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0181 : BasePool := (.leaf ⟨((-4865, 5260, -4120), (-6580,
    -2887, 4084), (1160, 5684, 5887)), 2, 5, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0182 : BasePool := (.node gPool6p80_pool80_part_0180
    gPool6p80_pool80_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0183 : BasePool := (.leaf ⟨((-5191, 3812, 5180), (4060,
    7105, -1160), (-4988, 1816, -6335)), 1, 1,
    12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0184 : BasePool := (.leaf ⟨((3809, -580, -7312), (6812,
    3335, 3284), (2720, -7540, 2015)), 1, 3, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0185 : BasePool := (.node gPool6p80_pool80_part_0183
    gPool6p80_pool80_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0186 : BasePool := (.node gPool6p80_pool80_part_0182
    gPool6p80_pool80_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0187 : BasePool := (.node gPool6p80_pool80_part_0179
    gPool6p80_pool80_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0188 : BasePool := (.node gPool6p80_pool80_part_0172
    gPool6p80_pool80_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0189 : BasePool := (.node gPool6p80_pool80_part_0157
    gPool6p80_pool80_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0190 : BasePool := (.leaf ⟨((-3641, 6700, 3188), (3788,
    -1375, 7216),
    (6380, 4640, -2465)), 2, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0191 : BasePool := (.leaf ⟨((377, -580, -8236), (3140,
    -7615, 680), (-7636,
    -3160, -127)), 1, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0192 : BasePool := (.node gPool6p80_pool80_part_0190
    gPool6p80_pool80_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0193 : BasePool := (.leaf ⟨((3655, 4540, -5860), (-4292,
    -4031, -5800),
    (-6044, 5608, 575)), 2, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0194 : BasePool := (.leaf ⟨((6625, 4732, 1424), (-4900,
    6599, 868), (-640,
    -1540, 8095)), 2, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0195 : BasePool := (.node gPool6p80_pool80_part_0193
    gPool6p80_pool80_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0196 : BasePool := (.node gPool6p80_pool80_part_0192
    gPool6p80_pool80_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0197 : BasePool := (.leaf ⟨((1735, 7900, 1700), (-8060,
    1567, 944),
    (580, -1856, 8033)), 2, 6, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0198 : BasePool := (.leaf ⟨((4439, 3280, -6152), (848,
    6985,
    4336), (6920,
    -2960, 3415)), 4, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0199 : BasePool := (.node gPool6p80_pool80_part_0197
    gPool6p80_pool80_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0200 : BasePool := (.leaf ⟨((-1033, 8200, -56), (-8120,
    -1015, 1160), (1144,
    200, 8183)), 4, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0201 : BasePool := (.leaf ⟨((-2785, 5120, -5860), (-6128,
    -5279, -1700), (-4796,
    3772, 5575)), 1, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0202 : BasePool := (.node gPool6p80_pool80_part_0200
    gPool6p80_pool80_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0203 : BasePool := (.node gPool6p80_pool80_part_0199
    gPool6p80_pool80_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0204 : BasePool := (.node gPool6p80_pool80_part_0196
    gPool6p80_pool80_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0205 : BasePool := (.leaf ⟨((841, 7888, 2320), (3760,
    1705,
    -7160), (-7312, 1784, -3415)), 1, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0206 : BasePool := (.leaf ⟨((-6359, -3080, 4288), (-1288,
    7415,
    3416), (-5120, 1960, -6185)), 1, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0207 : BasePool := (.node gPool6p80_pool80_part_0205
    gPool6p80_pool80_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0208 : BasePool := (.leaf ⟨((-4705, -3760, 5660), (-6752,
    3361, -3380), (-764, -6548, -4985)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0209 : BasePool := (.leaf ⟨((-1145, 5572, -5996), (6940,
    3871, 2272), (4340, -4720, -5215)), 1, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0210 : BasePool := (.node gPool6p80_pool80_part_0208
    gPool6p80_pool80_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0211 : BasePool := (.node gPool6p80_pool80_part_0207
    gPool6p80_pool80_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0212 : BasePool := (.leaf ⟨((-5545, 104, 6128),
    (6040, 1495, 5440), (-1040, 8128, -1079)), 1, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0213 : BasePool := (.leaf ⟨((-2785, 7580, 1760), (6980,
    1607, 4124), (3440, 2876, -6943)), 1, 6, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0214 : BasePool := (.node gPool6p80_pool80_part_0212
    gPool6p80_pool80_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0215 : BasePool := (.leaf ⟨((641, -6712, 4780), (680,
    -4735, -6740), (8212, 916, 185)), 2, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0216 : BasePool := (.leaf ⟨((-1015, 1160, -8120), (2104,
    7945,
    872), (7928, -1960, -1271)), 2, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0217 : BasePool := (.node gPool6p80_pool80_part_0215
    gPool6p80_pool80_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0218 : BasePool := (.node gPool6p80_pool80_part_0214
    gPool6p80_pool80_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0219 : BasePool := (.node gPool6p80_pool80_part_0211
    gPool6p80_pool80_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0220 : BasePool := (.node gPool6p80_pool80_part_0204
    gPool6p80_pool80_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0221 : BasePool := (.leaf ⟨((-3193,
    -5860, 4876), (4540, 2785, 6320), (-6124, 5120, 2143)), 2, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0222 : BasePool := (.leaf ⟨((-3167, -6644,
    -3760), (5356, 967, -6220), (5440, -4820, 3935)), 2, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0223 : BasePool := (.node gPool6p80_pool80_part_0221
    gPool6p80_pool80_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0224 : BasePool := (.leaf ⟨((-55, -3760,
    7360), (4432, 6199, 3200), (-6976, 3968, 1975)), 2, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0225 : BasePool := (.leaf ⟨((-1015, 8120, -1160),
    (7928, 1271, 1960), (2104, -872, -7945)), 2, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0226 : BasePool := (.node gPool6p80_pool80_part_0224
    gPool6p80_pool80_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0227 : BasePool := (.node gPool6p80_pool80_part_0223
    gPool6p80_pool80_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0228 : BasePool := (.leaf ⟨((1015, 5800,
    -5800), (-4760, -4343, -5176), (-6680, 3976, 2807)), 2, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0229 : BasePool := (.leaf ⟨((-7337, -400,
    3784), (-2320, 6985, -3760), (-3016, -4400, -6313)), 3, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0230 : BasePool := (.node gPool6p80_pool80_part_0228
    gPool6p80_pool80_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0231 : BasePool := (.leaf ⟨((2569,
    -3160, 7192), (-5992, 4105, 3944), (-5080, -6440, -1015)), 3, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0232 : BasePool := (.leaf ⟨((-1697,
    1196, -8000), (-6196, -5447, 500), (-5200, 6100, 2015)), 3, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0233 : BasePool := (.node gPool6p80_pool80_part_0231
    gPool6p80_pool80_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0234 : BasePool := (.node gPool6p80_pool80_part_0230
    gPool6p80_pool80_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0235 : BasePool := (.node gPool6p80_pool80_part_0227
    gPool6p80_pool80_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0236 : BasePool := (.leaf ⟨((-841, 7888, -2320), (-7120,
    -1865, -3760), (-4112, 1616, 6985)), 3, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0237 : BasePool := (.leaf ⟨((-647, -5404, 6220), (-7004,
    3647, 2440), (-4340, -5080, -4865)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0238 : BasePool := (.node gPool6p80_pool80_part_0236
    gPool6p80_pool80_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0239 : BasePool := (.leaf ⟨((8033, 1744, -860), (1856,
    -7967, 1180), (-580, -1340, -8135)), 4, 1, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0240 : BasePool := (.leaf ⟨((-7609, -212, 3220), (500,
    -8225, 640), (3188, 784, 7585)), 4, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0241 : BasePool := (.node gPool6p80_pool80_part_0239
    gPool6p80_pool80_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0242 : BasePool := (.node gPool6p80_pool80_part_0238
    gPool6p80_pool80_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0243 : BasePool := (.leaf ⟨((3455, -6440, -3860), (6104,
    -65, 5572), (-4372, -5180, 4729)), 4, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0244 : BasePool := (.leaf ⟨((-1015, -6440, 5080), (-3944,
    -4105, -5992), (7192, -3160, -2569)), 4, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0245 : BasePool := (.node gPool6p80_pool80_part_0243
    gPool6p80_pool80_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0246 : BasePool := (.leaf ⟨((-6815, -4480, 1340), (3248,
    -6239, -4340), (3364, -3052, 6905)), 4, 4, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0247 : BasePool := (.leaf ⟨((2593, -7024, 3500), (-5824,
    -4193, -4100), (5260, -1180, -6265)), 4, 4, 20,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0248 : BasePool := (.node gPool6p80_pool80_part_0246
    gPool6p80_pool80_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0249 : BasePool := (.node gPool6p80_pool80_part_0245
    gPool6p80_pool80_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0250 : BasePool := (.node gPool6p80_pool80_part_0242
    gPool6p80_pool80_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0251 : BasePool := (.node gPool6p80_pool80_part_0235
    gPool6p80_pool80_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0252 : BasePool := (.node gPool6p80_pool80_part_0220
    gPool6p80_pool80_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0253 : BasePool := (.node gPool6p80_pool80_part_0189
    gPool6p80_pool80_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0254 : BasePool := (.node gPool6p80_pool80_part_0126
    gPool6p80_pool80_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0255 : BasePool := (.leaf ⟨((-4735, 6280, -2540),
    (-1000, -3713, -7316), (-6700, -3884, 2887)), 4, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0256 : BasePool := (.leaf ⟨((-6265, 4100, -3500),
    (3500, 7175, 2140), (4100, 140, -7175)), 2, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0257 : BasePool := (.node gPool6p80_pool80_part_0255
    gPool6p80_pool80_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0258 : BasePool := (.leaf ⟨((-4729, 1028, -6700),
    (1660, -7745, -2360), (-6572, -2696, 4225)), 1, 1, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0259 : BasePool := (.leaf ⟨((4639, -3248, 6020), (1120,
    -6815, -4540), (6748, 3364, -3385)), 2, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0260 : BasePool := (.node gPool6p80_pool80_part_0258
    gPool6p80_pool80_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0261 : BasePool := (.node gPool6p80_pool80_part_0257
    gPool6p80_pool80_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0262 : BasePool := (.leaf ⟨((3625, 232, 7424),
    (1000, -8201, -232), (7360, 1000, -3625)), 2, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0263 : BasePool := (.leaf ⟨((-2113, 5060, -6184), (1660,
    6535, 4780), (7816, -20, -2687)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0264 : BasePool := (.node gPool6p80_pool80_part_0262
    gPool6p80_pool80_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0265 : BasePool := (.leaf ⟨((-1033, -8200, 56), (8120,
    -1015, 1160), (-1144, 200, 8183)), 1, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0266 : BasePool := (.leaf ⟨((-4031, -5800, 4292), (-5608,
    -575,
    -6044), (4540, -5860, -3655)), 4, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0267 : BasePool := (.node gPool6p80_pool80_part_0265
    gPool6p80_pool80_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0268 : BasePool := (.node gPool6p80_pool80_part_0264
    gPool6p80_pool80_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0269 : BasePool := (.node gPool6p80_pool80_part_0261
    gPool6p80_pool80_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0270 : BasePool := (.leaf ⟨((7879, 1700,
    -1828), (2428, -6625, 4304), (-580, -4640, -6815)), 4, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0271 : BasePool := (.leaf ⟨((-377, -6100,
    5564), (7540, 2015, 2720), (-3364, 5200, 5473)), 4, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0272 : BasePool := (.node gPool6p80_pool80_part_0270
    gPool6p80_pool80_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0273 : BasePool := (.leaf ⟨((-6919, -1420,
    -4292), (-2708, 7585, 1856), (3620, 2960, -6815)), 2, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0274 : BasePool := (.leaf ⟨((1751, 4232, -6880),
    (6520, 3415, 3760), (4768, -6224, -2615)), 1, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0275 : BasePool := (.node gPool6p80_pool80_part_0273
    gPool6p80_pool80_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0276 : BasePool := (.node gPool6p80_pool80_part_0272
    gPool6p80_pool80_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0277 : BasePool := (.leaf ⟨((-4991,
    -1388, -6440), (6100, -4025, -3860), (-2488, -7084, 3455)), 1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0278 : BasePool := (.leaf ⟨((7945,
    -1160, 1960), (2104, 1015, -7928), (872, 8120, 1271)), 1, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0279 : BasePool := (.node gPool6p80_pool80_part_0277
    gPool6p80_pool80_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0280 : BasePool := (.leaf ⟨((3385,
    -1340, 7420), (6044, 5345, -1792), (-4508, 6160, 3169)), 1, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0281 : BasePool := (.leaf ⟨((-3625, -7360,
    -1000), (7424, -3625, -232), (-232, -1000, 8201)), 1, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0282 : BasePool := (.node gPool6p80_pool80_part_0280
    gPool6p80_pool80_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0283 : BasePool := (.node gPool6p80_pool80_part_0279
    gPool6p80_pool80_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0284 : BasePool := (.node gPool6p80_pool80_part_0276
    gPool6p80_pool80_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0285 : BasePool := (.node gPool6p80_pool80_part_0269
    gPool6p80_pool80_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0286 : BasePool := (.leaf ⟨((1015, 5080, -6440), (-5800,
    5033, 3056), (5800, 4144, 4183)), 1, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0287 : BasePool := (.leaf ⟨((-343, 8176, 1160), (976,
    1193,
    -8120), (-8200, -200, -1015)), 3, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0288 : BasePool := (.node gPool6p80_pool80_part_0286
    gPool6p80_pool80_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0289 : BasePool := (.leaf ⟨((3935, -2720, 6740), (592,
    -7519, -3380), (7244, 2092, -3385)), 3, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0290 : BasePool := (.leaf ⟨((-1015, -1160, 8120), (-2104,
    7945, 872), (-7928, -1960, -1271)), 3, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0291 : BasePool := (.node gPool6p80_pool80_part_0289
    gPool6p80_pool80_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0292 : BasePool := (.node gPool6p80_pool80_part_0288
    gPool6p80_pool80_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0293 : BasePool := (.leaf ⟨((-5975, 2360, 5200), (1336,
    7895, -2048), (-5552, -640, -6089)), 3, 3, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0294 : BasePool := (.leaf ⟨((-6697, -896, -4760), (896,
    7753, -2720), (4760, -2720, -6185)), 4, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0295 : BasePool := (.node gPool6p80_pool80_part_0293
    gPool6p80_pool80_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0296 : BasePool := (.leaf ⟨((-1375, -3500, 7360), (-308,
    7481, 3500), (-8144, 308, -1375)), 4, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0297 : BasePool := (.leaf ⟨((-5887, -4916, -3080), (-116,
    4487, -6940), (5800, -4900, -3265)), 4, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0298 : BasePool := (.node gPool6p80_pool80_part_0296
    gPool6p80_pool80_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0299 : BasePool := (.node gPool6p80_pool80_part_0295
    gPool6p80_pool80_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0300 : BasePool := (.node gPool6p80_pool80_part_0292
    gPool6p80_pool80_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0301 : BasePool := (.leaf ⟨((-1607, 4124, 6980), (-2876,
    -6943, 3440), (7580, -1760, 2785)),
    4, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0302 : BasePool := (.leaf ⟨((1751, -4232, 6880), (-6520,
    3415, 3760), (-4768, -6224, -2615)), 4, 1,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0303 : BasePool := (.node gPool6p80_pool80_part_0301
    gPool6p80_pool80_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0304 : BasePool := (.leaf ⟨((-6623, -4780, -1264), (1420,
    185, -8140), (4736, -6740, 673)), 4,
    2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0305 : BasePool := (.leaf ⟨((-479, -1420, -8128), (428,
    -8135, 1396), (-8240, -340, 545)), 4, 3, 4,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0306 : BasePool := (.node gPool6p80_pool80_part_0304
    gPool6p80_pool80_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0307 : BasePool := (.node gPool6p80_pool80_part_0303
    gPool6p80_pool80_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0308 : BasePool := (.leaf ⟨((-5921, -3760, -4372), (4672,
    545, -6796), (3380, -7340, 1735)),
    4, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0309 : BasePool := (.leaf ⟨((-599, -232, -8240), (7400,
    3625, -640), (3632, -7424, -55)), 3, 1,
    18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0310 : BasePool := (.node gPool6p80_pool80_part_0308
    gPool6p80_pool80_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0311 : BasePool := (.leaf ⟨((-4535, 6880, 640), (1312,
    1609,
    -8000), (-6784, -4288, -1975)), 1,
    4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0312 : BasePool := (.leaf ⟨((-1975, 7808, 1856), (-3200,
    -2519, 7192), (7360, 1000, 3625)), 1, 6, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0313 : BasePool := (.node gPool6p80_pool80_part_0311
    gPool6p80_pool80_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0314 : BasePool := (.node gPool6p80_pool80_part_0310
    gPool6p80_pool80_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0315 : BasePool := (.node gPool6p80_pool80_part_0307
    gPool6p80_pool80_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0316 : BasePool := (.node gPool6p80_pool80_part_0300
    gPool6p80_pool80_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0317 : BasePool := (.node gPool6p80_pool80_part_0285
    gPool6p80_pool80_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0318 : BasePool := (.leaf ⟨((3041, 5380, 5488), (2212,
    -6265, 4916),
    (7360, -340, -3745)), 4, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0319 : BasePool := (.leaf ⟨((-5191, 812, 6380), (-6380,
    385,
    -5240), (-812,
    -8216, 385)), 1, 1, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0320 : BasePool := (.node gPool6p80_pool80_part_0318
    gPool6p80_pool80_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0321 : BasePool := (.leaf ⟨((-4865, -1160, 6580), (4120,
    5887, 4084), (-5260,
    5684, -2887)), 1, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0322 : BasePool := (.leaf ⟨((-5575, -3772, 4796), (1700,
    5279, 6128), (-5860, 5120,
    -2785)), 1, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0323 : BasePool := (.node gPool6p80_pool80_part_0321
    gPool6p80_pool80_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0324 : BasePool := (.node gPool6p80_pool80_part_0320
    gPool6p80_pool80_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0325 : BasePool := (.leaf ⟨((-3655, 1964, 7148), (-2260,
    7295, -3160),
    (-7060, -3352, -2689)), 1, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0326 : BasePool := (.leaf ⟨((967, -6220, 5356), (4820,
    -3935, -5440), (6644,
    3760, 3167)), 3, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0327 : BasePool := (.node gPool6p80_pool80_part_0325
    gPool6p80_pool80_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0328 : BasePool := (.leaf ⟨((-1033, -56, -8200), (-1144,
    -8183, 200), (-8120,
    1160, 1015)), 3, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0329 : BasePool := (.leaf ⟨((-2465, -7820, -1040),
    (-2668,
    -199, 7820), (-7424,
    2668, -2465)), 1, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0330 : BasePool := (.node gPool6p80_pool80_part_0328
    gPool6p80_pool80_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0331 : BasePool := (.node gPool6p80_pool80_part_0327
    gPool6p80_pool80_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0332 : BasePool := (.node gPool6p80_pool80_part_0324
    gPool6p80_pool80_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0333 : BasePool := (.leaf ⟨((-6583, 4544, -2080), (-1856,
    -5417, -5960), (-4640, -4280, 5335)), 1, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0334 : BasePool := (.leaf ⟨((2143, -5120, 6124), (6320,
    -2785, -4540), (4876, 5860, 3193)), 1, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0335 : BasePool := (.node gPool6p80_pool80_part_0333
    gPool6p80_pool80_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0336 : BasePool := (.leaf ⟨((1537, 280, 8116), (-8120,
    -65, 1540), (116, -8260, 263)), 1, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0337 : BasePool := (.leaf ⟨((1697, 4820, -6496), (3020,
    -6535,
    -4060), (-7504, -1540, -3103)), 1, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0338 : BasePool := (.node gPool6p80_pool80_part_0336
    gPool6p80_pool80_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0339 : BasePool := (.node gPool6p80_pool80_part_0335
    gPool6p80_pool80_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0340 : BasePool := (.leaf ⟨((-3713, -20, 7384),
    (-6740, 3385, -3380), (-3016, -7540, -1537)), 1, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0341 : BasePool := (.leaf ⟨((-4423, 764, -6940),
    (6236, 4127, -3520), (3140, -7120, -2785)), 1, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0342 : BasePool := (.node gPool6p80_pool80_part_0340
    gPool6p80_pool80_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0343 : BasePool := (.leaf ⟨((1927, -8036,
    -140), (-7364, -1823, 3280), (-3220, -640, -7585)), 1, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0344 : BasePool := (.leaf ⟨((-3335, -3284,
    -6812), (-7540, 2015, 2720), (580, 7312, -3809)), 1, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0345 : BasePool := (.node gPool6p80_pool80_part_0343
    gPool6p80_pool80_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0346 : BasePool := (.node gPool6p80_pool80_part_0342
    gPool6p80_pool80_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0347 : BasePool := (.node gPool6p80_pool80_part_0339
    gPool6p80_pool80_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0348 : BasePool := (.node gPool6p80_pool80_part_0332
    gPool6p80_pool80_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0349 : BasePool := (.leaf ⟨((-5335, -1912, -6016), (6280,
    -809, -5312), (640, -8000, 1975)), 1, 5, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0350 : BasePool := (.leaf ⟨((-6215, 5380, -860), (-2020,
    -3487, -7216), (-5060, -5216, 3937)), 1, 5, 14,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0351 : BasePool := (.node gPool6p80_pool80_part_0349
    gPool6p80_pool80_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0352 : BasePool := (.leaf ⟨((3745, 5488, -4916), (7360,
    -3041, 2212), (-340, -5380, -6265)), 1, 5,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0353 : BasePool := (.leaf ⟨((-2785, 1760, 7580), (3440,
    -6943, 2876), (6980, 4124, 1607)), 1, 5, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0354 : BasePool := (.node gPool6p80_pool80_part_0352
    gPool6p80_pool80_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0355 : BasePool := (.node gPool6p80_pool80_part_0351
    gPool6p80_pool80_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0356 : BasePool := (.leaf ⟨((991, 5488, -6100), (5120,
    -5215, -3860), (-6412, -3316,
    -4025)), 2, 1, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0357 : BasePool := (.leaf ⟨((-6623, 4780, -1264), (-1420,
    185, 8140), (4736, 6740, 673)),
    2, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0358 : BasePool := (.node gPool6p80_pool80_part_0356
    gPool6p80_pool80_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0359 : BasePool := (.leaf ⟨((2425, -140, -7900), (-724,
    8225, -368), (7868, 800, 2401)), 2,
    3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0360 : BasePool := (.leaf ⟨((841, 2320, -7888), (-4112,
    6985, 1616), (7120, 3760, 1865)), 2, 3, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0361 : BasePool := (.node gPool6p80_pool80_part_0359
    gPool6p80_pool80_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0362 : BasePool := (.node gPool6p80_pool80_part_0358
    gPool6p80_pool80_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0363 : BasePool := (.node gPool6p80_pool80_part_0355
    gPool6p80_pool80_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0364 : BasePool := (.leaf ⟨((5879, 1928, -5480), (-2440,
    7895, 160), (5272, 1504,
    6185)), 2, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0365 : BasePool := (.leaf ⟨((-1985, 7780, -1960), (868,
    -1799, -8020), (-7976, -2132,
    -385)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0366 : BasePool := (.node gPool6p80_pool80_part_0364
    gPool6p80_pool80_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0367 : BasePool := (.leaf ⟨((2785, -7580, 1760), (-1348,
    -2311, -7820), (7664, 2348,
    -2015)), 2, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0368 : BasePool := (.leaf ⟨((6569, -2408, 4400), (-280,
    -7415, -3640), (5008, 2744,
    -5975)), 3, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0369 : BasePool := (.node gPool6p80_pool80_part_0367
    gPool6p80_pool80_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0370 : BasePool := (.node gPool6p80_pool80_part_0366
    gPool6p80_pool80_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0371 : BasePool := (.leaf ⟨((-6713, 4820, -116), (3500,
    4735, -5800),
    (-3316, -4760, -5887)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0372 : BasePool := (.leaf ⟨((377, -3140, -7636), (580,
    -7615, 3160), (-8236,
    -680, -127)), 3, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0373 : BasePool := (.node gPool6p80_pool80_part_0371
    gPool6p80_pool80_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0374 : BasePool := (.leaf ⟨((-319, -4508, 6920), (4060,
    5945, 4060), (-7192,
    3556, 1985)), 3, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0375 : BasePool := (.leaf ⟨((-4609, 6712, -1420), (-5720,
    -2815, 5260), (3788, 3916,
    6215)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0376 : BasePool := (.node gPool6p80_pool80_part_0374
    gPool6p80_pool80_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0377 : BasePool := (.node gPool6p80_pool80_part_0373
    gPool6p80_pool80_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0378 : BasePool := (.node gPool6p80_pool80_part_0370
    gPool6p80_pool80_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0379 : BasePool := (.node gPool6p80_pool80_part_0363
    gPool6p80_pool80_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0380 : BasePool := (.node gPool6p80_pool80_part_0348
    gPool6p80_pool80_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0381 : BasePool := (.node gPool6p80_pool80_part_0317
    gPool6p80_pool80_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0382 : BasePool := (.leaf ⟨((-1015, 5800,
    -5800), (-6680, 2807, 3976), (4760, 5176, 4343)), 3, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0383 : BasePool := (.leaf ⟨((-8263, -116, 140),
    (-116, -1537, -8120), (140, -8120, 1535)), 3, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0384 : BasePool := (.node gPool6p80_pool80_part_0382
    gPool6p80_pool80_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0385 : BasePool := (.leaf ⟨((-6017, -340, 5656),
    (-3500, -6265, -4100), (4456, -5380, 4417)), 3, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0386 : BasePool := (.leaf ⟨((967, 6220, 5356), (-4820,
    -3935, 5440), (6644, -3760, 3167)), 1, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0387 : BasePool := (.node gPool6p80_pool80_part_0385
    gPool6p80_pool80_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0388 : BasePool := (.node gPool6p80_pool80_part_0384
    gPool6p80_pool80_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0389 : BasePool := (.leaf ⟨((-5369, -2140,
    5908), (1508, 7105, 3944), (-6100, 3640, -4225)), 3, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0390 : BasePool := (.leaf ⟨((3385, -3364, 6748),
    (4540, 6815, 1120), (-6020, 3248, 4639)), 3, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0391 : BasePool := (.node gPool6p80_pool80_part_0389
    gPool6p80_pool80_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0392 : BasePool := (.leaf ⟨((-6985, -3280, 2960),
    (848, 4439, 6920), (-4336, 6152, -3415)), 1, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0393 : BasePool := (.leaf ⟨((5215, -6304, -1172), (-6160,
    -5345, 1340), (-1780, 28, -8071)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0394 : BasePool := (.node gPool6p80_pool80_part_0392
    gPool6p80_pool80_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0395 : BasePool := (.node gPool6p80_pool80_part_0391
    gPool6p80_pool80_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0396 : BasePool := (.node gPool6p80_pool80_part_0388
    gPool6p80_pool80_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0397 : BasePool := (.leaf ⟨((-2211,
    5202, -6030), (7902, 2211, -990), (990, -6030, -5565)), 0, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0398 : BasePool := (.leaf ⟨((-7745, 1540,
    2440), (-892, 5369, -6220), (-2744, -6092, -4865)), 1, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0399 : BasePool := (.node gPool6p80_pool80_part_0397
    gPool6p80_pool80_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0400 : BasePool := (.leaf ⟨((4577,
    -3760, -5764), (6880, 2335, 3940), (-164, -6980, 4423)), 1, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0401 : BasePool := (.leaf ⟨((-5921, 3760,
    4372), (-4672, 545, -6796), (-3380, -7340, 1735)), 1, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0402 : BasePool := (.node gPool6p80_pool80_part_0400
    gPool6p80_pool80_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0403 : BasePool := (.node gPool6p80_pool80_part_0399
    gPool6p80_pool80_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0404 : BasePool := (.leaf ⟨((3199, 4168, -6380), (-1160,
    7105, 4060), (7532, -676, 3335)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0405 : BasePool := (.leaf ⟨((4735,
    2836, -6152), (2540, 6215, 4820), (6280, -4652, 2689)), 1, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0406 : BasePool := (.node gPool6p80_pool80_part_0404
    gPool6p80_pool80_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0407 : BasePool := (.leaf ⟨((-1145,
    -5996, 5572), (4340, -5215, -4720), (6940, 2272, 3871)), 1, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0408 : BasePool := (.leaf ⟨((6185, -5032,
    -2176), (680, -2551, 7832), (-5440, -6040, -1495)), 1, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0409 : BasePool := (.node gPool6p80_pool80_part_0407
    gPool6p80_pool80_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0410 : BasePool := (.node gPool6p80_pool80_part_0406
    gPool6p80_pool80_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0411 : BasePool := (.node gPool6p80_pool80_part_0403
    gPool6p80_pool80_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0412 : BasePool := (.node gPool6p80_pool80_part_0396
    gPool6p80_pool80_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0413 : BasePool := (.leaf ⟨((-1495, 7976, 1568), (6440,
    2135, -4720), (-4960, 368, -6601)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0414 : BasePool := (.leaf ⟨((4985, -2500, -6100), (-5860,
    1823, -5536), (3020, 7664, -673)), 1, 5, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0415 : BasePool := (.node gPool6p80_pool80_part_0413
    gPool6p80_pool80_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0416 : BasePool := (.leaf ⟨((385, 3244, -7592), (7660,
    2695,
    1540), (3080, -7108, -2881)), 1, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0417 : BasePool := (.leaf ⟨((-2135, 7504, 2728), (-7760,
    -2615, 1120), (1880, -2272, 7721)), 1, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0418 : BasePool := (.node gPool6p80_pool80_part_0416
    gPool6p80_pool80_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0419 : BasePool := (.node gPool6p80_pool80_part_0415
    gPool6p80_pool80_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0420 : BasePool := (.leaf ⟨((-6359, 5120, 1288), (-4288,
    -6185, 3416), (3080, 1960, 7415)), 3, 2,
    19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0421 : BasePool := (.leaf ⟨((3415, 4232, -6224), (6520,
    1751, 4768), (3760, -6880, -2615)), 3, 5, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0422 : BasePool := (.node gPool6p80_pool80_part_0420
    gPool6p80_pool80_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0423 : BasePool := (.leaf ⟨((-3335, -4060, -6380),
    (-1820,
    -6337, 4984), (-7340, 3416, 1663)), 3, 5,
    20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0424 : BasePool := (.leaf ⟨((4345, -4564, -5348), (-6860,
    -1375, -4400), (1540, 6752, -4511)), 3, 6, 20,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0425 : BasePool := (.node gPool6p80_pool80_part_0423
    gPool6p80_pool80_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0426 : BasePool := (.node gPool6p80_pool80_part_0422
    gPool6p80_pool80_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0427 : BasePool := (.node gPool6p80_pool80_part_0419
    gPool6p80_pool80_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0428 : BasePool := (.leaf ⟨((-3745, 7360, 340), (5488,
    3041,
    -5380), (-4916, -2212,
    -6265)), 4, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0429 : BasePool := (.leaf ⟨((-7081, 2008, 3760), (680,
    -6665, 4840), (4208, 4456, 5545)),
    4, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0430 : BasePool := (.node gPool6p80_pool80_part_0428
    gPool6p80_pool80_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0431 : BasePool := (.leaf ⟨((-3871, -572, -7280), (6500,
    -4025, -3140), (-3328, -7196,
    2335)), 4, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0432 : BasePool := (.leaf ⟨((-7895, -1504, 1928), (160,
    6185, 5480), (-2440, 5272,
    -5879)), 4, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0433 : BasePool := (.node gPool6p80_pool80_part_0431
    gPool6p80_pool80_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0434 : BasePool := (.node gPool6p80_pool80_part_0430
    gPool6p80_pool80_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0435 : BasePool := (.leaf ⟨((2465, -3188, 7216), (6380,
    -3641, -3788),
    (4640, 6700, 1375)), 4, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0436 : BasePool := (.leaf ⟨((2825, 5704, 5272), (-2360,
    5975, -5200), (-7400,
    272, 3671)), 4, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0437 : BasePool := (.node gPool6p80_pool80_part_0435
    gPool6p80_pool80_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0438 : BasePool := (.leaf ⟨((7225, 116, -4012), (-3860,
    2465, -6880), (1100,
    7888, 2209)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0439 : BasePool := (.leaf ⟨((-1015, -3944, 7192), (-6440,
    -4105, -3160), (5080,
    -5992, -2569)), 4, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0440 : BasePool := (.node gPool6p80_pool80_part_0438
    gPool6p80_pool80_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0441 : BasePool := (.node gPool6p80_pool80_part_0437
    gPool6p80_pool80_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0442 : BasePool := (.node gPool6p80_pool80_part_0434
    gPool6p80_pool80_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0443 : BasePool := (.node gPool6p80_pool80_part_0427
    gPool6p80_pool80_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0444 : BasePool := (.node gPool6p80_pool80_part_0412
    gPool6p80_pool80_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0445 : BasePool := (.leaf ⟨((223, -6836,
    -4640), (-2836, -4423, 6380), (-7760, 1420, -2465)), 1, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0446 : BasePool := (.leaf ⟨((-6185, 3944,
    3808), (4760, 1015, 6680), (2720, 7192, -3031)), 3, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0447 : BasePool := (.node gPool6p80_pool80_part_0445
    gPool6p80_pool80_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0448 : BasePool := (.leaf ⟨((-6359, 1288,
    -5120), (-3080, -7415, 1960), (-4288, 3416, 6185)), 1, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0449 : BasePool := (.leaf ⟨((7295, -2824,
    -2668), (3160, 7615, 580), (2260, -1532, 7801)), 1, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0450 : BasePool := (.node gPool6p80_pool80_part_0448
    gPool6p80_pool80_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0451 : BasePool := (.node gPool6p80_pool80_part_0447
    gPool6p80_pool80_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0452 : BasePool := (.leaf ⟨((6665,
    2360, 4280), (-4280, 6313, 3184), (-2360, -4784, 6313)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0453 : BasePool := (.leaf ⟨((-6905, 4540,
    -140), (-1796, -2495, 7672), (4172, 6440, 3071)), 1, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0454 : BasePool := (.node gPool6p80_pool80_part_0452
    gPool6p80_pool80_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0455 : BasePool := (.leaf ⟨((-2759, 7340,
    -2612), (6388, 545, -5216), (-4460, -3760, -5855)), 3, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0456 : BasePool := (.leaf ⟨((-7965, -270,
    2190), (-354, 8253, -270), (-2178, -354, -7965)), 0, 1, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0457 : BasePool := (.node gPool6p80_pool80_part_0455
    gPool6p80_pool80_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0458 : BasePool := (.node gPool6p80_pool80_part_0454
    gPool6p80_pool80_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0459 : BasePool := (.node gPool6p80_pool80_part_0451
    gPool6p80_pool80_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0460 : BasePool := (.leaf ⟨((5129, 1400, -6328), (6328,
    -2825, 4504), (-1400, -7640, -2825)), 1, 2, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0461 : BasePool := (.leaf ⟨((-505, 4460, -6940), (7316,
    3455, 1688), (3812, -6040, -4159)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0462 : BasePool := (.node gPool6p80_pool80_part_0460
    gPool6p80_pool80_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0463 : BasePool := (.leaf ⟨((-7945, 248, 2264), (-1160,
    -7511, -3248), (1960, -3440, 7255)), 1, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0464 : BasePool := (.leaf ⟨((265, 1000, 8200), (-5720,
    -5897, 904), (5960, -5704, 503)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0465 : BasePool := (.node gPool6p80_pool80_part_0463
    gPool6p80_pool80_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0466 : BasePool := (.node gPool6p80_pool80_part_0462
    gPool6p80_pool80_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0467 : BasePool := (.leaf ⟨((7295, -2668, -2824), (2260,
    7801, -1532), (3160, 580, 7615)), 1, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0468 : BasePool := (.leaf ⟨((3415, -4232, -6224), (-6520,
    1751, -4768), (3760, 6880, -2615)), 1, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0469 : BasePool := (.node gPool6p80_pool80_part_0467
    gPool6p80_pool80_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0470 : BasePool := (.leaf ⟨((4225, 5908, -3944), (-6100,
    5369, 1508), (3640, 2140, 7105)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0471 : BasePool := (.leaf ⟨((-3455, 2836, 6952), (-2260,
    6905, -3940), (-7160, -3548, -2111)), 1, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0472 : BasePool := (.node gPool6p80_pool80_part_0470
    gPool6p80_pool80_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0473 : BasePool := (.node gPool6p80_pool80_part_0469
    gPool6p80_pool80_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0474 : BasePool := (.node gPool6p80_pool80_part_0466
    gPool6p80_pool80_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0475 : BasePool := (.node gPool6p80_pool80_part_0459
    gPool6p80_pool80_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0476 : BasePool := (.leaf ⟨((2783, -4756, 6160), (-7756,
    -2233, 1780), (640, -6380, -5215)),
    2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0477 : BasePool := (.leaf ⟨((5249, 6380, 232), (-5932,
    4985,
    -2876), (-2360, 1660, 7745)), 2, 2,
    10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0478 : BasePool := (.node gPool6p80_pool80_part_0476
    gPool6p80_pool80_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0479 : BasePool := (.leaf ⟨((-1375, -8140, 400), (7636,
    -1145, 2948), (-2848, 860, 7711)), 2, 2,
    17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0480 : BasePool := (.leaf ⟨((5335, -4640, 4280), (2080,
    6583, 4544), (-5960, -1856, 5417)), 2, 5, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0481 : BasePool := (.node gPool6p80_pool80_part_0479
    gPool6p80_pool80_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0482 : BasePool := (.node gPool6p80_pool80_part_0478
    gPool6p80_pool80_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0483 : BasePool := (.leaf ⟨((2785, -5120, -5860), (-6320,
    2143, -4876), (4540, 6124, -3193)),
    2, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0484 : BasePool := (.leaf ⟨((1865, -1264, -7952), (-3440,
    7255, -1960), (7280, 3752, 1111)), 2, 5,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0485 : BasePool := (.node gPool6p80_pool80_part_0483
    gPool6p80_pool80_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0486 : BasePool := (.leaf ⟨((-5695, -5704, 1828), (1240,
    1345, 8060), (-5860, 5828, -71)), 2, 5,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0487 : BasePool := (.leaf ⟨((553, -6496, 5080), (-3104,
    4553, 6160), (-7640, -2320, -2135)), 3, 1, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0488 : BasePool := (.node gPool6p80_pool80_part_0486
    gPool6p80_pool80_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0489 : BasePool := (.node gPool6p80_pool80_part_0485
    gPool6p80_pool80_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0490 : BasePool := (.node gPool6p80_pool80_part_0482
    gPool6p80_pool80_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0491 : BasePool := (.leaf ⟨((-6335, -5080, 1540), (-3448,
    5761, 4820), (-4036, 3052,
    -6535)), 3, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0492 : BasePool := (.leaf ⟨((-5687, 2960, -5216), (-400,
    6985, 4400), (5984, 3280,
    -4663)), 3, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0493 : BasePool := (.node gPool6p80_pool80_part_0491
    gPool6p80_pool80_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0494 : BasePool := (.leaf ⟨((2135, -6440, -4720), (7976,
    1495, 1568), (-368,
    -4960, 6601)), 3, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0495 : BasePool := (.leaf ⟨((-7265, 80, 3940), (-3200,
    4703,
    -5996), (-2300, -6796,
    -4103)), 3, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0496 : BasePool := (.node gPool6p80_pool80_part_0494
    gPool6p80_pool80_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0497 : BasePool := (.node gPool6p80_pool80_part_0493
    gPool6p80_pool80_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0498 : BasePool := (.leaf ⟨((-185, -5356, 6292), (7540,
    2465, 2320),
    (-3380, 5792, 4831)), 3, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0499 : BasePool := (.leaf ⟨((-7585, -2708, 1856), (-1420,
    6919, 4292),
    (-2960, 3620, -6815)), 3, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0500 : BasePool := (.node gPool6p80_pool80_part_0498
    gPool6p80_pool80_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0501 : BasePool := (.leaf ⟨((-1015, -1160, 8120), (8200,
    -343, 976),
    (200, 8176, 1193)), 3, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0502 : BasePool := (.leaf ⟨((-3415, 2440, -7120), (6920,
    -2057, -4024),
    (-2960, -7624, -1193)), 3, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0503 : BasePool := (.node gPool6p80_pool80_part_0501
    gPool6p80_pool80_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0504 : BasePool := (.node gPool6p80_pool80_part_0500
    gPool6p80_pool80_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0505 : BasePool := (.node gPool6p80_pool80_part_0497
    gPool6p80_pool80_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0506 : BasePool := (.node gPool6p80_pool80_part_0490
    gPool6p80_pool80_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0507 : BasePool := (.node gPool6p80_pool80_part_0475
    gPool6p80_pool80_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0508 : BasePool := (.node gPool6p80_pool80_part_0444
    gPool6p80_pool80_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0509 : BasePool := (.node gPool6p80_pool80_part_0381
    gPool6p80_pool80_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p80_pool80_part_0510 : BasePool := (.node gPool6p80_pool80_part_0254
    gPool6p80_pool80_part_0509)

/-- Generated certificate root. -/
noncomputable def pool80 : BasePool := gPool6p80_pool80_part_0510

theorem pool80_ok : poolValid 19 29 dirs19 dirs29 pool80 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
