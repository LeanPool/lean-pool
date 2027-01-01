/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p29 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool29` for the quad geo pool6p29 case. -/
noncomputable abbrev gPool6p29_pool29_part_0000 : BasePool := (.leaf ⟨((-2311, -7820, 1348), (-2348,
    2015, 7664), (-7580, 1760, -2785)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0001 : BasePool := (.leaf ⟨((6215, 5380, -860), (4292,
    -4031,
    5800), (3356, -4808, -5825)), 4, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0002 : BasePool := (.node gPool6p29_pool29_part_0000
    gPool6p29_pool29_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0003 : BasePool := (.leaf ⟨((-2825, -7336, 2552), (7640,
    -2135, 2320), (-1400, 3152, 7511)), 4, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0004 : BasePool := (.leaf ⟨((-2785, 4540, -6320), (5860,
    -3193,
    -4876), (-5120, -6124, -2143)), 4, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0005 : BasePool := (.node gPool6p29_pool29_part_0003
    gPool6p29_pool29_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0006 : BasePool := (.node gPool6p29_pool29_part_0002
    gPool6p29_pool29_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0007 : BasePool := (.leaf ⟨((-3265, -3080, 6940),
    (-5800, 5887, -116), (-4900, -4916, -4487)), 4, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0008 : BasePool := (.leaf ⟨((-1415, 6380, 5060),
    (8140, 1247, 704), (-220, 5104, -6497)), 4, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0009 : BasePool := (.node gPool6p29_pool29_part_0007
    gPool6p29_pool29_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0010 : BasePool := (.leaf ⟨((-855, -2736, 7752),
    (-4560, -6327, -2736), (6840, -4560, -855)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0011 : BasePool := (.leaf ⟨((6061, 1102, -5510),
    (-3230, 7315, -2090), (4598, 3686, 5795)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0012 : BasePool := (.node gPool6p29_pool29_part_0010
    gPool6p29_pool29_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0013 : BasePool := (.node gPool6p29_pool29_part_0009
    gPool6p29_pool29_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0014 : BasePool := (.node gPool6p29_pool29_part_0006
    gPool6p29_pool29_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0015 : BasePool := (.leaf ⟨((1735, -5300, 6100), (-7900,
    -2425, 140), (1700, -5860, -5575)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0016 : BasePool := (.leaf ⟨((5235, -4050, 4950), (-270,
    -6531, -5058), (6390, 3042, -4269)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0017 : BasePool := (.node gPool6p29_pool29_part_0015
    gPool6p29_pool29_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0018 : BasePool := (.leaf ⟨((4365, -1110, 6930), (-3690,
    6579, 3378), (-5970, -4878, 2979)), 0, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0019 : BasePool := (.leaf ⟨((-4985, -3380, -5660),
    (-6548,
    3361, 3760), (764, 6752, -4705)), 1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0020 : BasePool := (.node gPool6p29_pool29_part_0018
    gPool6p29_pool29_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0021 : BasePool := (.node gPool6p29_pool29_part_0017
    gPool6p29_pool29_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0022 : BasePool := (.leaf ⟨((1025, -8200, 140), (-7112,
    -959, -4100), (4084, 388, -7175)), 1, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0023 : BasePool := (.leaf ⟨((-6185, 1960, -5120), (-3160,
    5033, 5744), (4480, 6256, -3017)), 1, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0024 : BasePool := (.node gPool6p29_pool29_part_0022
    gPool6p29_pool29_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0025 : BasePool := (.leaf ⟨((-545, 1396, 8128), (-340,
    8135,
    -1420), (-8240, -428, -479)), 1, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0026 : BasePool := (.leaf ⟨((2785, 7612, -1616), (-7780,
    2759, -412), (160, 1660, 8095)), 1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0027 : BasePool := (.node gPool6p29_pool29_part_0025
    gPool6p29_pool29_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0028 : BasePool := (.node gPool6p29_pool29_part_0024
    gPool6p29_pool29_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0029 : BasePool := (.node gPool6p29_pool29_part_0021
    gPool6p29_pool29_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0030 : BasePool := (.node gPool6p29_pool29_part_0014
    gPool6p29_pool29_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0031 : BasePool := (.leaf ⟨((2135, 2320, -7640), (6160,
    4553, 3104), (5080, -6496,
    -553)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0032 : BasePool := (.leaf ⟨((-7315, 1102, -3686), (-3230,
    -6061, 4598), (-2090, 5510,
    5795)), 4, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0033 : BasePool := (.node gPool6p29_pool29_part_0031
    gPool6p29_pool29_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0034 : BasePool := (.leaf ⟨((2465, 7760, -1420), (2320,
    -2135, -7640), (-7540, 1880,
    -2815)), 1, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0035 : BasePool := (.leaf ⟨((-2015, -7820, -1760), (7540,
    -2465, 2320), (-2720, -1040,
    7735)), 1, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0036 : BasePool := (.node gPool6p29_pool29_part_0034
    gPool6p29_pool29_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0037 : BasePool := (.node gPool6p29_pool29_part_0033
    gPool6p29_pool29_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0038 : BasePool := (.leaf ⟨((1505, -2140, -7840), (-4060,
    -7105, 1160),
    (-7040, 3640, -2345)), 1, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0039 : BasePool := (.leaf ⟨((-3027, -270, -7686), (5886,
    5235, -2502),
    (4950, -6390, -1725)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0040 : BasePool := (.node gPool6p29_pool29_part_0038
    gPool6p29_pool29_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0041 : BasePool := (.leaf ⟨((3123, -186, 7650), (-2250,
    7875, 1110),
    (-7314, -2502, 2925)), 0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0042 : BasePool := (.leaf ⟨((-3789, -1890, 7098), (6510,
    2835, 4230),
    (-3402, 7530, 189)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0043 : BasePool := (.node gPool6p29_pool29_part_0041
    gPool6p29_pool29_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0044 : BasePool := (.node gPool6p29_pool29_part_0040
    gPool6p29_pool29_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0045 : BasePool := (.node gPool6p29_pool29_part_0037
    gPool6p29_pool29_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0046 : BasePool := (.leaf ⟨((2547, 1350, -7746), (5046,
    -6525, 522), (-6030, -4890, -2835)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0047 : BasePool := (.leaf ⟨((-867, -2610, -7794), (-3006,
    7395, -2142), (7650, 2610, -1725)), 0, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0048 : BasePool := (.node gPool6p29_pool29_part_0046
    gPool6p29_pool29_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0049 : BasePool := (.leaf ⟨((-4995, -1590, -6390),
    (6282, -3555, -4026), (-1974, -7290, 3357)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0050 : BasePool := (.leaf ⟨((1677, -4410, -6786),
    (3114, -6045, 4698), (-7470, -3510, 435)), 0, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0051 : BasePool := (.node gPool6p29_pool29_part_0049
    gPool6p29_pool29_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0052 : BasePool := (.node gPool6p29_pool29_part_0048
    gPool6p29_pool29_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0053 : BasePool := (.leaf ⟨((2541, 7830,
    -738), (-3510, 435, -7470), (-7038, 2610, 3459)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0054 : BasePool := (.leaf ⟨((2925, 1110, -7650),
    (2502, -7875, -186), (-7314, -2250, -3123)), 0, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0055 : BasePool := (.node gPool6p29_pool29_part_0053
    gPool6p29_pool29_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0056 : BasePool := (.leaf ⟨((2349, 1218,
    7830), (7218, -3699, -1590), (3270, 7290, -2115)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0057 : BasePool := (.leaf ⟨((-3555, 6282,
    -4026), (-1590, -4995, -6390), (-7290, -1974, 3357)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0058 : BasePool := (.node gPool6p29_pool29_part_0056
    gPool6p29_pool29_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0059 : BasePool := (.node gPool6p29_pool29_part_0055
    gPool6p29_pool29_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0060 : BasePool := (.node gPool6p29_pool29_part_0052
    gPool6p29_pool29_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0061 : BasePool := (.node gPool6p29_pool29_part_0045
    gPool6p29_pool29_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0062 : BasePool := (.node gPool6p29_pool29_part_0030
    gPool6p29_pool29_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0063 : BasePool := (.leaf ⟨((4439, 6152, -3280), (6920,
    -3415, 2960), (848, -4336, -6985)), 1, 1,
    6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0064 : BasePool := (.leaf ⟨((1081, -6980, -4292), (7708,
    2335, -1856), (2780, -3760, 6815)), 1, 2, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0065 : BasePool := (.node gPool6p29_pool29_part_0063
    gPool6p29_pool29_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0066 : BasePool := (.leaf ⟨((-2345, 7840, -1160), (7136,
    2615, 3248), (3448, -80, -7511)), 1, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0067 : BasePool := (.leaf ⟨((-263, 8260, -116), (-1540,
    65,
    8120), (8116, 280, 1537)), 1, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0068 : BasePool := (.node gPool6p29_pool29_part_0066
    gPool6p29_pool29_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0069 : BasePool := (.node gPool6p29_pool29_part_0065
    gPool6p29_pool29_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0070 : BasePool := (.leaf ⟨((-4025, 6100, -3860), (-1388,
    -4991, -6440), (-7084, -2488, 3455)), 1, 4, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0071 : BasePool := (.leaf ⟨((5281, 1792, 6100), (2800,
    -7775, -140), (5708, 2156, -5575)), 1, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0072 : BasePool := (.node gPool6p29_pool29_part_0070
    gPool6p29_pool29_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0073 : BasePool := (.leaf ⟨((-1415, 220, 8140), (-4708,
    6719, -1000), (-6644, -4808, -1025)), 1, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0074 : BasePool := (.leaf ⟨((3319, -1592, -7400), (-2360,
    -7895, 640), (-7192, 1856, -3625)), 1, 4, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0075 : BasePool := (.node gPool6p29_pool29_part_0073
    gPool6p29_pool29_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0076 : BasePool := (.node gPool6p29_pool29_part_0072
    gPool6p29_pool29_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0077 : BasePool := (.node gPool6p29_pool29_part_0069
    gPool6p29_pool29_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0078 : BasePool := (.leaf ⟨((-2785, 7664, -1348), (-1760,
    -2015, -7820), (-7580,
    -2348, 2311)), 1, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0079 : BasePool := (.leaf ⟨((5033, -3056, 5800), (-4144,
    4183, 5800), (-5080,
    -6440, 1015)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0080 : BasePool := (.node gPool6p29_pool29_part_0078
    gPool6p29_pool29_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0081 : BasePool := (.leaf ⟨((71, -2180, 7972), (-2428,
    7615,
    2104), (-7900,
    -2360, -575)), 4, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0082 : BasePool := (.leaf ⟨((1193, -8120, 976), (200,
    1015,
    8200), (-8176, -1160,
    343)), 4, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0083 : BasePool := (.node gPool6p29_pool29_part_0081
    gPool6p29_pool29_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0084 : BasePool := (.node gPool6p29_pool29_part_0080
    gPool6p29_pool29_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0085 : BasePool := (.leaf ⟨((1735, -580, 8060), (-7108,
    -4031, 1240), (3844,
    -7192, -1345)), 4, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0086 : BasePool := (.leaf ⟨((575, -2852, -7736), (3100,
    -7111, 2852), (-7640,
    -3100, 575)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0087 : BasePool := (.node gPool6p29_pool29_part_0085
    gPool6p29_pool29_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0088 : BasePool := (.leaf ⟨((5795, -3686, -4598), (-2090,
    -7315, 3230),
    (-5510, -1102, -6061)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0089 : BasePool := (.leaf ⟨((4865, 2744, 6092), (2440,
    -7745, 1540), (6220,
    892, -5369)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0090 : BasePool := (.node gPool6p29_pool29_part_0088
    gPool6p29_pool29_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0091 : BasePool := (.node gPool6p29_pool29_part_0087
    gPool6p29_pool29_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0092 : BasePool := (.node gPool6p29_pool29_part_0084
    gPool6p29_pool29_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0093 : BasePool := (.node gPool6p29_pool29_part_0077
    gPool6p29_pool29_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0094 : BasePool := (.leaf ⟨((-7175, -2140, 3500),
    (3196, 1505, 7472), (-2572, 7840, -479)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0095 : BasePool := (.leaf ⟨((-5795, -2090, -5510),
    (-3382,
    -5149, 5510), (-4826, 6118, 2755)), 1, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0096 : BasePool := (.node gPool6p29_pool29_part_0094
    gPool6p29_pool29_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0097 : BasePool := (.leaf ⟨((6335, -5180, -1160),
    (-1540, -65, -8120), (5080, 6440, -1015)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0098 : BasePool := (.leaf ⟨((8159, 812, 1040), (140,
    5945, -5740), (-1312, 5684, 5855)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0099 : BasePool := (.node gPool6p29_pool29_part_0097
    gPool6p29_pool29_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0100 : BasePool := (.node gPool6p29_pool29_part_0096
    gPool6p29_pool29_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0101 : BasePool := (.leaf ⟨((1537, 3016, 7540),
    (-7384, 3713, 20), (-3380, -6740, 3385)), 1, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0102 : BasePool := (.leaf ⟨((-6943, 1760, 4124), (-3440,
    2785, -6980), (-2876, -7580, -1607)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0103 : BasePool := (.node gPool6p29_pool29_part_0101
    gPool6p29_pool29_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0104 : BasePool := (.leaf ⟨((7585, 1516, -2912),
    (140, 7175, 4100), (3280, -3812, 6559)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0105 : BasePool := (.leaf ⟨((-671, -400, 8228), (8128,
    -1375, 596), (1340, 8140, 505)), 4, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0106 : BasePool := (.node gPool6p29_pool29_part_0104
    gPool6p29_pool29_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0107 : BasePool := (.node gPool6p29_pool29_part_0103
    gPool6p29_pool29_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0108 : BasePool := (.node gPool6p29_pool29_part_0100
    gPool6p29_pool29_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0109 : BasePool := (.leaf ⟨((-7711, -860,
    2848), (-2948, 1145, -7636), (400, -8140, -1375)), 4, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0110 : BasePool := (.leaf ⟨((-7105, 1160,
    -4060), (-3944, 1015, 7192), (1508, 8120, -319)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0111 : BasePool := (.node gPool6p29_pool29_part_0109
    gPool6p29_pool29_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0112 : BasePool := (.leaf ⟨((-5249, 2668,
    5800), (-6380, -2465, -4640), (232, -7424, 3625)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0113 : BasePool := (.leaf ⟨((7725, -2610, -1350),
    (1350, 6525, -4890), (2610, 4350, 6525)), 0, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0114 : BasePool := (.node gPool6p29_pool29_part_0112
    gPool6p29_pool29_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0115 : BasePool := (.node gPool6p29_pool29_part_0111
    gPool6p29_pool29_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0116 : BasePool := (.leaf ⟨((5545, 3760,
    4840), (1040, 5855, -5740), (-6040, 4460, 3455)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0117 : BasePool := (.leaf ⟨((7875, 2250, -1110),
    (2454, -6147, 4950), (522, -5046, -6525)), 0, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0118 : BasePool := (.node gPool6p29_pool29_part_0116
    gPool6p29_pool29_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0119 : BasePool := (.leaf ⟨((-8259, 162, -270),
    (-162, 3891, 7290), (270, 7290, -3885)), 0, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0120 : BasePool := (.leaf ⟨((-4001, 2800, -6668), (1568,
    7775, 2324), (7060, -140, -4295)), 1, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0121 : BasePool := (.node gPool6p29_pool29_part_0119
    gPool6p29_pool29_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0122 : BasePool := (.node gPool6p29_pool29_part_0118
    gPool6p29_pool29_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0123 : BasePool := (.node gPool6p29_pool29_part_0115
    gPool6p29_pool29_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0124 : BasePool := (.node gPool6p29_pool29_part_0108
    gPool6p29_pool29_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0125 : BasePool := (.node gPool6p29_pool29_part_0093
    gPool6p29_pool29_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0126 : BasePool := (.node gPool6p29_pool29_part_0062
    gPool6p29_pool29_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0127 : BasePool := (.leaf ⟨((-3325, -4750, 5890), (6650,
    1235, 4750), (-3610, 6650, 3325)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0128 : BasePool := (.leaf ⟨((-3325, 4750, -5890), (-6650,
    1235, 4750), (3610, 6650, 3325)), 3, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0129 : BasePool := (.node gPool6p29_pool29_part_0127
    gPool6p29_pool29_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0130 : BasePool := (.leaf ⟨((1827, -1914, 7830), (-4350,
    6525, 2610), (-6786, -4698, 435)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0131 : BasePool := (.leaf ⟨((-1827, -4350, 6786), (-1914,
    -6525, -4698), (7830, -2610, 435)), 0, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0132 : BasePool := (.node gPool6p29_pool29_part_0130
    gPool6p29_pool29_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0133 : BasePool := (.node gPool6p29_pool29_part_0129
    gPool6p29_pool29_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0134 : BasePool := (.leaf ⟨((1827, 7830, 1914), (-6786,
    435,
    4698), (4350, -2610, 6525)), 0, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0135 : BasePool := (.leaf ⟨((-2349, -1218, -7830), (7482,
    2349, -2610), (2610, -7830, 435)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0136 : BasePool := (.node gPool6p29_pool29_part_0134
    gPool6p29_pool29_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0137 : BasePool := (.leaf ⟨((-2349, -2610, 7482), (7830,
    435, 2610), (-1218, 7830, 2349)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0138 : BasePool := (.leaf ⟨((435, 2610, -7830), (-4698,
    6525, 1914), (6786, 4350, 1827)), 0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0139 : BasePool := (.node gPool6p29_pool29_part_0137
    gPool6p29_pool29_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0140 : BasePool := (.node gPool6p29_pool29_part_0136
    gPool6p29_pool29_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0141 : BasePool := (.node gPool6p29_pool29_part_0133
    gPool6p29_pool29_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0142 : BasePool := (.leaf ⟨((435, -2610, 7830), (4698,
    6525,
    1914), (-6786, 4350, 1827)), 0, 2, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0143 : BasePool := (.leaf ⟨((57, -3420, 7524), (7524,
    3135,
    1368), (-3420, 6840, 3135)), 0, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0144 : BasePool := (.node gPool6p29_pool29_part_0142
    gPool6p29_pool29_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0145 : BasePool := (.leaf ⟨((-855, 4560, -6840), (-8208,
    -855, 456), (-456, 6840, 4617)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0146 : BasePool := (.leaf ⟨((6003, -4350, 3654), (5046,
    6525, -522), (-2610, 2610, 7395)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0147 : BasePool := (.node gPool6p29_pool29_part_0145
    gPool6p29_pool29_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0148 : BasePool := (.node gPool6p29_pool29_part_0144
    gPool6p29_pool29_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0149 : BasePool := (.leaf ⟨((5191, 6380, -812), (4988,
    -3335, 5684), (4060, -4060, -5945)), 3, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0150 : BasePool := (.leaf ⟨((1537, -3016, 7540), (3016,
    7337, 2320), (-7540, 2320, 2465)), 3, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0151 : BasePool := (.node gPool6p29_pool29_part_0149
    gPool6p29_pool29_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0152 : BasePool := (.leaf ⟨((1015, 5800, -5800), (8120,
    -1537, -116), (-1160, -5684, -5887)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0153 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-5800,
    -5887, -116), (5800, -5684, -1537)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0154 : BasePool := (.node gPool6p29_pool29_part_0152
    gPool6p29_pool29_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0155 : BasePool := (.node gPool6p29_pool29_part_0151
    gPool6p29_pool29_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0156 : BasePool := (.node gPool6p29_pool29_part_0148
    gPool6p29_pool29_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0157 : BasePool := (.node gPool6p29_pool29_part_0141
    gPool6p29_pool29_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0158 : BasePool := (.leaf ⟨((7105, -4060, 1160), (-1508,
    -319, 8120), (-3944, -7192,
    -1015)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0159 : BasePool := (.leaf ⟨((3335, 7540, -580), (7076,
    -3335, -2668), (-2668, 580, -7801)),
    3, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0160 : BasePool := (.node gPool6p29_pool29_part_0158
    gPool6p29_pool29_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0161 : BasePool := (.leaf ⟨((3335, -7540, 580), (-7076,
    -3335, -2668), (2668, 580, -7801)),
    2, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0162 : BasePool := (.leaf ⟨((-5945, 4060, -4060), (5684,
    3335, -4988), (-812, -6380, -5191)), 2, 2,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0163 : BasePool := (.node gPool6p29_pool29_part_0161
    gPool6p29_pool29_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0164 : BasePool := (.node gPool6p29_pool29_part_0160
    gPool6p29_pool29_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0165 : BasePool := (.leaf ⟨((4031, -5800, -4292), (7192,
    3625, 1856), (580, -4640,
    6815)), 2, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0166 : BasePool := (.leaf ⟨((-5191, 812, -6380), (4060,
    -5945, -4060), (-4988, -5684,
    3335)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0167 : BasePool := (.node gPool6p29_pool29_part_0165
    gPool6p29_pool29_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0168 : BasePool := (.leaf ⟨((-2755, -7714, 1102), (-7790,
    2755, -190), (-190, -1102,
    -8189)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0169 : BasePool := (.leaf ⟨((-2755, -7714, 1102), (-190,
    1235, 8170), (-7790, 2698, -589)),
    2, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0170 : BasePool := (.node gPool6p29_pool29_part_0168
    gPool6p29_pool29_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0171 : BasePool := (.node gPool6p29_pool29_part_0167
    gPool6p29_pool29_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0172 : BasePool := (.node gPool6p29_pool29_part_0164
    gPool6p29_pool29_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0173 : BasePool := (.leaf ⟨((-1235, -6650, -4750), (2470,
    -4883, 6194),
    (-7790, -494, 2717)), 2, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0174 : BasePool := (.leaf ⟨((4541, -1862, 6650), (-6650,
    -3325, 3610), (1862,
    -7334, -3325)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0175 : BasePool := (.node gPool6p29_pool29_part_0173
    gPool6p29_pool29_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0176 : BasePool := (.leaf ⟨((-2755, 1102, -7714), (7790,
    589, -2698), (190,
    -8170, -1235)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0177 : BasePool := (.leaf ⟨((2115, -1590, 7830), (-6990,
    3555, 2610), (-3870, -7290,
    -435)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0178 : BasePool := (.node gPool6p29_pool29_part_0176
    gPool6p29_pool29_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0179 : BasePool := (.node gPool6p29_pool29_part_0175
    gPool6p29_pool29_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0180 : BasePool := (.leaf ⟨((7315, -3230, 2090), (1102,
    6061, 5510), (-3686,
    -4598, 5795)), 2, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0181 : BasePool := (.leaf ⟨((1805, 2090, -7790), (7942,
    931,
    2090), (1406, -7942,
    -1805)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0182 : BasePool := (.node gPool6p29_pool29_part_0180
    gPool6p29_pool29_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0183 : BasePool := (.leaf ⟨((-2755, 5510, -5510), (-6118,
    -5149, -2090), (-4826,
    3382, 5795)), 2, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0184 : BasePool := (.leaf ⟨((-1235, 6650, 4750), (-2470,
    -4883, 6194), (7790, -494,
    2717)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0185 : BasePool := (.node gPool6p29_pool29_part_0183
    gPool6p29_pool29_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0186 : BasePool := (.node gPool6p29_pool29_part_0182
    gPool6p29_pool29_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0187 : BasePool := (.node gPool6p29_pool29_part_0179
    gPool6p29_pool29_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0188 : BasePool := (.node gPool6p29_pool29_part_0172
    gPool6p29_pool29_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0189 : BasePool := (.node gPool6p29_pool29_part_0157
    gPool6p29_pool29_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0190 : BasePool := (.leaf ⟨((-45, -4410, 6990),
    (-8190, -915, -630), (1110, -6930, -4365)), 0, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0191 : BasePool := (.leaf ⟨((-1235, -6422, 5054),
    (2470, 4579, 6422), (-7790, 2470, 1235)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0192 : BasePool := (.node gPool6p29_pool29_part_0190
    gPool6p29_pool29_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0193 : BasePool := (.leaf ⟨((-1235, -7790,
    -2470), (4750, -2717, 6194), (-6650, -494, 4883)), 2, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0194 : BasePool := (.leaf ⟨((1235, 8170, -190),
    (-2698, 589, 7790), (7714, -1102, 2755)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0195 : BasePool := (.node gPool6p29_pool29_part_0193
    gPool6p29_pool29_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0196 : BasePool := (.node gPool6p29_pool29_part_0192
    gPool6p29_pool29_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0197 : BasePool := (.leaf ⟨((-2755,
    -5510, 5510), (6118, -5149, -2090), (4826, 3382, 5795)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0198 : BasePool := (.leaf ⟨((6045, -5310,
    1890), (3510, 5715, 4830), (-4410, -2730, 6435)), 0, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0199 : BasePool := (.node gPool6p29_pool29_part_0197
    gPool6p29_pool29_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0200 : BasePool := (.leaf ⟨((2835,
    -6510, -4230), (4890, 4995, -4410), (6030, -990, 5565)), 0, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0201 : BasePool := (.leaf ⟨((1725, 2610,
    -7650), (4950, -6525, -1110), (-6390, -4350, -2925)), 0, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0202 : BasePool := (.node gPool6p29_pool29_part_0200
    gPool6p29_pool29_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0203 : BasePool := (.node gPool6p29_pool29_part_0199
    gPool6p29_pool29_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0204 : BasePool := (.node gPool6p29_pool29_part_0196
    gPool6p29_pool29_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0205 : BasePool := (.leaf ⟨((6973, -2090, 3914), (2470,
    7885, -190), (-3686, 1330, 7277)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0206 : BasePool := (.leaf ⟨((-589, 7790, 2698), (1102,
    2755,
    -7714), (-8170, -190, -1235)), 2, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0207 : BasePool := (.node gPool6p29_pool29_part_0205
    gPool6p29_pool29_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0208 : BasePool := (.leaf ⟨((-2755, -190, -7790), (7714,
    -1235, -2698), (-1102, -8170, 589)), 2, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0209 : BasePool := (.leaf ⟨((4883, -6650, 494), (-2470,
    -1235, 7790), (-6194, -4750, -2717)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0210 : BasePool := (.node gPool6p29_pool29_part_0208
    gPool6p29_pool29_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0211 : BasePool := (.node gPool6p29_pool29_part_0207
    gPool6p29_pool29_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0212 : BasePool := (.leaf ⟨((3629, -5510, 4978), (4522,
    -2755, -6346), (5890, 5510, 1805)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0213 : BasePool := (.leaf ⟨((7875, -1650, -1890), (1110,
    7875, -2250), (2250, 1890, 7725)), 0, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0214 : BasePool := (.node gPool6p29_pool29_part_0212
    gPool6p29_pool29_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0215 : BasePool := (.leaf ⟨((2115, 5310, -5970), (7290,
    1245, 3690), (3270, -6210, -4365)), 0, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0216 : BasePool := (.leaf ⟨((-5235, 4950, -4050), (4050,
    -1485, -7050), (-4950, -6450, -1485)), 0, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0217 : BasePool := (.node gPool6p29_pool29_part_0215
    gPool6p29_pool29_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0218 : BasePool := (.node gPool6p29_pool29_part_0214
    gPool6p29_pool29_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0219 : BasePool := (.node gPool6p29_pool29_part_0211
    gPool6p29_pool29_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0220 : BasePool := (.node gPool6p29_pool29_part_0204
    gPool6p29_pool29_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0221 : BasePool := (.leaf ⟨((-7155, 2190, -3510), (3210,
    -1485, -7470), (-2610, -7830,
    435)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0222 : BasePool := (.leaf ⟨((-5085, 270, -6510), (-5670,
    3885, 4590), (3210, 7290, -2205)),
    0, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0223 : BasePool := (.node gPool6p29_pool29_part_0221
    gPool6p29_pool29_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0224 : BasePool := (.leaf ⟨((-45, 4410, -6990), (8190,
    -915,
    -630), (-1110, -6930, -4365)),
    0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0225 : BasePool := (.leaf ⟨((435, 2610, -7830), (3510,
    -7155, -2190), (-7470, -3210, -1485)), 0,
    0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0226 : BasePool := (.node gPool6p29_pool29_part_0224
    gPool6p29_pool29_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0227 : BasePool := (.node gPool6p29_pool29_part_0223
    gPool6p29_pool29_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0228 : BasePool := (.leaf ⟨((-7225, 1100, -3860), (-2500,
    4985, 6100), (3140, 6500,
    -4025)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0229 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (1040,
    -7735, -2720), (-7820, -1760,
    2015)), 2, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0230 : BasePool := (.node gPool6p29_pool29_part_0228
    gPool6p29_pool29_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0231 : BasePool := (.leaf ⟨((-2135, -5080, 6160), (-6440,
    4865, 1780), (-4720,
    -4340, -5215)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0232 : BasePool := (.leaf ⟨((2785, -5860, -5120), (7780,
    1985, 1960), (-160, -5480,
    6185)), 3, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0233 : BasePool := (.node gPool6p29_pool29_part_0231
    gPool6p29_pool29_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0234 : BasePool := (.node gPool6p29_pool29_part_0230
    gPool6p29_pool29_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0235 : BasePool := (.node gPool6p29_pool29_part_0227
    gPool6p29_pool29_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0236 : BasePool := (.leaf ⟨((1975, -7360, -3200), (7360,
    2975,
    -2300), (3200, -2300, 7265)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0237 : BasePool := (.leaf ⟨((2115, -7830, -1590), (3870,
    -435,
    7290), (-6990, -2610, 3555)), 0, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0238 : BasePool := (.node gPool6p29_pool29_part_0236
    gPool6p29_pool29_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0239 : BasePool := (.leaf ⟨((-3455, -3860, 6440), (-2260,
    7295, 3160), (-7160, -440, -4105)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0240 : BasePool := (.leaf ⟨((-6335, 1540, -5080), (5180,
    65,
    -6440), (-1160, -8120, -1015)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0241 : BasePool := (.node gPool6p29_pool29_part_0239
    gPool6p29_pool29_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0242 : BasePool := (.node gPool6p29_pool29_part_0238
    gPool6p29_pool29_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0243 : BasePool := (.leaf ⟨((-2015, 6700, 4400),
    (6100, 4225, -3640), (-5200, 2360, -5975)), 2, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0244 : BasePool := (.leaf ⟨((-2815, 7640, 1420),
    (1880, 2135, -7760), (-7540, -2320, -2465)), 2, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0245 : BasePool := (.node gPool6p29_pool29_part_0243
    gPool6p29_pool29_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0246 : BasePool := (.leaf ⟨((4985, -5860,
    -3020), (6380, 3335, 4060), (-1660, -4780, 6535)), 2, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0247 : BasePool := (.leaf ⟨((4225, -6700,
    -2360), (6100, 2015, 5200), (-3640, -4400, 5975)), 3, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0248 : BasePool := (.node gPool6p29_pool29_part_0246
    gPool6p29_pool29_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0249 : BasePool := (.node gPool6p29_pool29_part_0245
    gPool6p29_pool29_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0250 : BasePool := (.node gPool6p29_pool29_part_0242
    gPool6p29_pool29_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0251 : BasePool := (.node gPool6p29_pool29_part_0235
    gPool6p29_pool29_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0252 : BasePool := (.node gPool6p29_pool29_part_0220
    gPool6p29_pool29_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0253 : BasePool := (.node gPool6p29_pool29_part_0189
    gPool6p29_pool29_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0254 : BasePool := (.node gPool6p29_pool29_part_0126
    gPool6p29_pool29_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0255 : BasePool := (.leaf ⟨((-4865, 6440, 1780), (-5080,
    -2135, -6160), (-4340,
    -4720, 5215)), 3, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0256 : BasePool := (.leaf ⟨((2465, -4640, 6380), (-6880,
    -4535, -640), (3860, -5120,
    -5215)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0257 : BasePool := (.node gPool6p29_pool29_part_0255
    gPool6p29_pool29_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0258 : BasePool := (.leaf ⟨((-5215, -6380, -640), (3860,
    -2465, -6880), (5120,
    -4640, 4535)), 3, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0259 : BasePool := (.leaf ⟨((1495, 5440, -6040), (4960,
    4255, 5060), (6440, -4540,
    -2495)), 2, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0260 : BasePool := (.node gPool6p29_pool29_part_0258
    gPool6p29_pool29_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0261 : BasePool := (.node gPool6p29_pool29_part_0257
    gPool6p29_pool29_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0262 : BasePool := (.leaf ⟨((-4985, -5660, 3380), (-4780,
    185, -6740),
    (4540, -6020, -3385)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0263 : BasePool := (.leaf ⟨((1735, -5300, -6100), (-7900,
    -2425, -140),
    (-1700, 5860, -5575)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0264 : BasePool := (.node gPool6p29_pool29_part_0262
    gPool6p29_pool29_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0265 : BasePool := (.leaf ⟨((3455, -5740, 4840), (4460,
    5855,
    3760), (-6040, 1040, 5545)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0266 : BasePool := (.leaf ⟨((6215, -5260, 1420), (5380,
    6265, -340),
    (-860, 1180, 8135)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0267 : BasePool := (.node gPool6p29_pool29_part_0265
    gPool6p29_pool29_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0268 : BasePool := (.node gPool6p29_pool29_part_0264
    gPool6p29_pool29_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0269 : BasePool := (.node gPool6p29_pool29_part_0261
    gPool6p29_pool29_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0270 : BasePool := (.leaf ⟨((65, 3640, -7420), (280,
    7415, 3640), (8260, -280, -65)), 3, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0271 : BasePool := (.leaf ⟨((-5335, -4640, 4280), (-3520,
    -2465,
    -7060), (5240, -6380, -385)), 3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0272 : BasePool := (.node gPool6p29_pool29_part_0270
    gPool6p29_pool29_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0273 : BasePool := (.leaf ⟨((-385, -6380, 5240), (-7060,
    -2465, -3520), (4280, -4640, -5335)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0274 : BasePool := (.leaf ⟨((1535, -8120, 140), (4760,
    1015,
    6680), (-6580, -1160, 4865)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0275 : BasePool := (.node gPool6p29_pool29_part_0273
    gPool6p29_pool29_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0276 : BasePool := (.node gPool6p29_pool29_part_0272
    gPool6p29_pool29_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0277 : BasePool := (.leaf ⟨((1375, 4400, -6860),
    (400, -6985, -4400), (-8140, 400, -1375)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0278 : BasePool := (.leaf ⟨((2975, 7360, 2300), (-7360,
    1975, 3200), (2300, -3200, 7265)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0279 : BasePool := (.node gPool6p29_pool29_part_0277
    gPool6p29_pool29_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0280 : BasePool := (.leaf ⟨((-5335, 640, -6280), (2080,
    -7585, -2540), (-5960, -3220, 4735)), 3, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0281 : BasePool := (.leaf ⟨((-2815, -7640, -1420),
    (-1880,
    2135, -7760), (7540, -2320, -2465)), 3, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0282 : BasePool := (.node gPool6p29_pool29_part_0280
    gPool6p29_pool29_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0283 : BasePool := (.node gPool6p29_pool29_part_0279
    gPool6p29_pool29_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0284 : BasePool := (.node gPool6p29_pool29_part_0276
    gPool6p29_pool29_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0285 : BasePool := (.node gPool6p29_pool29_part_0269
    gPool6p29_pool29_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0286 : BasePool := (.leaf ⟨((-4255, -5060, 4960), (4540,
    2495, 6440), (-5440, 6040, 1495)), 4, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0287 : BasePool := (.leaf ⟨((1735, -6100, 5300), (-1700,
    -5575, -5860), (7900, 140, -2425)), 4, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0288 : BasePool := (.node gPool6p29_pool29_part_0286
    gPool6p29_pool29_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0289 : BasePool := (.leaf ⟨((4345, -1540, 6860), (-6860,
    -2695, 3740), (1540, -7660, -2695)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0290 : BasePool := (.leaf ⟨((-4705, 3760, -5660), (-3440,
    -7255, -1960), (-5860, 1240, 5695)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0291 : BasePool := (.node gPool6p29_pool29_part_0289
    gPool6p29_pool29_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0292 : BasePool := (.node gPool6p29_pool29_part_0288
    gPool6p29_pool29_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0293 : BasePool := (.leaf ⟨((4105, 7160, 440), (6440,
    -3455,
    -3860), (-3160, 2260, -7295)), 4, 0,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0294 : BasePool := (.leaf ⟨((-3625, 7360, 1000), (-4640,
    -1375, -6700), (-5800, -3500, 4735)), 4, 0, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0295 : BasePool := (.node gPool6p29_pool29_part_0293
    gPool6p29_pool29_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0296 : BasePool := (.leaf ⟨((-4225, 6100, 3640), (6700,
    2015, 4400), (2360, 5200, -5975)), 4, 0, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0297 : BasePool := (.leaf ⟨((4865, -6680, -140), (-1160,
    -1015, 8120), (-6580, -4760, -1535)), 4, 0, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0298 : BasePool := (.node gPool6p29_pool29_part_0296
    gPool6p29_pool29_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0299 : BasePool := (.node gPool6p29_pool29_part_0295
    gPool6p29_pool29_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0300 : BasePool := (.node gPool6p29_pool29_part_0292
    gPool6p29_pool29_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0301 : BasePool := (.leaf ⟨((-6815, 3620, 2960), (4060,
    1985, 6920), (2320, 7160,
    -3415)), 4, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0302 : BasePool := (.leaf ⟨((-4735, 3220, -5960), (2540,
    7585, 2080), (6280, -640,
    -5335)), 4, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0303 : BasePool := (.node gPool6p29_pool29_part_0301
    gPool6p29_pool29_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0304 : BasePool := (.leaf ⟨((-1705, 3760, -7160), (-6160,
    -5345, -1340), (-5240,
    5060, 3905)), 4, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0305 : BasePool := (.leaf ⟨((-55, -7360, 3760), (-640,
    -3745, -7340), (8240, -340,
    -545)), 2, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0306 : BasePool := (.node gPool6p29_pool29_part_0304
    gPool6p29_pool29_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0307 : BasePool := (.node gPool6p29_pool29_part_0303
    gPool6p29_pool29_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0308 : BasePool := (.leaf ⟨((65, 6440, -5180), (8120,
    -1015,
    -1160),
    (-1540, -5080, -6335)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0309 : BasePool := (.leaf ⟨((3335, 7340, -1820), (-580,
    -1735, -8060),
    (-7540, 3380, -185)), 2, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0310 : BasePool := (.node gPool6p29_pool29_part_0308
    gPool6p29_pool29_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0311 : BasePool := (.leaf ⟨((-4735, 4820, -4760), (6740,
    3935,
    -2720), (680, -5440, -6185)), 2, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0312 : BasePool := (.leaf ⟨((-2785, 1760, -7580), (3520,
    7465, 440),
    (6940, -3080, -3265)), 2, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0313 : BasePool := (.node gPool6p29_pool29_part_0311
    gPool6p29_pool29_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0314 : BasePool := (.node gPool6p29_pool29_part_0310
    gPool6p29_pool29_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0315 : BasePool := (.node gPool6p29_pool29_part_0307
    gPool6p29_pool29_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0316 : BasePool := (.node gPool6p29_pool29_part_0300
    gPool6p29_pool29_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0317 : BasePool := (.node gPool6p29_pool29_part_0285
    gPool6p29_pool29_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0318 : BasePool := (.leaf ⟨((3335,
    7540, -580), (7420, -3385, -1340), (-1460, 20, -8135)), 3, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0319 : BasePool := (.leaf ⟨((6665, -4280,
    2360), (-4840, -6335, 2180), (680, -3140, -7615)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0320 : BasePool := (.node gPool6p29_pool29_part_0318
    gPool6p29_pool29_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0321 : BasePool := (.leaf ⟨((-1375, 7360,
    3500), (-4640, -3625, 5800), (6700, -1000, 4735)), 3, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0322 : BasePool := (.leaf ⟨((5345, -5060, -3760),
    (1340, -3905, 7160), (-6160, -5240, -1705)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0323 : BasePool := (.node gPool6p29_pool29_part_0321
    gPool6p29_pool29_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0324 : BasePool := (.node gPool6p29_pool29_part_0320
    gPool6p29_pool29_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0325 : BasePool := (.leaf ⟨((-2465,
    1040, -7820), (-2320, 7735, 1760), (7540, 2720, -2015)), 3, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0326 : BasePool := (.leaf ⟨((2615, 7840,
    -80), (-6880, 2335, 3940), (3760, -1180, 7265)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0327 : BasePool := (.node gPool6p29_pool29_part_0325
    gPool6p29_pool29_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0328 : BasePool := (.leaf ⟨((3335, 7420,
    -1460), (-7540, 3385, -20), (580, 1340, 8135)), 4, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0329 : BasePool := (.leaf ⟨((4735, 6740, 680),
    (4820, -3935, 5440), (4760, -2720, -6185)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0330 : BasePool := (.node gPool6p29_pool29_part_0328
    gPool6p29_pool29_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0331 : BasePool := (.node gPool6p29_pool29_part_0327
    gPool6p29_pool29_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0332 : BasePool := (.node gPool6p29_pool29_part_0324
    gPool6p29_pool29_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0333 : BasePool := (.leaf ⟨((5945, -140, 5740), (-4060,
    -5945, 4060), (4060, -5740, -4345)), 4, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0334 : BasePool := (.leaf ⟨((3745, -7360, -340), (640,
    -55,
    8240), (-7340, -3760, 545)), 4, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0335 : BasePool := (.node gPool6p29_pool29_part_0333
    gPool6p29_pool29_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0336 : BasePool := (.leaf ⟨((2495, 6040, -5060), (6440,
    1495, 4960), (4540, -5440, -4255)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0337 : BasePool := (.leaf ⟨((-1865, 7280, 3440), (-3760,
    2335, -6980), (-7120, -3140, 2785)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0338 : BasePool := (.node gPool6p29_pool29_part_0336
    gPool6p29_pool29_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0339 : BasePool := (.node gPool6p29_pool29_part_0335
    gPool6p29_pool29_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0340 : BasePool := (.leaf ⟨((-4105, -440, -7160), (-3160,
    -7295, 2260), (-6440, 3860, 3455)), 4, 0, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0341 : BasePool := (.leaf ⟨((-6535, 4780, 1660), (4060,
    3335, 6380), (3020, 5860, -4985)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0342 : BasePool := (.node gPool6p29_pool29_part_0340
    gPool6p29_pool29_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0343 : BasePool := (.leaf ⟨((1535, -4760, 6580), (8120,
    1015, -1160), (-140, 6680, 4865)), 4, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0344 : BasePool := (.leaf ⟨((-1735, -8060, 580), (3380,
    -185, 7540), (-7340, 1820, 3335)), 4, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0345 : BasePool := (.node gPool6p29_pool29_part_0343
    gPool6p29_pool29_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0346 : BasePool := (.node gPool6p29_pool29_part_0342
    gPool6p29_pool29_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0347 : BasePool := (.node gPool6p29_pool29_part_0339
    gPool6p29_pool29_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0348 : BasePool := (.node gPool6p29_pool29_part_0332
    gPool6p29_pool29_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0349 : BasePool := (.leaf ⟨((-2349, -6282, -4830), (7482,
    -99, -3510), (2610, -5370,
    5715)), 0, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0350 : BasePool := (.leaf ⟨((-99, -7482, 3510), (6282,
    -2349, -4830), (5370, 2610, 5715)),
    0, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0351 : BasePool := (.node gPool6p29_pool29_part_0349
    gPool6p29_pool29_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0352 : BasePool := (.leaf ⟨((-4365, 630, -6990), (5046,
    6003, -2610), (4878, -5646, -3555)),
    0, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0353 : BasePool := (.leaf ⟨((2925, -7650, -1110), (-354,
    1053, -8190), (7722, 2946, 45)), 0, 1,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0354 : BasePool := (.node gPool6p29_pool29_part_0352
    gPool6p29_pool29_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0355 : BasePool := (.node gPool6p29_pool29_part_0351
    gPool6p29_pool29_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0356 : BasePool := (.leaf ⟨((-819, 2730, -7758), (4410,
    -6435, -2730), (-6942, -4410,
    -819)), 0, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0357 : BasePool := (.leaf ⟨((99, 5370, -6282), (3510,
    -5715,
    -4830), (-7482, -2610,
    -2349)), 0, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0358 : BasePool := (.node gPool6p29_pool29_part_0356
    gPool6p29_pool29_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0359 : BasePool := (.leaf ⟨((1971, -270, 8022), (-2190,
    -7965, 270), (7722,
    -2190, -1971)), 0, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0360 : BasePool := (.leaf ⟨((2205, 6510, -4590), (7758,
    -2835, -294), (-1806,
    -4230, -6867)), 0, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0361 : BasePool := (.node gPool6p29_pool29_part_0359
    gPool6p29_pool29_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0362 : BasePool := (.node gPool6p29_pool29_part_0358
    gPool6p29_pool29_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0363 : BasePool := (.node gPool6p29_pool29_part_0355
    gPool6p29_pool29_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0364 : BasePool := (.leaf ⟨((-5715, 5970, 90), (1134,
    963,
    8130), (5862, 5634, -1485)), 0, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0365 : BasePool := (.leaf ⟨((3699, 7218, -1590), (1218,
    -2349, -7830),
    (-7290, 3270, -2115)), 0, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0366 : BasePool := (.node gPool6p29_pool29_part_0364
    gPool6p29_pool29_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0367 : BasePool := (.leaf ⟨((3789, 7098, -1890), (3402,
    189,
    7530),
    (6510, -4230, -2835)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0368 : BasePool := (.leaf ⟨((-3507, 7326, 1530), (-5310,
    -1245, -6210),
    (-5274, -3618, 5235)), 0, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0369 : BasePool := (.node gPool6p29_pool29_part_0367
    gPool6p29_pool29_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0370 : BasePool := (.node gPool6p29_pool29_part_0366
    gPool6p29_pool29_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0371 : BasePool := (.leaf ⟨((2643, -1674, 7650), (-7830,
    -435, 2610), (-126, -8082, -1725)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0372 : BasePool := (.leaf ⟨((-1245, -7290, -3690),
    (-8154,
    1347, 90), (522, 3654, -7395)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0373 : BasePool := (.node gPool6p29_pool29_part_0371
    gPool6p29_pool29_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0374 : BasePool := (.leaf ⟨((-7389, 3702, 90), (2502,
    5139, -5970), (-2730, -5310, -5715)), 0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0375 : BasePool := (.leaf ⟨((1827, 4014, -6990), (4350,
    -6525, -2610), (-6786, -3102, -3555)), 0, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0376 : BasePool := (.node gPool6p29_pool29_part_0374
    gPool6p29_pool29_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0377 : BasePool := (.node gPool6p29_pool29_part_0373
    gPool6p29_pool29_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0378 : BasePool := (.node gPool6p29_pool29_part_0370
    gPool6p29_pool29_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0379 : BasePool := (.node gPool6p29_pool29_part_0363
    gPool6p29_pool29_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0380 : BasePool := (.node gPool6p29_pool29_part_0348
    gPool6p29_pool29_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0381 : BasePool := (.node gPool6p29_pool29_part_0317
    gPool6p29_pool29_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0382 : BasePool := (.leaf ⟨((-435, -7470, 3510), (-6786,
    -1677, -4410), (4698, -3114, -6045)), 0, 4, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0383 : BasePool := (.leaf ⟨((-5085, 6462, 834), (-6510,
    -4995, -990), (-270, -1266, 8163)), 0, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0384 : BasePool := (.node gPool6p29_pool29_part_0382
    gPool6p29_pool29_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0385 : BasePool := (.leaf ⟨((-1485, 6450, -4950), (7470,
    3069, 1758), (3210, -4158, -6381)), 0, 6, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0386 : BasePool := (.leaf ⟨((-7395, 3654, -522), (90,
    1347,
    8154), (3690, 7290, -1245)), 0, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0387 : BasePool := (.node gPool6p29_pool29_part_0385
    gPool6p29_pool29_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0388 : BasePool := (.node gPool6p29_pool29_part_0384
    gPool6p29_pool29_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0389 : BasePool := (.leaf ⟨((6335, 4280, -3140), (4840,
    -6665, 680), (-2180, -2360, -7615)), 2, 0,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0390 : BasePool := (.leaf ⟨((5335, -3520, 5240), (-4640,
    2465, 6380), (-4280, -7060, -385)), 4, 0, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0391 : BasePool := (.node gPool6p29_pool29_part_0389
    gPool6p29_pool29_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0392 : BasePool := (.leaf ⟨((-2465, 7820, 1040), (-7540,
    -2015, -2720), (-2320, -1760, 7735)), 4, 0,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0393 : BasePool := (.leaf ⟨((2135, 2320, -7640), (-7760,
    2465, -1420), (1880, 7540, 2815)), 4, 0, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0394 : BasePool := (.node gPool6p29_pool29_part_0392
    gPool6p29_pool29_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0395 : BasePool := (.node gPool6p29_pool29_part_0391
    gPool6p29_pool29_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0396 : BasePool := (.node gPool6p29_pool29_part_0388
    gPool6p29_pool29_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0397 : BasePool := (.leaf ⟨((-3625, 640, -7400), (-4640,
    -6625, 1700), (-5800, 4900,
    3265)), 4, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0398 : BasePool := (.leaf ⟨((-3335, -5620, 5060), (4060,
    3335, 6380), (-6380, 5060,
    1415)), 4, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0399 : BasePool := (.node gPool6p29_pool29_part_0397
    gPool6p29_pool29_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0400 : BasePool := (.leaf ⟨((-5715, 4830, 3510), (5886,
    5373, 2190), (-1002, 4014,
    -7155)), 0, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0401 : BasePool := (.leaf ⟨((-5085, 5970, -2610), (-6174,
    -3357, 4350), (2082, 4626,
    6525)), 0, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0402 : BasePool := (.node gPool6p29_pool29_part_0400
    gPool6p29_pool29_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0403 : BasePool := (.node gPool6p29_pool29_part_0399
    gPool6p29_pool29_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0404 : BasePool := (.leaf ⟨((5565, -4230, 4410), (-2826,
    3507, 6930),
    (-5418, -6174, 915)), 0, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0405 : BasePool := (.leaf ⟨((2925, -4350, 6390), (-6786,
    1827, 4350), (-3702,
    -6786, -2925)), 0, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0406 : BasePool := (.node gPool6p29_pool29_part_0404
    gPool6p29_pool29_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0407 : BasePool := (.leaf ⟨((-5085, 5370, -3690), (1494,
    5517, 5970), (6342,
    3006, -4365)), 0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0408 : BasePool := (.leaf ⟨((4365, -6930, -1110), (-5214,
    -4077, 4950), (-4698,
    -1914, -6525)), 0, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0409 : BasePool := (.node gPool6p29_pool29_part_0407
    gPool6p29_pool29_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0410 : BasePool := (.node gPool6p29_pool29_part_0406
    gPool6p29_pool29_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0411 : BasePool := (.node gPool6p29_pool29_part_0403
    gPool6p29_pool29_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0412 : BasePool := (.node gPool6p29_pool29_part_0396
    gPool6p29_pool29_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0413 : BasePool := (.leaf ⟨((7155, -3510, 2190),
    (-4134, -6237, 3510), (162, -4134, -7155)), 0, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0414 : BasePool := (.leaf ⟨((3213, 7434, 1650), (7530,
    -2835, -1890), (-1134, 2238, -7875)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0415 : BasePool := (.node gPool6p29_pool29_part_0413
    gPool6p29_pool29_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0416 : BasePool := (.leaf ⟨((2349, -3618, 7050),
    (-1218, 7101, 4050), (-7830, -2190, 1485)), 0, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0417 : BasePool := (.leaf ⟨((-3459, 7038, 2610), (738,
    -2541, 7830), (7470, 3510, 435)), 0, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0418 : BasePool := (.node gPool6p29_pool29_part_0416
    gPool6p29_pool29_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0419 : BasePool := (.node gPool6p29_pool29_part_0415
    gPool6p29_pool29_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0420 : BasePool := (.leaf ⟨((-6003, 5046, -2610),
    (5670, 5085, -3210), (-354, -4122, -7155)), 0, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0421 : BasePool := (.leaf ⟨((-1245, 5310, -6210),
    (-1422, 6045, 5454), (8046, 1890, 3)), 0, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0422 : BasePool := (.node gPool6p29_pool29_part_0420
    gPool6p29_pool29_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0423 : BasePool := (.leaf ⟨((45, -6990, 4410),
    (7218, -2115, -3426), (4026, 3870, 6093)), 0, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0424 : BasePool := (.leaf ⟨((-6531, -270, -5058),
    (-4050, 5235, 4950), (3042, 6390, -4269)), 0, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0425 : BasePool := (.node gPool6p29_pool29_part_0423
    gPool6p29_pool29_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0426 : BasePool := (.node gPool6p29_pool29_part_0422
    gPool6p29_pool29_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0427 : BasePool := (.node gPool6p29_pool29_part_0419
    gPool6p29_pool29_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0428 : BasePool := (.leaf ⟨((-4131, -90, -7158), (7050,
    -1485, -4050), (-1242, -8130, 819)), 0, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0429 : BasePool := (.leaf ⟨((-7827, 2610, -486), (2286,
    7395, 2898), (1350, 2610, -7725)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0430 : BasePool := (.node gPool6p29_pool29_part_0428
    gPool6p29_pool29_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0431 : BasePool := (.leaf ⟨((-45, 8190, -1110), (-8238,
    45,
    666), (666, 1110, 8163)), 0, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0432 : BasePool := (.leaf ⟨((-6531,
    4050, 3042), (270, 5235, -6390), (-5058, -4950, -4269)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0433 : BasePool := (.node gPool6p29_pool29_part_0431
    gPool6p29_pool29_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0434 : BasePool := (.node gPool6p29_pool29_part_0430
    gPool6p29_pool29_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0435 : BasePool := (.leaf ⟨((-1053, 7650, 2946), (-354,
    2925, -7722), (-8190, -1110, -45)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0436 : BasePool := (.leaf ⟨((-5235, 6390, 270), (-2502,
    -1725, -7686), (-5886, -4950, 3027)), 0, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0437 : BasePool := (.node gPool6p29_pool29_part_0435
    gPool6p29_pool29_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0438 : BasePool := (.leaf ⟨((1971, -2190, 7722), (-270,
    -7965, -2190), (8022, 270, -1971)), 0, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0439 : BasePool := (.leaf ⟨((-4365, -6210, 3270), (2562,
    -4995, -6066), (6534, -2190, 4563)), 0, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0440 : BasePool := (.node gPool6p29_pool29_part_0438
    gPool6p29_pool29_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0441 : BasePool := (.node gPool6p29_pool29_part_0437
    gPool6p29_pool29_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0442 : BasePool := (.node gPool6p29_pool29_part_0434
    gPool6p29_pool29_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0443 : BasePool := (.node gPool6p29_pool29_part_0427
    gPool6p29_pool29_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0444 : BasePool := (.node gPool6p29_pool29_part_0412
    gPool6p29_pool29_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0445 : BasePool := (.leaf ⟨((-3027, -4950, 5886), (7686,
    -1725, 2502), (-270, 6390,
    5235)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0446 : BasePool := (.leaf ⟨((7101, -3270, 2682), (-630,
    4365, 6990), (-4182, -6210, 3501)),
    0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0447 : BasePool := (.node gPool6p29_pool29_part_0445
    gPool6p29_pool29_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0448 : BasePool := (.leaf ⟨((-99, 1782, -8070), (-6618,
    -4851, -990), (-4950, 6450,
    1485)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0449 : BasePool := (.leaf ⟨((6003, -3654, 4350), (5370,
    5715, -2610), (-1854, 4722, 6525)),
    0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0450 : BasePool := (.node gPool6p29_pool29_part_0448
    gPool6p29_pool29_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0451 : BasePool := (.node gPool6p29_pool29_part_0447
    gPool6p29_pool29_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0452 : BasePool := (.leaf ⟨((-4131, -6642, 2670), (-3858,
    -531, -7290), (6030,
    -4890, -2835)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0453 : BasePool := (.leaf ⟨((4131, -7158, -90), (-1242,
    -819, 8130), (-7050, -4050,
    -1485)), 0, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0454 : BasePool := (.node gPool6p29_pool29_part_0452
    gPool6p29_pool29_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0455 : BasePool := (.leaf ⟨((-7875, 2250, -1110), (186,
    -3123, -7650), (-2502,
    -7314, 2925)), 0, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0456 : BasePool := (.leaf ⟨((5613, 666, 6030), (-90,
    -8205,
    990), (6066, -738,
    -5565)), 0, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0457 : BasePool := (.node gPool6p29_pool29_part_0455
    gPool6p29_pool29_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0458 : BasePool := (.node gPool6p29_pool29_part_0454
    gPool6p29_pool29_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0459 : BasePool := (.node gPool6p29_pool29_part_0451
    gPool6p29_pool29_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0460 : BasePool := (.leaf ⟨((1347, 8154, -90), (7290,
    -1245,
    -3690), (-3654, 522, -7395)), 0, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0461 : BasePool := (.leaf ⟨((-45, 1110, -8190), (-666,
    8163,
    1110),
    (8238, 666, 45)), 0, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0462 : BasePool := (.node gPool6p29_pool29_part_0460
    gPool6p29_pool29_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0463 : BasePool := (.leaf ⟨((-4563, 6534, 2190), (3270,
    4365, -6210),
    (-6066, -2562, -4995)), 0, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0464 : BasePool := (.leaf ⟨((2925, 7650, 1110), (354,
    1053,
    -8190),
    (-7722, 2946, 45)), 0, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0465 : BasePool := (.node gPool6p29_pool29_part_0463
    gPool6p29_pool29_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0466 : BasePool := (.node gPool6p29_pool29_part_0462
    gPool6p29_pool29_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0467 : BasePool := (.leaf ⟨((3789, -3402, 6510), (-7098,
    189,
    4230), (-1890, -7530, -2835)), 0, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0468 : BasePool := (.leaf ⟨((2349, 3618, -7050), (1218,
    7101,
    4050), (7830, -2190, 1485)), 0, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0469 : BasePool := (.node gPool6p29_pool29_part_0467
    gPool6p29_pool29_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0470 : BasePool := (.leaf ⟨((-5085, 2610, -5970), (6510,
    2349, -4518), (270, -7482, -3501)), 0, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0471 : BasePool := (.leaf ⟨((-1245, 8046, -1422), (-6210,
    3,
    5454), (5310, 1890, 6045)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0472 : BasePool := (.node gPool6p29_pool29_part_0470
    gPool6p29_pool29_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0473 : BasePool := (.node gPool6p29_pool29_part_0469
    gPool6p29_pool29_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0474 : BasePool := (.node gPool6p29_pool29_part_0466
    gPool6p29_pool29_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0475 : BasePool := (.node gPool6p29_pool29_part_0459
    gPool6p29_pool29_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0476 : BasePool := (.leaf ⟨((-4365,
    5214, -4698), (6930, 4077, -1914), (1110, -4950, -6525)), 0, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0477 : BasePool := (.leaf ⟨((-2925, -6786,
    3702), (4350, 1827, 6786), (-6390, 4350, 2925)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0478 : BasePool := (.node gPool6p29_pool29_part_0476
    gPool6p29_pool29_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0479 : BasePool := (.leaf ⟨((-6525, 4014,
    3102), (4350, 1827, 6786), (2610, 6990, -3555)), 0, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0480 : BasePool := (.leaf ⟨((-2835, -7746, 522),
    (-6030, 2547, 5046), (-4890, 1350, -6525)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0481 : BasePool := (.node gPool6p29_pool29_part_0479
    gPool6p29_pool29_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0482 : BasePool := (.node gPool6p29_pool29_part_0478
    gPool6p29_pool29_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0483 : BasePool := (.leaf ⟨((45, -2946,
    7722), (-8190, -1053, -354), (1110, -7650, -2925)), 0, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0484 : BasePool := (.leaf ⟨((-4995, 4158,
    -5106), (2190, -4995, -6210), (-6210, -5106, 1917)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0485 : BasePool := (.node gPool6p29_pool29_part_0483
    gPool6p29_pool29_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0486 : BasePool := (.leaf ⟨((435,
    8154, -1278), (7830, -3, 2646), (2610, -1350, -7725)), 0, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0487 : BasePool := (.leaf ⟨((-2835, 7290,
    2670), (4890, -531, 6642), (6030, 3858, -4131)), 0, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0488 : BasePool := (.node gPool6p29_pool29_part_0486
    gPool6p29_pool29_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0489 : BasePool := (.node gPool6p29_pool29_part_0485
    gPool6p29_pool29_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0490 : BasePool := (.node gPool6p29_pool29_part_0482
    gPool6p29_pool29_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0491 : BasePool := (.leaf ⟨((-1725, -4554, 6678), (-4950,
    -4803, -4554), (6390, -4950, -1725)), 0, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0492 : BasePool := (.leaf ⟨((-5565, 738, -6066), (990,
    8205,
    90), (6030, -666, -5613)), 0, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0493 : BasePool := (.node gPool6p29_pool29_part_0491
    gPool6p29_pool29_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0494 : BasePool := (.leaf ⟨((-5565, 5418, -2826), (-4410,
    -915, 6930), (4230, 6174, 3507)), 0, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0495 : BasePool := (.leaf ⟨((5085, 6342, 1494), (3690,
    -4365, 5970), (5370, -3006, -5517)), 0, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0496 : BasePool := (.node gPool6p29_pool29_part_0494
    gPool6p29_pool29_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0497 : BasePool := (.node gPool6p29_pool29_part_0493
    gPool6p29_pool29_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0498 : BasePool := (.leaf ⟨((6525, -522, 5046), (-4890,
    -2835, 6030), (1350, -7746, -2547)), 0, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0499 : BasePool := (.leaf ⟨((-1485, 5634, -5862), (-8130,
    -963, 1134), (90, 5970, 5715)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0500 : BasePool := (.node gPool6p29_pool29_part_0498
    gPool6p29_pool29_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0501 : BasePool := (.leaf ⟨((-7105, 4060, -1160), (3740,
    7105, 1960), (1960, 1160, -7945)), 4, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0502 : BasePool := (.leaf ⟨((7735, -2320, 1760), (1040,
    -2465, -7820), (2720, 7540, -2015)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0503 : BasePool := (.node gPool6p29_pool29_part_0501
    gPool6p29_pool29_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0504 : BasePool := (.node gPool6p29_pool29_part_0500
    gPool6p29_pool29_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0505 : BasePool := (.node gPool6p29_pool29_part_0497
    gPool6p29_pool29_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0506 : BasePool := (.node gPool6p29_pool29_part_0490
    gPool6p29_pool29_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0507 : BasePool := (.node gPool6p29_pool29_part_0475
    gPool6p29_pool29_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0508 : BasePool := (.node gPool6p29_pool29_part_0444
    gPool6p29_pool29_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0509 : BasePool := (.node gPool6p29_pool29_part_0381
    gPool6p29_pool29_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29_part_0510 : BasePool := (.node gPool6p29_pool29_part_0254
    gPool6p29_pool29_part_0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool6p29_pool29_part_0510

theorem pool29_ok : poolValid 19 29 dirs19 dirs29 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
