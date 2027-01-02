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
noncomputable abbrev gPool6p29_pool29Part0000 : BasePool := (.leaf ⟨((-2311, -7820, 1348), (-2348,
    2015, 7664), (-7580, 1760, -2785)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0001 : BasePool := (.leaf ⟨((6215, 5380, -860), (4292,
    -4031,
    5800), (3356, -4808, -5825)), 4, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0002 : BasePool := (.node gPool6p29_pool29Part0000
    gPool6p29_pool29Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0003 : BasePool := (.leaf ⟨((-2825, -7336, 2552), (7640,
    -2135, 2320), (-1400, 3152, 7511)), 4, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0004 : BasePool := (.leaf ⟨((-2785, 4540, -6320), (5860,
    -3193,
    -4876), (-5120, -6124, -2143)), 4, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0005 : BasePool := (.node gPool6p29_pool29Part0003
    gPool6p29_pool29Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0006 : BasePool := (.node gPool6p29_pool29Part0002
    gPool6p29_pool29Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0007 : BasePool := (.leaf ⟨((-3265, -3080, 6940),
    (-5800, 5887, -116), (-4900, -4916, -4487)), 4, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0008 : BasePool := (.leaf ⟨((-1415, 6380, 5060),
    (8140, 1247, 704), (-220, 5104, -6497)), 4, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0009 : BasePool := (.node gPool6p29_pool29Part0007
    gPool6p29_pool29Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0010 : BasePool := (.leaf ⟨((-855, -2736, 7752),
    (-4560, -6327, -2736), (6840, -4560, -855)), 0, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0011 : BasePool := (.leaf ⟨((6061, 1102, -5510),
    (-3230, 7315, -2090), (4598, 3686, 5795)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0012 : BasePool := (.node gPool6p29_pool29Part0010
    gPool6p29_pool29Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0013 : BasePool := (.node gPool6p29_pool29Part0009
    gPool6p29_pool29Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0014 : BasePool := (.node gPool6p29_pool29Part0006
    gPool6p29_pool29Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0015 : BasePool := (.leaf ⟨((1735, -5300, 6100), (-7900,
    -2425, 140), (1700, -5860, -5575)), 1, 0, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0016 : BasePool := (.leaf ⟨((5235, -4050, 4950), (-270,
    -6531, -5058), (6390, 3042, -4269)), 0, 5, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0017 : BasePool := (.node gPool6p29_pool29Part0015
    gPool6p29_pool29Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0018 : BasePool := (.leaf ⟨((4365, -1110, 6930), (-3690,
    6579, 3378), (-5970, -4878, 2979)), 0, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0019 : BasePool := (.leaf ⟨((-4985, -3380, -5660),
    (-6548,
    3361, 3760), (764, 6752, -4705)), 1, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0020 : BasePool := (.node gPool6p29_pool29Part0018
    gPool6p29_pool29Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0021 : BasePool := (.node gPool6p29_pool29Part0017
    gPool6p29_pool29Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0022 : BasePool := (.leaf ⟨((1025, -8200, 140), (-7112,
    -959, -4100), (4084, 388, -7175)), 1, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0023 : BasePool := (.leaf ⟨((-6185, 1960, -5120), (-3160,
    5033, 5744), (4480, 6256, -3017)), 1, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0024 : BasePool := (.node gPool6p29_pool29Part0022
    gPool6p29_pool29Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0025 : BasePool := (.leaf ⟨((-545, 1396, 8128), (-340,
    8135,
    -1420), (-8240, -428, -479)), 1, 5, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0026 : BasePool := (.leaf ⟨((2785, 7612, -1616), (-7780,
    2759, -412), (160, 1660, 8095)), 1, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0027 : BasePool := (.node gPool6p29_pool29Part0025
    gPool6p29_pool29Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0028 : BasePool := (.node gPool6p29_pool29Part0024
    gPool6p29_pool29Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0029 : BasePool := (.node gPool6p29_pool29Part0021
    gPool6p29_pool29Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0030 : BasePool := (.node gPool6p29_pool29Part0014
    gPool6p29_pool29Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0031 : BasePool := (.leaf ⟨((2135, 2320, -7640), (6160,
    4553, 3104), (5080, -6496,
    -553)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0032 : BasePool := (.leaf ⟨((-7315, 1102, -3686), (-3230,
    -6061, 4598), (-2090, 5510,
    5795)), 4, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0033 : BasePool := (.node gPool6p29_pool29Part0031
    gPool6p29_pool29Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0034 : BasePool := (.leaf ⟨((2465, 7760, -1420), (2320,
    -2135, -7640), (-7540, 1880,
    -2815)), 1, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0035 : BasePool := (.leaf ⟨((-2015, -7820, -1760), (7540,
    -2465, 2320), (-2720, -1040,
    7735)), 1, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0036 : BasePool := (.node gPool6p29_pool29Part0034
    gPool6p29_pool29Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0037 : BasePool := (.node gPool6p29_pool29Part0033
    gPool6p29_pool29Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0038 : BasePool := (.leaf ⟨((1505, -2140, -7840), (-4060,
    -7105, 1160),
    (-7040, 3640, -2345)), 1, 0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0039 : BasePool := (.leaf ⟨((-3027, -270, -7686), (5886,
    5235, -2502),
    (4950, -6390, -1725)), 0, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0040 : BasePool := (.node gPool6p29_pool29Part0038
    gPool6p29_pool29Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0041 : BasePool := (.leaf ⟨((3123, -186, 7650), (-2250,
    7875, 1110),
    (-7314, -2502, 2925)), 0, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0042 : BasePool := (.leaf ⟨((-3789, -1890, 7098), (6510,
    2835, 4230),
    (-3402, 7530, 189)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0043 : BasePool := (.node gPool6p29_pool29Part0041
    gPool6p29_pool29Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0044 : BasePool := (.node gPool6p29_pool29Part0040
    gPool6p29_pool29Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0045 : BasePool := (.node gPool6p29_pool29Part0037
    gPool6p29_pool29Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0046 : BasePool := (.leaf ⟨((2547, 1350, -7746), (5046,
    -6525, 522), (-6030, -4890, -2835)), 0, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0047 : BasePool := (.leaf ⟨((-867, -2610, -7794), (-3006,
    7395, -2142), (7650, 2610, -1725)), 0, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0048 : BasePool := (.node gPool6p29_pool29Part0046
    gPool6p29_pool29Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0049 : BasePool := (.leaf ⟨((-4995, -1590, -6390),
    (6282, -3555, -4026), (-1974, -7290, 3357)), 0, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0050 : BasePool := (.leaf ⟨((1677, -4410, -6786),
    (3114, -6045, 4698), (-7470, -3510, 435)), 0, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0051 : BasePool := (.node gPool6p29_pool29Part0049
    gPool6p29_pool29Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0052 : BasePool := (.node gPool6p29_pool29Part0048
    gPool6p29_pool29Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0053 : BasePool := (.leaf ⟨((2541, 7830,
    -738), (-3510, 435, -7470), (-7038, 2610, 3459)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0054 : BasePool := (.leaf ⟨((2925, 1110, -7650),
    (2502, -7875, -186), (-7314, -2250, -3123)), 0, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0055 : BasePool := (.node gPool6p29_pool29Part0053
    gPool6p29_pool29Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0056 : BasePool := (.leaf ⟨((2349, 1218,
    7830), (7218, -3699, -1590), (3270, 7290, -2115)), 0, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0057 : BasePool := (.leaf ⟨((-3555, 6282,
    -4026), (-1590, -4995, -6390), (-7290, -1974, 3357)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0058 : BasePool := (.node gPool6p29_pool29Part0056
    gPool6p29_pool29Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0059 : BasePool := (.node gPool6p29_pool29Part0055
    gPool6p29_pool29Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0060 : BasePool := (.node gPool6p29_pool29Part0052
    gPool6p29_pool29Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0061 : BasePool := (.node gPool6p29_pool29Part0045
    gPool6p29_pool29Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0062 : BasePool := (.node gPool6p29_pool29Part0030
    gPool6p29_pool29Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0063 : BasePool := (.leaf ⟨((4439, 6152, -3280), (6920,
    -3415, 2960), (848, -4336, -6985)), 1, 1,
    6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0064 : BasePool := (.leaf ⟨((1081, -6980, -4292), (7708,
    2335, -1856), (2780, -3760, 6815)), 1, 2, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0065 : BasePool := (.node gPool6p29_pool29Part0063
    gPool6p29_pool29Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0066 : BasePool := (.leaf ⟨((-2345, 7840, -1160), (7136,
    2615, 3248), (3448, -80, -7511)), 1, 2, 14,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0067 : BasePool := (.leaf ⟨((-263, 8260, -116), (-1540,
    65,
    8120), (8116, 280, 1537)), 1, 3, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0068 : BasePool := (.node gPool6p29_pool29Part0066
    gPool6p29_pool29Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0069 : BasePool := (.node gPool6p29_pool29Part0065
    gPool6p29_pool29Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0070 : BasePool := (.leaf ⟨((-4025, 6100, -3860), (-1388,
    -4991, -6440), (-7084, -2488, 3455)), 1, 4, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0071 : BasePool := (.leaf ⟨((5281, 1792, 6100), (2800,
    -7775, -140), (5708, 2156, -5575)), 1, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0072 : BasePool := (.node gPool6p29_pool29Part0070
    gPool6p29_pool29Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0073 : BasePool := (.leaf ⟨((-1415, 220, 8140), (-4708,
    6719, -1000), (-6644, -4808, -1025)), 1, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0074 : BasePool := (.leaf ⟨((3319, -1592, -7400), (-2360,
    -7895, 640), (-7192, 1856, -3625)), 1, 4, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0075 : BasePool := (.node gPool6p29_pool29Part0073
    gPool6p29_pool29Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0076 : BasePool := (.node gPool6p29_pool29Part0072
    gPool6p29_pool29Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0077 : BasePool := (.node gPool6p29_pool29Part0069
    gPool6p29_pool29Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0078 : BasePool := (.leaf ⟨((-2785, 7664, -1348), (-1760,
    -2015, -7820), (-7580,
    -2348, 2311)), 1, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0079 : BasePool := (.leaf ⟨((5033, -3056, 5800), (-4144,
    4183, 5800), (-5080,
    -6440, 1015)), 4, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0080 : BasePool := (.node gPool6p29_pool29Part0078
    gPool6p29_pool29Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0081 : BasePool := (.leaf ⟨((71, -2180, 7972), (-2428,
    7615,
    2104), (-7900,
    -2360, -575)), 4, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0082 : BasePool := (.leaf ⟨((1193, -8120, 976), (200,
    1015,
    8200), (-8176, -1160,
    343)), 4, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0083 : BasePool := (.node gPool6p29_pool29Part0081
    gPool6p29_pool29Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0084 : BasePool := (.node gPool6p29_pool29Part0080
    gPool6p29_pool29Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0085 : BasePool := (.leaf ⟨((1735, -580, 8060), (-7108,
    -4031, 1240), (3844,
    -7192, -1345)), 4, 4, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0086 : BasePool := (.leaf ⟨((575, -2852, -7736), (3100,
    -7111, 2852), (-7640,
    -3100, 575)), 4, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0087 : BasePool := (.node gPool6p29_pool29Part0085
    gPool6p29_pool29Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0088 : BasePool := (.leaf ⟨((5795, -3686, -4598), (-2090,
    -7315, 3230),
    (-5510, -1102, -6061)), 4, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0089 : BasePool := (.leaf ⟨((4865, 2744, 6092), (2440,
    -7745, 1540), (6220,
    892, -5369)), 1, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0090 : BasePool := (.node gPool6p29_pool29Part0088
    gPool6p29_pool29Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0091 : BasePool := (.node gPool6p29_pool29Part0087
    gPool6p29_pool29Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0092 : BasePool := (.node gPool6p29_pool29Part0084
    gPool6p29_pool29Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0093 : BasePool := (.node gPool6p29_pool29Part0077
    gPool6p29_pool29Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0094 : BasePool := (.leaf ⟨((-7175, -2140, 3500),
    (3196, 1505, 7472), (-2572, 7840, -479)), 4, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0095 : BasePool := (.leaf ⟨((-5795, -2090, -5510),
    (-3382,
    -5149, 5510), (-4826, 6118, 2755)), 1, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0096 : BasePool := (.node gPool6p29_pool29Part0094
    gPool6p29_pool29Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0097 : BasePool := (.leaf ⟨((6335, -5180, -1160),
    (-1540, -65, -8120), (5080, 6440, -1015)), 4, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0098 : BasePool := (.leaf ⟨((8159, 812, 1040), (140,
    5945, -5740), (-1312, 5684, 5855)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0099 : BasePool := (.node gPool6p29_pool29Part0097
    gPool6p29_pool29Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0100 : BasePool := (.node gPool6p29_pool29Part0096
    gPool6p29_pool29Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0101 : BasePool := (.leaf ⟨((1537, 3016, 7540),
    (-7384, 3713, 20), (-3380, -6740, 3385)), 1, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0102 : BasePool := (.leaf ⟨((-6943, 1760, 4124), (-3440,
    2785, -6980), (-2876, -7580, -1607)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0103 : BasePool := (.node gPool6p29_pool29Part0101
    gPool6p29_pool29Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0104 : BasePool := (.leaf ⟨((7585, 1516, -2912),
    (140, 7175, 4100), (3280, -3812, 6559)), 1, 5, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0105 : BasePool := (.leaf ⟨((-671, -400, 8228), (8128,
    -1375, 596), (1340, 8140, 505)), 4, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0106 : BasePool := (.node gPool6p29_pool29Part0104
    gPool6p29_pool29Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0107 : BasePool := (.node gPool6p29_pool29Part0103
    gPool6p29_pool29Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0108 : BasePool := (.node gPool6p29_pool29Part0100
    gPool6p29_pool29Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0109 : BasePool := (.leaf ⟨((-7711, -860,
    2848), (-2948, 1145, -7636), (400, -8140, -1375)), 4, 3, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0110 : BasePool := (.leaf ⟨((-7105, 1160,
    -4060), (-3944, 1015, 7192), (1508, 8120, -319)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0111 : BasePool := (.node gPool6p29_pool29Part0109
    gPool6p29_pool29Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0112 : BasePool := (.leaf ⟨((-5249, 2668,
    5800), (-6380, -2465, -4640), (232, -7424, 3625)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0113 : BasePool := (.leaf ⟨((7725, -2610, -1350),
    (1350, 6525, -4890), (2610, 4350, 6525)), 0, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0114 : BasePool := (.node gPool6p29_pool29Part0112
    gPool6p29_pool29Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0115 : BasePool := (.node gPool6p29_pool29Part0111
    gPool6p29_pool29Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0116 : BasePool := (.leaf ⟨((5545, 3760,
    4840), (1040, 5855, -5740), (-6040, 4460, 3455)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0117 : BasePool := (.leaf ⟨((7875, 2250, -1110),
    (2454, -6147, 4950), (522, -5046, -6525)), 0, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0118 : BasePool := (.node gPool6p29_pool29Part0116
    gPool6p29_pool29Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0119 : BasePool := (.leaf ⟨((-8259, 162, -270),
    (-162, 3891, 7290), (270, 7290, -3885)), 0, 4, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0120 : BasePool := (.leaf ⟨((-4001, 2800, -6668), (1568,
    7775, 2324), (7060, -140, -4295)), 1, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0121 : BasePool := (.node gPool6p29_pool29Part0119
    gPool6p29_pool29Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0122 : BasePool := (.node gPool6p29_pool29Part0118
    gPool6p29_pool29Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0123 : BasePool := (.node gPool6p29_pool29Part0115
    gPool6p29_pool29Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0124 : BasePool := (.node gPool6p29_pool29Part0108
    gPool6p29_pool29Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0125 : BasePool := (.node gPool6p29_pool29Part0093
    gPool6p29_pool29Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0126 : BasePool := (.node gPool6p29_pool29Part0062
    gPool6p29_pool29Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0127 : BasePool := (.leaf ⟨((-3325, -4750, 5890), (6650,
    1235, 4750), (-3610, 6650, 3325)), 2, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0128 : BasePool := (.leaf ⟨((-3325, 4750, -5890), (-6650,
    1235, 4750), (3610, 6650, 3325)), 3, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0129 : BasePool := (.node gPool6p29_pool29Part0127
    gPool6p29_pool29Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0130 : BasePool := (.leaf ⟨((1827, -1914, 7830), (-4350,
    6525, 2610), (-6786, -4698, 435)), 0, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0131 : BasePool := (.leaf ⟨((-1827, -4350, 6786), (-1914,
    -6525, -4698), (7830, -2610, 435)), 0, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0132 : BasePool := (.node gPool6p29_pool29Part0130
    gPool6p29_pool29Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0133 : BasePool := (.node gPool6p29_pool29Part0129
    gPool6p29_pool29Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0134 : BasePool := (.leaf ⟨((1827, 7830, 1914), (-6786,
    435,
    4698), (4350, -2610, 6525)), 0, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0135 : BasePool := (.leaf ⟨((-2349, -1218, -7830), (7482,
    2349, -2610), (2610, -7830, 435)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0136 : BasePool := (.node gPool6p29_pool29Part0134
    gPool6p29_pool29Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0137 : BasePool := (.leaf ⟨((-2349, -2610, 7482), (7830,
    435, 2610), (-1218, 7830, 2349)), 0, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0138 : BasePool := (.leaf ⟨((435, 2610, -7830), (-4698,
    6525, 1914), (6786, 4350, 1827)), 0, 3, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0139 : BasePool := (.node gPool6p29_pool29Part0137
    gPool6p29_pool29Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0140 : BasePool := (.node gPool6p29_pool29Part0136
    gPool6p29_pool29Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0141 : BasePool := (.node gPool6p29_pool29Part0133
    gPool6p29_pool29Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0142 : BasePool := (.leaf ⟨((435, -2610, 7830), (4698,
    6525,
    1914), (-6786, 4350, 1827)), 0, 2, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0143 : BasePool := (.leaf ⟨((57, -3420, 7524), (7524,
    3135,
    1368), (-3420, 6840, 3135)), 0, 3, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0144 : BasePool := (.node gPool6p29_pool29Part0142
    gPool6p29_pool29Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0145 : BasePool := (.leaf ⟨((-855, 4560, -6840), (-8208,
    -855, 456), (-456, 6840, 4617)), 0, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0146 : BasePool := (.leaf ⟨((6003, -4350, 3654), (5046,
    6525, -522), (-2610, 2610, 7395)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0147 : BasePool := (.node gPool6p29_pool29Part0145
    gPool6p29_pool29Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0148 : BasePool := (.node gPool6p29_pool29Part0144
    gPool6p29_pool29Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0149 : BasePool := (.leaf ⟨((5191, 6380, -812), (4988,
    -3335, 5684), (4060, -4060, -5945)), 3, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0150 : BasePool := (.leaf ⟨((1537, -3016, 7540), (3016,
    7337, 2320), (-7540, 2320, 2465)), 3, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0151 : BasePool := (.node gPool6p29_pool29Part0149
    gPool6p29_pool29Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0152 : BasePool := (.leaf ⟨((1015, 5800, -5800), (8120,
    -1537, -116), (-1160, -5684, -5887)), 2, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0153 : BasePool := (.leaf ⟨((1015, -1160, 8120), (-5800,
    -5887, -116), (5800, -5684, -1537)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0154 : BasePool := (.node gPool6p29_pool29Part0152
    gPool6p29_pool29Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0155 : BasePool := (.node gPool6p29_pool29Part0151
    gPool6p29_pool29Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0156 : BasePool := (.node gPool6p29_pool29Part0148
    gPool6p29_pool29Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0157 : BasePool := (.node gPool6p29_pool29Part0141
    gPool6p29_pool29Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0158 : BasePool := (.leaf ⟨((7105, -4060, 1160), (-1508,
    -319, 8120), (-3944, -7192,
    -1015)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0159 : BasePool := (.leaf ⟨((3335, 7540, -580), (7076,
    -3335, -2668), (-2668, 580, -7801)),
    3, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0160 : BasePool := (.node gPool6p29_pool29Part0158
    gPool6p29_pool29Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0161 : BasePool := (.leaf ⟨((3335, -7540, 580), (-7076,
    -3335, -2668), (2668, 580, -7801)),
    2, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0162 : BasePool := (.leaf ⟨((-5945, 4060, -4060), (5684,
    3335, -4988), (-812, -6380, -5191)), 2, 2,
    11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0163 : BasePool := (.node gPool6p29_pool29Part0161
    gPool6p29_pool29Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0164 : BasePool := (.node gPool6p29_pool29Part0160
    gPool6p29_pool29Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0165 : BasePool := (.leaf ⟨((4031, -5800, -4292), (7192,
    3625, 1856), (580, -4640,
    6815)), 2, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0166 : BasePool := (.leaf ⟨((-5191, 812, -6380), (4060,
    -5945, -4060), (-4988, -5684,
    3335)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0167 : BasePool := (.node gPool6p29_pool29Part0165
    gPool6p29_pool29Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0168 : BasePool := (.leaf ⟨((-2755, -7714, 1102), (-7790,
    2755, -190), (-190, -1102,
    -8189)), 2, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0169 : BasePool := (.leaf ⟨((-2755, -7714, 1102), (-190,
    1235, 8170), (-7790, 2698, -589)),
    2, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0170 : BasePool := (.node gPool6p29_pool29Part0168
    gPool6p29_pool29Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0171 : BasePool := (.node gPool6p29_pool29Part0167
    gPool6p29_pool29Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0172 : BasePool := (.node gPool6p29_pool29Part0164
    gPool6p29_pool29Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0173 : BasePool := (.leaf ⟨((-1235, -6650, -4750), (2470,
    -4883, 6194),
    (-7790, -494, 2717)), 2, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0174 : BasePool := (.leaf ⟨((4541, -1862, 6650), (-6650,
    -3325, 3610), (1862,
    -7334, -3325)), 3, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0175 : BasePool := (.node gPool6p29_pool29Part0173
    gPool6p29_pool29Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0176 : BasePool := (.leaf ⟨((-2755, 1102, -7714), (7790,
    589, -2698), (190,
    -8170, -1235)), 3, 5, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0177 : BasePool := (.leaf ⟨((2115, -1590, 7830), (-6990,
    3555, 2610), (-3870, -7290,
    -435)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0178 : BasePool := (.node gPool6p29_pool29Part0176
    gPool6p29_pool29Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0179 : BasePool := (.node gPool6p29_pool29Part0175
    gPool6p29_pool29Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0180 : BasePool := (.leaf ⟨((7315, -3230, 2090), (1102,
    6061, 5510), (-3686,
    -4598, 5795)), 2, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0181 : BasePool := (.leaf ⟨((1805, 2090, -7790), (7942,
    931,
    2090), (1406, -7942,
    -1805)), 2, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0182 : BasePool := (.node gPool6p29_pool29Part0180
    gPool6p29_pool29Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0183 : BasePool := (.leaf ⟨((-2755, 5510, -5510), (-6118,
    -5149, -2090), (-4826,
    3382, 5795)), 2, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0184 : BasePool := (.leaf ⟨((-1235, 6650, 4750), (-2470,
    -4883, 6194), (7790, -494,
    2717)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0185 : BasePool := (.node gPool6p29_pool29Part0183
    gPool6p29_pool29Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0186 : BasePool := (.node gPool6p29_pool29Part0182
    gPool6p29_pool29Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0187 : BasePool := (.node gPool6p29_pool29Part0179
    gPool6p29_pool29Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0188 : BasePool := (.node gPool6p29_pool29Part0172
    gPool6p29_pool29Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0189 : BasePool := (.node gPool6p29_pool29Part0157
    gPool6p29_pool29Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0190 : BasePool := (.leaf ⟨((-45, -4410, 6990),
    (-8190, -915, -630), (1110, -6930, -4365)), 0, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0191 : BasePool := (.leaf ⟨((-1235, -6422, 5054),
    (2470, 4579, 6422), (-7790, 2470, 1235)), 2, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0192 : BasePool := (.node gPool6p29_pool29Part0190
    gPool6p29_pool29Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0193 : BasePool := (.leaf ⟨((-1235, -7790,
    -2470), (4750, -2717, 6194), (-6650, -494, 4883)), 2, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0194 : BasePool := (.leaf ⟨((1235, 8170, -190),
    (-2698, 589, 7790), (7714, -1102, 2755)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0195 : BasePool := (.node gPool6p29_pool29Part0193
    gPool6p29_pool29Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0196 : BasePool := (.node gPool6p29_pool29Part0192
    gPool6p29_pool29Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0197 : BasePool := (.leaf ⟨((-2755,
    -5510, 5510), (6118, -5149, -2090), (4826, 3382, 5795)), 3, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0198 : BasePool := (.leaf ⟨((6045, -5310,
    1890), (3510, 5715, 4830), (-4410, -2730, 6435)), 0, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0199 : BasePool := (.node gPool6p29_pool29Part0197
    gPool6p29_pool29Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0200 : BasePool := (.leaf ⟨((2835,
    -6510, -4230), (4890, 4995, -4410), (6030, -990, 5565)), 0, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0201 : BasePool := (.leaf ⟨((1725, 2610,
    -7650), (4950, -6525, -1110), (-6390, -4350, -2925)), 0, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0202 : BasePool := (.node gPool6p29_pool29Part0200
    gPool6p29_pool29Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0203 : BasePool := (.node gPool6p29_pool29Part0199
    gPool6p29_pool29Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0204 : BasePool := (.node gPool6p29_pool29Part0196
    gPool6p29_pool29Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0205 : BasePool := (.leaf ⟨((6973, -2090, 3914), (2470,
    7885, -190), (-3686, 1330, 7277)), 2, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0206 : BasePool := (.leaf ⟨((-589, 7790, 2698), (1102,
    2755,
    -7714), (-8170, -190, -1235)), 2, 2, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0207 : BasePool := (.node gPool6p29_pool29Part0205
    gPool6p29_pool29Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0208 : BasePool := (.leaf ⟨((-2755, -190, -7790), (7714,
    -1235, -2698), (-1102, -8170, 589)), 2, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0209 : BasePool := (.leaf ⟨((4883, -6650, 494), (-2470,
    -1235, 7790), (-6194, -4750, -2717)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0210 : BasePool := (.node gPool6p29_pool29Part0208
    gPool6p29_pool29Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0211 : BasePool := (.node gPool6p29_pool29Part0207
    gPool6p29_pool29Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0212 : BasePool := (.leaf ⟨((3629, -5510, 4978), (4522,
    -2755, -6346), (5890, 5510, 1805)), 4, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0213 : BasePool := (.leaf ⟨((7875, -1650, -1890), (1110,
    7875, -2250), (2250, 1890, 7725)), 0, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0214 : BasePool := (.node gPool6p29_pool29Part0212
    gPool6p29_pool29Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0215 : BasePool := (.leaf ⟨((2115, 5310, -5970), (7290,
    1245, 3690), (3270, -6210, -4365)), 0, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0216 : BasePool := (.leaf ⟨((-5235, 4950, -4050), (4050,
    -1485, -7050), (-4950, -6450, -1485)), 0, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0217 : BasePool := (.node gPool6p29_pool29Part0215
    gPool6p29_pool29Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0218 : BasePool := (.node gPool6p29_pool29Part0214
    gPool6p29_pool29Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0219 : BasePool := (.node gPool6p29_pool29Part0211
    gPool6p29_pool29Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0220 : BasePool := (.node gPool6p29_pool29Part0204
    gPool6p29_pool29Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0221 : BasePool := (.leaf ⟨((-7155, 2190, -3510), (3210,
    -1485, -7470), (-2610, -7830,
    435)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0222 : BasePool := (.leaf ⟨((-5085, 270, -6510), (-5670,
    3885, 4590), (3210, 7290, -2205)),
    0, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0223 : BasePool := (.node gPool6p29_pool29Part0221
    gPool6p29_pool29Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0224 : BasePool := (.leaf ⟨((-45, 4410, -6990), (8190,
    -915,
    -630), (-1110, -6930, -4365)),
    0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0225 : BasePool := (.leaf ⟨((435, 2610, -7830), (3510,
    -7155, -2190), (-7470, -3210, -1485)), 0,
    0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0226 : BasePool := (.node gPool6p29_pool29Part0224
    gPool6p29_pool29Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0227 : BasePool := (.node gPool6p29_pool29Part0223
    gPool6p29_pool29Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0228 : BasePool := (.leaf ⟨((-7225, 1100, -3860), (-2500,
    4985, 6100), (3140, 6500,
    -4025)), 2, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0229 : BasePool := (.leaf ⟨((-2465, 2320, -7540), (1040,
    -7735, -2720), (-7820, -1760,
    2015)), 2, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0230 : BasePool := (.node gPool6p29_pool29Part0228
    gPool6p29_pool29Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0231 : BasePool := (.leaf ⟨((-2135, -5080, 6160), (-6440,
    4865, 1780), (-4720,
    -4340, -5215)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0232 : BasePool := (.leaf ⟨((2785, -5860, -5120), (7780,
    1985, 1960), (-160, -5480,
    6185)), 3, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0233 : BasePool := (.node gPool6p29_pool29Part0231
    gPool6p29_pool29Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0234 : BasePool := (.node gPool6p29_pool29Part0230
    gPool6p29_pool29Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0235 : BasePool := (.node gPool6p29_pool29Part0227
    gPool6p29_pool29Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0236 : BasePool := (.leaf ⟨((1975, -7360, -3200), (7360,
    2975,
    -2300), (3200, -2300, 7265)), 3, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0237 : BasePool := (.leaf ⟨((2115, -7830, -1590), (3870,
    -435,
    7290), (-6990, -2610, 3555)), 0, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0238 : BasePool := (.node gPool6p29_pool29Part0236
    gPool6p29_pool29Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0239 : BasePool := (.leaf ⟨((-3455, -3860, 6440), (-2260,
    7295, 3160), (-7160, -440, -4105)), 2, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0240 : BasePool := (.leaf ⟨((-6335, 1540, -5080), (5180,
    65,
    -6440), (-1160, -8120, -1015)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0241 : BasePool := (.node gPool6p29_pool29Part0239
    gPool6p29_pool29Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0242 : BasePool := (.node gPool6p29_pool29Part0238
    gPool6p29_pool29Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0243 : BasePool := (.leaf ⟨((-2015, 6700, 4400),
    (6100, 4225, -3640), (-5200, 2360, -5975)), 2, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0244 : BasePool := (.leaf ⟨((-2815, 7640, 1420),
    (1880, 2135, -7760), (-7540, -2320, -2465)), 2, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0245 : BasePool := (.node gPool6p29_pool29Part0243
    gPool6p29_pool29Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0246 : BasePool := (.leaf ⟨((4985, -5860,
    -3020), (6380, 3335, 4060), (-1660, -4780, 6535)), 2, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0247 : BasePool := (.leaf ⟨((4225, -6700,
    -2360), (6100, 2015, 5200), (-3640, -4400, 5975)), 3, 0, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0248 : BasePool := (.node gPool6p29_pool29Part0246
    gPool6p29_pool29Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0249 : BasePool := (.node gPool6p29_pool29Part0245
    gPool6p29_pool29Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0250 : BasePool := (.node gPool6p29_pool29Part0242
    gPool6p29_pool29Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0251 : BasePool := (.node gPool6p29_pool29Part0235
    gPool6p29_pool29Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0252 : BasePool := (.node gPool6p29_pool29Part0220
    gPool6p29_pool29Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0253 : BasePool := (.node gPool6p29_pool29Part0189
    gPool6p29_pool29Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0254 : BasePool := (.node gPool6p29_pool29Part0126
    gPool6p29_pool29Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0255 : BasePool := (.leaf ⟨((-4865, 6440, 1780), (-5080,
    -2135, -6160), (-4340,
    -4720, 5215)), 3, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0256 : BasePool := (.leaf ⟨((2465, -4640, 6380), (-6880,
    -4535, -640), (3860, -5120,
    -5215)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0257 : BasePool := (.node gPool6p29_pool29Part0255
    gPool6p29_pool29Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0258 : BasePool := (.leaf ⟨((-5215, -6380, -640), (3860,
    -2465, -6880), (5120,
    -4640, 4535)), 3, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0259 : BasePool := (.leaf ⟨((1495, 5440, -6040), (4960,
    4255, 5060), (6440, -4540,
    -2495)), 2, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0260 : BasePool := (.node gPool6p29_pool29Part0258
    gPool6p29_pool29Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0261 : BasePool := (.node gPool6p29_pool29Part0257
    gPool6p29_pool29Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0262 : BasePool := (.leaf ⟨((-4985, -5660, 3380), (-4780,
    185, -6740),
    (4540, -6020, -3385)), 2, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0263 : BasePool := (.leaf ⟨((1735, -5300, -6100), (-7900,
    -2425, -140),
    (-1700, 5860, -5575)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0264 : BasePool := (.node gPool6p29_pool29Part0262
    gPool6p29_pool29Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0265 : BasePool := (.leaf ⟨((3455, -5740, 4840), (4460,
    5855,
    3760), (-6040, 1040, 5545)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0266 : BasePool := (.leaf ⟨((6215, -5260, 1420), (5380,
    6265, -340),
    (-860, 1180, 8135)), 2, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0267 : BasePool := (.node gPool6p29_pool29Part0265
    gPool6p29_pool29Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0268 : BasePool := (.node gPool6p29_pool29Part0264
    gPool6p29_pool29Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0269 : BasePool := (.node gPool6p29_pool29Part0261
    gPool6p29_pool29Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0270 : BasePool := (.leaf ⟨((65, 3640, -7420), (280,
    7415, 3640), (8260, -280, -65)), 3, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0271 : BasePool := (.leaf ⟨((-5335, -4640, 4280), (-3520,
    -2465,
    -7060), (5240, -6380, -385)), 3, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0272 : BasePool := (.node gPool6p29_pool29Part0270
    gPool6p29_pool29Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0273 : BasePool := (.leaf ⟨((-385, -6380, 5240), (-7060,
    -2465, -3520), (4280, -4640, -5335)), 3, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0274 : BasePool := (.leaf ⟨((1535, -8120, 140), (4760,
    1015,
    6680), (-6580, -1160, 4865)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0275 : BasePool := (.node gPool6p29_pool29Part0273
    gPool6p29_pool29Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0276 : BasePool := (.node gPool6p29_pool29Part0272
    gPool6p29_pool29Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0277 : BasePool := (.leaf ⟨((1375, 4400, -6860),
    (400, -6985, -4400), (-8140, 400, -1375)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0278 : BasePool := (.leaf ⟨((2975, 7360, 2300), (-7360,
    1975, 3200), (2300, -3200, 7265)), 3, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0279 : BasePool := (.node gPool6p29_pool29Part0277
    gPool6p29_pool29Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0280 : BasePool := (.leaf ⟨((-5335, 640, -6280), (2080,
    -7585, -2540), (-5960, -3220, 4735)), 3, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0281 : BasePool := (.leaf ⟨((-2815, -7640, -1420),
    (-1880,
    2135, -7760), (7540, -2320, -2465)), 3, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0282 : BasePool := (.node gPool6p29_pool29Part0280
    gPool6p29_pool29Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0283 : BasePool := (.node gPool6p29_pool29Part0279
    gPool6p29_pool29Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0284 : BasePool := (.node gPool6p29_pool29Part0276
    gPool6p29_pool29Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0285 : BasePool := (.node gPool6p29_pool29Part0269
    gPool6p29_pool29Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0286 : BasePool := (.leaf ⟨((-4255, -5060, 4960), (4540,
    2495, 6440), (-5440, 6040, 1495)), 4, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0287 : BasePool := (.leaf ⟨((1735, -6100, 5300), (-1700,
    -5575, -5860), (7900, 140, -2425)), 4, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0288 : BasePool := (.node gPool6p29_pool29Part0286
    gPool6p29_pool29Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0289 : BasePool := (.leaf ⟨((4345, -1540, 6860), (-6860,
    -2695, 3740), (1540, -7660, -2695)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0290 : BasePool := (.leaf ⟨((-4705, 3760, -5660), (-3440,
    -7255, -1960), (-5860, 1240, 5695)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0291 : BasePool := (.node gPool6p29_pool29Part0289
    gPool6p29_pool29Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0292 : BasePool := (.node gPool6p29_pool29Part0288
    gPool6p29_pool29Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0293 : BasePool := (.leaf ⟨((4105, 7160, 440), (6440,
    -3455,
    -3860), (-3160, 2260, -7295)), 4, 0,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0294 : BasePool := (.leaf ⟨((-3625, 7360, 1000), (-4640,
    -1375, -6700), (-5800, -3500, 4735)), 4, 0, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0295 : BasePool := (.node gPool6p29_pool29Part0293
    gPool6p29_pool29Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0296 : BasePool := (.leaf ⟨((-4225, 6100, 3640), (6700,
    2015, 4400), (2360, 5200, -5975)), 4, 0, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0297 : BasePool := (.leaf ⟨((4865, -6680, -140), (-1160,
    -1015, 8120), (-6580, -4760, -1535)), 4, 0, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0298 : BasePool := (.node gPool6p29_pool29Part0296
    gPool6p29_pool29Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0299 : BasePool := (.node gPool6p29_pool29Part0295
    gPool6p29_pool29Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0300 : BasePool := (.node gPool6p29_pool29Part0292
    gPool6p29_pool29Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0301 : BasePool := (.leaf ⟨((-6815, 3620, 2960), (4060,
    1985, 6920), (2320, 7160,
    -3415)), 4, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0302 : BasePool := (.leaf ⟨((-4735, 3220, -5960), (2540,
    7585, 2080), (6280, -640,
    -5335)), 4, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0303 : BasePool := (.node gPool6p29_pool29Part0301
    gPool6p29_pool29Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0304 : BasePool := (.leaf ⟨((-1705, 3760, -7160), (-6160,
    -5345, -1340), (-5240,
    5060, 3905)), 4, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0305 : BasePool := (.leaf ⟨((-55, -7360, 3760), (-640,
    -3745, -7340), (8240, -340,
    -545)), 2, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0306 : BasePool := (.node gPool6p29_pool29Part0304
    gPool6p29_pool29Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0307 : BasePool := (.node gPool6p29_pool29Part0303
    gPool6p29_pool29Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0308 : BasePool := (.leaf ⟨((65, 6440, -5180), (8120,
    -1015,
    -1160),
    (-1540, -5080, -6335)), 2, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0309 : BasePool := (.leaf ⟨((3335, 7340, -1820), (-580,
    -1735, -8060),
    (-7540, 3380, -185)), 2, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0310 : BasePool := (.node gPool6p29_pool29Part0308
    gPool6p29_pool29Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0311 : BasePool := (.leaf ⟨((-4735, 4820, -4760), (6740,
    3935,
    -2720), (680, -5440, -6185)), 2, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0312 : BasePool := (.leaf ⟨((-2785, 1760, -7580), (3520,
    7465, 440),
    (6940, -3080, -3265)), 2, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0313 : BasePool := (.node gPool6p29_pool29Part0311
    gPool6p29_pool29Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0314 : BasePool := (.node gPool6p29_pool29Part0310
    gPool6p29_pool29Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0315 : BasePool := (.node gPool6p29_pool29Part0307
    gPool6p29_pool29Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0316 : BasePool := (.node gPool6p29_pool29Part0300
    gPool6p29_pool29Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0317 : BasePool := (.node gPool6p29_pool29Part0285
    gPool6p29_pool29Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0318 : BasePool := (.leaf ⟨((3335,
    7540, -580), (7420, -3385, -1340), (-1460, 20, -8135)), 3, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0319 : BasePool := (.leaf ⟨((6665, -4280,
    2360), (-4840, -6335, 2180), (680, -3140, -7615)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0320 : BasePool := (.node gPool6p29_pool29Part0318
    gPool6p29_pool29Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0321 : BasePool := (.leaf ⟨((-1375, 7360,
    3500), (-4640, -3625, 5800), (6700, -1000, 4735)), 3, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0322 : BasePool := (.leaf ⟨((5345, -5060, -3760),
    (1340, -3905, 7160), (-6160, -5240, -1705)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0323 : BasePool := (.node gPool6p29_pool29Part0321
    gPool6p29_pool29Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0324 : BasePool := (.node gPool6p29_pool29Part0320
    gPool6p29_pool29Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0325 : BasePool := (.leaf ⟨((-2465,
    1040, -7820), (-2320, 7735, 1760), (7540, 2720, -2015)), 3, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0326 : BasePool := (.leaf ⟨((2615, 7840,
    -80), (-6880, 2335, 3940), (3760, -1180, 7265)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0327 : BasePool := (.node gPool6p29_pool29Part0325
    gPool6p29_pool29Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0328 : BasePool := (.leaf ⟨((3335, 7420,
    -1460), (-7540, 3385, -20), (580, 1340, 8135)), 4, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0329 : BasePool := (.leaf ⟨((4735, 6740, 680),
    (4820, -3935, 5440), (4760, -2720, -6185)), 4, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0330 : BasePool := (.node gPool6p29_pool29Part0328
    gPool6p29_pool29Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0331 : BasePool := (.node gPool6p29_pool29Part0327
    gPool6p29_pool29Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0332 : BasePool := (.node gPool6p29_pool29Part0324
    gPool6p29_pool29Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0333 : BasePool := (.leaf ⟨((5945, -140, 5740), (-4060,
    -5945, 4060), (4060, -5740, -4345)), 4, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0334 : BasePool := (.leaf ⟨((3745, -7360, -340), (640,
    -55,
    8240), (-7340, -3760, 545)), 4, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0335 : BasePool := (.node gPool6p29_pool29Part0333
    gPool6p29_pool29Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0336 : BasePool := (.leaf ⟨((2495, 6040, -5060), (6440,
    1495, 4960), (4540, -5440, -4255)), 4, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0337 : BasePool := (.leaf ⟨((-1865, 7280, 3440), (-3760,
    2335, -6980), (-7120, -3140, 2785)), 4, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0338 : BasePool := (.node gPool6p29_pool29Part0336
    gPool6p29_pool29Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0339 : BasePool := (.node gPool6p29_pool29Part0335
    gPool6p29_pool29Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0340 : BasePool := (.leaf ⟨((-4105, -440, -7160), (-3160,
    -7295, 2260), (-6440, 3860, 3455)), 4, 0, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0341 : BasePool := (.leaf ⟨((-6535, 4780, 1660), (4060,
    3335, 6380), (3020, 5860, -4985)), 4, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0342 : BasePool := (.node gPool6p29_pool29Part0340
    gPool6p29_pool29Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0343 : BasePool := (.leaf ⟨((1535, -4760, 6580), (8120,
    1015, -1160), (-140, 6680, 4865)), 4, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0344 : BasePool := (.leaf ⟨((-1735, -8060, 580), (3380,
    -185, 7540), (-7340, 1820, 3335)), 4, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0345 : BasePool := (.node gPool6p29_pool29Part0343
    gPool6p29_pool29Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0346 : BasePool := (.node gPool6p29_pool29Part0342
    gPool6p29_pool29Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0347 : BasePool := (.node gPool6p29_pool29Part0339
    gPool6p29_pool29Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0348 : BasePool := (.node gPool6p29_pool29Part0332
    gPool6p29_pool29Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0349 : BasePool := (.leaf ⟨((-2349, -6282, -4830), (7482,
    -99, -3510), (2610, -5370,
    5715)), 0, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0350 : BasePool := (.leaf ⟨((-99, -7482, 3510), (6282,
    -2349, -4830), (5370, 2610, 5715)),
    0, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0351 : BasePool := (.node gPool6p29_pool29Part0349
    gPool6p29_pool29Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0352 : BasePool := (.leaf ⟨((-4365, 630, -6990), (5046,
    6003, -2610), (4878, -5646, -3555)),
    0, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0353 : BasePool := (.leaf ⟨((2925, -7650, -1110), (-354,
    1053, -8190), (7722, 2946, 45)), 0, 1,
    17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0354 : BasePool := (.node gPool6p29_pool29Part0352
    gPool6p29_pool29Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0355 : BasePool := (.node gPool6p29_pool29Part0351
    gPool6p29_pool29Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0356 : BasePool := (.leaf ⟨((-819, 2730, -7758), (4410,
    -6435, -2730), (-6942, -4410,
    -819)), 0, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0357 : BasePool := (.leaf ⟨((99, 5370, -6282), (3510,
    -5715,
    -4830), (-7482, -2610,
    -2349)), 0, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0358 : BasePool := (.node gPool6p29_pool29Part0356
    gPool6p29_pool29Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0359 : BasePool := (.leaf ⟨((1971, -270, 8022), (-2190,
    -7965, 270), (7722,
    -2190, -1971)), 0, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0360 : BasePool := (.leaf ⟨((2205, 6510, -4590), (7758,
    -2835, -294), (-1806,
    -4230, -6867)), 0, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0361 : BasePool := (.node gPool6p29_pool29Part0359
    gPool6p29_pool29Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0362 : BasePool := (.node gPool6p29_pool29Part0358
    gPool6p29_pool29Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0363 : BasePool := (.node gPool6p29_pool29Part0355
    gPool6p29_pool29Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0364 : BasePool := (.leaf ⟨((-5715, 5970, 90), (1134,
    963,
    8130), (5862, 5634, -1485)), 0, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0365 : BasePool := (.leaf ⟨((3699, 7218, -1590), (1218,
    -2349, -7830),
    (-7290, 3270, -2115)), 0, 4, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0366 : BasePool := (.node gPool6p29_pool29Part0364
    gPool6p29_pool29Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0367 : BasePool := (.leaf ⟨((3789, 7098, -1890), (3402,
    189,
    7530),
    (6510, -4230, -2835)), 0, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0368 : BasePool := (.leaf ⟨((-3507, 7326, 1530), (-5310,
    -1245, -6210),
    (-5274, -3618, 5235)), 0, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0369 : BasePool := (.node gPool6p29_pool29Part0367
    gPool6p29_pool29Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0370 : BasePool := (.node gPool6p29_pool29Part0366
    gPool6p29_pool29Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0371 : BasePool := (.leaf ⟨((2643, -1674, 7650), (-7830,
    -435, 2610), (-126, -8082, -1725)), 0, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0372 : BasePool := (.leaf ⟨((-1245, -7290, -3690),
    (-8154,
    1347, 90), (522, 3654, -7395)), 0, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0373 : BasePool := (.node gPool6p29_pool29Part0371
    gPool6p29_pool29Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0374 : BasePool := (.leaf ⟨((-7389, 3702, 90), (2502,
    5139, -5970), (-2730, -5310, -5715)), 0, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0375 : BasePool := (.leaf ⟨((1827, 4014, -6990), (4350,
    -6525, -2610), (-6786, -3102, -3555)), 0, 4, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0376 : BasePool := (.node gPool6p29_pool29Part0374
    gPool6p29_pool29Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0377 : BasePool := (.node gPool6p29_pool29Part0373
    gPool6p29_pool29Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0378 : BasePool := (.node gPool6p29_pool29Part0370
    gPool6p29_pool29Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0379 : BasePool := (.node gPool6p29_pool29Part0363
    gPool6p29_pool29Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0380 : BasePool := (.node gPool6p29_pool29Part0348
    gPool6p29_pool29Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0381 : BasePool := (.node gPool6p29_pool29Part0317
    gPool6p29_pool29Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0382 : BasePool := (.leaf ⟨((-435, -7470, 3510), (-6786,
    -1677, -4410), (4698, -3114, -6045)), 0, 4, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0383 : BasePool := (.leaf ⟨((-5085, 6462, 834), (-6510,
    -4995, -990), (-270, -1266, 8163)), 0, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0384 : BasePool := (.node gPool6p29_pool29Part0382
    gPool6p29_pool29Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0385 : BasePool := (.leaf ⟨((-1485, 6450, -4950), (7470,
    3069, 1758), (3210, -4158, -6381)), 0, 6, 12,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0386 : BasePool := (.leaf ⟨((-7395, 3654, -522), (90,
    1347,
    8154), (3690, 7290, -1245)), 0, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0387 : BasePool := (.node gPool6p29_pool29Part0385
    gPool6p29_pool29Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0388 : BasePool := (.node gPool6p29_pool29Part0384
    gPool6p29_pool29Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0389 : BasePool := (.leaf ⟨((6335, 4280, -3140), (4840,
    -6665, 680), (-2180, -2360, -7615)), 2, 0,
    10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0390 : BasePool := (.leaf ⟨((5335, -3520, 5240), (-4640,
    2465, 6380), (-4280, -7060, -385)), 4, 0, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0391 : BasePool := (.node gPool6p29_pool29Part0389
    gPool6p29_pool29Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0392 : BasePool := (.leaf ⟨((-2465, 7820, 1040), (-7540,
    -2015, -2720), (-2320, -1760, 7735)), 4, 0,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0393 : BasePool := (.leaf ⟨((2135, 2320, -7640), (-7760,
    2465, -1420), (1880, 7540, 2815)), 4, 0, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0394 : BasePool := (.node gPool6p29_pool29Part0392
    gPool6p29_pool29Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0395 : BasePool := (.node gPool6p29_pool29Part0391
    gPool6p29_pool29Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0396 : BasePool := (.node gPool6p29_pool29Part0388
    gPool6p29_pool29Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0397 : BasePool := (.leaf ⟨((-3625, 640, -7400), (-4640,
    -6625, 1700), (-5800, 4900,
    3265)), 4, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0398 : BasePool := (.leaf ⟨((-3335, -5620, 5060), (4060,
    3335, 6380), (-6380, 5060,
    1415)), 4, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0399 : BasePool := (.node gPool6p29_pool29Part0397
    gPool6p29_pool29Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0400 : BasePool := (.leaf ⟨((-5715, 4830, 3510), (5886,
    5373, 2190), (-1002, 4014,
    -7155)), 0, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0401 : BasePool := (.leaf ⟨((-5085, 5970, -2610), (-6174,
    -3357, 4350), (2082, 4626,
    6525)), 0, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0402 : BasePool := (.node gPool6p29_pool29Part0400
    gPool6p29_pool29Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0403 : BasePool := (.node gPool6p29_pool29Part0399
    gPool6p29_pool29Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0404 : BasePool := (.leaf ⟨((5565, -4230, 4410), (-2826,
    3507, 6930),
    (-5418, -6174, 915)), 0, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0405 : BasePool := (.leaf ⟨((2925, -4350, 6390), (-6786,
    1827, 4350), (-3702,
    -6786, -2925)), 0, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0406 : BasePool := (.node gPool6p29_pool29Part0404
    gPool6p29_pool29Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0407 : BasePool := (.leaf ⟨((-5085, 5370, -3690), (1494,
    5517, 5970), (6342,
    3006, -4365)), 0, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0408 : BasePool := (.leaf ⟨((4365, -6930, -1110), (-5214,
    -4077, 4950), (-4698,
    -1914, -6525)), 0, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0409 : BasePool := (.node gPool6p29_pool29Part0407
    gPool6p29_pool29Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0410 : BasePool := (.node gPool6p29_pool29Part0406
    gPool6p29_pool29Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0411 : BasePool := (.node gPool6p29_pool29Part0403
    gPool6p29_pool29Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0412 : BasePool := (.node gPool6p29_pool29Part0396
    gPool6p29_pool29Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0413 : BasePool := (.leaf ⟨((7155, -3510, 2190),
    (-4134, -6237, 3510), (162, -4134, -7155)), 0, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0414 : BasePool := (.leaf ⟨((3213, 7434, 1650), (7530,
    -2835, -1890), (-1134, 2238, -7875)), 0, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0415 : BasePool := (.node gPool6p29_pool29Part0413
    gPool6p29_pool29Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0416 : BasePool := (.leaf ⟨((2349, -3618, 7050),
    (-1218, 7101, 4050), (-7830, -2190, 1485)), 0, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0417 : BasePool := (.leaf ⟨((-3459, 7038, 2610), (738,
    -2541, 7830), (7470, 3510, 435)), 0, 1, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0418 : BasePool := (.node gPool6p29_pool29Part0416
    gPool6p29_pool29Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0419 : BasePool := (.node gPool6p29_pool29Part0415
    gPool6p29_pool29Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0420 : BasePool := (.leaf ⟨((-6003, 5046, -2610),
    (5670, 5085, -3210), (-354, -4122, -7155)), 0, 1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0421 : BasePool := (.leaf ⟨((-1245, 5310, -6210),
    (-1422, 6045, 5454), (8046, 1890, 3)), 0, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0422 : BasePool := (.node gPool6p29_pool29Part0420
    gPool6p29_pool29Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0423 : BasePool := (.leaf ⟨((45, -6990, 4410),
    (7218, -2115, -3426), (4026, 3870, 6093)), 0, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0424 : BasePool := (.leaf ⟨((-6531, -270, -5058),
    (-4050, 5235, 4950), (3042, 6390, -4269)), 0, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0425 : BasePool := (.node gPool6p29_pool29Part0423
    gPool6p29_pool29Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0426 : BasePool := (.node gPool6p29_pool29Part0422
    gPool6p29_pool29Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0427 : BasePool := (.node gPool6p29_pool29Part0419
    gPool6p29_pool29Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0428 : BasePool := (.leaf ⟨((-4131, -90, -7158), (7050,
    -1485, -4050), (-1242, -8130, 819)), 0, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0429 : BasePool := (.leaf ⟨((-7827, 2610, -486), (2286,
    7395, 2898), (1350, 2610, -7725)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0430 : BasePool := (.node gPool6p29_pool29Part0428
    gPool6p29_pool29Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0431 : BasePool := (.leaf ⟨((-45, 8190, -1110), (-8238,
    45,
    666), (666, 1110, 8163)), 0, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0432 : BasePool := (.leaf ⟨((-6531,
    4050, 3042), (270, 5235, -6390), (-5058, -4950, -4269)), 0, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0433 : BasePool := (.node gPool6p29_pool29Part0431
    gPool6p29_pool29Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0434 : BasePool := (.node gPool6p29_pool29Part0430
    gPool6p29_pool29Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0435 : BasePool := (.leaf ⟨((-1053, 7650, 2946), (-354,
    2925, -7722), (-8190, -1110, -45)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0436 : BasePool := (.leaf ⟨((-5235, 6390, 270), (-2502,
    -1725, -7686), (-5886, -4950, 3027)), 0, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0437 : BasePool := (.node gPool6p29_pool29Part0435
    gPool6p29_pool29Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0438 : BasePool := (.leaf ⟨((1971, -2190, 7722), (-270,
    -7965, -2190), (8022, 270, -1971)), 0, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0439 : BasePool := (.leaf ⟨((-4365, -6210, 3270), (2562,
    -4995, -6066), (6534, -2190, 4563)), 0, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0440 : BasePool := (.node gPool6p29_pool29Part0438
    gPool6p29_pool29Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0441 : BasePool := (.node gPool6p29_pool29Part0437
    gPool6p29_pool29Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0442 : BasePool := (.node gPool6p29_pool29Part0434
    gPool6p29_pool29Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0443 : BasePool := (.node gPool6p29_pool29Part0427
    gPool6p29_pool29Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0444 : BasePool := (.node gPool6p29_pool29Part0412
    gPool6p29_pool29Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0445 : BasePool := (.leaf ⟨((-3027, -4950, 5886), (7686,
    -1725, 2502), (-270, 6390,
    5235)), 0, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0446 : BasePool := (.leaf ⟨((7101, -3270, 2682), (-630,
    4365, 6990), (-4182, -6210, 3501)),
    0, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0447 : BasePool := (.node gPool6p29_pool29Part0445
    gPool6p29_pool29Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0448 : BasePool := (.leaf ⟨((-99, 1782, -8070), (-6618,
    -4851, -990), (-4950, 6450,
    1485)), 0, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0449 : BasePool := (.leaf ⟨((6003, -3654, 4350), (5370,
    5715, -2610), (-1854, 4722, 6525)),
    0, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0450 : BasePool := (.node gPool6p29_pool29Part0448
    gPool6p29_pool29Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0451 : BasePool := (.node gPool6p29_pool29Part0447
    gPool6p29_pool29Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0452 : BasePool := (.leaf ⟨((-4131, -6642, 2670), (-3858,
    -531, -7290), (6030,
    -4890, -2835)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0453 : BasePool := (.leaf ⟨((4131, -7158, -90), (-1242,
    -819, 8130), (-7050, -4050,
    -1485)), 0, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0454 : BasePool := (.node gPool6p29_pool29Part0452
    gPool6p29_pool29Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0455 : BasePool := (.leaf ⟨((-7875, 2250, -1110), (186,
    -3123, -7650), (-2502,
    -7314, 2925)), 0, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0456 : BasePool := (.leaf ⟨((5613, 666, 6030), (-90,
    -8205,
    990), (6066, -738,
    -5565)), 0, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0457 : BasePool := (.node gPool6p29_pool29Part0455
    gPool6p29_pool29Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0458 : BasePool := (.node gPool6p29_pool29Part0454
    gPool6p29_pool29Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0459 : BasePool := (.node gPool6p29_pool29Part0451
    gPool6p29_pool29Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0460 : BasePool := (.leaf ⟨((1347, 8154, -90), (7290,
    -1245,
    -3690), (-3654, 522, -7395)), 0, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0461 : BasePool := (.leaf ⟨((-45, 1110, -8190), (-666,
    8163,
    1110),
    (8238, 666, 45)), 0, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0462 : BasePool := (.node gPool6p29_pool29Part0460
    gPool6p29_pool29Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0463 : BasePool := (.leaf ⟨((-4563, 6534, 2190), (3270,
    4365, -6210),
    (-6066, -2562, -4995)), 0, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0464 : BasePool := (.leaf ⟨((2925, 7650, 1110), (354,
    1053,
    -8190),
    (-7722, 2946, 45)), 0, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0465 : BasePool := (.node gPool6p29_pool29Part0463
    gPool6p29_pool29Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0466 : BasePool := (.node gPool6p29_pool29Part0462
    gPool6p29_pool29Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0467 : BasePool := (.leaf ⟨((3789, -3402, 6510), (-7098,
    189,
    4230), (-1890, -7530, -2835)), 0, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0468 : BasePool := (.leaf ⟨((2349, 3618, -7050), (1218,
    7101,
    4050), (7830, -2190, 1485)), 0, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0469 : BasePool := (.node gPool6p29_pool29Part0467
    gPool6p29_pool29Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0470 : BasePool := (.leaf ⟨((-5085, 2610, -5970), (6510,
    2349, -4518), (270, -7482, -3501)), 0, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0471 : BasePool := (.leaf ⟨((-1245, 8046, -1422), (-6210,
    3,
    5454), (5310, 1890, 6045)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0472 : BasePool := (.node gPool6p29_pool29Part0470
    gPool6p29_pool29Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0473 : BasePool := (.node gPool6p29_pool29Part0469
    gPool6p29_pool29Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0474 : BasePool := (.node gPool6p29_pool29Part0466
    gPool6p29_pool29Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0475 : BasePool := (.node gPool6p29_pool29Part0459
    gPool6p29_pool29Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0476 : BasePool := (.leaf ⟨((-4365,
    5214, -4698), (6930, 4077, -1914), (1110, -4950, -6525)), 0, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0477 : BasePool := (.leaf ⟨((-2925, -6786,
    3702), (4350, 1827, 6786), (-6390, 4350, 2925)), 0, 5, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0478 : BasePool := (.node gPool6p29_pool29Part0476
    gPool6p29_pool29Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0479 : BasePool := (.leaf ⟨((-6525, 4014,
    3102), (4350, 1827, 6786), (2610, 6990, -3555)), 0, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0480 : BasePool := (.leaf ⟨((-2835, -7746, 522),
    (-6030, 2547, 5046), (-4890, 1350, -6525)), 0, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0481 : BasePool := (.node gPool6p29_pool29Part0479
    gPool6p29_pool29Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0482 : BasePool := (.node gPool6p29_pool29Part0478
    gPool6p29_pool29Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0483 : BasePool := (.leaf ⟨((45, -2946,
    7722), (-8190, -1053, -354), (1110, -7650, -2925)), 0, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0484 : BasePool := (.leaf ⟨((-4995, 4158,
    -5106), (2190, -4995, -6210), (-6210, -5106, 1917)), 0, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0485 : BasePool := (.node gPool6p29_pool29Part0483
    gPool6p29_pool29Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0486 : BasePool := (.leaf ⟨((435,
    8154, -1278), (7830, -3, 2646), (2610, -1350, -7725)), 0, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0487 : BasePool := (.leaf ⟨((-2835, 7290,
    2670), (4890, -531, 6642), (6030, 3858, -4131)), 0, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0488 : BasePool := (.node gPool6p29_pool29Part0486
    gPool6p29_pool29Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0489 : BasePool := (.node gPool6p29_pool29Part0485
    gPool6p29_pool29Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0490 : BasePool := (.node gPool6p29_pool29Part0482
    gPool6p29_pool29Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0491 : BasePool := (.leaf ⟨((-1725, -4554, 6678), (-4950,
    -4803, -4554), (6390, -4950, -1725)), 0, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0492 : BasePool := (.leaf ⟨((-5565, 738, -6066), (990,
    8205,
    90), (6030, -666, -5613)), 0, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0493 : BasePool := (.node gPool6p29_pool29Part0491
    gPool6p29_pool29Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0494 : BasePool := (.leaf ⟨((-5565, 5418, -2826), (-4410,
    -915, 6930), (4230, 6174, 3507)), 0, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0495 : BasePool := (.leaf ⟨((5085, 6342, 1494), (3690,
    -4365, 5970), (5370, -3006, -5517)), 0, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0496 : BasePool := (.node gPool6p29_pool29Part0494
    gPool6p29_pool29Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0497 : BasePool := (.node gPool6p29_pool29Part0493
    gPool6p29_pool29Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0498 : BasePool := (.leaf ⟨((6525, -522, 5046), (-4890,
    -2835, 6030), (1350, -7746, -2547)), 0, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0499 : BasePool := (.leaf ⟨((-1485, 5634, -5862), (-8130,
    -963, 1134), (90, 5970, 5715)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0500 : BasePool := (.node gPool6p29_pool29Part0498
    gPool6p29_pool29Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0501 : BasePool := (.leaf ⟨((-7105, 4060, -1160), (3740,
    7105, 1960), (1960, 1160, -7945)), 4, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0502 : BasePool := (.leaf ⟨((7735, -2320, 1760), (1040,
    -2465, -7820), (2720, 7540, -2015)), 4, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0503 : BasePool := (.node gPool6p29_pool29Part0501
    gPool6p29_pool29Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0504 : BasePool := (.node gPool6p29_pool29Part0500
    gPool6p29_pool29Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0505 : BasePool := (.node gPool6p29_pool29Part0497
    gPool6p29_pool29Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0506 : BasePool := (.node gPool6p29_pool29Part0490
    gPool6p29_pool29Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0507 : BasePool := (.node gPool6p29_pool29Part0475
    gPool6p29_pool29Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0508 : BasePool := (.node gPool6p29_pool29Part0444
    gPool6p29_pool29Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0509 : BasePool := (.node gPool6p29_pool29Part0381
    gPool6p29_pool29Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p29_pool29Part0510 : BasePool := (.node gPool6p29_pool29Part0254
    gPool6p29_pool29Part0509)

/-- Generated certificate root. -/
noncomputable def pool29 : BasePool := gPool6p29_pool29Part0510

theorem pool29_ok : poolValid 19 29 dirs19 dirs29 pool29 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
