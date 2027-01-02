/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p33 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool33` for the quad geo pool6p33 case. -/
noncomputable abbrev gPool6p33_pool33Part0000 : BasePool := (.leaf ⟨((-7875, -2250, 1110), (-186,
    -3123, -7650), (2502, -7314, 2925)), 0, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0001 : BasePool := (.leaf ⟨((6051, -1530, 5418), (-4950,
    -5235, 4050), (2682, -6210, -4749)), 0, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0002 : BasePool := (.node gPool6p33_pool33Part0000
    gPool6p33_pool33Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0003 : BasePool := (.leaf ⟨((6003, -630, -5646), (5046,
    4365, 4878), (2610, -6990, 3555)), 0, 2, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0004 : BasePool := (.leaf ⟨((3, -1890, -8046), (5454,
    -6045,
    1422), (-6210, -5310, 1245)), 0, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0005 : BasePool := (.node gPool6p33_pool33Part0003
    gPool6p33_pool33Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0006 : BasePool := (.node gPool6p33_pool33Part0002
    gPool6p33_pool33Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0007 : BasePool := (.leaf ⟨((7293, 3510, 1674),
    (1674, -6045, 5382), (3510, -4410, -6045)), 0, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0008 : BasePool := (.leaf ⟨((6579, 1110, 4878),
    (-3690, -4365, 5970), (3378, -6930, -2979)), 0, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0009 : BasePool := (.node gPool6p33_pool33Part0007
    gPool6p33_pool33Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0010 : BasePool := (.leaf ⟨((-6531, 270,
    5058), (4050, 5235, 4950), (-3042, 6390, -4269)), 0, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0011 : BasePool := (.leaf ⟨((3069, 1758, -7470),
    (-4158, -6381, -3210), (-6450, 4950, -1485)), 0, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0012 : BasePool := (.node gPool6p33_pool33Part0010
    gPool6p33_pool33Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0013 : BasePool := (.node gPool6p33_pool33Part0009
    gPool6p33_pool33Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0014 : BasePool := (.node gPool6p33_pool33Part0006
    gPool6p33_pool33Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0015 : BasePool := (.leaf ⟨((-6051, -2682, 4950), (5418,
    -4749, 4050), (1530, 6210, 5235)), 0, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0016 : BasePool := (.leaf ⟨((-6003, -5046, 2610), (-630,
    4365, 6990), (-5646, 4878, -3555)), 0, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0017 : BasePool := (.node gPool6p33_pool33Part0015
    gPool6p33_pool33Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0018 : BasePool := (.leaf ⟨((-5715, -1002, 5886), (-3510,
    7155, -2190), (-4830, -4014, -5373)), 0, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0019 : BasePool := (.leaf ⟨((2205, -2454, -7578), (-7290,
    2547, -2946), (3210, 7470, -1485)), 0, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0020 : BasePool := (.node gPool6p33_pool33Part0018
    gPool6p33_pool33Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0021 : BasePool := (.node gPool6p33_pool33Part0017
    gPool6p33_pool33Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0022 : BasePool := (.leaf ⟨((-4995, 6558, -594), (-990,
    -1485, -8070), (-6510, -4806, 1683)), 0, 6,
    15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0023 : BasePool := (.leaf ⟨((45, -666, 8238), (1110,
    -8163,
    -666), (8190, 1110, 45)), 0, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0024 : BasePool := (.node gPool6p33_pool33Part0022
    gPool6p33_pool33Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0025 : BasePool := (.leaf ⟨((6881, -592, 4540), (-800,
    -8225, 140), (4508, -556, -6905)), 2, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0026 : BasePool := (.leaf ⟨((2849, 1232, 7660), (-640,
    -8095, 1540), (7732, -1124, -2695)), 2, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0027 : BasePool := (.node gPool6p33_pool33Part0025
    gPool6p33_pool33Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0028 : BasePool := (.node gPool6p33_pool33Part0024
    gPool6p33_pool33Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0029 : BasePool := (.node gPool6p33_pool33Part0021
    gPool6p33_pool33Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0030 : BasePool := (.node gPool6p33_pool33Part0014
    gPool6p33_pool33Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0031 : BasePool := (.leaf ⟨((-193, 7160, -4124), (-7400,
    -1985, -3100), (-3676, 3620,
    6457)), 2, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0032 : BasePool := (.leaf ⟨((-1, -2920, 7732), (1432,
    7615,
    2876), (-8140, 1340, 505)), 2,
    2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0033 : BasePool := (.node gPool6p33_pool33Part0031
    gPool6p33_pool33Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0034 : BasePool := (.leaf ⟨((3647, -2440, -7004), (5080,
    -4865, 4340), (-5404, -6220, -647)),
    2, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0035 : BasePool := (.leaf ⟨((3655, 4540, -5860), (7004,
    -4255, 1072), (-2428, -5440, -5729)), 2,
    2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0036 : BasePool := (.node gPool6p33_pool33Part0034
    gPool6p33_pool33Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0037 : BasePool := (.node gPool6p33_pool33Part0033
    gPool6p33_pool33Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0038 : BasePool := (.leaf ⟨((3679, 5740, -4672), (-7028,
    4345, -196), (2320, 4060,
    6815)), 2, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0039 : BasePool := (.leaf ⟨((2695, -6860, 3740), (-7052,
    -3839, -1960), (3364, -2552,
    -7105)), 2, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0040 : BasePool := (.node gPool6p33_pool33Part0038
    gPool6p33_pool33Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0041 : BasePool := (.leaf ⟨((-1663, 3284, -7400), (-8084,
    -263, 1700), (440, 7580,
    3265)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0042 : BasePool := (.leaf ⟨((8225, 500, 640), (-812,
    5191,
    6380), (-16, -6412, 5215)), 2, 4,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0043 : BasePool := (.node gPool6p33_pool33Part0041
    gPool6p33_pool33Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0044 : BasePool := (.node gPool6p33_pool33Part0040
    gPool6p33_pool33Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0045 : BasePool := (.node gPool6p33_pool33Part0037
    gPool6p33_pool33Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0046 : BasePool := (.leaf ⟨((-1865, 7120, -3760), (-7888,
    -841, 2320), (1616,
    4112, 6985)), 2, 4, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0047 : BasePool := (.leaf ⟨((2687, -7816, -20), (-6184,
    -2113, -5060), (4780, 1660,
    -6535)), 2, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0048 : BasePool := (.node gPool6p33_pool33Part0046
    gPool6p33_pool33Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0049 : BasePool := (.leaf ⟨((2335, -7280, 3140), (-3328,
    -3871, -6500), (7196,
    572, -4025)), 2, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0050 : BasePool := (.leaf ⟨((-3385, 4508, -6044), (-7420,
    -3169, 1792), (-1340,
    6160, 5345)), 2, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0051 : BasePool := (.node gPool6p33_pool33Part0049
    gPool6p33_pool33Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0052 : BasePool := (.node gPool6p33_pool33Part0048
    gPool6p33_pool33Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0053 : BasePool := (.leaf ⟨((-2425, 7900, 140), (1508,
    319,
    8120),
    (7756, 2408, -1535)), 3, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0054 : BasePool := (.leaf ⟨((-7175, 4100, -140), (388,
    959,
    8200), (4084,
    7112, -1025)), 3, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0055 : BasePool := (.node gPool6p33_pool33Part0053
    gPool6p33_pool33Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0056 : BasePool := (.leaf ⟨((2615, -80, -7840), (3248,
    -7511, 1160), (-7136,
    -3448, -2345)), 3, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0057 : BasePool := (.leaf ⟨((5249, 232, 6380), (2360,
    -7745,
    -1660), (5932, 2876,
    -4985)), 3, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0058 : BasePool := (.node gPool6p33_pool33Part0056
    gPool6p33_pool33Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0059 : BasePool := (.node gPool6p33_pool33Part0055
    gPool6p33_pool33Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0060 : BasePool := (.node gPool6p33_pool33Part0052
    gPool6p33_pool33Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0061 : BasePool := (.node gPool6p33_pool33Part0045
    gPool6p33_pool33Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0062 : BasePool := (.node gPool6p33_pool33Part0030
    gPool6p33_pool33Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0063 : BasePool := (.leaf ⟨((-7801, 2332, -1420),
    (-580, 2785, 7760), (2668, 7424, -2465)), 3, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0064 : BasePool := (.leaf ⟨((2335, 7280, -3140), (3328,
    -3871, -6500), (-7196, 572, -4025)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0065 : BasePool := (.node gPool6p33_pool33Part0063
    gPool6p33_pool33Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0066 : BasePool := (.leaf ⟨((2687, 7816, 20), (6184,
    -2113, -5060), (-4780, 1660, -6535)), 3, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0067 : BasePool := (.leaf ⟨((-841, -4112, -7120), (-2320,
    6985, -3760), (7888, 1616, -1865)), 3, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0068 : BasePool := (.node gPool6p33_pool33Part0066
    gPool6p33_pool33Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0069 : BasePool := (.node gPool6p33_pool33Part0065
    gPool6p33_pool33Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0070 : BasePool := (.leaf ⟨((-2815, -1880,
    -7540), (3448, -7489, 580), (-6964, -2948, 3335)), 3, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0071 : BasePool := (.leaf ⟨((3361, 6752, -3380),
    (3760, -4705, -5660), (-6548, 764, -4985)), 3, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0072 : BasePool := (.node gPool6p33_pool33Part0070
    gPool6p33_pool33Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0073 : BasePool := (.leaf ⟨((1193, 976, 8120),
    (8176, -343, -1160), (200, 8200, -1015)), 3, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0074 : BasePool := (.leaf ⟨((2849, -1232, -7660), (640,
    -8095, 1540), (-7732, -1124, -2695)), 3, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0075 : BasePool := (.node gPool6p33_pool33Part0073
    gPool6p33_pool33Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0076 : BasePool := (.node gPool6p33_pool33Part0072
    gPool6p33_pool33Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0077 : BasePool := (.node gPool6p33_pool33Part0069
    gPool6p33_pool33Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0078 : BasePool := (.leaf ⟨((-7255,
    -3248, 2264), (3440, -7511, 248), (1960, 1160, 7945)), 3, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0079 : BasePool := (.leaf ⟨((6815, 4672,
    -196), (-2320, 3679, 7028), (4060, -5740, 4345)), 3, 6, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0080 : BasePool := (.node gPool6p33_pool33Part0078
    gPool6p33_pool33Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0081 : BasePool := (.leaf ⟨((-1721,
    -7228, 3620), (1340, -3905, -7160), (7972, -904, 1985)), 4, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0082 : BasePool := (.leaf ⟨((-1985, 6920,
    -4060), (7192, -319, -4060), (-3556, -4508, -5945)), 4, 1, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0083 : BasePool := (.node gPool6p33_pool33Part0081
    gPool6p33_pool33Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0084 : BasePool := (.node gPool6p33_pool33Part0080
    gPool6p33_pool33Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0085 : BasePool := (.leaf ⟨((4423, -1420, 6836), (-6380,
    2465, 4640), (-2836, -7760, 223)), 4, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0086 : BasePool := (.leaf ⟨((-2465, 1040, 7820), (-7424,
    2465, -2668), (-2668, -7820, 199)), 4, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0087 : BasePool := (.node gPool6p33_pool33Part0085
    gPool6p33_pool33Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0088 : BasePool := (.leaf ⟨((-4393, -1760, -6776),
    (-1760,
    -7465, 3080), (-6776, 3080, 3593)), 4, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0089 : BasePool := (.leaf ⟨((-4087, 6520, 3016), (7160,
    3415, 2320), (584, 3760, -7337)), 4, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0090 : BasePool := (.node gPool6p33_pool33Part0088
    gPool6p33_pool33Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0091 : BasePool := (.node gPool6p33_pool33Part0087
    gPool6p33_pool33Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0092 : BasePool := (.node gPool6p33_pool33Part0084
    gPool6p33_pool33Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0093 : BasePool := (.node gPool6p33_pool33Part0077
    gPool6p33_pool33Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0094 : BasePool := (.leaf ⟨((-3961, -7052, -1700),
    (-6380,
    2465, 4640), (-3452, 3536,
    -6625)), 4, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0095 : BasePool := (.leaf ⟨((-4673, -2236, 6440), (5764,
    2873, 5180), (-3640, 7420, -65)),
    4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0096 : BasePool := (.node gPool6p33_pool33Part0094
    gPool6p33_pool33Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0097 : BasePool := (.leaf ⟨((-1111, -7952, 1960), (-7280,
    1865, 3440), (-3752, -1264,
    -7255)), 4, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0098 : BasePool := (.leaf ⟨((263, 8116, 1540), (-116,
    -1537,
    8120), (8260, -280, 65)), 4,
    4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0099 : BasePool := (.node gPool6p33_pool33Part0097
    gPool6p33_pool33Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0100 : BasePool := (.node gPool6p33_pool33Part0096
    gPool6p33_pool33Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0101 : BasePool := (.leaf ⟨((1609, -1312, 8000), (-6880,
    -4535, 640), (4288, -6784,
    -1975)), 4, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0102 : BasePool := (.leaf ⟨((4537, 6884, -580), (5884,
    -3487, 4640), (3620, -2960,
    -6815)), 4, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0103 : BasePool := (.node gPool6p33_pool33Part0101
    gPool6p33_pool33Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0104 : BasePool := (.leaf ⟨((-6943, -2876, -3440), (4124,
    -1607, -6980), (1760,
    -7580, 2785)), 4, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0105 : BasePool := (.leaf ⟨((-2815, 1420, -7640), (-6028,
    4729, 3100), (4904, 6628,
    -575)), 4, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0106 : BasePool := (.node gPool6p33_pool33Part0104
    gPool6p33_pool33Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0107 : BasePool := (.node gPool6p33_pool33Part0103
    gPool6p33_pool33Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0108 : BasePool := (.node gPool6p33_pool33Part0100
    gPool6p33_pool33Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0109 : BasePool := (.leaf ⟨((-4295, -364, 7052), (7060,
    -385,
    4280), (140, 8248, 511)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0110 : BasePool := (.leaf ⟨((-6335, 2180, -4840), (1540,
    -6457, -4924),
    (-5080, -4676, 4543)), 4, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0111 : BasePool := (.node gPool6p33_pool33Part0109
    gPool6p33_pool33Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0112 : BasePool := (.leaf ⟨((-4985, 6500, 1100), (1660,
    -97,
    8096),
    (6380, 5104, -1247)), 4, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0113 : BasePool := (.leaf ⟨((-7615, 1432, -2876), (-2920,
    1,
    7732), (1340,
    8140, 505)), 4, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0114 : BasePool := (.node gPool6p33_pool33Part0112
    gPool6p33_pool33Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0115 : BasePool := (.node gPool6p33_pool33Part0111
    gPool6p33_pool33Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0116 : BasePool := (.leaf ⟨((3335, -1820, -7340), (-4060,
    6337,
    -3416), (6380, 4984, 1663)), 4, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0117 : BasePool := (.leaf ⟨((435, 2610, -7830), (-7830,
    -2349,
    -1218), (-2610, 7482, 2349)), 0, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0118 : BasePool := (.node gPool6p33_pool33Part0116
    gPool6p33_pool33Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0119 : BasePool := (.leaf ⟨((-5249, -2668, 5800), (6380,
    -2465, 4640), (232, 7424, 3625)), 3, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0120 : BasePool := (.leaf ⟨((7277, -3914, -190), (-3686,
    -6973,
    2470), (-1330, -2090, -7885)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0121 : BasePool := (.node gPool6p33_pool33Part0119
    gPool6p33_pool33Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0122 : BasePool := (.node gPool6p33_pool33Part0118
    gPool6p33_pool33Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0123 : BasePool := (.node gPool6p33_pool33Part0115
    gPool6p33_pool33Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0124 : BasePool := (.node gPool6p33_pool33Part0108
    gPool6p33_pool33Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0125 : BasePool := (.node gPool6p33_pool33Part0093
    gPool6p33_pool33Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0126 : BasePool := (.node gPool6p33_pool33Part0062
    gPool6p33_pool33Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0127 : BasePool := (.leaf ⟨((1485, 7470, -3210), (-7830,
    435, -2610), (-2190, 3510, 7155)), 0, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0128 : BasePool := (.leaf ⟨((4995, 4890, 4410), (-6510,
    2835, 4230), (990, -6030, 5565)), 0, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0129 : BasePool := (.node gPool6p33_pool33Part0127
    gPool6p33_pool33Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0130 : BasePool := (.leaf ⟨((-2815, -5720, 5260), (7160,
    265, 4120), (-3020, 5960, 4865)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0131 : BasePool := (.leaf ⟨((5373,
    4014, 4830), (2190, -7155, 3510), (5886, -1002, -5715)), 0, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0132 : BasePool := (.node gPool6p33_pool33Part0130
    gPool6p33_pool33Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0133 : BasePool := (.node gPool6p33_pool33Part0129
    gPool6p33_pool33Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0134 : BasePool := (.leaf ⟨((-6051, 2682, -4950), (-5418,
    -4749, 4050), (-1530, 6210, 5235)), 0, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0135 : BasePool := (.leaf ⟨((4995, 4890, -4410), (-3114,
    -3123, -6990), (-5802, 5886, -45)), 0, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0136 : BasePool := (.node gPool6p33_pool33Part0134
    gPool6p33_pool33Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0137 : BasePool := (.leaf ⟨((6909, -1062, -4410), (1638,
    -6909, 4230), (-4230, -4410, -5565)), 0, 4, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0138 : BasePool := (.leaf ⟨((6237, -5166, -1650), (-4830,
    -6435, 1890), (-2466, -462, -7875)), 0, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0139 : BasePool := (.node gPool6p33_pool33Part0137
    gPool6p33_pool33Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0140 : BasePool := (.node gPool6p33_pool33Part0136
    gPool6p33_pool33Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0141 : BasePool := (.node gPool6p33_pool33Part0133
    gPool6p33_pool33Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0142 : BasePool := (.leaf ⟨((5085, 5370, 3690), (5670,
    -1341, -5862), (-3210, 6138, -4509)), 0, 6,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0143 : BasePool := (.leaf ⟨((1495, -6040, 5440), (-7832,
    -2551, -680), (2176, -5032, -6185)), 3, 1, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0144 : BasePool := (.node gPool6p33_pool33Part0142
    gPool6p33_pool33Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0145 : BasePool := (.leaf ⟨((7255, 3440, 1960), (3248,
    -7511, 1160), (2264, -248, -7945)), 3, 1, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0146 : BasePool := (.leaf ⟨((-6601, -368, -4960), (-4720,
    -2135, 6440), (-1568, 7976, 1495)), 3, 1, 14,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0147 : BasePool := (.node gPool6p33_pool33Part0145
    gPool6p33_pool33Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0148 : BasePool := (.node gPool6p33_pool33Part0144
    gPool6p33_pool33Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0149 : BasePool := (.leaf ⟨((-2519, 5408, -5720), (-2080,
    5335, 5960), (7592, 3256, -265)),
    3, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0150 : BasePool := (.leaf ⟨((3655, -2260, 7060), (7412,
    991,
    -3520), (116, 7888, 2465)), 3, 1, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0151 : BasePool := (.node gPool6p33_pool33Part0149
    gPool6p33_pool33Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0152 : BasePool := (.leaf ⟨((7735, -2800, -800), (2320,
    4553, 6496), (-1760, -6304, 5047)), 3, 6, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0153 : BasePool := (.leaf ⟨((2695, 5828, -5204), (3740,
    3871, 6272), (6860, -4400, -1375)), 3, 6, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0154 : BasePool := (.node gPool6p33_pool33Part0152
    gPool6p33_pool33Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0155 : BasePool := (.node gPool6p33_pool33Part0151
    gPool6p33_pool33Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0156 : BasePool := (.node gPool6p33_pool33Part0148
    gPool6p33_pool33Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0157 : BasePool := (.node gPool6p33_pool33Part0141
    gPool6p33_pool33Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0158 : BasePool := (.leaf ⟨((-1849, 6268, -5060), (5660,
    4705, 3760), (5732,
    -2624, -5345)), 4, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0159 : BasePool := (.leaf ⟨((6559, 2912, 4100), (3280,
    -7585, 140), (3812, 1516,
    -7175)), 4, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0160 : BasePool := (.node gPool6p33_pool33Part0158
    gPool6p33_pool33Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0161 : BasePool := (.leaf ⟨((2815, 3020, 7160), (7732,
    -1849, -2260), (776, 7468,
    -3455)), 4, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0162 : BasePool := (.leaf ⟨((-71, -2428, -7900), (2180,
    7615, -2360), (7972, -2104, 575)),
    4, 1, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0163 : BasePool := (.node gPool6p33_pool33Part0161
    gPool6p33_pool33Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0164 : BasePool := (.node gPool6p33_pool33Part0160
    gPool6p33_pool33Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0165 : BasePool := (.leaf ⟨((-2465, -2320, -7540),
    (-5632,
    6049, -20), (5524, 5132,
    -3385)), 4, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0166 : BasePool := (.leaf ⟨((4865, 1780, -6440), (-6668,
    1799, -4540), (424, 7868,
    2495)), 4, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0167 : BasePool := (.node gPool6p33_pool33Part0165
    gPool6p33_pool33Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0168 : BasePool := (.leaf ⟨((4409, 388, -6980), (-5860,
    4705, -3440), (3812, 6784,
    2785)), 4, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0169 : BasePool := (.leaf ⟨((185, 3748, -7364), (220,
    7361,
    3752), (8260, -280, 65)), 4,
    6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0170 : BasePool := (.node gPool6p33_pool33Part0168
    gPool6p33_pool33Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0171 : BasePool := (.node gPool6p33_pool33Part0167
    gPool6p33_pool33Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0172 : BasePool := (.node gPool6p33_pool33Part0164
    gPool6p33_pool33Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0173 : BasePool := (.leaf ⟨((-2695, 3244, 7108), (-7660,
    385, -3080), (-1540,
    -7592, 2881)), 4, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0174 : BasePool := (.leaf ⟨((6335, -3140, -4280), (-2180,
    -7615, 2360), (-4840,
    -680, -6665)), 4, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0175 : BasePool := (.node gPool6p33_pool33Part0173
    gPool6p33_pool33Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0176 : BasePool := (.leaf ⟨((-6815, 1856, 4292), (-4640,
    -3625, -5800),
    (580, -7192, 4031)), 4, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0177 : BasePool := (.leaf ⟨((-1537, -116, -8120), (-5684,
    -5887, 1160), (-5800,
    5800, 1015)), 4, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0178 : BasePool := (.node gPool6p33_pool33Part0176
    gPool6p33_pool33Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0179 : BasePool := (.node gPool6p33_pool33Part0175
    gPool6p33_pool33Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0180 : BasePool := (.leaf ⟨((6665, 4280, -2360), (4840,
    -6335, 2180),
    (-680, -3140, -7615)), 2, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0181 : BasePool := (.leaf ⟨((-4995, -6558, 594), (990,
    -1485, -8070), (6510,
    -4806, 1683)), 0, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0182 : BasePool := (.node gPool6p33_pool33Part0180
    gPool6p33_pool33Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0183 : BasePool := (.leaf ⟨((-4365, 1110, 6930), (6990,
    -45,
    4410), (630,
    8190, -915)), 0, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0184 : BasePool := (.leaf ⟨((-385, 7060, -4280), (6380,
    -2465, -4640), (-5240, -3520,
    -5335)), 4, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0185 : BasePool := (.node gPool6p33_pool33Part0183
    gPool6p33_pool33Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0186 : BasePool := (.node gPool6p33_pool33Part0182
    gPool6p33_pool33Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0187 : BasePool := (.node gPool6p33_pool33Part0179
    gPool6p33_pool33Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0188 : BasePool := (.node gPool6p33_pool33Part0172
    gPool6p33_pool33Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0189 : BasePool := (.node gPool6p33_pool33Part0157
    gPool6p33_pool33Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0190 : BasePool := (.leaf ⟨((-4865, -5260, -4120),
    (-3020, -2815, 7160), (-5960, 5720, -265)), 4, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0191 : BasePool := (.leaf ⟨((-5715, -5970, -90),
    (-1134, 963, 8130), (-5862, 5634, -1485)), 0, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0192 : BasePool := (.node gPool6p33_pool33Part0190
    gPool6p33_pool33Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0193 : BasePool := (.leaf ⟨((-3123, -6990,
    -3114), (-5886, 45, 5802), (-4890, 4410, -4995)), 0, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0194 : BasePool := (.leaf ⟨((-2835, -7158,
    -3006), (-7290, 3555, -1590), (2670, 2106, -7533)), 0, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0195 : BasePool := (.node gPool6p33_pool33Part0193
    gPool6p33_pool33Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0196 : BasePool := (.node gPool6p33_pool33Part0192
    gPool6p33_pool33Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0197 : BasePool := (.leaf ⟨((-6435, -1890, -4830), (4830,
    621, -6678), (1890, -8022, 621)), 0, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0198 : BasePool := (.leaf ⟨((-2115, -1758, 7794), (5310,
    5715, 2730), (-5970, 5706, -333)), 0, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0199 : BasePool := (.node gPool6p33_pool33Part0197
    gPool6p33_pool33Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0200 : BasePool := (.leaf ⟨((-6665, -2360, 4280), (-3464,
    -2825, -6952), (3448, -7400, 1289)), 2, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0201 : BasePool := (.leaf ⟨((-3839, 5048, -5300), (5480,
    -1985, -5860), (-4852, -6236, -2425)), 3, 1, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0202 : BasePool := (.node gPool6p33_pool33Part0200
    gPool6p33_pool33Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0203 : BasePool := (.node gPool6p33_pool33Part0199
    gPool6p33_pool33Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0204 : BasePool := (.node gPool6p33_pool33Part0196
    gPool6p33_pool33Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0205 : BasePool := (.leaf ⟨((-1975, -8000, -640), (5312,
    -809, -6280), (6016, -1912, 5335)),
    3, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0206 : BasePool := (.leaf ⟨((-6647, -4504, -1960),
    (-4904,
    5897, 3080), (-280, 3640, -7415)), 4, 4,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0207 : BasePool := (.node gPool6p33_pool33Part0205
    gPool6p33_pool33Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0208 : BasePool := (.leaf ⟨((-6185, -160, 5480), (4640,
    -4553, 5104), (2920, 6896, 3497)), 4, 6,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0209 : BasePool := (.leaf ⟨((-6525, -2610, 4350), (-4698,
    435, -6786), (1914, -7830, -1827)), 0, 3, 14,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0210 : BasePool := (.node gPool6p33_pool33Part0208
    gPool6p33_pool33Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0211 : BasePool := (.node gPool6p33_pool33Part0207
    gPool6p33_pool33Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0212 : BasePool := (.leaf ⟨((-5085, 3210, 5670), (-6510,
    -2205, -4590), (-270, -7290, 3885)),
    0, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0213 : BasePool := (.leaf ⟨((2205, -4590, 6510), (7290,
    3885, 270), (-3210, 5670, 5085)), 0, 0,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0214 : BasePool := (.node gPool6p33_pool33Part0212
    gPool6p33_pool33Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0215 : BasePool := (.leaf ⟨((-6185, -160, 5480), (5120,
    2785, 5860), (-1960, 7780, -1985)), 4,
    0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0216 : BasePool := (.leaf ⟨((-385, -3080, 7660), (-1960,
    -7415, -3080), (8020, -1960, -385)), 4, 0,
    18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0217 : BasePool := (.node gPool6p33_pool33Part0215
    gPool6p33_pool33Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0218 : BasePool := (.node gPool6p33_pool33Part0214
    gPool6p33_pool33Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0219 : BasePool := (.node gPool6p33_pool33Part0211
    gPool6p33_pool33Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0220 : BasePool := (.node gPool6p33_pool33Part0204
    gPool6p33_pool33Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0221 : BasePool := (.leaf ⟨((435, 2610, 7830), (3510,
    -7155,
    2190),
    (7470, 3210, -1485)), 0, 0, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0222 : BasePool := (.leaf ⟨((1375, 4640, 6700), (-7360,
    3625, -1000), (-3500,
    -5800, 4735)), 3, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0223 : BasePool := (.node gPool6p33_pool33Part0221
    gPool6p33_pool33Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0224 : BasePool := (.leaf ⟨((-7585, -2960, 1420), (3280,
    -6985, 2960), (140,
    3280, 7585)), 4, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0225 : BasePool := (.leaf ⟨((-5565, 990, 6030), (-6030,
    -2211, -5202), (990, -7902,
    2211)), 0, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0226 : BasePool := (.node gPool6p33_pool33Part0224
    gPool6p33_pool33Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0227 : BasePool := (.node gPool6p33_pool33Part0223
    gPool6p33_pool33Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0228 : BasePool := (.leaf ⟨((2785, -6320, -4540), (-4192,
    -5281, 4780),
    (-6556, 692, -4985)), 2, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0229 : BasePool := (.leaf ⟨((7225, 1012, 3884), (-1100,
    8191, -88), (-3860,
    -440, 7295)), 2, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0230 : BasePool := (.node gPool6p33_pool33Part0228
    gPool6p33_pool33Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0231 : BasePool := (.leaf ⟨((-2495, -4540, -6440), (1796,
    -6905, 4172),
    (-7672, -140, 3071)), 3, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0232 : BasePool := (.leaf ⟨((7673, 2764, -1340), (-2164,
    7423, 2920), (2180,
    -2360, 7615)), 4, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0233 : BasePool := (.node gPool6p33_pool33Part0231
    gPool6p33_pool33Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0234 : BasePool := (.node gPool6p33_pool33Part0230
    gPool6p33_pool33Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0235 : BasePool := (.node gPool6p33_pool33Part0227
    gPool6p33_pool33Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0236 : BasePool := (.leaf ⟨((-2785, 580, -7760), (-2332,
    7801, 1420), (7424, 2668, -2465)), 4, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0237 : BasePool := (.leaf ⟨((-1375, -3500, 7360), (7732,
    1799,
    2300), (-2576, 7268, 2975)), 4, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0238 : BasePool := (.node gPool6p33_pool33Part0236
    gPool6p33_pool33Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0239 : BasePool := (.leaf ⟨((4025, 3316, 6412), (3860,
    5215,
    -5120), (-6100, 5488, 991)), 4, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0240 : BasePool := (.leaf ⟨((7315, -2090, -3230), (1330,
    7885, -2090),
    (3610, 1330, 7315)), 1, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0241 : BasePool := (.node gPool6p33_pool33Part0239
    gPool6p33_pool33Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0242 : BasePool := (.node gPool6p33_pool33Part0238
    gPool6p33_pool33Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0243 : BasePool := (.leaf ⟨((-6583, 1856, 4640), (1856,
    8033,
    -580), (-4640, 580, -6815)), 1, 1, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0244 : BasePool := (.leaf ⟨((5191, -4988, 4060), (6380,
    3335, -4060),
    (812, 5684, 5945)), 1, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0245 : BasePool := (.node gPool6p33_pool33Part0243
    gPool6p33_pool33Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0246 : BasePool := (.leaf ⟨((7511, -2552, -2320), (-1160,
    -7105, 4060),
    (-3248, -3364, -6815)), 3, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0247 : BasePool := (.leaf ⟨((-1537, 7540, -3016), (7540,
    2465, 2320), (3016,
    -2320, -7337)), 3, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0248 : BasePool := (.node gPool6p33_pool33Part0246
    gPool6p33_pool33Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0249 : BasePool := (.node gPool6p33_pool33Part0245
    gPool6p33_pool33Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0250 : BasePool := (.node gPool6p33_pool33Part0242
    gPool6p33_pool33Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0251 : BasePool := (.node gPool6p33_pool33Part0235
    gPool6p33_pool33Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0252 : BasePool := (.node gPool6p33_pool33Part0220
    gPool6p33_pool33Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0253 : BasePool := (.node gPool6p33_pool33Part0189
    gPool6p33_pool33Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0254 : BasePool := (.node gPool6p33_pool33Part0126
    gPool6p33_pool33Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0255 : BasePool := (.leaf ⟨((-2465, 4640, 6380), (7424,
    3625, 232), (-2668, 5800, -5249)), 4, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0256 : BasePool := (.leaf ⟨((319,
    -8120, -1508), (-7192, -1015, 3944), (-4060, 1160, -7105)), 1, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0257 : BasePool := (.node gPool6p33_pool33Part0255
    gPool6p33_pool33Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0258 : BasePool := (.leaf ⟨((-6707, 874, 4750), (-4826,
    -893, -6650), (-190, -8170, 1235)), 1, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0259 : BasePool := (.leaf ⟨((931,
    -2090, -7942), (7942, -1805, 1406), (-2090, -7790, 1805)), 2, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0260 : BasePool := (.node gPool6p33_pool33Part0258
    gPool6p33_pool33Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0261 : BasePool := (.node gPool6p33_pool33Part0257
    gPool6p33_pool33Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0262 : BasePool := (.leaf ⟨((-893, 6650, 4826), (8170,
    1235,
    -190), (-874, 4750, -6707)), 4, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0263 : BasePool := (.leaf ⟨((-6707, 190, 4826), (-4750,
    1235, -6650), (-874, -8170, -893)), 2, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0264 : BasePool := (.node gPool6p33_pool33Part0262
    gPool6p33_pool33Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0265 : BasePool := (.leaf ⟨((-3059, -3838, -6650),
    (-1330,
    7315, -3610), (7562, -266, -3325)), 3, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0266 : BasePool := (.leaf ⟨((6061, -4598, -3230), (5510,
    5795, 2090), (1102, -3686, 7315)), 1, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0267 : BasePool := (.node gPool6p33_pool33Part0265
    gPool6p33_pool33Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0268 : BasePool := (.node gPool6p33_pool33Part0264
    gPool6p33_pool33Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0269 : BasePool := (.node gPool6p33_pool33Part0261
    gPool6p33_pool33Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0270 : BasePool := (.leaf ⟨((-3745, 7340, 640), (340,
    -545,
    8240), (7360, 3760, -55)), 2, 0, 11,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0271 : BasePool := (.leaf ⟨((2785, 6940, -3520), (7580,
    -3265, -440), (-1760, -3080, -7465)), 2, 0, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0272 : BasePool := (.node gPool6p33_pool33Part0270
    gPool6p33_pool33Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0273 : BasePool := (.leaf ⟨((-6815, 2960, -3620), (2320,
    -3415, -7160), (-4060, -6920, 1985)), 3, 0,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0274 : BasePool := (.leaf ⟨((-1015, -1160, -8120),
    (-5080,
    -6335, 1540), (-6440, 5180, 65)), 4, 0, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0275 : BasePool := (.node gPool6p33_pool33Part0273
    gPool6p33_pool33Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0276 : BasePool := (.node gPool6p33_pool33Part0272
    gPool6p33_pool33Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0277 : BasePool := (.leaf ⟨((-7585, 2960, 1420), (-3280,
    -6985, -2960), (140, -3280, 7585)),
    2, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0278 : BasePool := (.leaf ⟨((-5945, 4060, -4060), (5740,
    4345, -4060), (140, -5740, -5945)), 2, 0,
    11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0279 : BasePool := (.node gPool6p33_pool33Part0277
    gPool6p33_pool33Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0280 : BasePool := (.leaf ⟨((575, 7640, 3100), (2360,
    2825,
    -7400), (-7900, 1400, -1985)), 2, 0,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0281 : BasePool := (.leaf ⟨((-5345, 6160, 1340), (-3760,
    -1705, -7160), (-5060, -5240, 3905)), 2, 0, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0282 : BasePool := (.node gPool6p33_pool33Part0280
    gPool6p33_pool33Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0283 : BasePool := (.node gPool6p33_pool33Part0279
    gPool6p33_pool33Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0284 : BasePool := (.node gPool6p33_pool33Part0276
    gPool6p33_pool33Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0285 : BasePool := (.node gPool6p33_pool33Part0269
    gPool6p33_pool33Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0286 : BasePool := (.leaf ⟨((-7415, 1960, 3080), (3080,
    -385, 7660), (1960,
    8020, -385)), 2, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0287 : BasePool := (.leaf ⟨((1985, -7160, 3620), (-6920,
    -3415, -2960), (4060,
    -2320, -6815)), 3, 0, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0288 : BasePool := (.node gPool6p33_pool33Part0286
    gPool6p33_pool33Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0289 : BasePool := (.leaf ⟨((4535, -4640, 5120), (-6880,
    -2465, 3860),
    (-640, -6380, -5215)), 3, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0290 : BasePool := (.leaf ⟨((6215, -860, -5380), (-1420,
    -8135, -340),
    (-5260, 1180, -6265)), 3, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0291 : BasePool := (.node gPool6p33_pool33Part0289
    gPool6p33_pool33Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0292 : BasePool := (.node gPool6p33_pool33Part0288
    gPool6p33_pool33Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0293 : BasePool := (.leaf ⟨((-2135, 6440, 4720), (-5080,
    -4865, 4340), (6160, -1780, 5215)), 3, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0294 : BasePool := (.leaf ⟨((6265, -5380, -340), (5260,
    6215,
    -1420), (1180, 860, 8135)), 4, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0295 : BasePool := (.node gPool6p33_pool33Part0293
    gPool6p33_pool33Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0296 : BasePool := (.leaf ⟨((-7415, 3080, -1960), (1960,
    -385,
    -8020), (-3080, -7660, -385)), 4, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0297 : BasePool := (.leaf ⟨((-1865, -7280, -3440), (3760,
    2335,
    -6980), (7120, -3140, 2785)), 1, 0, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0298 : BasePool := (.node gPool6p33_pool33Part0296
    gPool6p33_pool33Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0299 : BasePool := (.node gPool6p33_pool33Part0295
    gPool6p33_pool33Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0300 : BasePool := (.node gPool6p33_pool33Part0292
    gPool6p33_pool33Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0301 : BasePool := (.leaf ⟨((-4025, 6100,
    -3860), (6500, 4985, 1100), (3140, -2500, -7225)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0302 : BasePool := (.leaf ⟨((2785, -5120, 5860),
    (-160, 6185, 5480), (-7780, -1960, 1985)), 1, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0303 : BasePool := (.node gPool6p33_pool33Part0301
    gPool6p33_pool33Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0304 : BasePool := (.leaf ⟨((4735, -6740, -680),
    (-4820, -3935, 5440), (-4760, -2720, -6185)), 1, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0305 : BasePool := (.leaf ⟨((6815, -4060, -2320),
    (-3620, -1985, -7160), (2960, 6920, -3415)), 1, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0306 : BasePool := (.node gPool6p33_pool33Part0304
    gPool6p33_pool33Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0307 : BasePool := (.node gPool6p33_pool33Part0303
    gPool6p33_pool33Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0308 : BasePool := (.leaf ⟨((4985,
    -6100, -2500), (-6500, -4025, -3140), (1100, 3860, -7225)), 1, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0309 : BasePool := (.leaf ⟨((-1015,
    8120, -1160), (-6440, -65, 5180), (5080, 1540, 6335)), 2, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0310 : BasePool := (.node gPool6p33_pool33Part0308
    gPool6p33_pool33Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0311 : BasePool := (.leaf ⟨((2785,
    -6940, 3520), (-7580, -3265, -440), (1760, -3080, -7465)), 3, 0, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0312 : BasePool := (.leaf ⟨((-2335,
    -7280, 3140), (-3760, -1865, -7120), (6980, -3440, -2785)), 3, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0313 : BasePool := (.node gPool6p33_pool33Part0311
    gPool6p33_pool33Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0314 : BasePool := (.node gPool6p33_pool33Part0310
    gPool6p33_pool33Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0315 : BasePool := (.node gPool6p33_pool33Part0307
    gPool6p33_pool33Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0316 : BasePool := (.node gPool6p33_pool33Part0300
    gPool6p33_pool33Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0317 : BasePool := (.node gPool6p33_pool33Part0285
    gPool6p33_pool33Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0318 : BasePool := (.leaf ⟨((-1015, -8120, 1160), (6440,
    -65, 5180), (-5080, 1540, 6335)),
    3, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0319 : BasePool := (.leaf ⟨((-5975, 2360, 5200), (-3640,
    4225, -6100), (-4400, -6700, -2015)), 3,
    0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0320 : BasePool := (.node gPool6p33_pool33Part0318
    gPool6p33_pool33Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0321 : BasePool := (.leaf ⟨((5855, -4460, -3760), (-5740,
    -3455, -4840), (1040, 6040,
    -5545)), 3, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0322 : BasePool := (.leaf ⟨((-1735, 580, 8060), (-7340,
    3335, -1820), (-3380, -7540,
    -185)), 3, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0323 : BasePool := (.node gPool6p33_pool33Part0321
    gPool6p33_pool33Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0324 : BasePool := (.node gPool6p33_pool33Part0320
    gPool6p33_pool33Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0325 : BasePool := (.leaf ⟨((3455, -4460, -6040), (5740,
    5855, -1040),
    (4840, -3760, 5545)), 3, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0326 : BasePool := (.leaf ⟨((5215, -4720, 4340), (-6160,
    -2135, 5080),
    (-1780, -6440, -4865)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0327 : BasePool := (.node gPool6p33_pool33Part0325
    gPool6p33_pool33Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0328 : BasePool := (.leaf ⟨((-1375, 8140, 400), (6860,
    1375,
    -4400), (-4400, -400, -6985)), 4, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0329 : BasePool := (.leaf ⟨((-4563, -6534, 2190), (-3270,
    4365,
    6210), (-6066, 2562, -4995)), 0, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0330 : BasePool := (.node gPool6p33_pool33Part0328
    gPool6p33_pool33Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0331 : BasePool := (.node gPool6p33_pool33Part0327
    gPool6p33_pool33Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0332 : BasePool := (.node gPool6p33_pool33Part0324
    gPool6p33_pool33Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0333 : BasePool := (.leaf ⟨((-531, 6642,
    -4890), (3858, -4131, -6030), (-7290, -2670, -2835)), 0, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0334 : BasePool := (.leaf ⟨((-5619, -4158,
    -4410), (4158, 1731, -6930), (4410, -6930, 915)), 0, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0335 : BasePool := (.node gPool6p33_pool33Part0333
    gPool6p33_pool33Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0336 : BasePool := (.leaf ⟨((-6045, 4410,
    -3510), (3114, -1677, -7470), (-4698, -6786, -435)), 0, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0337 : BasePool := (.leaf ⟨((5085, -2610,
    -5970), (6510, 2349, 4518), (270, -7482, 3501)), 0, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0338 : BasePool := (.node gPool6p33_pool33Part0336
    gPool6p33_pool33Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0339 : BasePool := (.node gPool6p33_pool33Part0335
    gPool6p33_pool33Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0340 : BasePool := (.leaf ⟨((3455,
    7160, -2260), (6440, -4105, -3160), (-3860, -440, -7295)), 1, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0341 : BasePool := (.leaf ⟨((2345, 7040,
    -3640), (7840, -1505, 2140), (1160, -4060, -7105)), 1, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0342 : BasePool := (.node gPool6p33_pool33Part0340
    gPool6p33_pool33Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0343 : BasePool := (.leaf ⟨((4105,
    -7160, -440), (-6440, -3455, -3860), (3160, 2260, -7295)), 1, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0344 : BasePool := (.leaf ⟨((-3385,
    -7420, 1340), (7540, -3335, 580), (20, 1460, 8135)), 1, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0345 : BasePool := (.node gPool6p33_pool33Part0343
    gPool6p33_pool33Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0346 : BasePool := (.node gPool6p33_pool33Part0342
    gPool6p33_pool33Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0347 : BasePool := (.node gPool6p33_pool33Part0339
    gPool6p33_pool33Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0348 : BasePool := (.node gPool6p33_pool33Part0332
    gPool6p33_pool33Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0349 : BasePool := (.leaf ⟨((2465, 6380, 4640), (-7060,
    -385, 4280), (3520, -5240, 5335)), 1, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0350 : BasePool := (.leaf ⟨((-1985, -6920, 4060), (7160,
    -3415, -2320), (3620, 2960, 6815)), 1, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0351 : BasePool := (.node gPool6p33_pool33Part0349
    gPool6p33_pool33Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0352 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (3860,
    5215, 5120), (6880, -640, -4535)), 3, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0353 : BasePool := (.leaf ⟨((2973, -7686, 630), (630,
    915,
    8190), (-7686, -2898, 915)), 0, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0354 : BasePool := (.node gPool6p33_pool33Part0352
    gPool6p33_pool33Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0355 : BasePool := (.node gPool6p33_pool33Part0351
    gPool6p33_pool33Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0356 : BasePool := (.leaf ⟨((5373, -5886, -2190), (-4830,
    -5715, 3510), (-4014, -1002, -7155)), 0, 1, 8,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0357 : BasePool := (.leaf ⟨((-621, 8022, -1890), (6678,
    -621, -4830), (-4830, -1890, -6435)), 0, 1, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0358 : BasePool := (.node gPool6p33_pool33Part0356
    gPool6p33_pool33Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0359 : BasePool := (.leaf ⟨((-6531, 3042, -4050), (-5058,
    -4269, 4950), (-270, 6390, 5235)), 0, 1,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0360 : BasePool := (.leaf ⟨((-3501, 4182, 6210), (-2682,
    -7101, 3270), (6990, -630, 4365)), 0, 1, 19,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0361 : BasePool := (.node gPool6p33_pool33Part0359
    gPool6p33_pool33Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0362 : BasePool := (.node gPool6p33_pool33Part0358
    gPool6p33_pool33Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0363 : BasePool := (.node gPool6p33_pool33Part0355
    gPool6p33_pool33Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0364 : BasePool := (.leaf ⟨((-5235, 6210, -1530), (-3618,
    -1245, 7326), (5274, 5310,
    3507)), 0, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0365 : BasePool := (.leaf ⟨((-2835, 6510, -4230), (7758,
    2205, -1806), (-294, -4590,
    -6867)), 0, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0366 : BasePool := (.node gPool6p33_pool33Part0364
    gPool6p33_pool33Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0367 : BasePool := (.leaf ⟨((6003, 630, -5646), (-5046,
    4365, -4878), (2610,
    6990, 3555)), 0, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0368 : BasePool := (.leaf ⟨((-1683, 8070, -594), (4806,
    1485, 6558), (6510, 990,
    -4995)), 0, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0369 : BasePool := (.node gPool6p33_pool33Part0367
    gPool6p33_pool33Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0370 : BasePool := (.node gPool6p33_pool33Part0366
    gPool6p33_pool33Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0371 : BasePool := (.leaf ⟨((819, -4050, -7158), (8130,
    1485, 90), (1242,
    -7050, 4131)), 0, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0372 : BasePool := (.leaf ⟨((-435, 3510, 7470), (4698,
    -6045, 3114), (6786, 4410,
    -1677)), 0, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0373 : BasePool := (.node gPool6p33_pool33Part0371
    gPool6p33_pool33Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0374 : BasePool := (.leaf ⟨((-3699, -7290, -1218), (1590,
    -2115, 7830), (-7218,
    3270, 2349)), 0, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0375 : BasePool := (.leaf ⟨((4509, 3210, 6138), (3690,
    5085,
    -5370), (-5862, 5670,
    1341)), 0, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0376 : BasePool := (.node gPool6p33_pool33Part0374
    gPool6p33_pool33Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0377 : BasePool := (.node gPool6p33_pool33Part0373
    gPool6p33_pool33Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0378 : BasePool := (.node gPool6p33_pool33Part0370
    gPool6p33_pool33Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0379 : BasePool := (.node gPool6p33_pool33Part0363
    gPool6p33_pool33Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0380 : BasePool := (.node gPool6p33_pool33Part0348
    gPool6p33_pool33Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0381 : BasePool := (.node gPool6p33_pool33Part0317
    gPool6p33_pool33Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0382 : BasePool := (.leaf ⟨((2547, -7470,
    2454), (2946, -1485, -7578), (7290, 3210, 2205)), 0, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0383 : BasePool := (.leaf ⟨((-3501, -7482, 270),
    (-4518, 2349, 6510), (-5970, 2610, -5085)), 0, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0384 : BasePool := (.node gPool6p33_pool33Part0382
    gPool6p33_pool33Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0385 : BasePool := (.leaf ⟨((7293, -1674, 3510),
    (-3510, -6045, 4410), (1674, -5382, -6045)), 0, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0386 : BasePool := (.leaf ⟨((-7101, 1218, 4050),
    (3618, -2349, 7050), (2190, 7830, 1485)), 0, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0387 : BasePool := (.node gPool6p33_pool33Part0385
    gPool6p33_pool33Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0388 : BasePool := (.node gPool6p33_pool33Part0384
    gPool6p33_pool33Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0389 : BasePool := (.leaf ⟨((-6003,
    -5046, -2610), (-630, 4365, -6990), (5646, -4878, -3555)), 0, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0390 : BasePool := (.leaf ⟨((5085,
    -6342, -1494), (-3690, -4365, 5970), (-5370, -3006, -5517)), 0, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0391 : BasePool := (.node gPool6p33_pool33Part0389
    gPool6p33_pool33Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0392 : BasePool := (.leaf ⟨((-7875, 2238, -1134), (1890,
    2835, -7530), (-1650, -7434, -3213)), 0, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0393 : BasePool := (.leaf ⟨((2785, 6940, 3520), (7580,
    -3265, 440), (1760, 3080, -7465)), 1, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0394 : BasePool := (.node gPool6p33_pool33Part0392
    gPool6p33_pool33Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0395 : BasePool := (.node gPool6p33_pool33Part0391
    gPool6p33_pool33Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0396 : BasePool := (.node gPool6p33_pool33Part0388
    gPool6p33_pool33Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0397 : BasePool := (.leaf ⟨((-8135, 340, 1420), (-1180,
    -6265, -5260), (860, -5380, 6215)), 1, 0,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0398 : BasePool := (.leaf ⟨((2925, 4350, 6390), (5454,
    -6003, 1590), (5478, 3654, -4995)), 0, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0399 : BasePool := (.node gPool6p33_pool33Part0397
    gPool6p33_pool33Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0400 : BasePool := (.leaf ⟨((-4077, 5214, -4950), (6930,
    4365, -1110), (1914, -4698, -6525)), 0, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0401 : BasePool := (.leaf ⟨((-6093, 4026, -3870), (4410,
    -45, -6990), (-3426, -7218, -2115)), 0, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0402 : BasePool := (.node gPool6p33_pool33Part0400
    gPool6p33_pool33Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0403 : BasePool := (.node gPool6p33_pool33Part0399
    gPool6p33_pool33Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0404 : BasePool := (.leaf ⟨((6531, -2142, -4590), (2142,
    -5619, 5670), (-4590, -5670, -3885)), 0,
    1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0405 : BasePool := (.leaf ⟨((-819, 7758, 2730), (6942,
    -819,
    4410), (4410, 2730, -6435)), 0, 1, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0406 : BasePool := (.node gPool6p33_pool33Part0404
    gPool6p33_pool33Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0407 : BasePool := (.leaf ⟨((-4077, 1914, 6930), (4950,
    6525, 1110), (-5214, 4698, -4365)), 0, 1,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0408 : BasePool := (.leaf ⟨((6579, -3378, 3690), (-4878,
    -2979, 5970), (-1110, -6930, -4365)), 0, 1, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0409 : BasePool := (.node gPool6p33_pool33Part0407
    gPool6p33_pool33Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0410 : BasePool := (.node gPool6p33_pool33Part0406
    gPool6p33_pool33Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0411 : BasePool := (.node gPool6p33_pool33Part0403
    gPool6p33_pool33Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0412 : BasePool := (.node gPool6p33_pool33Part0396
    gPool6p33_pool33Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0413 : BasePool := (.leaf ⟨((-4077, 4950, 5214), (-1914,
    -6525, 4698),
    (6930, 1110, 4365)), 0, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0414 : BasePool := (.leaf ⟨((-3501, -5970, -4518), (-270,
    5085, -6510), (7482,
    -2610, -2349)), 0, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0415 : BasePool := (.node gPool6p33_pool33Part0413
    gPool6p33_pool33Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0416 : BasePool := (.leaf ⟨((1725, 6390, -4950), (-6678,
    -1725, -4554),
    (-4554, 4950, 4803)), 0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0417 : BasePool := (.leaf ⟨((-3507, 4230, 6174), (2826,
    -5565, 5418), (6930,
    4410, 915)), 0, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0418 : BasePool := (.node gPool6p33_pool33Part0416
    gPool6p33_pool33Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0419 : BasePool := (.node gPool6p33_pool33Part0415
    gPool6p33_pool33Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0420 : BasePool := (.leaf ⟨((1725, -6390, -4950), (6678,
    -1725,
    4554), (-4554, -4950, 4803)), 0, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0421 : BasePool := (.leaf ⟨((-2547, -7290, 2946), (2454,
    2205,
    7578), (-7470, 3210, 1485)), 0, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0422 : BasePool := (.node gPool6p33_pool33Part0420
    gPool6p33_pool33Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0423 : BasePool := (.leaf ⟨((-2115, -6990, 3870), (7218,
    45,
    4026), (-3426, 4410, 6093)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0424 : BasePool := (.leaf ⟨((2835, -4890, -6030), (-522,
    -6525, 5046),
    (-7746, -1350, -2547)), 0, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0425 : BasePool := (.node gPool6p33_pool33Part0423
    gPool6p33_pool33Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0426 : BasePool := (.node gPool6p33_pool33Part0422
    gPool6p33_pool33Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0427 : BasePool := (.node gPool6p33_pool33Part0419
    gPool6p33_pool33Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0428 : BasePool := (.leaf ⟨((-3891, -7290, -162),
    (7290, -3885, -270), (162, -270, 8259)), 0, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0429 : BasePool := (.leaf ⟨((6435, -1890, -4830), (-462,
    -7875, 2466), (-5166, -1650, -6237)), 0, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0430 : BasePool := (.node gPool6p33_pool33Part0428
    gPool6p33_pool33Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0431 : BasePool := (.leaf ⟨((1725, -6390, 4950),
    (6678, -1725, -4554), (4554, 4950, 4803)), 0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0432 : BasePool := (.leaf ⟨((-8109, 1530, 462), (1590,
    7965, 1530), (-162, 1590, -8109)), 0, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0433 : BasePool := (.node gPool6p33_pool33Part0431
    gPool6p33_pool33Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0434 : BasePool := (.node gPool6p33_pool33Part0430
    gPool6p33_pool33Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0435 : BasePool := (.leaf ⟨((-1485, 90, 8130),
    (5862, -5715, 1134), (5634, 5970, 963)), 0, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0436 : BasePool := (.leaf ⟨((-1917, 5106, 6210), (6210,
    4995, -2190), (-5106, 4158, -4995)), 0, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0437 : BasePool := (.node gPool6p33_pool33Part0435
    gPool6p33_pool33Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0438 : BasePool := (.leaf ⟨((-8205, 990, -90), (846,
    7347, 3690), (522, 3654, -7395)), 0, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0439 : BasePool := (.leaf ⟨((-2925, 6786, -3702), (-4350,
    1827,
    6786), (6390, 4350, 2925)), 0, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0440 : BasePool := (.node gPool6p33_pool33Part0438
    gPool6p33_pool33Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0441 : BasePool := (.node gPool6p33_pool33Part0437
    gPool6p33_pool33Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0442 : BasePool := (.node gPool6p33_pool33Part0434
    gPool6p33_pool33Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0443 : BasePool := (.node gPool6p33_pool33Part0427
    gPool6p33_pool33Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0444 : BasePool := (.node gPool6p33_pool33Part0412
    gPool6p33_pool33Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0445 : BasePool := (.leaf ⟨((-2835, 7746, -522), (6030,
    2547, 5046), (4890, 1350, -6525)), 0, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0446 : BasePool := (.leaf ⟨((-5565, 6066, 738), (6030,
    5613,
    -666), (-990, 90, -8205)), 0, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0447 : BasePool := (.node gPool6p33_pool33Part0445
    gPool6p33_pool33Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0448 : BasePool := (.leaf ⟨((915, -4410, -6930), (4410,
    -5619, 4158), (-6930, -4158, 1731)), 0, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0449 : BasePool := (.leaf ⟨((915, 4410, 6930), (-4410,
    -5619, 4158), (6930, -4158, 1731)), 0, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0450 : BasePool := (.node gPool6p33_pool33Part0448
    gPool6p33_pool33Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0451 : BasePool := (.node gPool6p33_pool33Part0447
    gPool6p33_pool33Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0452 : BasePool := (.leaf ⟨((6525, -3858, -3294), (2610,
    7155, -3210), (4350, 1494, 6867)), 0, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0453 : BasePool := (.leaf ⟨((-7725, 666, 2862), (-2250,
    3837, -6966), (-1890, -7290, -3405)), 0, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0454 : BasePool := (.node gPool6p33_pool33Part0452
    gPool6p33_pool33Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0455 : BasePool := (.leaf ⟨((8109, 162, -1590), (-462,
    8109,
    -1530), (1530, 1590, 7965)), 0, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0456 : BasePool := (.leaf ⟨((-1683, -8070, 594), (-4806,
    1485, 6558), (-6510, 990, -4995)), 0, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0457 : BasePool := (.node gPool6p33_pool33Part0455
    gPool6p33_pool33Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0458 : BasePool := (.node gPool6p33_pool33Part0454
    gPool6p33_pool33Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0459 : BasePool := (.node gPool6p33_pool33Part0451
    gPool6p33_pool33Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0460 : BasePool := (.leaf ⟨((8109, -1590, -162), (1530,
    7965, -1590), (462, 1530, 8109)), 0,
    3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0461 : BasePool := (.leaf ⟨((-621, -1890, -8022), (-4830,
    -6435, 1890), (-6678, 4830, -621)), 0, 3,
    14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0462 : BasePool := (.node gPool6p33_pool33Part0460
    gPool6p33_pool33Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0463 : BasePool := (.leaf ⟨((7293, -3510, -1674), (-1674,
    -6045, 5382), (-3510, -4410, -6045)),
    0, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0464 : BasePool := (.leaf ⟨((-435, -3510, -7470), (-4698,
    -6045, 3114), (-6786, 4410, -1677)), 0,
    3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0465 : BasePool := (.node gPool6p33_pool33Part0463
    gPool6p33_pool33Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0466 : BasePool := (.node gPool6p33_pool33Part0462
    gPool6p33_pool33Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0467 : BasePool := (.leaf ⟨((2973, 7686, -630), (-630,
    915,
    8190), (7686, -2898,
    915)), 0, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0468 : BasePool := (.leaf ⟨((-2211, -7902, 990), (-5202,
    2211, 6030), (-6030, 990, -5565)),
    0, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0469 : BasePool := (.node gPool6p33_pool33Part0467
    gPool6p33_pool33Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0470 : BasePool := (.leaf ⟨((4183, -3056, -6440), (4144,
    -5033, 5080), (-5800, -5800,
    -1015)), 1, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0471 : BasePool := (.leaf ⟨((-1799, 5668, 5740), (-8060,
    -1505, -1040), (332, -5824,
    5855)), 1, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0472 : BasePool := (.node gPool6p33_pool33Part0470
    gPool6p33_pool33Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0473 : BasePool := (.node gPool6p33_pool33Part0469
    gPool6p33_pool33Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0474 : BasePool := (.node gPool6p33_pool33Part0466
    gPool6p33_pool33Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0475 : BasePool := (.node gPool6p33_pool33Part0459
    gPool6p33_pool33Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0476 : BasePool := (.leaf ⟨((-5191, 812, 6380), (500,
    8225,
    -640), (-6412, -16, -5215)), 1, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0477 : BasePool := (.leaf ⟨((1145, -6940, 4340), (5572,
    3871, 4720),
    (-5996, 2272, 5215)), 1, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0478 : BasePool := (.node gPool6p33_pool33Part0476
    gPool6p33_pool33Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0479 : BasePool := (.leaf ⟨((-2335, -6880, -3940),
    (-5648,
    -1439,
    5860), (-5564, 4348, -4295)), 1, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0480 : BasePool := (.leaf ⟨((-6919, 2708, 3620), (1420,
    7585, -2960),
    (-4292, -1856, -6815)), 1, 1, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0481 : BasePool := (.node gPool6p33_pool33Part0479
    gPool6p33_pool33Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0482 : BasePool := (.node gPool6p33_pool33Part0478
    gPool6p33_pool33Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0483 : BasePool := (.leaf ⟨((-7777, 2564, -1120), (-1564,
    -6727, -4540), (-2320, -4060, 6815)), 1, 1, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0484 : BasePool := (.leaf ⟨((1889, -3748, -7120), (-2500,
    -7225, 3140), (-7648, 1436, -2785)), 1, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0485 : BasePool := (.node gPool6p33_pool33Part0483
    gPool6p33_pool33Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0486 : BasePool := (.leaf ⟨((7265, -1180, -3760),
    (-2428, 4871, -6220), (3104, 6572, 3935)), 1, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0487 : BasePool := (.leaf ⟨((7351, -3632, -1040),
    (-3760, -7255, -1240), (-368, 1576, -8105)), 1, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0488 : BasePool := (.node gPool6p33_pool33Part0486
    gPool6p33_pool33Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0489 : BasePool := (.node gPool6p33_pool33Part0485
    gPool6p33_pool33Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0490 : BasePool := (.node gPool6p33_pool33Part0482
    gPool6p33_pool33Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0491 : BasePool := (.leaf ⟨((3847, 3196, 6580), (3196,
    5953,
    -4760), (-6580, 4760, 1535)), 1, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0492 : BasePool := (.leaf ⟨((6497, -5104, -220), (-704,
    -1247, 8140), (-5060, -6380, -1415)), 1, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0493 : BasePool := (.node gPool6p33_pool33Part0491
    gPool6p33_pool33Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0494 : BasePool := (.leaf ⟨((-6905, 2260, 3940), (-2612,
    -7841, -80), (3716, -1312, 7265)), 1, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0495 : BasePool := (.leaf ⟨((6199, -3968, 3760), (-3200,
    1975, 7360), (-4432, -6976, -55)), 1, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0496 : BasePool := (.node gPool6p33_pool33Part0494
    gPool6p33_pool33Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0497 : BasePool := (.node gPool6p33_pool33Part0493
    gPool6p33_pool33Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0498 : BasePool := (.leaf ⟨((-65, -8120, 1540), (-8008,
    -319, -2020), (2044, -1508, -7865)), 1, 1, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0499 : BasePool := (.leaf ⟨((3647, -5404, -5080), (7004,
    647, 4340), (-2440, -6220, 4865)), 1, 1, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0500 : BasePool := (.node gPool6p33_pool33Part0498
    gPool6p33_pool33Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0501 : BasePool := (.leaf ⟨((185, -8140, -1420), (6476,
    1025, -5032), (5132, -1000, 6401)), 1, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0502 : BasePool := (.leaf ⟨((6881, -4540, -592), (4508,
    6905, -556), (800, 140, 8225)), 1, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0503 : BasePool := (.node gPool6p33_pool33Part0501
    gPool6p33_pool33Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0504 : BasePool := (.node gPool6p33_pool33Part0500
    gPool6p33_pool33Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0505 : BasePool := (.node gPool6p33_pool33Part0497
    gPool6p33_pool33Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0506 : BasePool := (.node gPool6p33_pool33Part0490
    gPool6p33_pool33Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0507 : BasePool := (.node gPool6p33_pool33Part0475
    gPool6p33_pool33Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0508 : BasePool := (.node gPool6p33_pool33Part0444
    gPool6p33_pool33Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0509 : BasePool := (.node gPool6p33_pool33Part0381
    gPool6p33_pool33Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p33_pool33Part0510 : BasePool := (.node gPool6p33_pool33Part0254
    gPool6p33_pool33Part0509)

/-- Generated certificate root. -/
noncomputable def pool33 : BasePool := gPool6p33_pool33Part0510

theorem pool33_ok : poolValid 19 29 dirs19 dirs29 pool33 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
