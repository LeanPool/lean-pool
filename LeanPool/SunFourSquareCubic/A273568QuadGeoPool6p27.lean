/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p27 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool27` for the quad geo pool6p27 case. -/
noncomputable abbrev gPool6p27_pool27_part_0000 : BasePool := (.leaf ⟨((-5191, 4988, -4060), (5180,
    6335, 1160), (3812, -1816, -7105)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0001 : BasePool := (.leaf ⟨((3647, 7004, -2440), (5404,
    -647,
    6220), (5080, -4340, -4865)), 1, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0002 : BasePool := (.node gPool6p27_pool27_part_0000
    gPool6p27_pool27_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0003 : BasePool := (.leaf ⟨((5033, 3056, -5800), (4144,
    4183, 5800), (5080, -6440, 1015)), 1, 4, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0004 : BasePool := (.leaf ⟨((3385, 7420, -1340), (-4540,
    833,
    -6856), (-6020, 3544, 4417)), 1, 5, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0005 : BasePool := (.node gPool6p27_pool27_part_0003
    gPool6p27_pool27_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0006 : BasePool := (.node gPool6p27_pool27_part_0002
    gPool6p27_pool27_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0007 : BasePool := (.leaf ⟨((505, -596, -8228),
    (8140, 1375, 400), (1340, -8128, 671)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0008 : BasePool := (.leaf ⟨((385, 8248, 364), (-4280,
    511,
    -7052), (-7060, 140, 4295)), 1, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0009 : BasePool := (.node gPool6p27_pool27_part_0007
    gPool6p27_pool27_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0010 : BasePool := (.leaf ⟨((575, 2852, 7736), (-3100,
    -7111,
    2852), (7640, -3100, 575)), 1, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0011 : BasePool := (.leaf ⟨((-2615, 4768, -6224), (-6880,
    1751, 4232),
    (3760, 6520, 3415)), 1, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0012 : BasePool := (.node gPool6p27_pool27_part_0010
    gPool6p27_pool27_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0013 : BasePool := (.node gPool6p27_pool27_part_0009
    gPool6p27_pool27_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0014 : BasePool := (.node gPool6p27_pool27_part_0006
    gPool6p27_pool27_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0015 : BasePool := (.leaf ⟨((-4025, -6100, 3860),
    (1388, -4991, -6440), (7084, -2488, 3455)), 4, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0016 : BasePool := (.leaf ⟨((5281, -1792, -6100),
    (-2800, -7775, -140), (-5708, 2156, -5575)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0017 : BasePool := (.node gPool6p27_pool27_part_0015
    gPool6p27_pool27_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0018 : BasePool := (.leaf ⟨((4417, -2044,
    6680), (3644, 7417, -140), (-5960, 3020, 4865)), 4, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0019 : BasePool := (.leaf ⟨((-4105, -440, -7160),
    (7048, 1289, -4120), (1336, -8152, -265)), 4, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0020 : BasePool := (.node gPool6p27_pool27_part_0018
    gPool6p27_pool27_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0021 : BasePool := (.node gPool6p27_pool27_part_0017
    gPool6p27_pool27_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0022 : BasePool := (.leaf ⟨((-1415,
    -220, -8140), (4708, 6719, -1000), (6644, -4808, -1025)), 4, 1, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0023 : BasePool := (.leaf ⟨((3319, 1592,
    7400), (2360, -7895, 640), (7192, 1856, -3625)), 4, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0024 : BasePool := (.node gPool6p27_pool27_part_0022
    gPool6p27_pool27_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0025 : BasePool := (.leaf ⟨((3647, -7004,
    2440), (-5404, -647, 6220), (-5080, -4340, -4865)), 4, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0026 : BasePool := (.leaf ⟨((-3455, 4460,
    -6040), (7316, 505, -3812), (-1688, -6940, -4159)), 4, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0027 : BasePool := (.node gPool6p27_pool27_part_0025
    gPool6p27_pool27_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0028 : BasePool := (.node gPool6p27_pool27_part_0024
    gPool6p27_pool27_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0029 : BasePool := (.node gPool6p27_pool27_part_0021
    gPool6p27_pool27_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0030 : BasePool := (.node gPool6p27_pool27_part_0014
    gPool6p27_pool27_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0031 : BasePool := (.leaf ⟨((-263, -8260, 116), (1540,
    65,
    8120), (-8116, 280, 1537)), 4, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0032 : BasePool := (.leaf ⟨((4729, -3100, -6028), (-6628,
    -575, -4904), (1420, 7640, -2815)), 4, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0033 : BasePool := (.node gPool6p27_pool27_part_0031
    gPool6p27_pool27_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0034 : BasePool := (.leaf ⟨((5303, -6320, 496), (-3760,
    -2615, 6880), (-5104, -4640, -4553)), 4, 3, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0035 : BasePool := (.leaf ⟨((1081, 6980, 4292), (-7708,
    2335, -1856), (-2780, -3760, 6815)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0036 : BasePool := (.node gPool6p27_pool27_part_0034
    gPool6p27_pool27_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0037 : BasePool := (.node gPool6p27_pool27_part_0033
    gPool6p27_pool27_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0038 : BasePool := (.leaf ⟨((4831, 4460, -5008), (-5708,
    -505, -5956), (-3520, 6940, 2785)), 4, 3,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0039 : BasePool := (.leaf ⟨((-2345, -7840, 1160), (-7136,
    2615, 3248), (-3448, -80, -7511)), 4, 3, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0040 : BasePool := (.node gPool6p27_pool27_part_0038
    gPool6p27_pool27_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0041 : BasePool := (.leaf ⟨((-5953, 580, 5704), (-5060,
    3335, -5620), (-2696, -7540, -2047)), 4, 3,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0042 : BasePool := (.leaf ⟨((4439, -6152, 3280), (-6920,
    -3415, 2960), (-848, -4336, -6985)), 4, 4, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0043 : BasePool := (.node gPool6p27_pool27_part_0041
    gPool6p27_pool27_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0044 : BasePool := (.node gPool6p27_pool27_part_0040
    gPool6p27_pool27_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0045 : BasePool := (.node gPool6p27_pool27_part_0037
    gPool6p27_pool27_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0046 : BasePool := (.leaf ⟨((-4609, 6712, 1420), (-5720,
    -2815, -5260), (-3788,
    -3916, 6215)), 4, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0047 : BasePool := (.leaf ⟨((-6047, 4196, -3760), (-3196,
    -7097, -2780), (-4640,
    -580, 6815)), 4, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0048 : BasePool := (.node gPool6p27_pool27_part_0046
    gPool6p27_pool27_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0049 : BasePool := (.leaf ⟨((-6185, -1960, 5120), (3160,
    5033, 5744),
    (-4480, 6256, -3017)), 4, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0050 : BasePool := (.leaf ⟨((-2785, -7664, 1348), (1760,
    -2015, -7820),
    (7580, -2348, 2311)), 4, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0051 : BasePool := (.node gPool6p27_pool27_part_0049
    gPool6p27_pool27_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0052 : BasePool := (.node gPool6p27_pool27_part_0048
    gPool6p27_pool27_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0053 : BasePool := (.leaf ⟨((2785, -7612, 1616), (7780,
    2759,
    -412), (-160, 1660, 8095)), 4, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0054 : BasePool := (.leaf ⟨((-7105, -1160, 4060), (3944,
    1015, 7192),
    (-1508, 8120, -319)), 4, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0055 : BasePool := (.node gPool6p27_pool27_part_0053
    gPool6p27_pool27_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0056 : BasePool := (.leaf ⟨((-5795, 2090, 5510), (3382,
    -5149, 5510),
    (4826, 6118, 2755)), 4, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0057 : BasePool := (.leaf ⟨((-5249, -2668, -5800), (6380,
    -2465, -4640), (-232,
    -7424, 3625)), 4, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0058 : BasePool := (.node gPool6p27_pool27_part_0056
    gPool6p27_pool27_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0059 : BasePool := (.node gPool6p27_pool27_part_0055
    gPool6p27_pool27_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0060 : BasePool := (.node gPool6p27_pool27_part_0052
    gPool6p27_pool27_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0061 : BasePool := (.node gPool6p27_pool27_part_0045
    gPool6p27_pool27_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0062 : BasePool := (.node gPool6p27_pool27_part_0030
    gPool6p27_pool27_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0063 : BasePool := (.leaf ⟨((6335, 5180,
    1160), (1540, -65, -8120), (-5080, 6440, -1015)), 1, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0064 : BasePool := (.leaf ⟨((7725, 2610, 1350),
    (-1350, 6525, -4890), (-2610, 4350, 6525)), 0, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0065 : BasePool := (.node gPool6p27_pool27_part_0063
    gPool6p27_pool27_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0066 : BasePool := (.leaf ⟨((4995, -6210,
    2190), (-6390, -5235, -270), (1590, -1530, -7965)), 0, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0067 : BasePool := (.leaf ⟨((2335, 3940,
    6880), (1180, -7265, 3760), (7840, -80, -2615)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0068 : BasePool := (.node gPool6p27_pool27_part_0066
    gPool6p27_pool27_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0069 : BasePool := (.node gPool6p27_pool27_part_0065
    gPool6p27_pool27_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0070 : BasePool := (.leaf ⟨((5545,
    -3760, -4840), (-1040, 5855, -5740), (6040, 4460, 3455)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0071 : BasePool := (.leaf ⟨((7875,
    -2250, 1110), (-2454, -6147, 4950), (-522, -5046, -6525)), 0, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0072 : BasePool := (.node gPool6p27_pool27_part_0070
    gPool6p27_pool27_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0073 : BasePool := (.leaf ⟨((-8259, -162, 270), (162,
    3891,
    7290), (-270, 7290, -3885)), 0, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0074 : BasePool := (.leaf ⟨((-671,
    400, -8228), (-8128, -1375, 596), (-1340, 8140, 505)), 1, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0075 : BasePool := (.node gPool6p27_pool27_part_0073
    gPool6p27_pool27_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0076 : BasePool := (.node gPool6p27_pool27_part_0072
    gPool6p27_pool27_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0077 : BasePool := (.node gPool6p27_pool27_part_0069
    gPool6p27_pool27_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0078 : BasePool := (.leaf ⟨((-4001, -2800, 6668), (-1568,
    7775, 2324), (-7060, -140, -4295)), 4, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0079 : BasePool := (.leaf ⟨((-1985, -7400, 3100), (-1400,
    -2825, -7640), (7900, -2360, -575)), 1, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0080 : BasePool := (.node gPool6p27_pool27_part_0078
    gPool6p27_pool27_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0081 : BasePool := (.leaf ⟨((3335, -7540, -580), (-7076,
    -3335, 2668), (-2668, -580, -7801)), 1, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0082 : BasePool := (.leaf ⟨((-3555, 6990, 2610), (6786,
    1827, 4350), (3102, 4014, -6525)), 0, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0083 : BasePool := (.node gPool6p27_pool27_part_0081
    gPool6p27_pool27_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0084 : BasePool := (.node gPool6p27_pool27_part_0080
    gPool6p27_pool27_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0085 : BasePool := (.leaf ⟨((1245, -6210, 5310), (-8046,
    3,
    1890), (-1422, -5454, -6045)), 0, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0086 : BasePool := (.leaf ⟨((-4131, 7158, -90), (1242,
    819,
    8130), (7050, 4050, -1485)), 0, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0087 : BasePool := (.node gPool6p27_pool27_part_0085
    gPool6p27_pool27_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0088 : BasePool := (.leaf ⟨((-3, -2646, 7830), (1350,
    -7725,
    -2610), (8154, 1278, 435)), 0, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0089 : BasePool := (.leaf ⟨((6525, -2082, -4626), (2610,
    -5085, 5970), (-4350, -6174, -3357)), 0, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0090 : BasePool := (.node gPool6p27_pool27_part_0088
    gPool6p27_pool27_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0091 : BasePool := (.node gPool6p27_pool27_part_0087
    gPool6p27_pool27_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0092 : BasePool := (.node gPool6p27_pool27_part_0084
    gPool6p27_pool27_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0093 : BasePool := (.node gPool6p27_pool27_part_0077
    gPool6p27_pool27_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0094 : BasePool := (.leaf ⟨((6525, 2082, 4626), (-2610,
    -5085, 5970), (4350, -6174, -3357)),
    0, 5, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0095 : BasePool := (.leaf ⟨((-7711, 860, -2848), (2948,
    1145, -7636), (-400, -8140, -1375)), 1, 2,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0096 : BasePool := (.node gPool6p27_pool27_part_0094
    gPool6p27_pool27_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0097 : BasePool := (.leaf ⟨((3319, -7400, -1592), (-7192,
    -3625, 1856), (-2360, 640, -7895)), 1,
    3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0098 : BasePool := (.leaf ⟨((-2465, 7540, 2320), (3860,
    -967, 7244), (6880, 3244, -3233)), 1, 5, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0099 : BasePool := (.node gPool6p27_pool27_part_0097
    gPool6p27_pool27_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0100 : BasePool := (.node gPool6p27_pool27_part_0096
    gPool6p27_pool27_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0101 : BasePool := (.leaf ⟨((-6943, -1760, -4124), (3440,
    2785, -6980), (2876, -7580,
    -1607)), 4, 2, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0102 : BasePool := (.leaf ⟨((8159, -812, -1040), (-140,
    5945, -5740), (1312, 5684,
    5855)), 4, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0103 : BasePool := (.node gPool6p27_pool27_part_0101
    gPool6p27_pool27_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0104 : BasePool := (.leaf ⟨((1537, -3016, -7540), (7384,
    3713, 20), (3380, -6740,
    3385)), 4, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0105 : BasePool := (.leaf ⟨((7585, -1516, 2912), (-140,
    7175, 4100), (-3280, -3812,
    6559)), 4, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0106 : BasePool := (.node gPool6p27_pool27_part_0104
    gPool6p27_pool27_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0107 : BasePool := (.node gPool6p27_pool27_part_0103
    gPool6p27_pool27_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0108 : BasePool := (.node gPool6p27_pool27_part_0100
    gPool6p27_pool27_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0109 : BasePool := (.leaf ⟨((3385, -7420, 1340), (4540,
    833,
    -6856),
    (6020, 3544, 4417)), 4, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0110 : BasePool := (.leaf ⟨((5795, 3686, 4598), (2090,
    -7315, 3230), (5510,
    -1102, -6061)), 1, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0111 : BasePool := (.node gPool6p27_pool27_part_0109
    gPool6p27_pool27_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0112 : BasePool := (.leaf ⟨((3135, 6840, 3420), (-6840,
    4161, -2052),
    (-3420, -2052, 7239)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0113 : BasePool := (.leaf ⟨((-855, 8208, 456), (-4560,
    -855,
    6840), (6840,
    456, 4617)), 0, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0114 : BasePool := (.node gPool6p27_pool27_part_0112
    gPool6p27_pool27_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0115 : BasePool := (.node gPool6p27_pool27_part_0111
    gPool6p27_pool27_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0116 : BasePool := (.leaf ⟨((-45, -4410, -6990), (-8190,
    -915, 630),
    (-1110, 6930, -4365)), 0, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0117 : BasePool := (.leaf ⟨((-45, 4410, 6990), (8190,
    -915,
    630), (1110,
    6930, -4365)), 0, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0118 : BasePool := (.node gPool6p27_pool27_part_0116
    gPool6p27_pool27_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0119 : BasePool := (.leaf ⟨((589, -8170, -1102), (2698,
    1235, -7714),
    (7790, 190, 2755)), 4, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0120 : BasePool := (.leaf ⟨((2785, 6320, -4540), (-7760,
    2615, -1120), (580,
    4640, 6815)), 4, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0121 : BasePool := (.node gPool6p27_pool27_part_0119
    gPool6p27_pool27_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0122 : BasePool := (.node gPool6p27_pool27_part_0118
    gPool6p27_pool27_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0123 : BasePool := (.node gPool6p27_pool27_part_0115
    gPool6p27_pool27_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0124 : BasePool := (.node gPool6p27_pool27_part_0108
    gPool6p27_pool27_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0125 : BasePool := (.node gPool6p27_pool27_part_0093
    gPool6p27_pool27_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0126 : BasePool := (.node gPool6p27_pool27_part_0062
    gPool6p27_pool27_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0127 : BasePool := (.leaf ⟨((-5715,
    5310, 2730), (-5970, -5139, -2502), (90, -3702, 7389)), 0, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0128 : BasePool := (.leaf ⟨((6815, -4060,
    -2320), (3364, 7105, -2552), (3248, 1160, 7511)), 1, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0129 : BasePool := (.node gPool6p27_pool27_part_0127
    gPool6p27_pool27_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0130 : BasePool := (.leaf ⟨((-4995, 4890,
    4410), (3114, -3123, 6990), (5802, 5886, 45)), 0, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0131 : BasePool := (.leaf ⟨((-3267, -3906, 6510),
    (6510, 2205, 4590), (-3906, 6942, 2205)), 0, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0132 : BasePool := (.node gPool6p27_pool27_part_0130
    gPool6p27_pool27_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0133 : BasePool := (.node gPool6p27_pool27_part_0129
    gPool6p27_pool27_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0134 : BasePool := (.leaf ⟨((-1917,
    6210, 5106), (-5106, -4995, 4158), (6210, -2190, 4995)), 0, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0135 : BasePool := (.leaf ⟨((-5663, 16,
    -6020), (6016, -287, -5660), (-220, -8260, 185)), 1, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0136 : BasePool := (.node gPool6p27_pool27_part_0134
    gPool6p27_pool27_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0137 : BasePool := (.leaf ⟨((-3671,
    5272, 5200), (-7400, -2825, -2360), (272, -5704, 5975)), 1, 1, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0138 : BasePool := (.leaf ⟨((-7175, 2140,
    -3500), (-3196, 1505, 7472), (2572, 7840, -479)), 1, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0139 : BasePool := (.node gPool6p27_pool27_part_0137
    gPool6p27_pool27_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0140 : BasePool := (.node gPool6p27_pool27_part_0136
    gPool6p27_pool27_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0141 : BasePool := (.node gPool6p27_pool27_part_0133
    gPool6p27_pool27_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0142 : BasePool := (.leaf ⟨((4729, 3100, 6028), (6628,
    -575,
    -4904), (-1420, 7640, -2815)), 1, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0143 : BasePool := (.leaf ⟨((8033, -1856, 580), (-1744,
    -7967, -1340), (860, 1180, -8135)), 4, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0144 : BasePool := (.node gPool6p27_pool27_part_0142
    gPool6p27_pool27_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0145 : BasePool := (.leaf ⟨((-647, -6700, 4796), (-7820,
    2015, 1760), (-2596, -4400, -6497)), 4, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0146 : BasePool := (.leaf ⟨((-3071, 7028, 3080), (4340,
    -1145, 6940), (6328, 4196, -3265)), 4, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0147 : BasePool := (.node gPool6p27_pool27_part_0145
    gPool6p27_pool27_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0148 : BasePool := (.node gPool6p27_pool27_part_0144
    gPool6p27_pool27_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0149 : BasePool := (.leaf ⟨((4865, -2744, -6092), (-2440,
    -7745, 1540), (-6220, 892, -5369)), 4, 5,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0150 : BasePool := (.leaf ⟨((-7105, -2552, 3364), (-1160,
    7511, 3248), (-4060, 2320, -6815)), 4, 5, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0151 : BasePool := (.node gPool6p27_pool27_part_0149
    gPool6p27_pool27_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0152 : BasePool := (.leaf ⟨((2465, -7540, -2320), (7540,
    1537, 3016), (-2320, -3016, 7337)), 1, 5,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0153 : BasePool := (.leaf ⟨((2465, 7540, 2320), (-7540,
    1537, 3016), (2320, -3016, 7337)), 4, 5, 16,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0154 : BasePool := (.node gPool6p27_pool27_part_0152
    gPool6p27_pool27_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0155 : BasePool := (.node gPool6p27_pool27_part_0151
    gPool6p27_pool27_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0156 : BasePool := (.node gPool6p27_pool27_part_0148
    gPool6p27_pool27_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0157 : BasePool := (.node gPool6p27_pool27_part_0141
    gPool6p27_pool27_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0158 : BasePool := (.leaf ⟨((-4959, -6612, 0), (4788,
    -3591,
    5700), (-4560,
    3420, 5985)), 0, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0159 : BasePool := (.leaf ⟨((5887, -5800, 116), (-1160,
    -1015, 8120), (-5684, -5800,
    -1537)), 4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0160 : BasePool := (.node gPool6p27_pool27_part_0158
    gPool6p27_pool27_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0161 : BasePool := (.leaf ⟨((5491, 2470, 5662), (1862,
    -7885, 1634), (5890, 190,
    -5795)), 1, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0162 : BasePool := (.leaf ⟨((-4579, -6422, 2470), (2470,
    1235, 7790), (-6422, 5054, 1235)),
    4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0163 : BasePool := (.node gPool6p27_pool27_part_0161
    gPool6p27_pool27_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0164 : BasePool := (.node gPool6p27_pool27_part_0160
    gPool6p27_pool27_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0165 : BasePool := (.leaf ⟨((3135, -6840, -3420), (6840,
    4161, -2052), (3420, -2052,
    7239)), 0, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0166 : BasePool := (.leaf ⟨((4995, -6390, -1590), (-6210,
    -5235, 1530), (-2190, 270,
    -7965)), 0, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0167 : BasePool := (.node gPool6p27_pool27_part_0165
    gPool6p27_pool27_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0168 : BasePool := (.leaf ⟨((1235, 7714, 2698), (-190,
    2755,
    -7790), (-8170,
    1102, 589)), 4, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0169 : BasePool := (.leaf ⟨((5795, -3382, 4826), (2090,
    -5149, -6118), (5510, 5510,
    -2755)), 1, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0170 : BasePool := (.node gPool6p27_pool27_part_0168
    gPool6p27_pool27_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0171 : BasePool := (.node gPool6p27_pool27_part_0167
    gPool6p27_pool27_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0172 : BasePool := (.node gPool6p27_pool27_part_0164
    gPool6p27_pool27_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0173 : BasePool := (.leaf ⟨((-3059, -3838, 6650), (-1330,
    7315,
    3610), (-7562, 266, -3325)), 4, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0174 : BasePool := (.leaf ⟨((-2755, 6346, 4522), (-5510,
    1805, -5890),
    (-5510, -4978, 3629)), 4, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0175 : BasePool := (.node gPool6p27_pool27_part_0173
    gPool6p27_pool27_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0176 : BasePool := (.leaf ⟨((1805, -7790, -2090), (8018,
    1501,
    1330), (-874, -2318, 7885)), 4, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0177 : BasePool := (.leaf ⟨((-4865, -5080, 4340), (6440,
    -2135, 4720),
    (-1780, 6160, 5215)), 4, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0178 : BasePool := (.node gPool6p27_pool27_part_0176
    gPool6p27_pool27_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0179 : BasePool := (.node gPool6p27_pool27_part_0175
    gPool6p27_pool27_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0180 : BasePool := (.leaf ⟨((-2835, 7290, 2670), (1890,
    3405, -7290), (-7530, -1890, -2835)), 0, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0181 : BasePool := (.leaf ⟨((5085, -5670, -3210), (270,
    -3885, 7290), (-6510, -4590, -2205)), 0, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0182 : BasePool := (.node gPool6p27_pool27_part_0180
    gPool6p27_pool27_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0183 : BasePool := (.leaf ⟨((-5715, 5310, -2730),
    (-3510, -6045, -4410), (-4830, -1890, 6435)), 0, 0, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0184 : BasePool := (.leaf ⟨((-4579, 6422, -2470),
    (-2470, 1235, 7790), (6422, 5054, 1235)), 1, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0185 : BasePool := (.node gPool6p27_pool27_part_0183
    gPool6p27_pool27_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0186 : BasePool := (.node gPool6p27_pool27_part_0182
    gPool6p27_pool27_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0187 : BasePool := (.node gPool6p27_pool27_part_0179
    gPool6p27_pool27_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0188 : BasePool := (.node gPool6p27_pool27_part_0172
    gPool6p27_pool27_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0189 : BasePool := (.node gPool6p27_pool27_part_0157
    gPool6p27_pool27_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0190 : BasePool := (.leaf ⟨((-1025, 8140, 1000), (-140,
    -1025, 8200), (8200, 1000, 265)), 1, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0191 : BasePool := (.leaf ⟨((4535, 6880, 640), (-4640,
    2465,
    6380), (5120, -3860, 5215)), 4, 0, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0192 : BasePool := (.node gPool6p27_pool27_part_0190
    gPool6p27_pool27_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0193 : BasePool := (.leaf ⟨((-1535, -6580, 4760), (-140,
    4865, 6680), (-8120, 1160, -1015)), 4, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0194 : BasePool := (.leaf ⟨((-2015, 4400, -6700), (-5200,
    -5975, -2360), (-6100, 3640, 4225)), 4, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0195 : BasePool := (.node gPool6p27_pool27_part_0193
    gPool6p27_pool27_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0196 : BasePool := (.node gPool6p27_pool27_part_0192
    gPool6p27_pool27_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0197 : BasePool := (.leaf ⟨((6185, -4640, 2920), (4480,
    6815, 1340), (-3160, 580, 7615)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0198 : BasePool := (.leaf ⟨((1735, -7900, 1700), (5300,
    2425, 5860), (-6100, -140, 5575)), 4, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0199 : BasePool := (.node gPool6p27_pool27_part_0197
    gPool6p27_pool27_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0200 : BasePool := (.leaf ⟨((5565, -6030, 990), (4230,
    2835,
    -6510), (4410, 4890, 4995)), 0, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0201 : BasePool := (.leaf ⟨((5565, -4230, -4410), (6030,
    2835, 4890), (-990, -6510, 4995)), 0, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0202 : BasePool := (.node gPool6p27_pool27_part_0200
    gPool6p27_pool27_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0203 : BasePool := (.node gPool6p27_pool27_part_0199
    gPool6p27_pool27_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0204 : BasePool := (.node gPool6p27_pool27_part_0196
    gPool6p27_pool27_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0205 : BasePool := (.leaf ⟨((6185, 4640, -2920), (-4480,
    6815, 1340), (3160, 580, 7615)), 1, 0, 14,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0206 : BasePool := (.leaf ⟨((-4735, 6280, -2540), (5960,
    5335, 2080), (3220, -640, -7585)), 4, 0, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0207 : BasePool := (.node gPool6p27_pool27_part_0205
    gPool6p27_pool27_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0208 : BasePool := (.leaf ⟨((3655, -5860, -4540), (-7060,
    -4295, -140), (-2260, 3940, -6905)), 4, 0, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0209 : BasePool := (.leaf ⟨((2717, 6194, -4750), (494,
    4883,
    6650), (7790, -2470, 1235)), 1, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0210 : BasePool := (.node gPool6p27_pool27_part_0208
    gPool6p27_pool27_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0211 : BasePool := (.node gPool6p27_pool27_part_0207
    gPool6p27_pool27_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0212 : BasePool := (.leaf ⟨((6335, -4840, 2180), (-4280,
    -6665, -2360), (3140, 680, -7615)), 1, 0,
    10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0213 : BasePool := (.leaf ⟨((-5215, 4340, -4720), (1780,
    -4865, -6440), (-6160, -5080, 2135)), 1, 0, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0214 : BasePool := (.node gPool6p27_pool27_part_0212
    gPool6p27_pool27_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0215 : BasePool := (.leaf ⟨((-2465, 7540, 2320), (-1420,
    -2815, 7640), (7760, 1880, 2135)), 1, 0,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0216 : BasePool := (.leaf ⟨((-4985, 6500, 1100), (-6100,
    -4025, -3860), (-2500, -3140, 7225)), 4, 0, 11,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0217 : BasePool := (.node gPool6p27_pool27_part_0215
    gPool6p27_pool27_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0218 : BasePool := (.node gPool6p27_pool27_part_0214
    gPool6p27_pool27_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0219 : BasePool := (.node gPool6p27_pool27_part_0211
    gPool6p27_pool27_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0220 : BasePool := (.node gPool6p27_pool27_part_0204
    gPool6p27_pool27_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0221 : BasePool := (.leaf ⟨((-4025, 6500, 3140), (6100,
    4985, -2500),
    (-3860, 1100, -7225)), 4, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0222 : BasePool := (.leaf ⟨((-5855, 4460, -3760), (-5740,
    -3455, 4840),
    (1040, 6040, 5545)), 4, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0223 : BasePool := (.node gPool6p27_pool27_part_0221
    gPool6p27_pool27_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0224 : BasePool := (.leaf ⟨((6861, 3798, 2610), (-2502,
    -861, 7830),
    (3870, -7290, 435)), 0, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0225 : BasePool := (.leaf ⟨((-45, 6990, 4410), (5886,
    3123,
    -4890), (-5802,
    3114, -4995)), 0, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0226 : BasePool := (.node gPool6p27_pool27_part_0224
    gPool6p27_pool27_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0227 : BasePool := (.node gPool6p27_pool27_part_0223
    gPool6p27_pool27_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0228 : BasePool := (.leaf ⟨((7725, 1350, 2610), (-486,
    7827,
    -2610), (-2898, 2286, 7395)), 0, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0229 : BasePool := (.leaf ⟨((5715, -5310, -2730), (1758,
    -2115,
    7794), (-5706, -5970, -333)), 0, 2, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0230 : BasePool := (.node gPool6p27_pool27_part_0228
    gPool6p27_pool27_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0231 : BasePool := (.leaf ⟨((5085, -4122, -5046), (-3210,
    -7155, 2610), (-5670, 354, -6003)), 0, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0232 : BasePool := (.leaf ⟨((1485, -8130, 90), (4050,
    819,
    7158), (-7050, -1242, 4131)), 0, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0233 : BasePool := (.node gPool6p27_pool27_part_0231
    gPool6p27_pool27_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0234 : BasePool := (.node gPool6p27_pool27_part_0230
    gPool6p27_pool27_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0235 : BasePool := (.node gPool6p27_pool27_part_0227
    gPool6p27_pool27_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0236 : BasePool := (.leaf ⟨((-483, -5994,
    -5670), (-5670, -3885, 4590), (-5994, 4158, -3885)), 0, 1, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0237 : BasePool := (.leaf ⟨((4995, 6510, 990),
    (594, -1683, 8070), (6558, -4806, -1485)), 0, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0238 : BasePool := (.node gPool6p27_pool27_part_0236
    gPool6p27_pool27_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0239 : BasePool := (.leaf ⟨((5139, 3702, 5310),
    (2502, -7389, 2730), (5970, -90, -5715)), 0, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0240 : BasePool := (.leaf ⟨((4749, -5418, -4050), (2682,
    6051, -4950), (6210, 1530, 5235)), 0, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0241 : BasePool := (.node gPool6p27_pool27_part_0239
    gPool6p27_pool27_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0242 : BasePool := (.node gPool6p27_pool27_part_0238
    gPool6p27_pool27_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0243 : BasePool := (.leaf ⟨((3405, 7290, -1890),
    (6966, -3837, -2250), (-2862, -666, -7725)), 0, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0244 : BasePool := (.leaf ⟨((5715, -2730, 5310),
    (-5706, -333, 5970), (-1758, -7794, -2115)), 0, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0245 : BasePool := (.node gPool6p27_pool27_part_0243
    gPool6p27_pool27_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0246 : BasePool := (.leaf ⟨((-3267, -3906,
    -6510), (6510, 2205, -4590), (3906, -6942, 2205)), 0, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0247 : BasePool := (.leaf ⟨((-5619, 4158,
    -4410), (-4158, 1731, 6930), (4410, 6930, 915)), 0, 1, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0248 : BasePool := (.node gPool6p27_pool27_part_0246
    gPool6p27_pool27_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0249 : BasePool := (.node gPool6p27_pool27_part_0245
    gPool6p27_pool27_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0250 : BasePool := (.node gPool6p27_pool27_part_0242
    gPool6p27_pool27_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0251 : BasePool := (.node gPool6p27_pool27_part_0235
    gPool6p27_pool27_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0252 : BasePool := (.node gPool6p27_pool27_part_0220
    gPool6p27_pool27_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0253 : BasePool := (.node gPool6p27_pool27_part_0189
    gPool6p27_pool27_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0254 : BasePool := (.node gPool6p27_pool27_part_0126
    gPool6p27_pool27_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0255 : BasePool := (.leaf ⟨((2925, 7650, 1110), (7314,
    -3123, 2250), (2502, 186,
    -7875)), 0, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0256 : BasePool := (.leaf ⟨((-4323, -1890, 6786), (-5886,
    -3405, -4698), (3870, -7290,
    435)), 0, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0257 : BasePool := (.node gPool6p27_pool27_part_0255
    gPool6p27_pool27_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0258 : BasePool := (.leaf ⟨((7395, -2610, 2610), (-2142,
    1725, 7794), (-3006, -7650,
    867)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0259 : BasePool := (.leaf ⟨((-5085, -3210, 5670), (4122,
    -7155, -354), (5046, 2610, 6003)),
    0, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0260 : BasePool := (.node gPool6p27_pool27_part_0258
    gPool6p27_pool27_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0261 : BasePool := (.node gPool6p27_pool27_part_0257
    gPool6p27_pool27_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0262 : BasePool := (.leaf ⟨((-963, 5970, -5634), (-1134,
    -5715, -5862), (-8130,
    90, 1485)), 0, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0263 : BasePool := (.leaf ⟨((1485, 3210, 7470), (7578,
    2205,
    -2454), (-2946, 7290,
    -2547)), 0, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0264 : BasePool := (.node gPool6p27_pool27_part_0262
    gPool6p27_pool27_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0265 : BasePool := (.leaf ⟨((1725, 2610, 7650), (2142,
    7395,
    -3006), (-7794, 2610,
    867)), 0, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0266 : BasePool := (.leaf ⟨((-4131, 7050, -1242), (90,
    1485,
    8130), (7158, 4050, -819)), 0,
    3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0267 : BasePool := (.node gPool6p27_pool27_part_0265
    gPool6p27_pool27_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0268 : BasePool := (.node gPool6p27_pool27_part_0264
    gPool6p27_pool27_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0269 : BasePool := (.node gPool6p27_pool27_part_0261
    gPool6p27_pool27_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0270 : BasePool := (.leaf ⟨((-6003, -2610, -5046),
    (-5646,
    3555, 4878), (630,
    6990, -4365)), 0, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0271 : BasePool := (.leaf ⟨((5613, -6030, 666), (-6066,
    -5565, 738), (-90, -990,
    -8205)), 0, 3, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0272 : BasePool := (.node gPool6p27_pool27_part_0270
    gPool6p27_pool27_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0273 : BasePool := (.leaf ⟨((-6867, -4350, -1494),
    (-3294,
    6525, -3858), (3210,
    -2610, -7155)), 0, 3, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0274 : BasePool := (.leaf ⟨((-2541, 7038, 3510), (-738,
    3459, -7470), (-7830,
    -2610, -435)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0275 : BasePool := (.node gPool6p27_pool27_part_0273
    gPool6p27_pool27_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0276 : BasePool := (.node gPool6p27_pool27_part_0272
    gPool6p27_pool27_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0277 : BasePool := (.leaf ⟨((5139, -3702, -5310), (-2502,
    -7389,
    2730), (-5970, -90, -5715)), 0, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0278 : BasePool := (.leaf ⟨((-7875, -1650, 1890), (1134,
    3213, 7530),
    (-2238, 7434, -2835)), 0, 4, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0279 : BasePool := (.node gPool6p27_pool27_part_0277
    gPool6p27_pool27_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0280 : BasePool := (.leaf ⟨((1725, -7650, 2610), (-126,
    2643, 7830),
    (-8082, -1674, 435)), 0, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0281 : BasePool := (.leaf ⟨((-5619, -4158, 4410), (4158,
    1731, 6930), (-4410,
    6930, 915)), 0, 4, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0282 : BasePool := (.node gPool6p27_pool27_part_0280
    gPool6p27_pool27_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0283 : BasePool := (.node gPool6p27_pool27_part_0279
    gPool6p27_pool27_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0284 : BasePool := (.node gPool6p27_pool27_part_0276
    gPool6p27_pool27_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0285 : BasePool := (.node gPool6p27_pool27_part_0269
    gPool6p27_pool27_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0286 : BasePool := (.leaf ⟨((2925, -7650, -1110),
    (-7314, -3123, 2250), (-2502, 186, -7875)), 0, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0287 : BasePool := (.leaf ⟨((-4995, 4698, 4614),
    (4890, 6525, -1350), (-4410, 1914, -6723)), 0, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0288 : BasePool := (.node gPool6p27_pool27_part_0286
    gPool6p27_pool27_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0289 : BasePool := (.leaf ⟨((-435, -6786,
    -4698), (-7470, -1677, 3114), (-3510, 4410, -6045)), 0, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0290 : BasePool := (.leaf ⟨((5085, 4122,
    5046), (3210, -7155, 2610), (5670, 354, -6003)), 0, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0291 : BasePool := (.node gPool6p27_pool27_part_0289
    gPool6p27_pool27_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0292 : BasePool := (.node gPool6p27_pool27_part_0288
    gPool6p27_pool27_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0293 : BasePool := (.leaf ⟨((-5235, 4050, -4950), (6210,
    4749, -2682), (1530, -5418, -6051)), 0, 6, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0294 : BasePool := (.leaf ⟨((-5235, -4050, 4950), (-6210,
    4749, -2682), (-1530, -5418, -6051)), 0, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0295 : BasePool := (.node gPool6p27_pool27_part_0293
    gPool6p27_pool27_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0296 : BasePool := (.leaf ⟨((915, -7686, 2898), (-630,
    -2973, -7686), (8190, 630, -915)), 0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0297 : BasePool := (.leaf ⟨((5235, -6390, 270), (4950,
    4269,
    5058), (-4050, -3042, 6531)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0298 : BasePool := (.node gPool6p27_pool27_part_0296
    gPool6p27_pool27_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0299 : BasePool := (.node gPool6p27_pool27_part_0295
    gPool6p27_pool27_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0300 : BasePool := (.node gPool6p27_pool27_part_0292
    gPool6p27_pool27_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0301 : BasePool := (.leaf ⟨((2925, -7722, -354), (1110,
    45,
    8190), (-7650, -2946, 1053)), 0, 6, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0302 : BasePool := (.leaf ⟨((45, -8238, -666), (8190,
    -45,
    1110), (-1110, -666, 8163)), 0, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0303 : BasePool := (.node gPool6p27_pool27_part_0301
    gPool6p27_pool27_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0304 : BasePool := (.leaf ⟨((-1725, 6678, -4554), (-6390,
    1725, 4950), (4950, 4554, 4803)), 0, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0305 : BasePool := (.leaf ⟨((-3071, -7028, -3080),
    (-4340,
    -1145, 6940), (-6328, 4196, -3265)), 1, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0306 : BasePool := (.node gPool6p27_pool27_part_0304
    gPool6p27_pool27_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0307 : BasePool := (.node gPool6p27_pool27_part_0303
    gPool6p27_pool27_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0308 : BasePool := (.leaf ⟨((4729, -5180, 4372), (-5572,
    65,
    6104), (-3860, -6440, -3455)), 1, 2,
    6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0309 : BasePool := (.leaf ⟨((6625, -4640, -1700), (4304,
    6815, -1828), (2428, 580, 7879)), 1, 2, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0310 : BasePool := (.node gPool6p27_pool27_part_0308
    gPool6p27_pool27_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0311 : BasePool := (.leaf ⟨((-2311, 7820, -1348), (2348,
    2015, 7664), (7580, 1760, -2785)), 1, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0312 : BasePool := (.leaf ⟨((3745, 7360, 340), (-6256,
    2975,
    4508), (3892, -2300, 6919)), 1, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0313 : BasePool := (.node gPool6p27_pool27_part_0311
    gPool6p27_pool27_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0314 : BasePool := (.node gPool6p27_pool27_part_0310
    gPool6p27_pool27_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0315 : BasePool := (.node gPool6p27_pool27_part_0307
    gPool6p27_pool27_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0316 : BasePool := (.node gPool6p27_pool27_part_0300
    gPool6p27_pool27_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0317 : BasePool := (.node gPool6p27_pool27_part_0285
    gPool6p27_pool27_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0318 : BasePool := (.leaf ⟨((185, 5660, 6020), (2524,
    5695,
    -5432), (-7868,
    1960, -1601)), 1, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0319 : BasePool := (.leaf ⟨((-4985, 4540, 4780), (-6556,
    -2785, -4192), (-692,
    -6320, 5281)), 1, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0320 : BasePool := (.node gPool6p27_pool27_part_0318
    gPool6p27_pool27_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0321 : BasePool := (.leaf ⟨((-4031, -4292, 5800), (4540,
    3655, 5860),
    (-5608, 6044, 575)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0322 : BasePool := (.leaf ⟨((-2825, 7336, -2552), (-7640,
    -2135, 2320),
    (1400, 3152, 7511)), 1, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0323 : BasePool := (.node gPool6p27_pool27_part_0321
    gPool6p27_pool27_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0324 : BasePool := (.node gPool6p27_pool27_part_0320
    gPool6p27_pool27_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0325 : BasePool := (.leaf ⟨((-1505, -6416, -4988), (7040,
    1505,
    -4060), (4060, -4988, 5191)), 1, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0326 : BasePool := (.leaf ⟨((3265, 4900, 5800), (-6940,
    4487, 116),
    (-3080, -4916, 5887)), 1, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0327 : BasePool := (.node gPool6p27_pool27_part_0325
    gPool6p27_pool27_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0328 : BasePool := (.leaf ⟨((5335, 6280, 640), (-5240,
    4873,
    -4136),
    (-3520, 2264, 7127)), 1, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0329 : BasePool := (.leaf ⟨((-2335, -7840, -1180), (7280,
    -1633, -3556),
    (3140, -2044, 7367)), 1, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0330 : BasePool := (.node gPool6p27_pool27_part_0328
    gPool6p27_pool27_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0331 : BasePool := (.node gPool6p27_pool27_part_0327
    gPool6p27_pool27_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0332 : BasePool := (.node gPool6p27_pool27_part_0324
    gPool6p27_pool27_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0333 : BasePool := (.leaf ⟨((-65, 1540, -8120),
    (-8260, 263, 116), (280, 8116, 1537)), 1, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0334 : BasePool := (.leaf ⟨((-2785, -4540, 6320), (-5860,
    -3193, -4876), (5120, -6124, -2143)), 1, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0335 : BasePool := (.node gPool6p27_pool27_part_0333
    gPool6p27_pool27_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0336 : BasePool := (.leaf ⟨((-1415, -6380, -5060),
    (-8140, 1247, 704), (220, 5104, -6497)), 1, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0337 : BasePool := (.leaf ⟨((-3265, 3080, -6940), (5800,
    5887, -116), (4900, -4916, -4487)), 1, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0338 : BasePool := (.node gPool6p27_pool27_part_0336
    gPool6p27_pool27_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0339 : BasePool := (.node gPool6p27_pool27_part_0335
    gPool6p27_pool27_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0340 : BasePool := (.leaf ⟨((6689, 4852, 160),
    (4780, -6535, -1660), (-848, 1436, -8095)), 4, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0341 : BasePool := (.leaf ⟨((-1183, -7844, 2320),
    (-6844, 2233, 4060), (-4480, -1340, -6815)), 4, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0342 : BasePool := (.node gPool6p27_pool27_part_0340
    gPool6p27_pool27_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0343 : BasePool := (.leaf ⟨((-3193, 4876,
    5860), (-6124, 2143, -5120), (-4540, -6320, 2785)), 4, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0344 : BasePool := (.leaf ⟨((3745, -7360,
    -340), (6256, 2975, 4508), (-3892, -2300, 6919)), 4, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0345 : BasePool := (.node gPool6p27_pool27_part_0343
    gPool6p27_pool27_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0346 : BasePool := (.node gPool6p27_pool27_part_0342
    gPool6p27_pool27_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0347 : BasePool := (.node gPool6p27_pool27_part_0339
    gPool6p27_pool27_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0348 : BasePool := (.node gPool6p27_pool27_part_0332
    gPool6p27_pool27_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0349 : BasePool := (.leaf ⟨((-4105, -7160, -440), (1336,
    -265, -8152), (7048, -4120, 1289)), 4, 2, 11,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0350 : BasePool := (.leaf ⟨((3385, 6740, 3380), (7244,
    -3935, 592), (2092, 2720, -7519)), 4, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0351 : BasePool := (.node gPool6p27_pool27_part_0349
    gPool6p27_pool27_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0352 : BasePool := (.leaf ⟨((-967, -4820, -6644), (-6220,
    -3935, 3760), (-5356, 5440, -3167)), 4, 3, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0353 : BasePool := (.leaf ⟨((-4897, -6380, -1904), (1460,
    -3335, 7420), (-6496, 4060, 3103)), 4, 3, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0354 : BasePool := (.node gPool6p27_pool27_part_0352
    gPool6p27_pool27_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0355 : BasePool := (.node gPool6p27_pool27_part_0351
    gPool6p27_pool27_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0356 : BasePool := (.leaf ⟨((-7111, 3100, -2852), (-2852,
    575, 7736), (3100, 7640, 575)), 4,
    3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0357 : BasePool := (.leaf ⟨((-3415, -7160, 2320), (1784,
    1705, 7888), (-7312, 3760, 841)), 4, 3, 17,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0358 : BasePool := (.node gPool6p27_pool27_part_0356
    gPool6p27_pool27_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0359 : BasePool := (.leaf ⟨((-5575, -140, 6100), (2156,
    -7775, 1792), (5708, 2800, 5281)), 4, 3, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0360 : BasePool := (.leaf ⟨((3415, -6520, -3760), (4232,
    -1751, 6880), (-6224, -4768, 2615)), 4, 4, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0361 : BasePool := (.node gPool6p27_pool27_part_0359
    gPool6p27_pool27_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0362 : BasePool := (.node gPool6p27_pool27_part_0358
    gPool6p27_pool27_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0363 : BasePool := (.node gPool6p27_pool27_part_0355
    gPool6p27_pool27_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0364 : BasePool := (.leaf ⟨((-2209, 4012, 6880), (-1100,
    -7225, 3860), (7888, 116,
    2465)), 4, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0365 : BasePool := (.leaf ⟨((-6215, 3788, -3916), (1420,
    -4609, -6712), (-5260, -5720,
    2815)), 4, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0366 : BasePool := (.node gPool6p27_pool27_part_0364
    gPool6p27_pool27_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0367 : BasePool := (.leaf ⟨((65, -5180, -6440), (-7420,
    -2873, 2236), (-3640, 5764,
    -4673)), 4, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0368 : BasePool := (.leaf ⟨((-6335, -5308, 56), (2180,
    -2681, -7508), (4840, -5740,
    3455)), 4, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0369 : BasePool := (.node gPool6p27_pool27_part_0367
    gPool6p27_pool27_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0370 : BasePool := (.node gPool6p27_pool27_part_0366
    gPool6p27_pool27_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0371 : BasePool := (.leaf ⟨((-1505, 6416, 4988), (-7040,
    1505, -4060),
    (-4060, -4988, 5191)), 4, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0372 : BasePool := (.leaf ⟨((505, 596, 8228), (-8140,
    1375,
    400), (-1340,
    -8128, 671)), 4, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0373 : BasePool := (.node gPool6p27_pool27_part_0371
    gPool6p27_pool27_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0374 : BasePool := (.leaf ⟨((3265, -4900, -5800), (6940,
    4487, 116), (3080,
    -4916, 5887)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0375 : BasePool := (.leaf ⟨((-4225, -3944, 5908), (-3640,
    7105, 2140), (-6100,
    -1508, -5369)), 4, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0376 : BasePool := (.node gPool6p27_pool27_part_0374
    gPool6p27_pool27_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0377 : BasePool := (.node gPool6p27_pool27_part_0373
    gPool6p27_pool27_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0378 : BasePool := (.node gPool6p27_pool27_part_0370
    gPool6p27_pool27_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0379 : BasePool := (.node gPool6p27_pool27_part_0363
    gPool6p27_pool27_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0380 : BasePool := (.node gPool6p27_pool27_part_0348
    gPool6p27_pool27_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0381 : BasePool := (.node gPool6p27_pool27_part_0317
    gPool6p27_pool27_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0382 : BasePool := (.leaf ⟨((1375,
    -4564, 6752), (-6860, -4345, -1540), (4400, -5348, -4511)), 4, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0383 : BasePool := (.leaf ⟨((-2335,
    7840, 1180), (-7280, -1633, -3556), (-3140, -2044, 7367)), 4, 6, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0384 : BasePool := (.node gPool6p27_pool27_part_0382
    gPool6p27_pool27_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0385 : BasePool := (.leaf ⟨((-2335, -5564, -5648), (3940,
    4295, -5860), (6880, -4348, 1439)), 4, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0386 : BasePool := (.leaf ⟨((6665, 3448, -3464), (4280,
    -1289, 6952), (2360, -7400, -2825)), 4, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0387 : BasePool := (.node gPool6p27_pool27_part_0385
    gPool6p27_pool27_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0388 : BasePool := (.node gPool6p27_pool27_part_0384
    gPool6p27_pool27_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0389 : BasePool := (.leaf ⟨((4865, -6092, -2744), (-6220,
    -5369, 892), (-2440, 1540, -7745)), 4, 6, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0390 : BasePool := (.leaf ⟨((-6525, 4350, 2610), (1914,
    -1827, 7830), (4698, 6786, 435)), 0, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0391 : BasePool := (.node gPool6p27_pool27_part_0389
    gPool6p27_pool27_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0392 : BasePool := (.leaf ⟨((-6525, -4350, -2610),
    (-1914,
    -1827, 7830), (-4698, 6786, 435)), 0, 1, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0393 : BasePool := (.leaf ⟨((-855, 2736, -7752), (4560,
    -6327, -2736), (-6840, -4560, -855)), 0, 5, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0394 : BasePool := (.node gPool6p27_pool27_part_0392
    gPool6p27_pool27_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0395 : BasePool := (.node gPool6p27_pool27_part_0391
    gPool6p27_pool27_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0396 : BasePool := (.node gPool6p27_pool27_part_0388
    gPool6p27_pool27_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0397 : BasePool := (.leaf ⟨((-45, 6990, 4410), (1110,
    -4365,
    6930), (8190, 630,
    -915)), 0, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0398 : BasePool := (.leaf ⟨((-855, -8208, -456), (4560,
    -855, 6840), (-6840, 456, 4617)),
    0, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0399 : BasePool := (.node gPool6p27_pool27_part_0397
    gPool6p27_pool27_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0400 : BasePool := (.leaf ⟨((5491, -2470, -5662), (-1862,
    -7885, 1634), (-5890, 190,
    -5795)), 4, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0401 : BasePool := (.leaf ⟨((-7295, 3160, 2260), (-440,
    4105, -7160), (-3860, -6440,
    -3455)), 1, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0402 : BasePool := (.node gPool6p27_pool27_part_0400
    gPool6p27_pool27_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0403 : BasePool := (.node gPool6p27_pool27_part_0399
    gPool6p27_pool27_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0404 : BasePool := (.leaf ⟨((-3405, -7290, -1890), (4698,
    -435, -6786),
    (5886, -3870, 4323)), 0, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0405 : BasePool := (.leaf ⟨((-1917, -6210, -5106), (5106,
    -4995, 4158),
    (-6210, -2190, 4995)), 0, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0406 : BasePool := (.node gPool6p27_pool27_part_0404
    gPool6p27_pool27_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0407 : BasePool := (.leaf ⟨((5235, 4050, -4950), (270,
    -6531,
    -5058), (-6390, 3042, -4269)), 0, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0408 : BasePool := (.leaf ⟨((4365, 1110, -6930), (3690,
    6579, 3378),
    (5970, -4878, 2979)), 0, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0409 : BasePool := (.node gPool6p27_pool27_part_0407
    gPool6p27_pool27_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0410 : BasePool := (.node gPool6p27_pool27_part_0406
    gPool6p27_pool27_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0411 : BasePool := (.node gPool6p27_pool27_part_0403
    gPool6p27_pool27_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0412 : BasePool := (.node gPool6p27_pool27_part_0396
    gPool6p27_pool27_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0413 : BasePool := (.leaf ⟨((-5575, 140,
    -6100), (-2156, -7775, 1792), (-5708, 2800, 5281)), 1, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0414 : BasePool := (.leaf ⟨((3385, -6740,
    -3380), (-7244, -3935, 592), (-2092, 2720, -7519)), 1, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0415 : BasePool := (.node gPool6p27_pool27_part_0413
    gPool6p27_pool27_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0416 : BasePool := (.leaf ⟨((2135,
    -2320, 7640), (-6160, 4553, 3104), (-5080, -6496, -553)), 1, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0417 : BasePool := (.leaf ⟨((1025, 8200,
    -140), (7112, -959, -4100), (-4084, 388, -7175)), 4, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0418 : BasePool := (.node gPool6p27_pool27_part_0416
    gPool6p27_pool27_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0419 : BasePool := (.node gPool6p27_pool27_part_0415
    gPool6p27_pool27_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0420 : BasePool := (.leaf ⟨((-6199, 3760, -3968), (4432,
    -55, -6976), (-3200, -7360, -1975)), 4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0421 : BasePool := (.leaf ⟨((-4985, 3380, 5660), (6548,
    3361, 3760), (-764, 6752, -4705)), 4, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0422 : BasePool := (.node gPool6p27_pool27_part_0420
    gPool6p27_pool27_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0423 : BasePool := (.leaf ⟨((4985, 6556, -692), (-4540,
    2785, -6320), (-4780, 4192, 5281)), 4, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0424 : BasePool := (.leaf ⟨((-545, -1396, -8128), (340,
    8135, -1420), (8240, -428, -479)), 4, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0425 : BasePool := (.node gPool6p27_pool27_part_0423
    gPool6p27_pool27_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0426 : BasePool := (.node gPool6p27_pool27_part_0422
    gPool6p27_pool27_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0427 : BasePool := (.node gPool6p27_pool27_part_0419
    gPool6p27_pool27_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0428 : BasePool := (.leaf ⟨((6525, -4698, 1914), (2610,
    435,
    -7830), (4350, 6786, 1827)), 0, 6, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0429 : BasePool := (.leaf ⟨((5945, -4060, -4060), (-5684,
    -3335, -4988), (812, 6380, -5191)), 1, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0430 : BasePool := (.node gPool6p27_pool27_part_0428
    gPool6p27_pool27_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0431 : BasePool := (.leaf ⟨((6061, -5510, 1102), (3002,
    1805, -7486), (4750, 5890, 3325)), 1, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0432 : BasePool := (.leaf ⟨((-5149, 2090, -6118), (-3382,
    5795, 4826), (5510, 5510, -2755)), 1, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0433 : BasePool := (.node gPool6p27_pool27_part_0431
    gPool6p27_pool27_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0434 : BasePool := (.node gPool6p27_pool27_part_0430
    gPool6p27_pool27_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0435 : BasePool := (.leaf ⟨((3325, -7334, -1862), (-3610,
    -3325, 6650), (-6650, -1862, -4541)), 1,
    5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0436 : BasePool := (.leaf ⟨((2717, -7106, -3230), (7106,
    3667, -2090), (3230, -2090, 7315)), 4, 4, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0437 : BasePool := (.node gPool6p27_pool27_part_0435
    gPool6p27_pool27_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0438 : BasePool := (.leaf ⟨((-1725, -4950, 6390), (2610,
    -6525, -4350), (7650, 1110, 2925)), 0, 0,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0439 : BasePool := (.leaf ⟨((-3405, -7290, 1890), (1890,
    -2835, -7530), (7290, -2670, 2835)), 0, 0, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0440 : BasePool := (.node gPool6p27_pool27_part_0438
    gPool6p27_pool27_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0441 : BasePool := (.node gPool6p27_pool27_part_0437
    gPool6p27_pool27_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0442 : BasePool := (.node gPool6p27_pool27_part_0434
    gPool6p27_pool27_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0443 : BasePool := (.node gPool6p27_pool27_part_0427
    gPool6p27_pool27_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0444 : BasePool := (.node gPool6p27_pool27_part_0412
    gPool6p27_pool27_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0445 : BasePool := (.leaf ⟨((2015, 500, 8000), (-500,
    -8225,
    640),
    (8000, -640, -1975)), 1, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0446 : BasePool := (.leaf ⟨((3455, -2260, 7160), (-3860,
    -7295, -440), (6440,
    -3160, -4105)), 1, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0447 : BasePool := (.node gPool6p27_pool27_part_0445
    gPool6p27_pool27_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0448 : BasePool := (.leaf ⟨((3415, -6920, -2960), (7160,
    1985, 3620),
    (-2320, -4060, 6815)), 1, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0449 : BasePool := (.leaf ⟨((-3335, -5060, 5620), (6380,
    1415, 5060),
    (-4060, 6380, 3335)), 1, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0450 : BasePool := (.node gPool6p27_pool27_part_0448
    gPool6p27_pool27_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0451 : BasePool := (.node gPool6p27_pool27_part_0447
    gPool6p27_pool27_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0452 : BasePool := (.leaf ⟨((-2495, -4540, 6440), (-5060,
    -4255, -4960), (6040, -5440, -1495)), 4, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0453 : BasePool := (.leaf ⟨((-6335, 2180, -4840), (-3140,
    -7615, 680), (-4280, 2360, 6665)), 4, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0454 : BasePool := (.node gPool6p27_pool27_part_0452
    gPool6p27_pool27_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0455 : BasePool := (.leaf ⟨((4865, 6440, -1780), (5080,
    -2135, 6160), (4340, -4720, -5215)), 1, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0456 : BasePool := (.leaf ⟨((-2785, 6980, 3440), (3140,
    -2335,
    7280), (7120, 3760, -1865)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0457 : BasePool := (.node gPool6p27_pool27_part_0455
    gPool6p27_pool27_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0458 : BasePool := (.node gPool6p27_pool27_part_0454
    gPool6p27_pool27_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0459 : BasePool := (.node gPool6p27_pool27_part_0451
    gPool6p27_pool27_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0460 : BasePool := (.leaf ⟨((8135, -1180,
    860), (340, 6265, 5380), (-1420, -5260, 6215)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0461 : BasePool := (.leaf ⟨((-545, 8240, -340),
    (3760, -55, -7360), (-7340, -640, -3745)), 4, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0462 : BasePool := (.node gPool6p27_pool27_part_0460
    gPool6p27_pool27_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0463 : BasePool := (.leaf ⟨((1245, 5310, -6210),
    (7290, 2115, 3270), (3690, -5970, -4365)), 0, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0464 : BasePool := (.leaf ⟨((-4865, 6520, -1460),
    (-2440, -3415, -7120), (-6220, -3760, 3935)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0465 : BasePool := (.node gPool6p27_pool27_part_0463
    gPool6p27_pool27_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0466 : BasePool := (.node gPool6p27_pool27_part_0462
    gPool6p27_pool27_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0467 : BasePool := (.leaf ⟨((-55,
    -8240, 640), (-3760, -545, -7340), (7360, -340, -3745)), 4, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0468 : BasePool := (.leaf ⟨((-65, 8120,
    -1540), (-6440, -1015, -5080), (-5180, 1160, 6335)), 4, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0469 : BasePool := (.node gPool6p27_pool27_part_0467
    gPool6p27_pool27_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0470 : BasePool := (.leaf ⟨((-575,
    -5860, -5800), (860, -5825, 5800), (-8200, -200, 1015)), 4, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0471 : BasePool := (.leaf ⟨((3501, -7482,
    -270), (-4518, -2349, 6510), (-5970, -2610, -5085)), 0, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0472 : BasePool := (.node gPool6p27_pool27_part_0470
    gPool6p27_pool27_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0473 : BasePool := (.node gPool6p27_pool27_part_0469
    gPool6p27_pool27_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0474 : BasePool := (.node gPool6p27_pool27_part_0466
    gPool6p27_pool27_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0475 : BasePool := (.node gPool6p27_pool27_part_0459
    gPool6p27_pool27_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0476 : BasePool := (.leaf ⟨((-3123, -3114, 6990), (-4890,
    -4995, -4410), (5886, -5802, 45)), 0, 1, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0477 : BasePool := (.leaf ⟨((-3027, -7686, 270), (4950,
    -1725, 6390), (-5886, 2502, 5235)), 0, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0478 : BasePool := (.node gPool6p27_pool27_part_0476
    gPool6p27_pool27_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0479 : BasePool := (.leaf ⟨((-1485, 8070, 990), (4806,
    1683,
    -6510), (-6558, -594, -4995)), 0, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0480 : BasePool := (.leaf ⟨((6525, -4350, -2610), (-4014,
    -1827, -6990), (3102, 6786, -3555)), 0, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0481 : BasePool := (.node gPool6p27_pool27_part_0479
    gPool6p27_pool27_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0482 : BasePool := (.node gPool6p27_pool27_part_0478
    gPool6p27_pool27_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0483 : BasePool := (.leaf ⟨((-4851, 1782, -6450), (-6618,
    -99, 4950), (990, 8070, 1485)), 0, 1, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0484 : BasePool := (.leaf ⟨((-7101, 2190, -3618), (4050,
    1485, -7050), (-1218, -7830, -2349)), 0, 2, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0485 : BasePool := (.node gPool6p27_pool27_part_0483
    gPool6p27_pool27_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0486 : BasePool := (.leaf ⟨((2349, 7830, -1218), (-3270,
    2115, 7290), (7218, -1590, 3699)), 0, 2,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0487 : BasePool := (.leaf ⟨((4269, -4950, -5058), (6390,
    5235, 270), (3042, -4050, 6531)), 0, 2, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0488 : BasePool := (.node gPool6p27_pool27_part_0486
    gPool6p27_pool27_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0489 : BasePool := (.node gPool6p27_pool27_part_0485
    gPool6p27_pool27_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0490 : BasePool := (.node gPool6p27_pool27_part_0482
    gPool6p27_pool27_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0491 : BasePool := (.leaf ⟨((-2115, 7290, 3270), (7962,
    2205, 234), (-666, 3210,
    -7587)), 0, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0492 : BasePool := (.leaf ⟨((5373, 4830, -4014), (5886,
    -5715, 1002), (-2190, -3510,
    -7155)), 0, 3, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0493 : BasePool := (.node gPool6p27_pool27_part_0491
    gPool6p27_pool27_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0494 : BasePool := (.leaf ⟨((6525, -2610, 4350), (3858,
    7155, -1494), (-3294,
    3210, 6867)), 0, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0495 : BasePool := (.leaf ⟨((-1917, -6210, 5106), (5106,
    -4995, -4158), (6210, 2190,
    4995)), 0, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0496 : BasePool := (.node gPool6p27_pool27_part_0494
    gPool6p27_pool27_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0497 : BasePool := (.node gPool6p27_pool27_part_0493
    gPool6p27_pool27_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0498 : BasePool := (.leaf ⟨((3789, 6510, -3402), (-1890,
    -2835, -7530),
    (-7098, 4230, 189)), 0, 3, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0499 : BasePool := (.leaf ⟨((2925, -1110, 7650), (7722,
    45,
    -2946), (354,
    8190, 1053)), 0, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0500 : BasePool := (.node gPool6p27_pool27_part_0498
    gPool6p27_pool27_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0501 : BasePool := (.leaf ⟨((-3267, -6510, 3906), (3906,
    2205, 6942),
    (-6510, 4590, 2205)), 0, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0502 : BasePool := (.leaf ⟨((2205, -7290, -3210), (2454,
    -2547, 7470),
    (-7578, -2946, 1485)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0503 : BasePool := (.node gPool6p27_pool27_part_0501
    gPool6p27_pool27_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0504 : BasePool := (.node gPool6p27_pool27_part_0500
    gPool6p27_pool27_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0505 : BasePool := (.node gPool6p27_pool27_part_0497
    gPool6p27_pool27_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0506 : BasePool := (.node gPool6p27_pool27_part_0490
    gPool6p27_pool27_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0507 : BasePool := (.node gPool6p27_pool27_part_0475
    gPool6p27_pool27_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0508 : BasePool := (.node gPool6p27_pool27_part_0444
    gPool6p27_pool27_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0509 : BasePool := (.node gPool6p27_pool27_part_0381
    gPool6p27_pool27_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p27_pool27_part_0510 : BasePool := (.node gPool6p27_pool27_part_0254
    gPool6p27_pool27_part_0509)

/-- Generated certificate root. -/
noncomputable def pool27 : BasePool := gPool6p27_pool27_part_0510

theorem pool27_ok : poolValid 19 29 dirs19 dirs29 pool27 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
