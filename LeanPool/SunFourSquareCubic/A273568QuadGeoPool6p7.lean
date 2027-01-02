/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p7 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool7` for the quad geo pool6p7 case. -/
noncomputable abbrev gPool6p7_pool7Part0000 : BasePool := (.leaf ⟨((45, 8238, -666), (-8190, -45,
    -1110), (-1110, 666, 8163)), 0, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0001 : BasePool := (.leaf ⟨((-3885, 270, 7290), (-270,
    -8259,
    162),
    (7290, -162, 3891)), 0, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0002 : BasePool := (.node gPool6p7_pool7Part0000
    gPool6p7_pool7Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0003 : BasePool := (.leaf ⟨((435, -7830, 2610), (3870,
    -2115,
    -6990),
    (7290, 1590, 3555)), 0, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0004 : BasePool := (.leaf ⟨((3555, 2610, -6990), (-7290,
    -435,
    -3870), (-1590,
    7830, 2115)), 0, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0005 : BasePool := (.node gPool6p7_pool7Part0003
    gPool6p7_pool7Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0006 : BasePool := (.node gPool6p7_pool7Part0002
    gPool6p7_pool7Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0007 : BasePool := (.leaf ⟨((1485, 90, -8130), (-990, 8205,
    -90),
    (8070, 990, 1485)), 0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0008 : BasePool := (.leaf ⟨((-435, 7470, -3510), (7830,
    1485,
    2190), (2610,
    -3210, -7155)), 0, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0009 : BasePool := (.node gPool6p7_pool7Part0007
    gPool6p7_pool7Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0010 : BasePool := (.leaf ⟨((7315, 1330, -3610), (3838,
    -3059,
    6650),
    (-266, -7562, -3325)), 2, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0011 : BasePool := (.leaf ⟨((-575, 8200, -860), (5800,
    1015,
    5800), (5860,
    -200, -5825)), 1, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0012 : BasePool := (.node gPool6p7_pool7Part0010
    gPool6p7_pool7Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0013 : BasePool := (.node gPool6p7_pool7Part0009
    gPool6p7_pool7Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0014 : BasePool := (.node gPool6p7_pool7Part0006
    gPool6p7_pool7Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0015 : BasePool := (.leaf ⟨((-7615, 2180, 2360), (3140,
    6335, 4280), (-680, 4840, -6665)), 1, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0016 : BasePool := (.leaf ⟨((-385, 5240, 6380), (4280,
    -5335,
    4640), (7060, 3520, -2465)), 1, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0017 : BasePool := (.node gPool6p7_pool7Part0015
    gPool6p7_pool7Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0018 : BasePool := (.leaf ⟨((4735, -5960, 3220), (-6280,
    -5335, -640), (2540, -2080, -7585)), 1, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0019 : BasePool := (.leaf ⟨((-7225, 1100, 3860), (-2500,
    4985, -6100), (-3140, -6500, -4025)), 1, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0020 : BasePool := (.node gPool6p7_pool7Part0018
    gPool6p7_pool7Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0021 : BasePool := (.node gPool6p7_pool7Part0017
    gPool6p7_pool7Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0022 : BasePool := (.leaf ⟨((6815, -2320,
    4060), (-2960, 3415, 6920), (-3620, -7160, 1985)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0023 : BasePool := (.leaf ⟨((185, -4780, -6740),
    (-5660, -4985, 3380), (-6020, 4540, -3385)), 2, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0024 : BasePool := (.node gPool6p7_pool7Part0022
    gPool6p7_pool7Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0025 : BasePool := (.leaf ⟨((2345, 7040,
    3640), (7840, -1505, -2140), (-1160, 4060, -7105)), 2, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0026 : BasePool := (.leaf ⟨((-3385, -4540,
    -6020), (-3380, -4985, 5660), (-6740, 4780, 185)), 2, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0027 : BasePool := (.node gPool6p7_pool7Part0025
    gPool6p7_pool7Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0028 : BasePool := (.node gPool6p7_pool7Part0024
    gPool6p7_pool7Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0029 : BasePool := (.node gPool6p7_pool7Part0021
    gPool6p7_pool7Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0030 : BasePool := (.node gPool6p7_pool7Part0014
    gPool6p7_pool7Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0031 : BasePool := (.leaf ⟨((-6665, -4840, -680), (-4280,
    6335, -3140), (2360, -2180, -7615)), 3, 0, 5,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0032 : BasePool := (.leaf ⟨((-4255, 5440, -4540), (-4960,
    1495, 6440), (5060, 6040, 2495)), 3, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0033 : BasePool := (.node gPool6p7_pool7Part0031
    gPool6p7_pool7Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0034 : BasePool := (.leaf ⟨((2815, 1880, 7540), (-7640,
    2135,
    2320), (-1420, -7760, 2465)), 3, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0035 : BasePool := (.leaf ⟨((2615, -80, -7840), (3760,
    7265,
    1180), (6880, -3940, 2335)), 3, 0, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0036 : BasePool := (.node gPool6p7_pool7Part0034
    gPool6p7_pool7Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0037 : BasePool := (.node gPool6p7_pool7Part0033
    gPool6p7_pool7Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0038 : BasePool := (.leaf ⟨((-575, 860, 8200), (-5860,
    -5825,
    200), (5800, -5800, 1015)), 3, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0039 : BasePool := (.leaf ⟨((185, -1820, 8060), (-7540,
    -3335,
    -580), (3380, -7340, -1735)), 3, 0, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0040 : BasePool := (.node gPool6p7_pool7Part0038
    gPool6p7_pool7Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0041 : BasePool := (.leaf ⟨((-1015, -6440, -5080), (8120,
    -65,
    -1540), (1160, -5180, 6335)), 3, 0, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0042 : BasePool := (.leaf ⟨((7735, 800, -2800), (800,
    -8225,
    -140), (-2800, -140, -7775)), 4, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0043 : BasePool := (.node gPool6p7_pool7Part0041
    gPool6p7_pool7Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0044 : BasePool := (.node gPool6p7_pool7Part0040
    gPool6p7_pool7Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0045 : BasePool := (.node gPool6p7_pool7Part0037
    gPool6p7_pool7Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0046 : BasePool := (.leaf ⟨((-7745, -1660, 2360), (1540,
    -8095, -640), (2440, -160, 7895)),
    4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0047 : BasePool := (.leaf ⟨((1015, -5800, -5800), (-200,
    5825,
    -5860), (8200, 860, 575)), 4, 0, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0048 : BasePool := (.node gPool6p7_pool7Part0046
    gPool6p7_pool7Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0049 : BasePool := (.leaf ⟨((-1865, -7120, -3760), (-3440,
    -2785, 6980), (-7280, 3140, -2335)), 4,
    0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0050 : BasePool := (.leaf ⟨((-7585, 640, 3220), (-2080,
    5335,
    -5960), (-2540, -6280, -4735)), 4, 0,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0051 : BasePool := (.node gPool6p7_pool7Part0049
    gPool6p7_pool7Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0052 : BasePool := (.node gPool6p7_pool7Part0048
    gPool6p7_pool7Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0053 : BasePool := (.leaf ⟨((2205, 4590, 6510), (1806,
    -6867,
    4230), (7758, 294,
    -2835)), 0, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0054 : BasePool := (.leaf ⟨((4269, 6390, -3042), (-4950,
    5235,
    4050), (5058, -270, 6531)),
    0, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0055 : BasePool := (.node gPool6p7_pool7Part0053
    gPool6p7_pool7Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0056 : BasePool := (.leaf ⟨((-45, -4410, -6990), (5802,
    -4995,
    3114), (-5886, -4890,
    3123)), 0, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0057 : BasePool := (.leaf ⟨((-4365, 6210, 3270), (-2562,
    -4995, 6066), (6534, 2190,
    4563)), 0, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0058 : BasePool := (.node gPool6p7_pool7Part0056
    gPool6p7_pool7Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0059 : BasePool := (.node gPool6p7_pool7Part0055
    gPool6p7_pool7Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0060 : BasePool := (.node gPool6p7_pool7Part0052
    gPool6p7_pool7Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0061 : BasePool := (.node gPool6p7_pool7Part0045
    gPool6p7_pool7Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0062 : BasePool := (.node gPool6p7_pool7Part0030
    gPool6p7_pool7Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0063 : BasePool := (.leaf ⟨((-861, 3798, 7290),
    (2502, -6861, 3870), (7830, 2610, -435)), 0, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0064 : BasePool := (.leaf ⟨((7875, 1650, 1890), (1134,
    3213, -7530), (-2238, 7434, 2835)), 0, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0065 : BasePool := (.node gPool6p7_pool7Part0063
    gPool6p7_pool7Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0066 : BasePool := (.leaf ⟨((1827, -6786, -4350),
    (4350, -2925, 6390), (-6786, -3702, 2925)), 0, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0067 : BasePool := (.leaf ⟨((3789, -3402, -6510),
    (-7098, 189, -4230), (1890, 7530, -2835)), 0, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0068 : BasePool := (.node gPool6p7_pool7Part0066
    gPool6p7_pool7Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0069 : BasePool := (.node gPool6p7_pool7Part0065
    gPool6p7_pool7Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0070 : BasePool := (.leaf ⟨((7395,
    3006, -2142), (2610, -867, 7794), (2610, -7650, -1725)), 0, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0071 : BasePool := (.leaf ⟨((-6525, 522,
    5046), (-1110, 7875, -2250), (-4950, -2454, -6147)), 0, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0072 : BasePool := (.node gPool6p7_pool7Part0070
    gPool6p7_pool7Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0073 : BasePool := (.leaf ⟨((-8205,
    738, -666), (-990, -5565, 6030), (90, 6066, 5613)), 0, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0074 : BasePool := (.leaf ⟨((-1485, 4050,
    7050), (-8130, -819, -1242), (90, -7158, 4131)), 0, 5, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0075 : BasePool := (.node gPool6p7_pool7Part0073
    gPool6p7_pool7Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0076 : BasePool := (.node gPool6p7_pool7Part0072
    gPool6p7_pool7Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0077 : BasePool := (.node gPool6p7_pool7Part0069
    gPool6p7_pool7Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0078 : BasePool := (.leaf ⟨((-1725, -8082, -126), (-2610,
    435,
    7830), (-7650, 1674, -2643)), 0, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0079 : BasePool := (.leaf ⟨((1245, -8046, -1422), (-6210,
    3,
    -5454), (5310, 1890, -6045)), 0, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0080 : BasePool := (.node gPool6p7_pool7Part0078
    gPool6p7_pool7Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0081 : BasePool := (.leaf ⟨((-435, -2610, 7830), (-3870,
    -6861, -2502), (7290, -3798, -861)), 0, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0082 : BasePool := (.leaf ⟨((-4995, 1266, 6462), (990,
    8163,
    -834), (-6510, 270, -5085)), 0, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0083 : BasePool := (.node gPool6p7_pool7Part0081
    gPool6p7_pool7Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0084 : BasePool := (.node gPool6p7_pool7Part0080
    gPool6p7_pool7Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0085 : BasePool := (.leaf ⟨((1485, -4050, 7050), (-8130,
    -819,
    1242), (90, -7158, -4131)), 0, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0086 : BasePool := (.leaf ⟨((2205, -1806, 7758), (4590,
    6867,
    294), (-6510, 4230, 2835)), 0, 6, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0087 : BasePool := (.node gPool6p7_pool7Part0085
    gPool6p7_pool7Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0088 : BasePool := (.leaf ⟨((5085, 4122, -5046), (3210,
    -7155,
    -2610), (-5670, -354, -6003)), 0, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0089 : BasePool := (.leaf ⟨((3625, 5800, -4640), (6488, 41,
    5120), (3616, -5888, -4535)), 1, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0090 : BasePool := (.node gPool6p7_pool7Part0088
    gPool6p7_pool7Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0091 : BasePool := (.node gPool6p7_pool7Part0087
    gPool6p7_pool7Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0092 : BasePool := (.node gPool6p7_pool7Part0084
    gPool6p7_pool7Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0093 : BasePool := (.node gPool6p7_pool7Part0077
    gPool6p7_pool7Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0094 : BasePool := (.leaf ⟨((1415, -220, -8140), (-5060,
    -6497, -704), (-6380, 5104,
    -1247)), 1, 6, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0095 : BasePool := (.leaf ⟨((2785, 7780, -160), (7612,
    -2759,
    -1660), (-1616, 412,
    -8095)), 2, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0096 : BasePool := (.node gPool6p7_pool7Part0094
    gPool6p7_pool7Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0097 : BasePool := (.leaf ⟨((4873, -4136, 5240), (-2264,
    -7127, -3520), (6280, 640,
    -5335)), 2, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0098 : BasePool := (.leaf ⟨((-1193, 8176, 200), (-976,
    -343,
    8200), (8120, 1160, 1015)),
    2, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0099 : BasePool := (.node gPool6p7_pool7Part0097
    gPool6p7_pool7Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0100 : BasePool := (.node gPool6p7_pool7Part0096
    gPool6p7_pool7Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0101 : BasePool := (.leaf ⟨((8225, 140, -800), (-724,
    -2425,
    -7868), (-368, 7900,
    -2401)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0102 : BasePool := (.leaf ⟨((4831, -3380, 5792), (6292,
    -185,
    -5356), (2320, 7540, 2465)),
    2, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0103 : BasePool := (.node gPool6p7_pool7Part0101
    gPool6p7_pool7Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0104 : BasePool := (.leaf ⟨((5153, 4820, -4304), (1420,
    -6215,
    -5260), (-6304, 2540,
    -4703)), 2, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0105 : BasePool := (.leaf ⟨((65, 5180, -6440), (7420,
    -2873,
    -2236), (-3640, -5764,
    -4673)), 2, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0106 : BasePool := (.node gPool6p7_pool7Part0104
    gPool6p7_pool7Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0107 : BasePool := (.node gPool6p7_pool7Part0103
    gPool6p7_pool7Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0108 : BasePool := (.node gPool6p7_pool7Part0100
    gPool6p7_pool7Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0109 : BasePool := (.leaf ⟨((-1375, -4640, -6700), (-7216,
    -2465,
    3188), (-3788, 6380, -3641)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0110 : BasePool := (.leaf ⟨((-263, -8116, 1540), (-116,
    -1537,
    -8120),
    (8260, -280, -65)), 3, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0111 : BasePool := (.node gPool6p7_pool7Part0109
    gPool6p7_pool7Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0112 : BasePool := (.leaf ⟨((-6815, -196, 4672), (-4060,
    4345,
    -5740),
    (-2320, -7028, -3679)), 3, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0113 : BasePool := (.leaf ⟨((-7735, -1040, 2720), (2800,
    -4777, 6136),
    (800, 6664, 4823)), 3, 6, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0114 : BasePool := (.node gPool6p7_pool7Part0112
    gPool6p7_pool7Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0115 : BasePool := (.node gPool6p7_pool7Part0111
    gPool6p7_pool7Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0116 : BasePool := (.leaf ⟨((-7415, 3080, 1960), (-3640,
    -5897,
    -4504), (-280, -4904, 6647)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0117 : BasePool := (.leaf ⟨((-1247, 8096, 1100), (-5104,
    97,
    -6500),
    (-6380, -1660, 4985)), 4, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0118 : BasePool := (.node gPool6p7_pool7Part0116
    gPool6p7_pool7Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0119 : BasePool := (.leaf ⟨((-1601, 7868, -1960), (6020,
    -185,
    -5660), (-5432, -2524, -5695)), 4, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0120 : BasePool := (.leaf ⟨((-185, -6292, -5356), (3380,
    4831,
    -5792), (7540, -2320, 2465)), 4, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0121 : BasePool := (.node gPool6p7_pool7Part0119
    gPool6p7_pool7Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0122 : BasePool := (.node gPool6p7_pool7Part0118
    gPool6p7_pool7Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0123 : BasePool := (.node gPool6p7_pool7Part0115
    gPool6p7_pool7Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0124 : BasePool := (.node gPool6p7_pool7Part0108
    gPool6p7_pool7Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0125 : BasePool := (.node gPool6p7_pool7Part0093
    gPool6p7_pool7Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0126 : BasePool := (.node gPool6p7_pool7Part0062
    gPool6p7_pool7Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0127 : BasePool := (.leaf ⟨((7265, -3200, -2300), (-80,
    4703,
    -6796), (3940, 5996, 4103)), 4, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0128 : BasePool := (.leaf ⟨((4865, -4340, 5080), (-6220,
    -647,
    5404), (-2440, -7004, -3647)), 4, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0129 : BasePool := (.node gPool6p7_pool7Part0127
    gPool6p7_pool7Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0130 : BasePool := (.leaf ⟨((-2785, -6980, -3440), (7580,
    -1607, -2876), (1760, -4124, 6943)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0131 : BasePool := (.leaf ⟨((-1375, -596, 8128), (-8140,
    505,
    -1340), (-400, -8228, -671)), 4, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0132 : BasePool := (.node gPool6p7_pool7Part0130
    gPool6p7_pool7Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0133 : BasePool := (.node gPool6p7_pool7Part0129
    gPool6p7_pool7Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0134 : BasePool := (.leaf ⟨((1495, 1568, 7976), (-4960,
    6601,
    -368), (-6440, -4720, 2135)), 4, 6,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0135 : BasePool := (.leaf ⟨((-185, 5660, 6020), (-8260,
    -287,
    16), (220, -6016, 5663)), 4, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0136 : BasePool := (.node gPool6p7_pool7Part0134
    gPool6p7_pool7Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0137 : BasePool := (.leaf ⟨((-55, 6976, 4432), (7360,
    -1975,
    3200), (3760, 3968, -6199)), 4, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0138 : BasePool := (.leaf ⟨((2755, 5510, 5510), (1102,
    -6061,
    5510), (7714, -1102, -2755)), 4, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0139 : BasePool := (.node gPool6p7_pool7Part0137
    gPool6p7_pool7Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0140 : BasePool := (.node gPool6p7_pool7Part0136
    gPool6p7_pool7Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0141 : BasePool := (.node gPool6p7_pool7Part0133
    gPool6p7_pool7Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0142 : BasePool := (.leaf ⟨((-7395, -2610, -2610), (-2610,
    -435, 7830), (-2610, 7830,
    -435)), 0, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0143 : BasePool := (.leaf ⟨((-5985, 3420, 4560), (3420,
    -3135,
    6840), (4560, 6840, 855)),
    0, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0144 : BasePool := (.node gPool6p7_pool7Part0142
    gPool6p7_pool7Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0145 : BasePool := (.leaf ⟨((5985, 5700, 0), (-3420, 3591,
    6612), (4560, -4788, 4959)), 0,
    6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0146 : BasePool := (.leaf ⟨((2465, 2320, -7540), (4640,
    -6815,
    -580), (-6380, -4060, -3335)), 3, 0, 15,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0147 : BasePool := (.node gPool6p7_pool7Part0145
    gPool6p7_pool7Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0148 : BasePool := (.node gPool6p7_pool7Part0144
    gPool6p7_pool7Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0149 : BasePool := (.leaf ⟨((-5795, -5890, -190), (2090,
    -1805, -7790), (5510, -5510, 2755)),
    4, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0150 : BasePool := (.leaf ⟨((7395, 3654, -522), (-2610,
    6003,
    5046), (2610, -4350, 6525)), 0, 6,
    19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0151 : BasePool := (.node gPool6p7_pool7Part0149
    gPool6p7_pool7Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0152 : BasePool := (.leaf ⟨((3335, -580, 7540), (7540,
    -377,
    -3364), (580, 8236, 377)), 2, 6, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0153 : BasePool := (.leaf ⟨((1805, 7942, -1406), (-2090,
    -931,
    -7942), (-7790, 2090, 1805)), 4, 6, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0154 : BasePool := (.node gPool6p7_pool7Part0152
    gPool6p7_pool7Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0155 : BasePool := (.node gPool6p7_pool7Part0151
    gPool6p7_pool7Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0156 : BasePool := (.node gPool6p7_pool7Part0148
    gPool6p7_pool7Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0157 : BasePool := (.node gPool6p7_pool7Part0141
    gPool6p7_pool7Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0158 : BasePool := (.leaf ⟨((7885, -1330, -2090), (2090,
    7315,
    3230), (1330,
    -3610, 7315)), 3, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0159 : BasePool := (.leaf ⟨((-2755, -6346, 4522), (5510,
    1805,
    5890), (-5510, 4978,
    3629)), 2, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0160 : BasePool := (.node gPool6p7_pool7Part0158
    gPool6p7_pool7Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0161 : BasePool := (.leaf ⟨((7885, 1634, 1862), (-190,
    -5795,
    5890), (2470, -5662,
    -5491)), 4, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0162 : BasePool := (.leaf ⟨((1805, -2090, -7790), (5890,
    5795,
    -190), (5510, -5510,
    2755)), 4, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0163 : BasePool := (.node gPool6p7_pool7Part0161
    gPool6p7_pool7Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0164 : BasePool := (.node gPool6p7_pool7Part0160
    gPool6p7_pool7Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0165 : BasePool := (.leaf ⟨((6815, 2320, 4060), (-2320,
    -4553,
    6496), (4060,
    -6496, -3103)), 4, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0166 : BasePool := (.leaf ⟨((-3325, -4750, -5890), (6650,
    1235, -4750), (3610,
    -6650, 3325)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0167 : BasePool := (.node gPool6p7_pool7Part0165
    gPool6p7_pool7Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0168 : BasePool := (.leaf ⟨((1485, -990, -8070), (-90,
    -8205,
    990), (-8130,
    -90, -1485)), 0, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0169 : BasePool := (.leaf ⟨((-1235, -7790, 2470), (4750,
    -2717, -6194), (6650, 494,
    4883)), 1, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0170 : BasePool := (.node gPool6p7_pool7Part0168
    gPool6p7_pool7Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0171 : BasePool := (.node gPool6p7_pool7Part0167
    gPool6p7_pool7Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0172 : BasePool := (.node gPool6p7_pool7Part0164
    gPool6p7_pool7Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0173 : BasePool := (.leaf ⟨((-7315, -1330, 3610), (-1330,
    -6403,
    -5054), (3610, -5054, 5453)), 2, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0174 : BasePool := (.leaf ⟨((1505, 7840, -2140), (7040,
    -2345,
    -3640), (-4060, -1160, -7105)), 3, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0175 : BasePool := (.node gPool6p7_pool7Part0173
    gPool6p7_pool7Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0176 : BasePool := (.leaf ⟨((-2835, -7290, 2670), (-4890,
    -531, -6642), (6030, -3858, -4131)), 0, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0177 : BasePool := (.leaf ⟨((-7965, 270, 2190), (1530,
    -5235,
    6210), (1590, 6390, 4995)), 0, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0178 : BasePool := (.node gPool6p7_pool7Part0176
    gPool6p7_pool7Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0179 : BasePool := (.node gPool6p7_pool7Part0175
    gPool6p7_pool7Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0180 : BasePool := (.leaf ⟨((-7395, 3690, -90), (-2610,
    -5085, 5970), (2610, 5370, 5715)), 0, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0181 : BasePool := (.leaf ⟨((435, -3510, 7470), (2610,
    7155,
    3210), (-7830, 2190, 1485)), 0, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0182 : BasePool := (.node gPool6p7_pool7Part0180
    gPool6p7_pool7Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0183 : BasePool := (.leaf ⟨((-1485, 2190, -7830), (-3210,
    7155, 2610), (7470, 3510, -435)), 0, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0184 : BasePool := (.leaf ⟨((-5235, -6390, -270), (6210,
    -4995,
    -2190), (1530, -1590, 7965)), 0, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0185 : BasePool := (.node gPool6p7_pool7Part0183
    gPool6p7_pool7Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0186 : BasePool := (.node gPool6p7_pool7Part0182
    gPool6p7_pool7Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0187 : BasePool := (.node gPool6p7_pool7Part0179
    gPool6p7_pool7Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0188 : BasePool := (.node gPool6p7_pool7Part0172
    gPool6p7_pool7Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0189 : BasePool := (.node gPool6p7_pool7Part0157
    gPool6p7_pool7Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0190 : BasePool := (.leaf ⟨((4345, 5740, -4060), (4060,
    -5945,
    -4060), (-5740, 140, -5945)), 2, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0191 : BasePool := (.leaf ⟨((-4255, -4960, -5060), (5440,
    1495, -6040), (4540, -6440, 2495)), 2, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0192 : BasePool := (.node gPool6p7_pool7Part0190
    gPool6p7_pool7Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0193 : BasePool := (.leaf ⟨((-2465, -7540, 2320), (7820,
    -2015, 1760), (-1040, 2720, 7735)), 3, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0194 : BasePool := (.leaf ⟨((-2815, -7640, 1420), (-1880,
    2135, 7760), (-7540, 2320, -2465)), 4, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0195 : BasePool := (.node gPool6p7_pool7Part0193
    gPool6p7_pool7Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0196 : BasePool := (.node gPool6p7_pool7Part0192
    gPool6p7_pool7Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0197 : BasePool := (.leaf ⟨((7965, 354, -2178), (270,
    -8253,
    -354), (-2190, 270, -7965)), 0, 5, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0198 : BasePool := (.leaf ⟨((5235, 5886, 2502), (-270,
    -3027,
    7686), (6390, -4950, -1725)), 0, 6, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0199 : BasePool := (.node gPool6p7_pool7Part0197
    gPool6p7_pool7Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0200 : BasePool := (.leaf ⟨((-5715, -5310, 2730), (5970,
    -5139, 2502), (90, 3702, 7389)), 0, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0201 : BasePool := (.leaf ⟨((5795, -3382, -4826), (2090,
    -5149, 6118), (-5510, -5510, -2755)), 2, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0202 : BasePool := (.node gPool6p7_pool7Part0200
    gPool6p7_pool7Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0203 : BasePool := (.node gPool6p7_pool7Part0199
    gPool6p7_pool7Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0204 : BasePool := (.node gPool6p7_pool7Part0196
    gPool6p7_pool7Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0205 : BasePool := (.leaf ⟨((-6185, -4760, -2720), (-680,
    4735, -6740), (5440, -4820,
    -3935)), 1, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0206 : BasePool := (.leaf ⟨((7175, 4100, -140), (3500,
    -6265,
    -4100), (-2140, 3500,
    -7175)), 2, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0207 : BasePool := (.node gPool6p7_pool7Part0205
    gPool6p7_pool7Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0208 : BasePool := (.leaf ⟨((-2465, -7060, 3520), (-6380,
    -385, -5240), (4640,
    -4280, -5335)), 3, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0209 : BasePool := (.leaf ⟨((-2465, -3520, 7060), (-4640,
    -5335, -4280), (6380,
    -5240, -385)), 3, 0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0210 : BasePool := (.node gPool6p7_pool7Part0208
    gPool6p7_pool7Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0211 : BasePool := (.node gPool6p7_pool7Part0207
    gPool6p7_pool7Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0212 : BasePool := (.leaf ⟨((-4865, -6520, -1460), (2440,
    -3415,
    7120), (-6220, 3760, 3935)), 3, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0213 : BasePool := (.leaf ⟨((1145, 6940, -4340), (-8140,
    505,
    -1340),
    (-860, 4460, 6905)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0214 : BasePool := (.node gPool6p7_pool7Part0212
    gPool6p7_pool7Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0215 : BasePool := (.leaf ⟨((-5335, -5240, 3520), (4280,
    385,
    7060),
    (-4640, 6380, 2465)), 4, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0216 : BasePool := (.leaf ⟨((-1015, 8200, -200), (-5800,
    -575,
    5860), (5800,
    860, 5825)), 4, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0217 : BasePool := (.node gPool6p7_pool7Part0215
    gPool6p7_pool7Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0218 : BasePool := (.node gPool6p7_pool7Part0214
    gPool6p7_pool7Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0219 : BasePool := (.node gPool6p7_pool7Part0211
    gPool6p7_pool7Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0220 : BasePool := (.node gPool6p7_pool7Part0204
    gPool6p7_pool7Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0221 : BasePool := (.leaf ⟨((8253, 270, -354), (354,
    -7965, 2178), (-270, -2190, -7965)), 0, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0222 : BasePool := (.leaf ⟨((1971, 7722, 2190), (8022,
    -1971,
    -270), (270, 2190, -7965)), 0, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0223 : BasePool := (.node gPool6p7_pool7Part0221
    gPool6p7_pool7Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0224 : BasePool := (.leaf ⟨((915, 6174, -5418), (6930,
    -3507,
    -2826), (-4410, -4230, -5565)), 0, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0225 : BasePool := (.leaf ⟨((-7965, 270, -2190), (-2190,
    -1971,
    7722), (-270, 8022, 1971)), 0, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0226 : BasePool := (.node gPool6p7_pool7Part0224
    gPool6p7_pool7Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0227 : BasePool := (.node gPool6p7_pool7Part0223
    gPool6p7_pool7Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0228 : BasePool := (.leaf ⟨((4365, 6930, 1110), (5970,
    -2979, -4878), (-3690, 3378, -6579)), 0, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0229 : BasePool := (.leaf ⟨((6525, 3102, 4014), (-2610,
    -3555, 6990), (4350, -6786, -1827)), 0, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0230 : BasePool := (.node gPool6p7_pool7Part0228
    gPool6p7_pool7Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0231 : BasePool := (.leaf ⟨((-5085, -6174, 2082),
    (-5970, 3357, -4626), (2610, -4350, -6525)), 0, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0232 : BasePool := (.leaf ⟨((-6815, -4292, -1856),
    (3620, -6919, 2708), (-2960, 1420, 7585)), 1, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0233 : BasePool := (.node gPool6p7_pool7Part0231
    gPool6p7_pool7Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0234 : BasePool := (.node gPool6p7_pool7Part0230
    gPool6p7_pool7Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0235 : BasePool := (.node gPool6p7_pool7Part0227
    gPool6p7_pool7Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0236 : BasePool := (.leaf ⟨((3169, 6160, 4508), (1792,
    -5345,
    6044), (7420, -1340, -3385)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0237 : BasePool := (.leaf ⟨((4873, -5240, 4136), (6280,
    5335,
    -640), (-2264, 3520, 7127)), 2, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0238 : BasePool := (.node gPool6p7_pool7Part0236
    gPool6p7_pool7Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0239 : BasePool := (.leaf ⟨((-6983, 844, 4340), (2156,
    -6433,
    4720), (3860, 5120, 5215)), 2, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0240 : BasePool := (.leaf ⟨((-193,
    -3676, -7400), (-4124, 6457, -3100), (7160, 3620, -1985)), 2, 4, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0241 : BasePool := (.node gPool6p7_pool7Part0239
    gPool6p7_pool7Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0242 : BasePool := (.node gPool6p7_pool7Part0238
    gPool6p7_pool7Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0243 : BasePool := (.leaf ⟨((-8023, -1936, -440), (-1936,
    7223, 3520), (-440, 3520, -7465)), 2, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0244 : BasePool := (.leaf ⟨((-4735, -6700, 1000), (-2540,
    2887, 7316), (-6280, 3884, -3713)), 2, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0245 : BasePool := (.node gPool6p7_pool7Part0243
    gPool6p7_pool7Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0246 : BasePool := (.leaf ⟨((-4735, 2540, 6280), (6700,
    2887,
    3884), (-1000, 7316, -3713)), 2, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0247 : BasePool := (.leaf ⟨((4553, -4640, -5104), (-6880,
    -2615, -3760), (496, 6320, -5303)), 3, 3, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0248 : BasePool := (.node gPool6p7_pool7Part0246
    gPool6p7_pool7Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0249 : BasePool := (.node gPool6p7_pool7Part0245
    gPool6p7_pool7Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0250 : BasePool := (.node gPool6p7_pool7Part0242
    gPool6p7_pool7Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0251 : BasePool := (.node gPool6p7_pool7Part0235
    gPool6p7_pool7Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0252 : BasePool := (.node gPool6p7_pool7Part0220
    gPool6p7_pool7Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0253 : BasePool := (.node gPool6p7_pool7Part0189
    gPool6p7_pool7Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0254 : BasePool := (.node gPool6p7_pool7Part0126
    gPool6p7_pool7Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0255 : BasePool := (.leaf ⟨((-3137, 7640, 316),
    (-7160, -2815, -3020), (-2684, -1420, 7687)), 3, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0256 : BasePool := (.leaf ⟨((7585, -1420, -2960),
    (2540, -2183, 7556), (-2080, -7844, -1567)), 3, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0257 : BasePool := (.node gPool6p7_pool7Part0255
    gPool6p7_pool7Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0258 : BasePool := (.leaf ⟨((1015, 6680,
    -4760), (-5800, -2807, -5176), (-5800, 3976, 4343)), 3, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0259 : BasePool := (.leaf ⟨((5695, 4964,
    3352), (-5860, 5575, 1700), (-1240, -3548, 7361)), 3, 5, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0260 : BasePool := (.node gPool6p7_pool7Part0258
    gPool6p7_pool7Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0261 : BasePool := (.node gPool6p7_pool7Part0257
    gPool6p7_pool7Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0262 : BasePool := (.leaf ⟨((2335, 7868, 976), (-1180,
    1351,
    -8068), (-7840, 2140, 1505)), 3, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0263 : BasePool := (.leaf ⟨((-7745, -1660, 2360), (-2876,
    4985, -5932), (-232, -6380, -5249)), 4, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0264 : BasePool := (.node gPool6p7_pool7Part0262
    gPool6p7_pool7Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0265 : BasePool := (.leaf ⟨((-2681, 2180, 7508), (-5308,
    -6335, -56), (5740, -4840, 3455)), 4, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0266 : BasePool := (.leaf ⟨((-3871, -6500, 3328), (-572,
    4025,
    7196), (-7280, 3140, -2335)), 4, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0267 : BasePool := (.node gPool6p7_pool7Part0265
    gPool6p7_pool7Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0268 : BasePool := (.node gPool6p7_pool7Part0264
    gPool6p7_pool7Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0269 : BasePool := (.node gPool6p7_pool7Part0261
    gPool6p7_pool7Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0270 : BasePool := (.leaf ⟨((1015, -2104, 7928), (1160,
    7945,
    1960), (-8120, 872, 1271)), 4, 5, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0271 : BasePool := (.leaf ⟨((7865, -2444, -692), (2540,
    7585,
    2080), (20, -2192, 7969)), 4, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0272 : BasePool := (.node gPool6p7_pool7Part0270
    gPool6p7_pool7Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0273 : BasePool := (.leaf ⟨((6665, -3464, 3448), (2360,
    -2825,
    -7400), (4280, 6952, -1289)), 4, 5, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0274 : BasePool := (.leaf ⟨((3335, 7420, -1460), (-4060,
    3103,
    6496), (6380, -1904, 4897)), 4, 6, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0275 : BasePool := (.node gPool6p7_pool7Part0273
    gPool6p7_pool7Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0276 : BasePool := (.node gPool6p7_pool7Part0272
    gPool6p7_pool7Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0277 : BasePool := (.leaf ⟨((-1495, -7832, 2176), (-6040,
    2551, 5032), (-5440, -680, -6185)), 4, 6,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0278 : BasePool := (.leaf ⟨((-435, -2610, -7830), (-2610,
    -7395, 2610), (-7830, 2610, -435)), 0, 0, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0279 : BasePool := (.node gPool6p7_pool7Part0277
    gPool6p7_pool7Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0280 : BasePool := (.leaf ⟨((5945, -4060, -4060), (4060,
    7105,
    -1160), (4060, -1160, 7105)), 1, 0,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0281 : BasePool := (.leaf ⟨((3325, -3610, -6650), (5890,
    -3325, 4750), (-4750, -6650, 1235)), 3, 0, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0282 : BasePool := (.node gPool6p7_pool7Part0280
    gPool6p7_pool7Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0283 : BasePool := (.node gPool6p7_pool7Part0279
    gPool6p7_pool7Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0284 : BasePool := (.node gPool6p7_pool7Part0276
    gPool6p7_pool7Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0285 : BasePool := (.node gPool6p7_pool7Part0269
    gPool6p7_pool7Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0286 : BasePool := (.leaf ⟨((-7395, 2610, -2610), (522,
    6525,
    5046), (3654,
    4350, -6003)), 0, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0287 : BasePool := (.leaf ⟨((7395, -2610, 2610), (3654,
    6003,
    -4350), (-522, 5046,
    6525)), 0, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0288 : BasePool := (.node gPool6p7_pool7Part0286
    gPool6p7_pool7Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0289 : BasePool := (.leaf ⟨((2755, -190, 7790), (5510,
    -5795,
    -2090), (5510, 5890,
    -1805)), 4, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0290 : BasePool := (.leaf ⟨((-2349, 7830, 1218), (-2610,
    435,
    -7830), (-7482, -2610,
    2349)), 0, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0291 : BasePool := (.node gPool6p7_pool7Part0289
    gPool6p7_pool7Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0292 : BasePool := (.node gPool6p7_pool7Part0288
    gPool6p7_pool7Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0293 : BasePool := (.leaf ⟨((-2349, 7482, 2610), (-1218,
    2349,
    -7830),
    (-7830, -2610, 435)), 0, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0294 : BasePool := (.leaf ⟨((-1235, -7790, 2470), (-8170,
    1235, -190), (-190,
    -2470, -7885)), 1, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0295 : BasePool := (.node gPool6p7_pool7Part0293
    gPool6p7_pool7Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0296 : BasePool := (.leaf ⟨((57, -3420, -7524), (7524,
    3135,
    -1368), (3420,
    -6840, 3135)), 0, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0297 : BasePool := (.leaf ⟨((-855, -8208, 456), (4560,
    -855,
    -6840), (6840, -456,
    4617)), 0, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0298 : BasePool := (.node gPool6p7_pool7Part0296
    gPool6p7_pool7Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0299 : BasePool := (.node gPool6p7_pool7Part0295
    gPool6p7_pool7Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0300 : BasePool := (.node gPool6p7_pool7Part0292
    gPool6p7_pool7Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0301 : BasePool := (.leaf ⟨((-3135, -6840, -3420), (1368,
    3135,
    -7524), (7524, -3420, -57)), 0, 3, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0302 : BasePool := (.leaf ⟨((4161, -2052, -6840), (-2052,
    7239,
    -3420), (6840, 3420, 3135)), 0, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0303 : BasePool := (.node gPool6p7_pool7Part0301
    gPool6p7_pool7Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0304 : BasePool := (.leaf ⟨((-4031, 580, -7192), (-4292,
    -6815,
    1856), (-5800, 4640, 3625)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0305 : BasePool := (.leaf ⟨((3103, -6496, -4060), (-6496,
    -4553,
    2320), (-4060, 2320, -6815)), 4, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0306 : BasePool := (.node gPool6p7_pool7Part0304
    gPool6p7_pool7Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0307 : BasePool := (.node gPool6p7_pool7Part0303
    gPool6p7_pool7Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0308 : BasePool := (.leaf ⟨((6815, 580, -4640), (-580,
    -8033, -1856), (-4640, 1856, -6583)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0309 : BasePool := (.leaf ⟨((-5191, 6380, 812), (-4988,
    -3335, -5684), (-4060, -4060, 5945)), 1, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0310 : BasePool := (.node gPool6p7_pool7Part0308
    gPool6p7_pool7Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0311 : BasePool := (.leaf ⟨((-4553, -5104, 4640),
    (5104, 1247, 6380), (-4640, 6380, 2465)), 4, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0312 : BasePool := (.leaf ⟨((2465, 2320, 7540), (-7888,
    841, 2320), (-116, -7888, 2465)), 4, 1, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0313 : BasePool := (.node gPool6p7_pool7Part0311
    gPool6p7_pool7Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0314 : BasePool := (.node gPool6p7_pool7Part0310
    gPool6p7_pool7Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0315 : BasePool := (.node gPool6p7_pool7Part0307
    gPool6p7_pool7Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0316 : BasePool := (.node gPool6p7_pool7Part0300
    gPool6p7_pool7Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0317 : BasePool := (.node gPool6p7_pool7Part0285
    gPool6p7_pool7Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0318 : BasePool := (.leaf ⟨((6815, -4060, -2320), (-4060,
    -3103, -6496), (2320, 6496, -4553)), 1, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0319 : BasePool := (.leaf ⟨((-5945, 5684, -812), (4060,
    3335,
    -6380), (-4060, -4988, -5191)), 3, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0320 : BasePool := (.node gPool6p7_pool7Part0318
    gPool6p7_pool7Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0321 : BasePool := (.leaf ⟨((-7105, 4060, 1160), (3364,
    6815,
    -3248), (-2552, -2320, -7511)), 3, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0322 : BasePool := (.leaf ⟨((-915, -8190, -630), (-4410,
    -45,
    6990), (-6930, 1110, -4365)), 0, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0323 : BasePool := (.node gPool6p7_pool7Part0321
    gPool6p7_pool7Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0324 : BasePool := (.node gPool6p7_pool7Part0320
    gPool6p7_pool7Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0325 : BasePool := (.leaf ⟨((2115, 7290, -3270), (5310,
    1245,
    6210), (5970, -3690, -4365)), 0, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0326 : BasePool := (.leaf ⟨((4161, -6840, -2052), (6840,
    3135,
    3420), (-2052, -3420, 7239)), 0, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0327 : BasePool := (.node gPool6p7_pool7Part0325
    gPool6p7_pool7Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0328 : BasePool := (.leaf ⟨((915, 6930, 4410), (630, 4365,
    -6990), (-8190, 1110, -45)), 0, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0329 : BasePool := (.leaf ⟨((2755, 7790, 190), (7714,
    -2755,
    1102), (1102, -190, -8189)), 3, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0330 : BasePool := (.node gPool6p7_pool7Part0328
    gPool6p7_pool7Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0331 : BasePool := (.node gPool6p7_pool7Part0327
    gPool6p7_pool7Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0332 : BasePool := (.node gPool6p7_pool7Part0324
    gPool6p7_pool7Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0333 : BasePool := (.leaf ⟨((-3325, 5890, -4750), (7486,
    1805,
    -3002), (-1102, -5510, -6061)), 3, 2, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0334 : BasePool := (.leaf ⟨((1501, 2318, 7790), (1330,
    -7885,
    2090), (8018, 874, -1805)), 4, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0335 : BasePool := (.node gPool6p7_pool7Part0333
    gPool6p7_pool7Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0336 : BasePool := (.leaf ⟨((7885, 2090, -1330), (2470,
    -6973,
    3686), (-190, -3914, -7277)), 4, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0337 : BasePool := (.leaf ⟨((3135, -7524, 1368), (3420, 57,
    -7524), (6840, 3420, 3135)), 0, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0338 : BasePool := (.node gPool6p7_pool7Part0336
    gPool6p7_pool7Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0339 : BasePool := (.node gPool6p7_pool7Part0335
    gPool6p7_pool7Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0340 : BasePool := (.leaf ⟨((-3625, -4640, -5800), (7424,
    -2465, -2668), (-232, -6380, 5249)), 3, 2, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0341 : BasePool := (.leaf ⟨((6525, -2610, -4350), (-4950,
    -1725, -6390), (1110, 7650, -2925)), 0, 0, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0342 : BasePool := (.node gPool6p7_pool7Part0340
    gPool6p7_pool7Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0343 : BasePool := (.leaf ⟨((1805, -874, -8018), (2090,
    -7885,
    1330), (-7790, -2318, -1501)), 2, 6,
    0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0344 : BasePool := (.leaf ⟨((-7315, 3838, 266), (1330,
    3059,
    -7562), (-3610, -6650, -3325)), 3, 6, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0345 : BasePool := (.node gPool6p7_pool7Part0343
    gPool6p7_pool7Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0346 : BasePool := (.node gPool6p7_pool7Part0342
    gPool6p7_pool7Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0347 : BasePool := (.node gPool6p7_pool7Part0339
    gPool6p7_pool7Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0348 : BasePool := (.node gPool6p7_pool7Part0332
    gPool6p7_pool7Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0349 : BasePool := (.leaf ⟨((3325, 7334, -1862), (3610,
    -3325,
    -6650),
    (-6650, 1862, -4541)), 3, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0350 : BasePool := (.leaf ⟨((3325, -5890, -4750), (-3154,
    -5795, 4978),
    (-6878, -190, -4579)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0351 : BasePool := (.node gPool6p7_pool7Part0349
    gPool6p7_pool7Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0352 : BasePool := (.leaf ⟨((3667, 2090, 7106), (2090,
    7315,
    -3230),
    (-7106, 3230, 2717)), 4, 2, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0353 : BasePool := (.leaf ⟨((-185, 220, -8260), (8140,
    -1415,
    -220), (-1420,
    -8140, -185)), 2, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0354 : BasePool := (.node gPool6p7_pool7Part0352
    gPool6p7_pool7Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0355 : BasePool := (.node gPool6p7_pool7Part0351
    gPool6p7_pool7Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0356 : BasePool := (.leaf ⟨((1535, 6580, 4760), (-140,
    4865,
    -6680),
    (-8120, 1160, 1015)), 3, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0357 : BasePool := (.leaf ⟨((-7885, 190, 2470), (-2470,
    -1235,
    -7790), (190,
    -8170, 1235)), 4, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0358 : BasePool := (.node gPool6p7_pool7Part0356
    gPool6p7_pool7Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0359 : BasePool := (.leaf ⟨((-45, 8190, 1110), (4410, -915,
    6930), (6990,
    630, -4365)), 0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0360 : BasePool := (.leaf ⟨((-6707, 4750, 874), (190,
    -1235,
    8170), (4826, 6650,
    893)), 1, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0361 : BasePool := (.node gPool6p7_pool7Part0359
    gPool6p7_pool7Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0362 : BasePool := (.node gPool6p7_pool7Part0358
    gPool6p7_pool7Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0363 : BasePool := (.node gPool6p7_pool7Part0355
    gPool6p7_pool7Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0364 : BasePool := (.leaf ⟨((1805, 7790, 2090), (1406,
    1805,
    -7942),
    (-7942, 2090, -931)), 1, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0365 : BasePool := (.leaf ⟨((-4579, 190, 6878), (4978,
    5795,
    3154), (-4750,
    5890, -3325)), 3, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0366 : BasePool := (.node gPool6p7_pool7Part0364
    gPool6p7_pool7Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0367 : BasePool := (.leaf ⟨((7885, -2470, -190), (-1862,
    -5491, -5890),
    (1634, 5662, -5795)), 4, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0368 : BasePool := (.leaf ⟨((931, -7942, 2090), (-2090,
    1805,
    7790), (-7942,
    -1406, -1805)), 4, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0369 : BasePool := (.node gPool6p7_pool7Part0367
    gPool6p7_pool7Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0370 : BasePool := (.node gPool6p7_pool7Part0366
    gPool6p7_pool7Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0371 : BasePool := (.leaf ⟨((-2755, -5510, -5510), (-6346,
    -1805,
    4978), (-4522, 5890, -3629)), 4, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0372 : BasePool := (.leaf ⟨((-185, -8060, 1820), (-3380,
    1735,
    7340),
    (-7540, -580, -3335)), 2, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0373 : BasePool := (.node gPool6p7_pool7Part0371
    gPool6p7_pool7Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0374 : BasePool := (.leaf ⟨((6215, -5380, -860), (-5260,
    -6265,
    1180), (-1420, -340, -8135)), 2, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0375 : BasePool := (.leaf ⟨((1985, -6920, -4060), (-7160,
    -3415,
    2320), (-3620, 2960, -6815)), 3, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0376 : BasePool := (.node gPool6p7_pool7Part0374
    gPool6p7_pool7Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0377 : BasePool := (.node gPool6p7_pool7Part0373
    gPool6p7_pool7Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0378 : BasePool := (.node gPool6p7_pool7Part0370
    gPool6p7_pool7Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0379 : BasePool := (.node gPool6p7_pool7Part0363
    gPool6p7_pool7Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0380 : BasePool := (.node gPool6p7_pool7Part0348
    gPool6p7_pool7Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0381 : BasePool := (.node gPool6p7_pool7Part0317
    gPool6p7_pool7Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0382 : BasePool := (.leaf ⟨((-5695, -5660, -1960), (5860,
    -4705, -3440), (1240, -3760, 7255)), 3, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0383 : BasePool := (.leaf ⟨((-1345, -8060, 1240), (-8060,
    1505, 1040), (-1240, -1040, -8105)), 4, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0384 : BasePool := (.node gPool6p7_pool7Part0382
    gPool6p7_pool7Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0385 : BasePool := (.leaf ⟨((2349, 2610, 7482), (4830,
    5715,
    -3510), (-6282, 5370, 99)), 0, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0386 : BasePool := (.leaf ⟨((-2205, 3210, 7290), (-6510,
    -5085, 270), (4590, -5670, 3885)), 0, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0387 : BasePool := (.node gPool6p7_pool7Part0385
    gPool6p7_pool7Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0388 : BasePool := (.node gPool6p7_pool7Part0384
    gPool6p7_pool7Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0389 : BasePool := (.leaf ⟨((3325, 4750, 5890), (6878,
    -4579,
    -190), (3154, 4978, -5795)), 1, 4, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0390 : BasePool := (.leaf ⟨((2615, 4640, 6320), (1120,
    -6815,
    4540), (7760, -580, -2785)), 1, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0391 : BasePool := (.node gPool6p7_pool7Part0389
    gPool6p7_pool7Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0392 : BasePool := (.leaf ⟨((-4985, 4540, 4780), (3380,
    -3385,
    6740), (5660, 6020, 185)), 1, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0393 : BasePool := (.leaf ⟨((2785, -3140, -7120), (-6980,
    2335, -3760), (3440, 7280, -1865)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0394 : BasePool := (.node gPool6p7_pool7Part0392
    gPool6p7_pool7Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0395 : BasePool := (.node gPool6p7_pool7Part0391
    gPool6p7_pool7Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0396 : BasePool := (.node gPool6p7_pool7Part0388
    gPool6p7_pool7Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0397 : BasePool := (.leaf ⟨((-545, -340, -8240), (-7340,
    -3745, 640), (-3760, 7360, -55)),
    3, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0398 : BasePool := (.leaf ⟨((2615, 3760, -6880), (80,
    -7265,
    -3940), (-7840, 1180, -2335)), 3, 0,
    9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0399 : BasePool := (.node gPool6p7_pool7Part0397
    gPool6p7_pool7Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0400 : BasePool := (.leaf ⟨((-385, 8020, -1960), (7660,
    -385,
    -3080), (-3080, -1960, -7415)), 3,
    0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0401 : BasePool := (.leaf ⟨((3555, 1590, 7290), (2106,
    7533,
    -2670), (-7158, 3006, 2835)), 0, 1, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0402 : BasePool := (.node gPool6p7_pool7Part0400
    gPool6p7_pool7Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0403 : BasePool := (.node gPool6p7_pool7Part0399
    gPool6p7_pool7Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0404 : BasePool := (.leaf ⟨((-1827, 1914, -7830), (-7830,
    1485, 2190), (1914, 7902, 1485)),
    0, 1, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0405 : BasePool := (.leaf ⟨((861, -7830, -2502), (-7290,
    435,
    -3870), (3798, 2610, -6861)), 0, 2,
    5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0406 : BasePool := (.node gPool6p7_pool7Part0404
    gPool6p7_pool7Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0407 : BasePool := (.leaf ⟨((4995, -6510, -990), (-6462,
    -5085, 834), (-1266, 270, -8163)), 0, 2,
    5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0408 : BasePool := (.leaf ⟨((5565, 4410, -4230), (-5418,
    915,
    -6174), (-2826, 6930, 3507)), 0, 2, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0409 : BasePool := (.node gPool6p7_pool7Part0407
    gPool6p7_pool7Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0410 : BasePool := (.node gPool6p7_pool7Part0406
    gPool6p7_pool7Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0411 : BasePool := (.node gPool6p7_pool7Part0403
    gPool6p7_pool7Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0412 : BasePool := (.node gPool6p7_pool7Part0396
    gPool6p7_pool7Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0413 : BasePool := (.leaf ⟨((-3555, -7290, -1590), (-7158,
    2835, 3006),
    (-2106, 2670, -7533)), 0, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0414 : BasePool := (.leaf ⟨((-3555, -1590, -7290), (6282,
    -4995, -1974),
    (-4026, -6390, 3357)), 0, 2, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0415 : BasePool := (.node gPool6p7_pool7Part0413
    gPool6p7_pool7Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0416 : BasePool := (.leaf ⟨((-5085, -3690, -5370), (6342,
    -4365,
    -3006), (-1494, -5970, 5517)), 0, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0417 : BasePool := (.leaf ⟨((1245, 3690, 7290), (7974,
    -2157,
    -270),
    (1782, 7074, -3885)), 0, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0418 : BasePool := (.node gPool6p7_pool7Part0416
    gPool6p7_pool7Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0419 : BasePool := (.node gPool6p7_pool7Part0415
    gPool6p7_pool7Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0420 : BasePool := (.leaf ⟨((7725, -486, -2898), (1350,
    7827, 2286), (2610, -2610, 7395)), 0, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0421 : BasePool := (.leaf ⟨((-5235, -4950, -4050), (-1530,
    6051,
    -5418), (6210, -2682, -4749)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0422 : BasePool := (.node gPool6p7_pool7Part0420
    gPool6p7_pool7Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0423 : BasePool := (.leaf ⟨((-2205, 234, -7962), (3210,
    7587, -666), (7290, -3270, -2115)), 0, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0424 : BasePool := (.leaf ⟨((-4365, -6342, 3006), (-3690,
    5085,
    5370), (-5970, 1494, -5517)), 0, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0425 : BasePool := (.node gPool6p7_pool7Part0423
    gPool6p7_pool7Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0426 : BasePool := (.node gPool6p7_pool7Part0422
    gPool6p7_pool7Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0427 : BasePool := (.node gPool6p7_pool7Part0419
    gPool6p7_pool7Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0428 : BasePool := (.leaf ⟨((4365, -6534,
    2562), (-3270, -4563, -6066), (6210, 2190, -4995)), 0, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0429 : BasePool := (.leaf ⟨((-3885, -270,
    -7290), (270, -8259, 162), (-7290, -162, 3891)), 0, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0430 : BasePool := (.node gPool6p7_pool7Part0428
    gPool6p7_pool7Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0431 : BasePool := (.leaf ⟨((7725, 2250,
    -1890), (-1890, 7875, 1650), (2250, -1110, 7875)), 0, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0432 : BasePool := (.leaf ⟨((45, 8190, -1110),
    (-4410, -915, -6930), (-6990, 630, 4365)), 0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0433 : BasePool := (.node gPool6p7_pool7Part0431
    gPool6p7_pool7Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0434 : BasePool := (.node gPool6p7_pool7Part0430
    gPool6p7_pool7Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0435 : BasePool := (.leaf ⟨((-5149,
    -6118, 2090), (5510, -2755, 5510), (-3382, 4826, 5795)), 1, 4, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0436 : BasePool := (.leaf ⟨((-5825, 5800,
    -860), (-200, 1015, 8200), (5860, 5800, -575)), 1, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0437 : BasePool := (.node gPool6p7_pool7Part0435
    gPool6p7_pool7Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0438 : BasePool := (.leaf ⟨((-1975, 640,
    8000), (-640, -8225, 500), (8000, -500, 2015)), 3, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0439 : BasePool := (.leaf ⟨((-3335, -5860, 4780),
    (-6380, 4985, 1660), (-4060, -3020, -6535)), 3, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0440 : BasePool := (.node gPool6p7_pool7Part0438
    gPool6p7_pool7Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0441 : BasePool := (.node gPool6p7_pool7Part0437
    gPool6p7_pool7Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0442 : BasePool := (.node gPool6p7_pool7Part0434
    gPool6p7_pool7Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0443 : BasePool := (.node gPool6p7_pool7Part0427
    gPool6p7_pool7Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0444 : BasePool := (.node gPool6p7_pool7Part0412
    gPool6p7_pool7Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0445 : BasePool := (.leaf ⟨((-3385, -6740, -3380), (-6020,
    185, 5660), (-4540, 4780, -4985)), 4, 0, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0446 : BasePool := (.leaf ⟨((7827, 2286, -1350), (2610,
    -7395,
    2610), (-486, -2898, -7725)), 0, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0447 : BasePool := (.node gPool6p7_pool7Part0445
    gPool6p7_pool7Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0448 : BasePool := (.leaf ⟨((-7875, 2250, 1110), (2454,
    6147,
    4950), (522, 5046, -6525)), 0, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0449 : BasePool := (.leaf ⟨((1245, -3690, -7290), (-7974,
    -2157, -270), (-1782, 7074, -3885)), 0, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0450 : BasePool := (.node gPool6p7_pool7Part0448
    gPool6p7_pool7Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0451 : BasePool := (.node gPool6p7_pool7Part0447
    gPool6p7_pool7Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0452 : BasePool := (.leaf ⟨((6867, -4590, -294), (1806,
    2205,
    7758), (-4230, -6510, 2835)), 0, 2,
    2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0453 : BasePool := (.leaf ⟨((-7725, 1890, 2250), (2862,
    3405,
    6966), (666, 7290, -3837)), 0, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0454 : BasePool := (.node gPool6p7_pool7Part0452
    gPool6p7_pool7Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0455 : BasePool := (.leaf ⟨((3501, 6990, -2682), (-6210,
    4365,
    3270), (4182, 630, 7101)), 0, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0456 : BasePool := (.leaf ⟨((-3405, 7290, -1890), (-4698,
    -435, 6786), (5886, 3870, 4323)), 0, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0457 : BasePool := (.node gPool6p7_pool7Part0455
    gPool6p7_pool7Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0458 : BasePool := (.node gPool6p7_pool7Part0454
    gPool6p7_pool7Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0459 : BasePool := (.node gPool6p7_pool7Part0451
    gPool6p7_pool7Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0460 : BasePool := (.leaf ⟨((2925, 6390, 4350), (-3702,
    -2925,
    6786), (6786, -4350, 1827)),
    0, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0461 : BasePool := (.leaf ⟨((2115, -6990, -3870), (-7218,
    45,
    -4026), (3426, 4410, -6093)), 0, 3, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0462 : BasePool := (.node gPool6p7_pool7Part0460
    gPool6p7_pool7Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0463 : BasePool := (.leaf ⟨((435, -2610, -7830), (8082,
    1725,
    -126), (1674, -7650, 2643)), 0, 3, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0464 : BasePool := (.leaf ⟨((6003, -4350, -3654), (-5454,
    -2925, -5478), (1590, 6390, -4995)), 0, 3, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0465 : BasePool := (.node gPool6p7_pool7Part0463
    gPool6p7_pool7Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0466 : BasePool := (.node gPool6p7_pool7Part0462
    gPool6p7_pool7Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0467 : BasePool := (.leaf ⟨((-6381, 4158, 3210), (-1758,
    3069,
    -7470), (-4950, -6450,
    -1485)), 0, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0468 : BasePool := (.leaf ⟨((-2115, -3426, -7218), (-3870,
    -6093, 4026), (-6990, 4410,
    -45)), 0, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0469 : BasePool := (.node gPool6p7_pool7Part0467
    gPool6p7_pool7Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0470 : BasePool := (.leaf ⟨((-1485, -7050, -4050), (-7830,
    2349, -1218), (2190,
    3618, -7101)), 0, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0471 : BasePool := (.leaf ⟨((5085, -6342, 1494), (-3690,
    -4365, -5970), (5370, 3006,
    -5517)), 0, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0472 : BasePool := (.node gPool6p7_pool7Part0470
    gPool6p7_pool7Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0473 : BasePool := (.node gPool6p7_pool7Part0469
    gPool6p7_pool7Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0474 : BasePool := (.node gPool6p7_pool7Part0466
    gPool6p7_pool7Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0475 : BasePool := (.node gPool6p7_pool7Part0459
    gPool6p7_pool7Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0476 : BasePool := (.leaf ⟨((3405, 2862, 6966), (1890,
    -7725, 2250), (7290, 666, -3837)), 0, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0477 : BasePool := (.leaf ⟨((1245, 7326, 3618), (5310,
    -3507,
    5274), (6210, 1530, -5235)), 0, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0478 : BasePool := (.node gPool6p7_pool7Part0476
    gPool6p7_pool7Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0479 : BasePool := (.leaf ⟨((1485, -2190, 7830), (-4050,
    -7101, -1218), (7050, -3618, -2349)), 0, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0480 : BasePool := (.leaf ⟨((1485, 7050, 4050), (-90, 4131,
    -7158), (-8130, 1242, 819)), 0, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0481 : BasePool := (.node gPool6p7_pool7Part0479
    gPool6p7_pool7Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0482 : BasePool := (.node gPool6p7_pool7Part0478
    gPool6p7_pool7Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0483 : BasePool := (.leaf ⟨((-1725, 2142, 7794),
    (-2610, 7395, -2610), (-7650, -3006, -867)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0484 : BasePool := (.leaf ⟨((-1245, 7326, -3618),
    (5310, 3507, 5274), (6210, -1530, -5235)), 0, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0485 : BasePool := (.node gPool6p7_pool7Part0483
    gPool6p7_pool7Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0486 : BasePool := (.leaf ⟨((3529, 2272, 7120),
    (-160, 7895, -2440), (-7472, 904, 3415)), 1, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0487 : BasePool := (.leaf ⟨((6625, 4900, 640), (-4732,
    6599, -1540), (-1424, 868, 8095)), 1, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0488 : BasePool := (.node gPool6p7_pool7Part0486
    gPool6p7_pool7Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0489 : BasePool := (.node gPool6p7_pool7Part0485
    gPool6p7_pool7Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0490 : BasePool := (.node gPool6p7_pool7Part0482
    gPool6p7_pool7Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0491 : BasePool := (.leaf ⟨((-1025,
    8200, -140), (5912, 641, -5740), (-5684, -812, -5945)), 1, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0492 : BasePool := (.leaf ⟨((7199, -3760,
    1532), (-3968, -5855, 4276), (-860, -4460, -6905)), 1, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0493 : BasePool := (.node gPool6p7_pool7Part0491
    gPool6p7_pool7Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0494 : BasePool := (.leaf ⟨((-5695,
    5660, -1960), (2524, -185, -7868), (-5432, -6020, -1601)), 1, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0495 : BasePool := (.leaf ⟨((959, 4100,
    7112), (-388, 7175, -4084), (-8200, 140, 1025)), 1, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0496 : BasePool := (.node gPool6p7_pool7Part0494
    gPool6p7_pool7Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0497 : BasePool := (.node gPool6p7_pool7Part0493
    gPool6p7_pool7Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0498 : BasePool := (.leaf ⟨((-3415, -3760, -6520), (6224,
    2615, -4768), (4232, -6880, 1751)), 1, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0499 : BasePool := (.leaf ⟨((4295, -5860, -3940), (4124,
    5825,
    -4168), (5732, 200, 5951)), 1, 2, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0500 : BasePool := (.node gPool6p7_pool7Part0498
    gPool6p7_pool7Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0501 : BasePool := (.leaf ⟨((-6625, 1700, 4640), (-3452,
    3961,
    -6380), (-3536, -7052, -2465)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0502 : BasePool := (.leaf ⟨((-4001, -7232, -20), (-7120,
    3935,
    1460), (-1268, 724, -8135)), 1, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0503 : BasePool := (.node gPool6p7_pool7Part0501
    gPool6p7_pool7Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0504 : BasePool := (.node gPool6p7_pool7Part0500
    gPool6p7_pool7Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0505 : BasePool := (.node gPool6p7_pool7Part0497
    gPool6p7_pool7Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0506 : BasePool := (.node gPool6p7_pool7Part0490
    gPool6p7_pool7Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0507 : BasePool := (.node gPool6p7_pool7Part0475
    gPool6p7_pool7Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0508 : BasePool := (.node gPool6p7_pool7Part0444
    gPool6p7_pool7Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0509 : BasePool := (.node gPool6p7_pool7Part0381
    gPool6p7_pool7Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p7_pool7Part0510 : BasePool := (.node gPool6p7_pool7Part0254
    gPool6p7_pool7Part0509)

/-- Generated certificate root. -/
noncomputable def pool7 : BasePool := gPool6p7_pool7Part0510

theorem pool7_ok : poolValid 19 29 dirs19 dirs29 pool7 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
