/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p20 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool20` for the quad geo pool6p20 case. -/
noncomputable abbrev gPool6p20_pool20Part0000 : BasePool := (.leaf ⟨((2785, -7780, 160), (-7612,
    -2759, -1660), (1616, 412, -8095)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0001 : BasePool := (.leaf ⟨((4873, 4136, -5240), (2264,
    -7127,
    -3520), (-6280, 640, -5335)), 3, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0002 : BasePool := (.node gPool6p20_pool20Part0000
    gPool6p20_pool20Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0003 : BasePool := (.leaf ⟨((-1193, -8176, -200), (976,
    -343, 8200), (-8120, 1160, 1015)), 3, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0004 : BasePool := (.leaf ⟨((65, -5180, 6440), (-7420,
    -2873,
    -2236), (3640, -5764, -4673)), 3, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0005 : BasePool := (.node gPool6p20_pool20Part0003
    gPool6p20_pool20Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0006 : BasePool := (.node gPool6p20_pool20Part0002
    gPool6p20_pool20Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0007 : BasePool := (.leaf ⟨((3625, -5800, 4640),
    (-6488, 41, 5120), (-3616, -5888, -4535)), 4, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0008 : BasePool := (.leaf ⟨((1415, 220, 8140), (5060,
    -6497, -704), (6380, 5104, -1247)), 4, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0009 : BasePool := (.node gPool6p20_pool20Part0007
    gPool6p20_pool20Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0010 : BasePool := (.leaf ⟨((2755, -5510, -5510),
    (-1102, -6061, 5510), (-7714, -1102, -2755)), 1, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0011 : BasePool := (.leaf ⟨((-7395, 2610, 2610),
    (2610, -435, 7830), (2610, 7830, -435)), 0, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0012 : BasePool := (.node gPool6p20_pool20Part0010
    gPool6p20_pool20Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0013 : BasePool := (.node gPool6p20_pool20Part0009
    gPool6p20_pool20Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0014 : BasePool := (.node gPool6p20_pool20Part0006
    gPool6p20_pool20Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0015 : BasePool := (.leaf ⟨((5985,
    -5700, 0), (3420, 3591, 6612), (-4560, -4788, 4959)), 0, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0016 : BasePool := (.leaf ⟨((2465, -2320,
    7540), (-4640, -6815, -580), (6380, -4060, -3335)), 2, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0017 : BasePool := (.node gPool6p20_pool20Part0015
    gPool6p20_pool20Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0018 : BasePool := (.leaf ⟨((-5795,
    5890, 190), (-2090, -1805, -7790), (-5510, -5510, 2755)), 1, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0019 : BasePool := (.leaf ⟨((7395, -3654,
    522), (2610, 6003, 5046), (-2610, -4350, 6525)), 0, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0020 : BasePool := (.node gPool6p20_pool20Part0018
    gPool6p20_pool20Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0021 : BasePool := (.node gPool6p20_pool20Part0017
    gPool6p20_pool20Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0022 : BasePool := (.leaf ⟨((3335,
    580, -7540), (-7540, -377, -3364), (-580, 8236, 377)), 3, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0023 : BasePool := (.leaf ⟨((1805, -7942,
    1406), (2090, -931, -7942), (7790, 2090, 1805)), 1, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0024 : BasePool := (.node gPool6p20_pool20Part0022
    gPool6p20_pool20Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0025 : BasePool := (.leaf ⟨((7885, 1330,
    2090), (-2090, 7315, 3230), (-1330, -3610, 7315)), 2, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0026 : BasePool := (.leaf ⟨((7885, -1634,
    -1862), (190, -5795, 5890), (-2470, -5662, -5491)), 1, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0027 : BasePool := (.node gPool6p20_pool20Part0025
    gPool6p20_pool20Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0028 : BasePool := (.node gPool6p20_pool20Part0024
    gPool6p20_pool20Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0029 : BasePool := (.node gPool6p20_pool20Part0021
    gPool6p20_pool20Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0030 : BasePool := (.node gPool6p20_pool20Part0014
    gPool6p20_pool20Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0031 : BasePool := (.leaf ⟨((-2755, 6346, -4522), (-5510,
    1805, 5890), (5510, 4978, 3629)), 3, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0032 : BasePool := (.leaf ⟨((6815, -2320, -4060), (2320,
    -4553, 6496), (-4060, -6496, -3103)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0033 : BasePool := (.node gPool6p20_pool20Part0031
    gPool6p20_pool20Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0034 : BasePool := (.leaf ⟨((-3325, 4750, 5890), (-6650,
    1235, -4750), (-3610, -6650, 3325)), 4, 0, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0035 : BasePool := (.leaf ⟨((1485, 990, 8070), (90,
    -8205,
    990), (8130, -90, -1485)), 0, 0, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0036 : BasePool := (.node gPool6p20_pool20Part0034
    gPool6p20_pool20Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0037 : BasePool := (.node gPool6p20_pool20Part0033
    gPool6p20_pool20Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0038 : BasePool := (.leaf ⟨((-7315, 1330, -3610), (1330,
    -6403, -5054), (-3610, -5054, 5453)), 3,
    5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0039 : BasePool := (.leaf ⟨((-1235, 7790, -2470), (-4750,
    -2717, -6194), (-6650, 494, 4883)), 4, 6, 0,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0040 : BasePool := (.node gPool6p20_pool20Part0038
    gPool6p20_pool20Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0041 : BasePool := (.leaf ⟨((1505, -7840, 2140), (-7040,
    -2345, -3640), (4060, -1160, -7105)), 2, 0,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0042 : BasePool := (.leaf ⟨((-2835, 7290, -2670), (4890,
    -531, -6642), (-6030, -3858, -4131)), 0, 6, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0043 : BasePool := (.node gPool6p20_pool20Part0041
    gPool6p20_pool20Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0044 : BasePool := (.node gPool6p20_pool20Part0040
    gPool6p20_pool20Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0045 : BasePool := (.node gPool6p20_pool20Part0037
    gPool6p20_pool20Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0046 : BasePool := (.leaf ⟨((-7965, -270, -2190), (-1530,
    -5235, 6210), (-1590, 6390,
    4995)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0047 : BasePool := (.leaf ⟨((-7395, -3690, 90), (2610,
    -5085, 5970), (-2610, 5370, 5715)),
    0, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0048 : BasePool := (.node gPool6p20_pool20Part0046
    gPool6p20_pool20Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0049 : BasePool := (.leaf ⟨((-1485, -2190, 7830), (3210,
    7155, 2610), (-7470, 3510, -435)),
    0, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0050 : BasePool := (.leaf ⟨((435, 3510, -7470), (-2610,
    7155, 3210), (7830, 2190, 1485)), 0, 0, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0051 : BasePool := (.node gPool6p20_pool20Part0049
    gPool6p20_pool20Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0052 : BasePool := (.node gPool6p20_pool20Part0048
    gPool6p20_pool20Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0053 : BasePool := (.leaf ⟨((-5235, 6390, 270), (-6210,
    -4995, -2190), (-1530, -1590,
    7965)), 0, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0054 : BasePool := (.leaf ⟨((-2815, 7640, -1420), (1880,
    2135, 7760), (7540, 2320,
    -2465)), 1, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0055 : BasePool := (.node gPool6p20_pool20Part0053
    gPool6p20_pool20Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0056 : BasePool := (.leaf ⟨((-2465, 7540, -2320), (-7820,
    -2015, 1760), (1040,
    2720, 7735)), 2, 0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0057 : BasePool := (.leaf ⟨((-4255, 4960, 5060), (-5440,
    1495, -6040), (-4540,
    -6440, 2495)), 3, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0058 : BasePool := (.node gPool6p20_pool20Part0056
    gPool6p20_pool20Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0059 : BasePool := (.node gPool6p20_pool20Part0055
    gPool6p20_pool20Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0060 : BasePool := (.node gPool6p20_pool20Part0052
    gPool6p20_pool20Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0061 : BasePool := (.node gPool6p20_pool20Part0045
    gPool6p20_pool20Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0062 : BasePool := (.node gPool6p20_pool20Part0030
    gPool6p20_pool20Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0063 : BasePool := (.leaf ⟨((4345, -5740,
    4060), (-4060, -5945, -4060), (5740, 140, -5945)), 3, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0064 : BasePool := (.leaf ⟨((7965, -354, 2178),
    (-270, -8253, -354), (2190, 270, -7965)), 0, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0065 : BasePool := (.node gPool6p20_pool20Part0063
    gPool6p20_pool20Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0066 : BasePool := (.leaf ⟨((5235, -5886,
    -2502), (270, -3027, 7686), (-6390, -4950, -1725)), 0, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0067 : BasePool := (.leaf ⟨((-5715, 5310,
    -2730), (-5970, -5139, 2502), (-90, 3702, 7389)), 0, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0068 : BasePool := (.node gPool6p20_pool20Part0066
    gPool6p20_pool20Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0069 : BasePool := (.node gPool6p20_pool20Part0065
    gPool6p20_pool20Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0070 : BasePool := (.leaf ⟨((5795, 3382, 4826), (-2090,
    -5149, 6118), (5510, -5510, -2755)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0071 : BasePool := (.leaf ⟨((-5335, 5240, -3520), (-4280,
    385, 7060), (4640, 6380, 2465)), 1, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0072 : BasePool := (.node gPool6p20_pool20Part0070
    gPool6p20_pool20Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0073 : BasePool := (.leaf ⟨((1145, -6940, 4340), (8140,
    505,
    -1340), (860, 4460, 6905)), 1, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0074 : BasePool := (.leaf ⟨((-1015,
    -8200, 200), (5800, -575, 5860), (-5800, 860, 5825)), 1, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0075 : BasePool := (.node gPool6p20_pool20Part0073
    gPool6p20_pool20Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0076 : BasePool := (.node gPool6p20_pool20Part0072
    gPool6p20_pool20Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0077 : BasePool := (.node gPool6p20_pool20Part0069
    gPool6p20_pool20Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0078 : BasePool := (.leaf ⟨((-2465, 3520, -7060), (4640,
    -5335, -4280), (-6380, -5240, -385)), 2, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0079 : BasePool := (.leaf ⟨((-2465, 7060, -3520), (6380,
    -385, -5240), (-4640, -4280, -5335)), 2, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0080 : BasePool := (.node gPool6p20_pool20Part0078
    gPool6p20_pool20Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0081 : BasePool := (.leaf ⟨((-4865, 6520, 1460), (-2440,
    -3415, 7120), (6220, 3760, 3935)), 2, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0082 : BasePool := (.leaf ⟨((7175, -4100, 140), (-3500,
    -6265, -4100), (2140, 3500, -7175)), 3, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0083 : BasePool := (.node gPool6p20_pool20Part0081
    gPool6p20_pool20Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0084 : BasePool := (.node gPool6p20_pool20Part0080
    gPool6p20_pool20Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0085 : BasePool := (.leaf ⟨((-6185, 4760, 2720), (680,
    4735,
    -6740), (-5440, -4820, -3935)), 4, 0,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0086 : BasePool := (.leaf ⟨((8253, -270, 354), (-354,
    -7965,
    2178), (270, -2190, -7965)), 0, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0087 : BasePool := (.node gPool6p20_pool20Part0085
    gPool6p20_pool20Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0088 : BasePool := (.leaf ⟨((-7965, -270, 2190), (2190,
    -1971, 7722), (270, 8022, 1971)), 0, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0089 : BasePool := (.leaf ⟨((915, -6174, 5418), (-6930,
    -3507, -2826), (4410, -4230, -5565)), 0, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0090 : BasePool := (.node gPool6p20_pool20Part0088
    gPool6p20_pool20Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0091 : BasePool := (.node gPool6p20_pool20Part0087
    gPool6p20_pool20Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0092 : BasePool := (.node gPool6p20_pool20Part0084
    gPool6p20_pool20Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0093 : BasePool := (.node gPool6p20_pool20Part0077
    gPool6p20_pool20Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0094 : BasePool := (.leaf ⟨((4365, -6930, -1110), (-5970,
    -2979, -4878), (3690, 3378,
    -6579)), 0, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0095 : BasePool := (.leaf ⟨((6525, -3102, -4014), (2610,
    -3555, 6990), (-4350, -6786,
    -1827)), 0, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0096 : BasePool := (.node gPool6p20_pool20Part0094
    gPool6p20_pool20Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0097 : BasePool := (.leaf ⟨((-5085, 6174, -2082), (5970,
    3357, -4626), (-2610,
    -4350, -6525)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0098 : BasePool := (.leaf ⟨((-7745, 1660, -2360), (2876,
    4985, -5932), (232,
    -6380, -5249)), 1, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0099 : BasePool := (.node gPool6p20_pool20Part0097
    gPool6p20_pool20Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0100 : BasePool := (.node gPool6p20_pool20Part0096
    gPool6p20_pool20Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0101 : BasePool := (.leaf ⟨((-3871, 6500, -3328), (572,
    4025,
    7196), (7280, 3140, -2335)), 1, 2, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0102 : BasePool := (.leaf ⟨((-2681, -2180, -7508), (5308,
    -6335, -56),
    (-5740, -4840, 3455)), 1, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0103 : BasePool := (.node gPool6p20_pool20Part0101
    gPool6p20_pool20Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0104 : BasePool := (.leaf ⟨((1015, 2104, -7928), (-1160,
    7945,
    1960), (8120, 872, 1271)), 1, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0105 : BasePool := (.leaf ⟨((6665, 3464, -3448), (-2360,
    -2825, -7400),
    (-4280, 6952, -1289)), 1, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0106 : BasePool := (.node gPool6p20_pool20Part0104
    gPool6p20_pool20Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0107 : BasePool := (.node gPool6p20_pool20Part0103
    gPool6p20_pool20Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0108 : BasePool := (.node gPool6p20_pool20Part0100
    gPool6p20_pool20Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0109 : BasePool := (.leaf ⟨((7865, 2444, 692),
    (-2540, 7585, 2080), (-20, -2192, 7969)), 1, 5, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0110 : BasePool := (.leaf ⟨((3335, -7420, 1460), (4060,
    3103, 6496), (-6380, -1904, 4897)), 1, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0111 : BasePool := (.node gPool6p20_pool20Part0109
    gPool6p20_pool20Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0112 : BasePool := (.leaf ⟨((-1495, 7832, -2176),
    (6040, 2551, 5032), (5440, -680, -6185)), 1, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0113 : BasePool := (.leaf ⟨((-3137, -7640, -316), (7160,
    -2815, -3020), (2684, -1420, 7687)), 2, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0114 : BasePool := (.node gPool6p20_pool20Part0112
    gPool6p20_pool20Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0115 : BasePool := (.node gPool6p20_pool20Part0111
    gPool6p20_pool20Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0116 : BasePool := (.leaf ⟨((4553, 4640,
    5104), (6880, -2615, -3760), (-496, 6320, -5303)), 2, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0117 : BasePool := (.leaf ⟨((5695, -4964,
    -3352), (5860, 5575, 1700), (1240, -3548, 7361)), 2, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0118 : BasePool := (.node gPool6p20_pool20Part0116
    gPool6p20_pool20Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0119 : BasePool := (.leaf ⟨((1015, -6680,
    4760), (5800, -2807, -5176), (5800, 3976, 4343)), 2, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0120 : BasePool := (.leaf ⟨((7585, 1420, 2960),
    (-2540, -2183, 7556), (2080, -7844, -1567)), 2, 5, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0121 : BasePool := (.node gPool6p20_pool20Part0119
    gPool6p20_pool20Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0122 : BasePool := (.node gPool6p20_pool20Part0118
    gPool6p20_pool20Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0123 : BasePool := (.node gPool6p20_pool20Part0115
    gPool6p20_pool20Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0124 : BasePool := (.node gPool6p20_pool20Part0108
    gPool6p20_pool20Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0125 : BasePool := (.node gPool6p20_pool20Part0093
    gPool6p20_pool20Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0126 : BasePool := (.node gPool6p20_pool20Part0062
    gPool6p20_pool20Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0127 : BasePool := (.leaf ⟨((2335, -7868, -976), (1180,
    1351, -8068), (7840, 2140, 1505)), 2, 6, 1,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0128 : BasePool := (.leaf ⟨((-193, 3676, 7400), (4124,
    6457,
    -3100), (-7160, 3620, -1985)), 3, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0129 : BasePool := (.node gPool6p20_pool20Part0127
    gPool6p20_pool20Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0130 : BasePool := (.leaf ⟨((-6983, -844, -4340), (-2156,
    -6433, 4720), (-3860, 5120, 5215)), 3, 1, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0131 : BasePool := (.leaf ⟨((-8023, 1936, 440), (1936,
    7223,
    3520), (440, 3520, -7465)), 3, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0132 : BasePool := (.node gPool6p20_pool20Part0130
    gPool6p20_pool20Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0133 : BasePool := (.node gPool6p20_pool20Part0129
    gPool6p20_pool20Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0134 : BasePool := (.leaf ⟨((3169, -6160, -4508), (-1792,
    -5345, 6044), (-7420, -1340, -3385)), 3,
    2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0135 : BasePool := (.leaf ⟨((4873, 5240, -4136), (-6280,
    5335, -640), (2264, 3520, 7127)), 3, 2, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0136 : BasePool := (.node gPool6p20_pool20Part0134
    gPool6p20_pool20Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0137 : BasePool := (.leaf ⟨((-4735, 6700, -1000), (2540,
    2887, 7316), (6280, 3884, -3713)), 3, 5,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0138 : BasePool := (.leaf ⟨((-4735, -2540, -6280),
    (-6700,
    2887, 3884), (1000, 7316, -3713)), 3, 6, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0139 : BasePool := (.node gPool6p20_pool20Part0137
    gPool6p20_pool20Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0140 : BasePool := (.node gPool6p20_pool20Part0136
    gPool6p20_pool20Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0141 : BasePool := (.node gPool6p20_pool20Part0133
    gPool6p20_pool20Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0142 : BasePool := (.leaf ⟨((5945, 4060, 4060), (-4060,
    7105, -1160), (-4060, -1160,
    7105)), 4, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0143 : BasePool := (.leaf ⟨((3325, 3610, 6650), (-5890,
    -3325, 4750), (4750, -6650, 1235)),
    2, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0144 : BasePool := (.node gPool6p20_pool20Part0142
    gPool6p20_pool20Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0145 : BasePool := (.leaf ⟨((-7395, -2610, 2610), (-522,
    6525, 5046), (-3654, 4350,
    -6003)), 0, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0146 : BasePool := (.leaf ⟨((7395, 2610, -2610), (-3654,
    6003, -4350), (522, 5046, 6525)),
    0, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0147 : BasePool := (.node gPool6p20_pool20Part0145
    gPool6p20_pool20Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0148 : BasePool := (.node gPool6p20_pool20Part0144
    gPool6p20_pool20Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0149 : BasePool := (.leaf ⟨((-1235, 7790, -2470), (8170,
    1235, -190), (190, -2470,
    -7885)), 4, 0, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0150 : BasePool := (.leaf ⟨((-3135, 6840, 3420), (-1368,
    3135, -7524), (-7524, -3420,
    -57)), 0, 2, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0151 : BasePool := (.node gPool6p20_pool20Part0149
    gPool6p20_pool20Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0152 : BasePool := (.leaf ⟨((3103, 6496, 4060), (6496,
    -4553, 2320), (4060, 2320,
    -6815)), 1, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0153 : BasePool := (.leaf ⟨((6815, -580, 4640), (580,
    -8033,
    -1856), (4640, 1856, -6583)),
    1, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0154 : BasePool := (.node gPool6p20_pool20Part0152
    gPool6p20_pool20Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0155 : BasePool := (.node gPool6p20_pool20Part0151
    gPool6p20_pool20Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0156 : BasePool := (.node gPool6p20_pool20Part0148
    gPool6p20_pool20Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0157 : BasePool := (.node gPool6p20_pool20Part0141
    gPool6p20_pool20Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0158 : BasePool := (.leaf ⟨((-5191, -6380, -812), (4988,
    -3335,
    -5684), (4060, -4060, 5945)), 4, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0159 : BasePool := (.leaf ⟨((-4553, 5104, -4640), (-5104,
    1247, 6380),
    (4640, 6380, 2465)), 1, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0160 : BasePool := (.node gPool6p20_pool20Part0158
    gPool6p20_pool20Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0161 : BasePool := (.leaf ⟨((2465, -2320, -7540), (7888,
    841, 2320),
    (116, -7888, 2465)), 1, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0162 : BasePool := (.leaf ⟨((-5945, -5684, 812), (-4060,
    3335, -6380), (4060,
    -4988, -5191)), 2, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0163 : BasePool := (.node gPool6p20_pool20Part0161
    gPool6p20_pool20Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0164 : BasePool := (.node gPool6p20_pool20Part0160
    gPool6p20_pool20Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0165 : BasePool := (.leaf ⟨((6815, 4060, 2320), (4060,
    -3103,
    -6496), (-2320, 6496, -4553)), 4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0166 : BasePool := (.leaf ⟨((-7105, -4060, -1160),
    (-3364,
    6815,
    -3248), (2552, -2320, -7511)), 2, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0167 : BasePool := (.node gPool6p20_pool20Part0165
    gPool6p20_pool20Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0168 : BasePool := (.leaf ⟨((2115, -7290, 3270), (-5310,
    1245, 6210), (-5970, -3690, -4365)), 0, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0169 : BasePool := (.leaf ⟨((4161, 6840, 2052), (-6840,
    3135,
    3420), (2052, -3420, 7239)), 0, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0170 : BasePool := (.node gPool6p20_pool20Part0168
    gPool6p20_pool20Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0171 : BasePool := (.node gPool6p20_pool20Part0167
    gPool6p20_pool20Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0172 : BasePool := (.node gPool6p20_pool20Part0164
    gPool6p20_pool20Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0173 : BasePool := (.leaf ⟨((915, -6930,
    -4410), (-630, 4365, -6990), (8190, 1110, -45)), 0, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0174 : BasePool := (.leaf ⟨((2755, -7790, -190),
    (-7714, -2755, 1102), (-1102, -190, -8189)), 2, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0175 : BasePool := (.node gPool6p20_pool20Part0173
    gPool6p20_pool20Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0176 : BasePool := (.leaf ⟨((1501, -2318,
    -7790), (-1330, -7885, 2090), (-8018, 874, -1805)), 1, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0177 : BasePool := (.leaf ⟨((7885, -2090, 1330),
    (-2470, -6973, 3686), (190, -3914, -7277)), 1, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0178 : BasePool := (.node gPool6p20_pool20Part0176
    gPool6p20_pool20Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0179 : BasePool := (.node gPool6p20_pool20Part0175
    gPool6p20_pool20Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0180 : BasePool := (.leaf ⟨((-3325,
    -5890, 4750), (-7486, 1805, -3002), (1102, -5510, -6061)), 2, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0181 : BasePool := (.leaf ⟨((-3625,
    4640, 5800), (-7424, -2465, -2668), (232, -6380, 5249)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0182 : BasePool := (.node gPool6p20_pool20Part0180
    gPool6p20_pool20Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0183 : BasePool := (.leaf ⟨((3667,
    -2090, -7106), (-2090, 7315, -3230), (7106, 3230, 2717)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0184 : BasePool := (.leaf ⟨((3325, 5890,
    4750), (3154, -5795, 4978), (6878, -190, -4579)), 1, 3, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0185 : BasePool := (.node gPool6p20_pool20Part0183
    gPool6p20_pool20Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0186 : BasePool := (.node gPool6p20_pool20Part0182
    gPool6p20_pool20Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0187 : BasePool := (.node gPool6p20_pool20Part0179
    gPool6p20_pool20Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0188 : BasePool := (.node gPool6p20_pool20Part0172
    gPool6p20_pool20Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0189 : BasePool := (.node gPool6p20_pool20Part0157
    gPool6p20_pool20Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0190 : BasePool := (.leaf ⟨((3325, -7334, 1862), (-3610,
    -3325, -6650), (6650, 1862, -4541)), 2, 6,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0191 : BasePool := (.leaf ⟨((-7315, -3838, -266), (-1330,
    3059, -7562), (3610, -6650, -3325)), 2, 6, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0192 : BasePool := (.node gPool6p20_pool20Part0190
    gPool6p20_pool20Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0193 : BasePool := (.leaf ⟨((1535, -6580, -4760), (140,
    4865, -6680), (8120, 1160, 1015)), 2, 0, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0194 : BasePool := (.leaf ⟨((-185, -220, 8260), (-8140,
    -1415, -220), (1420, -8140, -185)), 3, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0195 : BasePool := (.node gPool6p20_pool20Part0193
    gPool6p20_pool20Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0196 : BasePool := (.node gPool6p20_pool20Part0192
    gPool6p20_pool20Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0197 : BasePool := (.leaf ⟨((-7885, -190, -2470), (2470,
    -1235, -7790), (-190, -8170, 1235)), 1, 0,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0198 : BasePool := (.leaf ⟨((-45, -8190, -1110), (-4410,
    -915, 6930), (-6990, 630, -4365)), 0, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0199 : BasePool := (.node gPool6p20_pool20Part0197
    gPool6p20_pool20Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0200 : BasePool := (.leaf ⟨((-2755, 5510, 5510), (6346,
    -1805, 4978), (4522, 5890, -3629)), 1, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0201 : BasePool := (.leaf ⟨((931, 7942, -2090), (2090,
    1805,
    7790), (7942, -1406, -1805)), 1, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0202 : BasePool := (.node gPool6p20_pool20Part0200
    gPool6p20_pool20Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0203 : BasePool := (.node gPool6p20_pool20Part0199
    gPool6p20_pool20Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0204 : BasePool := (.node gPool6p20_pool20Part0196
    gPool6p20_pool20Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0205 : BasePool := (.leaf ⟨((-4579, -190, -6878), (-4978,
    5795, 3154), (4750, 5890, -3325)),
    2, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0206 : BasePool := (.leaf ⟨((1805, -7790, -2090), (-1406,
    1805, -7942), (7942, 2090, -931)), 4, 3,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0207 : BasePool := (.node gPool6p20_pool20Part0205
    gPool6p20_pool20Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0208 : BasePool := (.leaf ⟨((-6707, -4750, -874), (-190,
    -1235, 8170), (-4826, 6650, 893)), 4, 3,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0209 : BasePool := (.leaf ⟨((-1345, 8060, -1240), (8060,
    1505, 1040), (1240, -1040, -8105)), 1, 0, 1,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0210 : BasePool := (.node gPool6p20_pool20Part0208
    gPool6p20_pool20Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0211 : BasePool := (.node gPool6p20_pool20Part0207
    gPool6p20_pool20Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0212 : BasePool := (.leaf ⟨((1985, 6920, 4060), (7160,
    -3415, 2320), (3620, 2960, -6815)),
    2, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0213 : BasePool := (.leaf ⟨((-5695, 5660, 1960), (-5860,
    -4705, -3440), (-1240, -3760, 7255)), 2,
    0, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0214 : BasePool := (.node gPool6p20_pool20Part0212
    gPool6p20_pool20Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0215 : BasePool := (.leaf ⟨((-185, 8060, -1820), (3380,
    1735, 7340), (7540, -580, -3335)), 3,
    0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0216 : BasePool := (.leaf ⟨((6215, 5380, 860), (5260,
    -6265,
    1180), (1420, -340, -8135)), 3, 0, 19,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0217 : BasePool := (.node gPool6p20_pool20Part0215
    gPool6p20_pool20Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0218 : BasePool := (.node gPool6p20_pool20Part0214
    gPool6p20_pool20Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0219 : BasePool := (.node gPool6p20_pool20Part0211
    gPool6p20_pool20Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0220 : BasePool := (.node gPool6p20_pool20Part0204
    gPool6p20_pool20Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0221 : BasePool := (.leaf ⟨((2349, -2610, -7482), (-4830,
    5715, -3510),
    (6282, 5370, 99)), 0, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0222 : BasePool := (.leaf ⟨((-2205, -3210, -7290), (6510,
    -5085, 270), (-4590,
    -5670, 3885)), 0, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0223 : BasePool := (.node gPool6p20_pool20Part0221
    gPool6p20_pool20Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0224 : BasePool := (.leaf ⟨((3325, -4750, -5890), (-6878,
    -4579, -190),
    (-3154, 4978, -5795)), 4, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0225 : BasePool := (.leaf ⟨((-545, 340, 8240), (7340,
    -3745,
    640), (3760,
    7360, -55)), 2, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0226 : BasePool := (.node gPool6p20_pool20Part0224
    gPool6p20_pool20Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0227 : BasePool := (.node gPool6p20_pool20Part0223
    gPool6p20_pool20Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0228 : BasePool := (.leaf ⟨((2615, -3760, 6880), (-80,
    -7265, -3940),
    (7840, 1180, -2335)), 2, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0229 : BasePool := (.leaf ⟨((-385, -8020, 1960), (-7660,
    -385, -3080),
    (3080, -1960, -7415)), 2, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0230 : BasePool := (.node gPool6p20_pool20Part0228
    gPool6p20_pool20Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0231 : BasePool := (.leaf ⟨((2785, 3140, 7120), (6980,
    2335,
    -3760), (-3440, 7280, -1865)), 3, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0232 : BasePool := (.leaf ⟨((2615, -4640, -6320), (-1120,
    -6815,
    4540), (-7760, -580, -2785)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0233 : BasePool := (.node gPool6p20_pool20Part0231
    gPool6p20_pool20Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0234 : BasePool := (.node gPool6p20_pool20Part0230
    gPool6p20_pool20Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0235 : BasePool := (.node gPool6p20_pool20Part0227
    gPool6p20_pool20Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0236 : BasePool := (.leaf ⟨((-4985, -4540,
    -4780), (-3380, -3385, 6740), (-5660, 6020, 185)), 4, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0237 : BasePool := (.leaf ⟨((-5085, 3690,
    5370), (-6342, -4365, -3006), (1494, -5970, 5517)), 0, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0238 : BasePool := (.node gPool6p20_pool20Part0236
    gPool6p20_pool20Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0239 : BasePool := (.leaf ⟨((5565,
    -4410, 4230), (5418, 915, -6174), (2826, 6930, 3507)), 0, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0240 : BasePool := (.leaf ⟨((861, 7830,
    2502), (7290, 435, -3870), (-3798, 2610, -6861)), 0, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0241 : BasePool := (.node gPool6p20_pool20Part0239
    gPool6p20_pool20Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0242 : BasePool := (.node gPool6p20_pool20Part0238
    gPool6p20_pool20Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0243 : BasePool := (.leaf ⟨((4995,
    6510, 990), (6462, -5085, 834), (1266, 270, -8163)), 0, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0244 : BasePool := (.leaf ⟨((-3555, 1590,
    7290), (-6282, -4995, -1974), (4026, -6390, 3357)), 0, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0245 : BasePool := (.node gPool6p20_pool20Part0243
    gPool6p20_pool20Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0246 : BasePool := (.leaf ⟨((-3555,
    7290, 1590), (7158, 2835, 3006), (2106, 2670, -7533)), 0, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0247 : BasePool := (.leaf ⟨((3555, -1590,
    -7290), (-2106, 7533, -2670), (7158, 3006, 2835)), 0, 4, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0248 : BasePool := (.node gPool6p20_pool20Part0246
    gPool6p20_pool20Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0249 : BasePool := (.node gPool6p20_pool20Part0245
    gPool6p20_pool20Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0250 : BasePool := (.node gPool6p20_pool20Part0242
    gPool6p20_pool20Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0251 : BasePool := (.node gPool6p20_pool20Part0235
    gPool6p20_pool20Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0252 : BasePool := (.node gPool6p20_pool20Part0220
    gPool6p20_pool20Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0253 : BasePool := (.node gPool6p20_pool20Part0189
    gPool6p20_pool20Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0254 : BasePool := (.node gPool6p20_pool20Part0126
    gPool6p20_pool20Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0255 : BasePool := (.leaf ⟨((7725, 486, 2898), (-1350,
    7827,
    2286), (-2610, -2610,
    7395)), 0, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0256 : BasePool := (.leaf ⟨((-2205, -234, 7962), (-3210,
    7587, -666), (-7290, -3270,
    -2115)), 0, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0257 : BasePool := (.node gPool6p20_pool20Part0255
    gPool6p20_pool20Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0258 : BasePool := (.leaf ⟨((-5235, 4950, 4050), (1530,
    6051, -5418), (-6210,
    -2682, -4749)), 0, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0259 : BasePool := (.leaf ⟨((-4365, 6342, -3006), (3690,
    5085, 5370), (5970, 1494,
    -5517)), 0, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0260 : BasePool := (.node gPool6p20_pool20Part0258
    gPool6p20_pool20Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0261 : BasePool := (.node gPool6p20_pool20Part0257
    gPool6p20_pool20Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0262 : BasePool := (.leaf ⟨((4365, 6534, -2562), (3270,
    -4563, -6066),
    (-6210, 2190, -4995)), 0, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0263 : BasePool := (.leaf ⟨((7725, -2250, 1890), (1890,
    7875, 1650),
    (-2250, -1110, 7875)), 0, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0264 : BasePool := (.node gPool6p20_pool20Part0262
    gPool6p20_pool20Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0265 : BasePool := (.leaf ⟨((45, -8190, 1110), (4410,
    -915,
    -6930),
    (6990, 630, 4365)), 0, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0266 : BasePool := (.leaf ⟨((-5149, 6118, -2090), (-5510,
    -2755, 5510), (3382,
    4826, 5795)), 4, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0267 : BasePool := (.node gPool6p20_pool20Part0265
    gPool6p20_pool20Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0268 : BasePool := (.node gPool6p20_pool20Part0264
    gPool6p20_pool20Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0269 : BasePool := (.node gPool6p20_pool20Part0261
    gPool6p20_pool20Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0270 : BasePool := (.leaf ⟨((-3385, 6740, 3380), (6020,
    185,
    5660), (4540, 4780, -4985)), 1, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0271 : BasePool := (.leaf ⟨((-1975, -640, -8000), (640,
    -8225, 500),
    (-8000, -500, 2015)), 2, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0272 : BasePool := (.node gPool6p20_pool20Part0270
    gPool6p20_pool20Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0273 : BasePool := (.leaf ⟨((-3335, 5860, -4780), (6380,
    4985, 1660),
    (4060, -3020, -6535)), 2, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0274 : BasePool := (.leaf ⟨((-5825, -5800, 860), (200,
    1015,
    8200), (-5860,
    5800, -575)), 4, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0275 : BasePool := (.node gPool6p20_pool20Part0273
    gPool6p20_pool20Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0276 : BasePool := (.node gPool6p20_pool20Part0272
    gPool6p20_pool20Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0277 : BasePool := (.leaf ⟨((-6381, -4158, -3210), (1758,
    3069,
    -7470), (4950, -6450, -1485)), 0, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0278 : BasePool := (.leaf ⟨((6003, 4350, 3654), (5454,
    -2925,
    -5478), (-1590, 6390, -4995)), 0, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0279 : BasePool := (.node gPool6p20_pool20Part0277
    gPool6p20_pool20Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0280 : BasePool := (.leaf ⟨((435, 2610, 7830), (-8082,
    1725,
    -126), (-1674, -7650, 2643)), 0, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0281 : BasePool := (.leaf ⟨((2115, 6990, 3870), (7218,
    45,
    -4026),
    (-3426, 4410, -6093)), 0, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0282 : BasePool := (.node gPool6p20_pool20Part0280
    gPool6p20_pool20Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0283 : BasePool := (.node gPool6p20_pool20Part0279
    gPool6p20_pool20Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0284 : BasePool := (.node gPool6p20_pool20Part0276
    gPool6p20_pool20Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0285 : BasePool := (.node gPool6p20_pool20Part0269
    gPool6p20_pool20Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0286 : BasePool := (.leaf ⟨((-7725, -1890,
    -2250), (-2862, 3405, 6966), (-666, 7290, -3837)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0287 : BasePool := (.leaf ⟨((6867, 4590, 294),
    (-1806, 2205, 7758), (4230, -6510, 2835)), 0, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0288 : BasePool := (.node gPool6p20_pool20Part0286
    gPool6p20_pool20Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0289 : BasePool := (.leaf ⟨((3501, -6990, 2682),
    (6210, 4365, 3270), (-4182, 630, 7101)), 0, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0290 : BasePool := (.leaf ⟨((-3405, -7290, 1890), (4698,
    -435, 6786), (-5886, 3870, 4323)), 0, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0291 : BasePool := (.node gPool6p20_pool20Part0289
    gPool6p20_pool20Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0292 : BasePool := (.node gPool6p20_pool20Part0288
    gPool6p20_pool20Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0293 : BasePool := (.leaf ⟨((-7875, -2250,
    -1110), (-2454, 6147, 4950), (-522, 5046, -6525)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0294 : BasePool := (.leaf ⟨((-1485, 7050, 4050),
    (7830, 2349, -1218), (-2190, 3618, -7101)), 0, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0295 : BasePool := (.node gPool6p20_pool20Part0293
    gPool6p20_pool20Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0296 : BasePool := (.leaf ⟨((5085, 6342,
    -1494), (3690, -4365, -5970), (-5370, 3006, -5517)), 0, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0297 : BasePool := (.leaf ⟨((1245, -7326,
    -3618), (-5310, -3507, 5274), (-6210, 1530, -5235)), 0, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0298 : BasePool := (.node gPool6p20_pool20Part0296
    gPool6p20_pool20Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0299 : BasePool := (.node gPool6p20_pool20Part0295
    gPool6p20_pool20Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0300 : BasePool := (.node gPool6p20_pool20Part0292
    gPool6p20_pool20Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0301 : BasePool := (.leaf ⟨((3405, -2862, -6966), (-1890,
    -7725, 2250), (-7290, 666, -3837)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0302 : BasePool := (.leaf ⟨((1485, 2190, -7830), (4050,
    -7101, -1218), (-7050, -3618, -2349)), 0, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0303 : BasePool := (.node gPool6p20_pool20Part0301
    gPool6p20_pool20Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0304 : BasePool := (.leaf ⟨((1485, -7050, -4050), (90,
    4131,
    -7158), (8130, 1242, 819)), 0, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0305 : BasePool := (.leaf ⟨((-1245, -7326, 3618), (-5310,
    3507, 5274), (-6210, -1530, -5235)), 0, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0306 : BasePool := (.node gPool6p20_pool20Part0304
    gPool6p20_pool20Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0307 : BasePool := (.node gPool6p20_pool20Part0303
    gPool6p20_pool20Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0308 : BasePool := (.leaf ⟨((-1505, -8060, -1040), (4004,
    185, -7228), (7072, -1820, 3871)), 1, 2,
    1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0309 : BasePool := (.leaf ⟨((2807, -5800, -5176), (6680,
    -1015, 4760), (-3976, -5800, 4343)), 1, 3, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0310 : BasePool := (.node gPool6p20_pool20Part0308
    gPool6p20_pool20Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0311 : BasePool := (.leaf ⟨((-4577, 6880, -164), (3760,
    2335, -6980), (-5764, -3940, -4423)), 1, 3,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0312 : BasePool := (.leaf ⟨((-6401, 1000, -5132), (5032,
    -1025, -6476), (-1420, -8140, 185)), 1, 3, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0313 : BasePool := (.node gPool6p20_pool20Part0311
    gPool6p20_pool20Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0314 : BasePool := (.node gPool6p20_pool20Part0310
    gPool6p20_pool20Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0315 : BasePool := (.node gPool6p20_pool20Part0307
    gPool6p20_pool20Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0316 : BasePool := (.node gPool6p20_pool20Part0300
    gPool6p20_pool20Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0317 : BasePool := (.node gPool6p20_pool20Part0285
    gPool6p20_pool20Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0318 : BasePool := (.leaf ⟨((-1535, -140, -8120), (7756,
    2425,
    -1508), (2408, -7900, -319)), 1, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0319 : BasePool := (.leaf ⟨((8105, 1040, -1240), (-1616,
    5545, -5912),
    (88, 6040, 5641)), 1, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0320 : BasePool := (.node gPool6p20_pool20Part0318
    gPool6p20_pool20Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0321 : BasePool := (.leaf ⟨((-4871, -6572, 1180), (-6220,
    3935, -3760),
    (2428, -3104, -7265)), 1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0322 : BasePool := (.leaf ⟨((-2785, 6980, 3440), (-3812,
    -4409, 5860),
    (6784, 388, 4705)), 1, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0323 : BasePool := (.node gPool6p20_pool20Part0321
    gPool6p20_pool20Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0324 : BasePool := (.node gPool6p20_pool20Part0320
    gPool6p20_pool20Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0325 : BasePool := (.leaf ⟨((-7841, -2612, -80), (2260,
    -6905,
    3940), (-1312, 3716, 7265)), 1, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0326 : BasePool := (.leaf ⟨((8135, -724, 1268), (1460,
    3935,
    -7120),
    (20, 7232, 4001)), 1, 5, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0327 : BasePool := (.node gPool6p20_pool20Part0325
    gPool6p20_pool20Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0328 : BasePool := (.leaf ⟨((4735, 5800, -3500), (5960,
    -1537, 5516),
    (3220, -5684, -5063)), 1, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0329 : BasePool := (.leaf ⟨((-3335, 7540, 580), (-5620,
    -2047, -5704),
    (-5060, -2696, 5953)), 1, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0330 : BasePool := (.node gPool6p20_pool20Part0328
    gPool6p20_pool20Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0331 : BasePool := (.node gPool6p20_pool20Part0327
    gPool6p20_pool20Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0332 : BasePool := (.node gPool6p20_pool20Part0324
    gPool6p20_pool20Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0333 : BasePool := (.leaf ⟨((-4225, 2696, 6572),
    (-2360, -7745, 1660), (6700, -1028, 4729)), 1, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0334 : BasePool := (.leaf ⟨((3415, -6152, 4336), (6920,
    4439, 848), (-2960, 3280, 6985)), 1, 6, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0335 : BasePool := (.node gPool6p20_pool20Part0333
    gPool6p20_pool20Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0336 : BasePool := (.leaf ⟨((6905, -556, 4508), (140,
    8225, 800), (-4540, -592, 6881)), 1, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0337 : BasePool := (.leaf ⟨((6817, 556, 4640), (4556,
    -2617,
    -6380), (1040, 7820, -2465)), 2, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0338 : BasePool := (.node gPool6p20_pool20Part0336
    gPool6p20_pool20Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0339 : BasePool := (.node gPool6p20_pool20Part0335
    gPool6p20_pool20Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0340 : BasePool := (.leaf ⟨((-2345, 7840, 1160),
    (-1312, 809, -8120), (-7816, -2488, 1015)), 2, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0341 : BasePool := (.leaf ⟨((-55, -7360, 3760), (6976,
    1975, 3968), (-4432, 3200, 6199)), 2, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0342 : BasePool := (.node gPool6p20_pool20Part0340
    gPool6p20_pool20Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0343 : BasePool := (.leaf ⟨((7295, 3860, -440), (-3884,
    7225, -1012), (-88, 1100, 8191)), 2, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0344 : BasePool := (.leaf ⟨((-6017, -3500, -4456), (-340,
    -6265,
    5380), (-5656, 4100, 4417)), 2, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0345 : BasePool := (.node gPool6p20_pool20Part0343
    gPool6p20_pool20Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0346 : BasePool := (.node gPool6p20_pool20Part0342
    gPool6p20_pool20Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0347 : BasePool := (.node gPool6p20_pool20Part0339
    gPool6p20_pool20Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0348 : BasePool := (.node gPool6p20_pool20Part0332
    gPool6p20_pool20Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0349 : BasePool := (.leaf ⟨((-2111,
    -4280, -6748), (4648, -6335, 2564), (-6500, -3140, 4025)), 2, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0350 : BasePool := (.leaf ⟨((7585,
    1420, 2960), (-2708, 6919, 3620), (-1856, -4292, 6815)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0351 : BasePool := (.node gPool6p20_pool20Part0349
    gPool6p20_pool20Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0352 : BasePool := (.leaf ⟨((3593,
    6776, -3080), (-6776, 4393, 1760), (3080, 1760, 7465)), 2, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0353 : BasePool := (.leaf ⟨((4345, 1540,
    6860), (-5348, -4511, 4400), (4564, -6752, -1375)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0354 : BasePool := (.node gPool6p20_pool20Part0352
    gPool6p20_pool20Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0355 : BasePool := (.node gPool6p20_pool20Part0351
    gPool6p20_pool20Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0356 : BasePool := (.leaf ⟨((55, -8240, -640), (-3632,
    -599,
    7400), (-7424, 232, -3625)), 2, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0357 : BasePool := (.leaf ⟨((1025,
    -5032, -6476), (-1000, 6401, -5132), (8140, 1420, 185)), 2, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0358 : BasePool := (.node gPool6p20_pool20Part0356
    gPool6p20_pool20Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0359 : BasePool := (.leaf ⟨((3385, -6020, -4540), (-1340,
    4417, -6856), (7420, 3544, 833)), 2, 6, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0360 : BasePool := (.leaf ⟨((-4705, 764, -6752), (-5660,
    -4985, 3380), (-3760, 6548, 3361)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0361 : BasePool := (.node gPool6p20_pool20Part0359
    gPool6p20_pool20Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0362 : BasePool := (.node gPool6p20_pool20Part0358
    gPool6p20_pool20Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0363 : BasePool := (.node gPool6p20_pool20Part0355
    gPool6p20_pool20Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0364 : BasePool := (.leaf ⟨((6265, -4100, 3500), (5380,
    4417, -4456), (340, 5656, 6017)), 2, 6, 9,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0365 : BasePool := (.leaf ⟨((7615, -1532, -2824), (580,
    7801, -2668), (3160, 2260, 7295)), 2, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0366 : BasePool := (.node gPool6p20_pool20Part0364
    gPool6p20_pool20Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0367 : BasePool := (.leaf ⟨((7735, 2464, -1552), (-1760,
    7465, 3080), (2320, -2552, 7511)), 2, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0368 : BasePool := (.leaf ⟨((-6185, -5480, -160), (-2920,
    3497, -6896), (4640, -5104, -4553)), 2, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0369 : BasePool := (.node gPool6p20_pool20Part0367
    gPool6p20_pool20Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0370 : BasePool := (.node gPool6p20_pool20Part0366
    gPool6p20_pool20Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0371 : BasePool := (.leaf ⟨((4255, -7076, 368), (-5060,
    -3335, -5620), (4960, 2668, -6049)), 2, 6,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0372 : BasePool := (.leaf ⟨((-7615, -680, 3140), (328,
    7871,
    2500), (-3196, 2428, -7225)), 3, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0373 : BasePool := (.node gPool6p20_pool20Part0371
    gPool6p20_pool20Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0374 : BasePool := (.leaf ⟨((-6913, 4084, -1960), (-1484,
    1337, 8020), (4280, 7060, -385)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0375 : BasePool := (.leaf ⟨((-7895, -2440, 160), (-1928,
    5879, -5480), (1504, -5272, -6185)), 3, 4, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0376 : BasePool := (.node gPool6p20_pool20Part0374
    gPool6p20_pool20Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0377 : BasePool := (.node gPool6p20_pool20Part0373
    gPool6p20_pool20Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0378 : BasePool := (.node gPool6p20_pool20Part0370
    gPool6p20_pool20Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0379 : BasePool := (.node gPool6p20_pool20Part0363
    gPool6p20_pool20Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0380 : BasePool := (.node gPool6p20_pool20Part0348
    gPool6p20_pool20Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0381 : BasePool := (.node gPool6p20_pool20Part0317
    gPool6p20_pool20Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0382 : BasePool := (.leaf ⟨((-5855, -3760, -4460),
    (-3968,
    7199, -860), (4276, 1532, -6905)), 3, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0383 : BasePool := (.leaf ⟨((-2873, -2236, 7420), (5764,
    4673,
    3640), (-5180, 6440, -65)), 3, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0384 : BasePool := (.node gPool6p20_pool20Part0382
    gPool6p20_pool20Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0385 : BasePool := (.leaf ⟨((-2135, 1880, -7760), (-2728,
    -7721, -1120), (-7504, 2272, 2615)), 3, 4, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0386 : BasePool := (.leaf ⟨((-6215, 3356, -4292), (860,
    -5825, -5800), (-5380, -4808, 4031)), 3, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0387 : BasePool := (.node gPool6p20_pool20Part0385
    gPool6p20_pool20Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0388 : BasePool := (.node gPool6p20_pool20Part0384
    gPool6p20_pool20Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0389 : BasePool := (.leaf ⟨((-6625, -1700,
    -4640), (3452, 3961, -6380), (3536, -7052, -2465)), 4, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0390 : BasePool := (.leaf ⟨((-4001, 7232, 20),
    (7120, 3935, 1460), (1268, 724, -8135)), 4, 1, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0391 : BasePool := (.node gPool6p20_pool20Part0389
    gPool6p20_pool20Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0392 : BasePool := (.leaf ⟨((7199, 3760, -1532),
    (3968, -5855, 4276), (860, -4460, -6905)), 4, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0393 : BasePool := (.leaf ⟨((-5695, -5660, 1960),
    (-2524, -185, -7868), (5432, -6020, -1601)), 4, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0394 : BasePool := (.node gPool6p20_pool20Part0392
    gPool6p20_pool20Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0395 : BasePool := (.node gPool6p20_pool20Part0391
    gPool6p20_pool20Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0396 : BasePool := (.node gPool6p20_pool20Part0388
    gPool6p20_pool20Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0397 : BasePool := (.leaf ⟨((4295, 5860, 3940), (-4124,
    5825, -4168), (-5732, 200, 5951)), 4, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0398 : BasePool := (.leaf ⟨((-3415, 3760, 6520), (-6224,
    2615, -4768), (-4232, -6880, 1751)), 4, 3, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0399 : BasePool := (.node gPool6p20_pool20Part0397
    gPool6p20_pool20Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0400 : BasePool := (.leaf ⟨((959, -4100, -7112), (388,
    7175,
    -4084), (8200, 140, 1025)), 4, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0401 : BasePool := (.leaf ⟨((3529, -2272, -7120), (160,
    7895, -2440), (7472, 904, 3415)), 4, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0402 : BasePool := (.node gPool6p20_pool20Part0400
    gPool6p20_pool20Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0403 : BasePool := (.node gPool6p20_pool20Part0399
    gPool6p20_pool20Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0404 : BasePool := (.leaf ⟨((6625, -4900, -640), (4732,
    6599, -1540), (1424, 868, 8095)), 4, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0405 : BasePool := (.leaf ⟨((-1025, -8200, 140), (-5912,
    641, -5740), (5684, -812, -5945)), 4, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0406 : BasePool := (.node gPool6p20_pool20Part0404
    gPool6p20_pool20Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0407 : BasePool := (.leaf ⟨((6985, 2960, -3280), (-400,
    -5687, -5984), (-4400, 5216, -4663)), 4, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0408 : BasePool := (.leaf ⟨((2465, -4640, -6380), (-7760,
    -223, -2836), (1420, 6836, -4423)), 4, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0409 : BasePool := (.node gPool6p20_pool20Part0407
    gPool6p20_pool20Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0410 : BasePool := (.node gPool6p20_pool20Part0406
    gPool6p20_pool20Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0411 : BasePool := (.node gPool6p20_pool20Part0403
    gPool6p20_pool20Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0412 : BasePool := (.node gPool6p20_pool20Part0396
    gPool6p20_pool20Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0413 : BasePool := (.leaf ⟨((-2975, -6256, 4508), (7360,
    -3745, -340), (2300, 3892, 6919)),
    4, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0414 : BasePool := (.leaf ⟨((-2345, -7816, -1312), (1160,
    1015, -8120), (7840, -2488, 809)), 4, 6,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0415 : BasePool := (.node gPool6p20_pool20Part0413
    gPool6p20_pool20Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0416 : BasePool := (.leaf ⟨((6985, 1616, 4112), (3760,
    1865,
    -7120), (-2320, 7888, 841)), 4, 6,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0417 : BasePool := (.leaf ⟨((1015, 8120, -1160), (1160,
    1015, 8120), (8120, -1160, -1015)), 3, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0418 : BasePool := (.node gPool6p20_pool20Part0416
    gPool6p20_pool20Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0419 : BasePool := (.node gPool6p20_pool20Part0415
    gPool6p20_pool20Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0420 : BasePool := (.leaf ⟨((-1805, -5890, -5510), (2090,
    -5795, 5510), (-7790, -190, 2755)),
    3, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0421 : BasePool := (.leaf ⟨((-377, -3364, 7540), (-8236,
    -377, -580), (580, -7540, -3335)), 3, 4, 6,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0422 : BasePool := (.node gPool6p20_pool20Part0420
    gPool6p20_pool20Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0423 : BasePool := (.leaf ⟨((1235, -4750, -6650), (-6650,
    3325, -3610), (4750, 5890, -3325)), 2, 0,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0424 : BasePool := (.leaf ⟨((-969, -8208, 0), (8208,
    -969,
    0), (0, 0, 8265)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0425 : BasePool := (.node gPool6p20_pool20Part0423
    gPool6p20_pool20Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0426 : BasePool := (.node gPool6p20_pool20Part0422
    gPool6p20_pool20Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0427 : BasePool := (.node gPool6p20_pool20Part0419
    gPool6p20_pool20Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0428 : BasePool := (.leaf ⟨((3325, -4750, 5890), (-6878,
    -4579, 190), (3154, -4978, -5795)), 3, 1,
    0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0429 : BasePool := (.leaf ⟨((3059, 1330, -7562), (3838,
    -7315, 266), (-6650, -3610, -3325)), 4, 3, 0,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0430 : BasePool := (.node gPool6p20_pool20Part0428
    gPool6p20_pool20Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0431 : BasePool := (.leaf ⟨((2825, 2360, -7400), (7640,
    575,
    3100), (1400, -7900, -1985)), 2, 0, 16,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0432 : BasePool := (.leaf ⟨((3591, -3420, -6612), (5700,
    5985, 0), (4788, -4560, 4959)), 0, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0433 : BasePool := (.node gPool6p20_pool20Part0431
    gPool6p20_pool20Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0434 : BasePool := (.node gPool6p20_pool20Part0430
    gPool6p20_pool20Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0435 : BasePool := (.leaf ⟨((-8225, -140, -800), (140,
    7775,
    -2800), (800, -2800, -7735)), 1, 0, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0436 : BasePool := (.leaf ⟨((3885, -270, -7290), (-7074,
    -2157, -3690), (-1782, 7974, -1245)), 0, 1, 18,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0437 : BasePool := (.node gPool6p20_pool20Part0435
    gPool6p20_pool20Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0438 : BasePool := (.leaf ⟨((-3357, 6390, -4026), (1974,
    4995, 6282), (7290, 1590, -3555)), 0, 2, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0439 : BasePool := (.leaf ⟨((-4365, 1110, 6930), (3690,
    -6579, 3378), (5970, 4878, 2979)), 0, 5, 4,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0440 : BasePool := (.node gPool6p20_pool20Part0438
    gPool6p20_pool20Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0441 : BasePool := (.node gPool6p20_pool20Part0437
    gPool6p20_pool20Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0442 : BasePool := (.node gPool6p20_pool20Part0434
    gPool6p20_pool20Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0443 : BasePool := (.node gPool6p20_pool20Part0427
    gPool6p20_pool20Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0444 : BasePool := (.node gPool6p20_pool20Part0412
    gPool6p20_pool20Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0445 : BasePool := (.leaf ⟨((-1485, -4050, -7050),
    (-2190,
    7101,
    -3618), (7830, 1218, -2349)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0446 : BasePool := (.leaf ⟨((855, -6840, 4560), (7752,
    -855,
    -2736),
    (2736, 4560, 6327)), 0, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0447 : BasePool := (.node gPool6p20_pool20Part0445
    gPool6p20_pool20Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0448 : BasePool := (.leaf ⟨((1501, -8018, 1330), (7790,
    1805, 2090),
    (-2318, 874, 7885)), 1, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0449 : BasePool := (.leaf ⟨((-8189, -1102, -190), (190,
    -2755, 7790), (-1102,
    7714, 2755)), 4, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0450 : BasePool := (.node gPool6p20_pool20Part0448
    gPool6p20_pool20Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0451 : BasePool := (.node gPool6p20_pool20Part0447
    gPool6p20_pool20Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0452 : BasePool := (.leaf ⟨((1505, 8060, 1040), (8060,
    -1345, -1240),
    (-1040, 1240, -8105)), 1, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0453 : BasePool := (.leaf ⟨((4985, 1100, 6500), (2500,
    7225,
    -3140), (-6100,
    3860, 4025)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0454 : BasePool := (.node gPool6p20_pool20Part0452
    gPool6p20_pool20Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0455 : BasePool := (.leaf ⟨((2015, 6100, 5200), (-6700,
    4225, -2360),
    (-4400, -3640, 5975)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0456 : BasePool := (.leaf ⟨((5575, 140, -6100), (-5860,
    2425, -5300), (1700,
    7900, 1735)), 4, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0457 : BasePool := (.node gPool6p20_pool20Part0455
    gPool6p20_pool20Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0458 : BasePool := (.node gPool6p20_pool20Part0454
    gPool6p20_pool20Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0459 : BasePool := (.node gPool6p20_pool20Part0451
    gPool6p20_pool20Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0460 : BasePool := (.leaf ⟨((-915, 6930, -4410), (6174,
    3507, 4230), (5418, -2826, -5565)), 0, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0461 : BasePool := (.leaf ⟨((-6435, 4410, 2730), (-4998,
    -6435, -1386), (1386, -2730, 7677)), 0, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0462 : BasePool := (.node gPool6p20_pool20Part0460
    gPool6p20_pool20Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0463 : BasePool := (.leaf ⟨((-2115, -1590, -7830),
    (1098, 7965, -1914), (7914, -1530, -1827)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0464 : BasePool := (.leaf ⟨((-3123, 4890, -5886), (3114,
    -4995, -5802), (-6990, -4410, 45)), 0, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0465 : BasePool := (.node gPool6p20_pool20Part0463
    gPool6p20_pool20Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0466 : BasePool := (.node gPool6p20_pool20Part0462
    gPool6p20_pool20Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0467 : BasePool := (.leaf ⟨((1485, 3210,
    -7470), (4950, -6381, -1758), (-6450, -4158, -3069)), 0, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0468 : BasePool := (.leaf ⟨((-6525, 4698,
    -1914), (-1110, -4365, -6930), (-4950, -5214, 4077)), 0, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0469 : BasePool := (.node gPool6p20_pool20Part0467
    gPool6p20_pool20Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0470 : BasePool := (.leaf ⟨((2335,
    7840, 1180), (-976, 1505, -8068), (-7868, 2140, 1351)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0471 : BasePool := (.leaf ⟨((2233, -6380,
    4756), (-7660, -385, 3080), (-2156, -5240, -6017)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0472 : BasePool := (.node gPool6p20_pool20Part0470
    gPool6p20_pool20Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0473 : BasePool := (.node gPool6p20_pool20Part0469
    gPool6p20_pool20Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0474 : BasePool := (.node gPool6p20_pool20Part0466
    gPool6p20_pool20Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0475 : BasePool := (.node gPool6p20_pool20Part0459
    gPool6p20_pool20Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0476 : BasePool := (.leaf ⟨((-5215, -640, 6380), (-6160,
    2783, -4756), (-1780, -7756, -2233)), 1, 5, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0477 : BasePool := (.leaf ⟨((-2345, -3776, 6968), (7040,
    2345, 3640), (-3640, 6968, 2551)), 2, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0478 : BasePool := (.node gPool6p20_pool20Part0476
    gPool6p20_pool20Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0479 : BasePool := (.leaf ⟨((-3871, -1040, -7228),
    (-7072,
    -1505, 4004), (-1820, 8060, -185)), 3, 2, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0480 : BasePool := (.leaf ⟨((-3385, 7540, -20), (5524,
    2465,
    -5632), (-5132, -2320, -6049)), 4, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0481 : BasePool := (.node gPool6p20_pool20Part0479
    gPool6p20_pool20Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0482 : BasePool := (.node gPool6p20_pool20Part0478
    gPool6p20_pool20Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0483 : BasePool := (.leaf ⟨((-6327, -4560, -2736),
    (-2736,
    -855, 7752), (-4560, 6840, -855)), 0, 2,
    0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0484 : BasePool := (.leaf ⟨((3335, -2668, -7076), (-580,
    -7801, 2668), (-7540, -580, -3335)), 2, 6, 9,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0485 : BasePool := (.node gPool6p20_pool20Part0483
    gPool6p20_pool20Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0486 : BasePool := (.leaf ⟨((-6525, -1110, -4950),
    (-4350,
    -2925, 6390), (-2610, 7650, 1725)), 0, 0,
    2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0487 : BasePool := (.leaf ⟨((-4617, -6840, 456), (456,
    -855,
    -8208), (6840, -4560, 855)), 0, 3, 0,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0488 : BasePool := (.node gPool6p20_pool20Part0486
    gPool6p20_pool20Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0489 : BasePool := (.node gPool6p20_pool20Part0485
    gPool6p20_pool20Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0490 : BasePool := (.node gPool6p20_pool20Part0482
    gPool6p20_pool20Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0491 : BasePool := (.leaf ⟨((-1485, 990, -8070), (90,
    8205,
    990), (8130, 90,
    -1485)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0492 : BasePool := (.leaf ⟨((-4883, -6194, -2470), (-494,
    -2717, 7790), (-6650, 4750,
    1235)), 2, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0493 : BasePool := (.node gPool6p20_pool20Part0491
    gPool6p20_pool20Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0494 : BasePool := (.leaf ⟨((-2465, 7760, 1420), (2320,
    2135, -7640), (-7540,
    -1880, -2815)), 3, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0495 : BasePool := (.leaf ⟨((-3415, -6920, 2960), (-7160,
    1985, -3620), (2320,
    -4060, -6815)), 3, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0496 : BasePool := (.node gPool6p20_pool20Part0494
    gPool6p20_pool20Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0497 : BasePool := (.node gPool6p20_pool20Part0493
    gPool6p20_pool20Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0498 : BasePool := (.leaf ⟨((1535, -8120, -140), (4760,
    1015,
    -6680), (6580, 1160, 4865)), 4, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0499 : BasePool := (.leaf ⟨((-435, 3870, -7290), (-2610,
    6861, 3798),
    (7830, 2502, 861)), 0, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0500 : BasePool := (.node gPool6p20_pool20Part0498
    gPool6p20_pool20Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0501 : BasePool := (.leaf ⟨((5715, -2610, -5370), (-4830,
    2349,
    -6282), (3510, 7482, 99)), 0, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0502 : BasePool := (.leaf ⟨((319, 4060, -7192), (1508,
    -7105, -3944),
    (-8120, -1160, -1015)), 2, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0503 : BasePool := (.node gPool6p20_pool20Part0501
    gPool6p20_pool20Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0504 : BasePool := (.node gPool6p20_pool20Part0500
    gPool6p20_pool20Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0505 : BasePool := (.node gPool6p20_pool20Part0497
    gPool6p20_pool20Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0506 : BasePool := (.node gPool6p20_pool20Part0490
    gPool6p20_pool20Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0507 : BasePool := (.node gPool6p20_pool20Part0475
    gPool6p20_pool20Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0508 : BasePool := (.node gPool6p20_pool20Part0444
    gPool6p20_pool20Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0509 : BasePool := (.node gPool6p20_pool20Part0381
    gPool6p20_pool20Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p20_pool20Part0510 : BasePool := (.node gPool6p20_pool20Part0254
    gPool6p20_pool20Part0509)

/-- Generated certificate root. -/
noncomputable def pool20 : BasePool := gPool6p20_pool20Part0510

theorem pool20_ok : poolValid 19 29 dirs19 dirs29 pool20 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
