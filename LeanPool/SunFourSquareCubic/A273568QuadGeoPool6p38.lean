/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p38 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool38` for the quad geo pool6p38 case. -/
noncomputable abbrev gPool6p38_pool38Part0000 : BasePool := (.leaf ⟨((1735, 6100, -5300), (1700,
    -5575, -5860), (-7900, 140, -2425)), 1, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0001 : BasePool := (.leaf ⟨((4865, 6680, 140), (1160,
    -1015,
    8120), (6580, -4760, -1535)), 1, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0002 : BasePool := (.node gPool6p38_pool38Part0000
    gPool6p38_pool38Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0003 : BasePool := (.leaf ⟨((-6815, -3620, -2960),
    (-4060,
    1985, 6920), (-2320, 7160, -3415)), 1, 0, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0004 : BasePool := (.leaf ⟨((-1705, -3760, 7160), (6160,
    -5345, -1340), (5240, 5060, 3905)), 1, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0005 : BasePool := (.node gPool6p38_pool38Part0003
    gPool6p38_pool38Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0006 : BasePool := (.node gPool6p38_pool38Part0002
    gPool6p38_pool38Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0007 : BasePool := (.leaf ⟨((-4735, -3220,
    5960), (-2540, 7585, 2080), (-6280, -640, -5335)), 1, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0008 : BasePool := (.leaf ⟨((1535, 8120, -140),
    (-4760, 1015, 6680), (6580, -1160, 4865)), 2, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0009 : BasePool := (.node gPool6p38_pool38Part0007
    gPool6p38_pool38Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0010 : BasePool := (.leaf ⟨((1375, -4400, 6860),
    (-400, -6985, -4400), (8140, 400, -1375)), 2, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0011 : BasePool := (.leaf ⟨((6215, 5260, -1420),
    (-5380, 6265, -340), (860, 1180, 8135)), 3, 0, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0012 : BasePool := (.node gPool6p38_pool38Part0010
    gPool6p38_pool38Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0013 : BasePool := (.node gPool6p38_pool38Part0009
    gPool6p38_pool38Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0014 : BasePool := (.node gPool6p38_pool38Part0006
    gPool6p38_pool38Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0015 : BasePool := (.leaf ⟨((2495, -6040, 5060), (-6440,
    1495, 4960), (-4540, -5440, -4255)), 1, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0016 : BasePool := (.leaf ⟨((3745, 7360, 340), (-640,
    -55,
    8240), (7340, -3760, 545)), 1, 0, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0017 : BasePool := (.node gPool6p38_pool38Part0015
    gPool6p38_pool38Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0018 : BasePool := (.leaf ⟨((2615, -7840, 80), (6880,
    2335,
    3940), (-3760, -1180, 7265)), 1, 0, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0019 : BasePool := (.leaf ⟨((-4105,
    440, 7160), (3160, -7295, 2260), (6440, 3860, 3455)), 1, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0020 : BasePool := (.node gPool6p38_pool38Part0018
    gPool6p38_pool38Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0021 : BasePool := (.node gPool6p38_pool38Part0017
    gPool6p38_pool38Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0022 : BasePool := (.leaf ⟨((-6535, -4780, -1660),
    (-4060,
    3335, 6380), (-3020, 5860, -4985)), 1, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0023 : BasePool := (.leaf ⟨((-1735, 8060, -580), (-3380,
    -185, 7540), (7340, 1820, 3335)), 1, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0024 : BasePool := (.node gPool6p38_pool38Part0022
    gPool6p38_pool38Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0025 : BasePool := (.leaf ⟨((-55, 7360, -3760), (640,
    -3745,
    -7340), (-8240, -340, -545)), 3, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0026 : BasePool := (.leaf ⟨((-2785, -1760, 7580), (-3520,
    7465, 440), (-6940, -3080, -3265)), 3, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0027 : BasePool := (.node gPool6p38_pool38Part0025
    gPool6p38_pool38Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0028 : BasePool := (.node gPool6p38_pool38Part0024
    gPool6p38_pool38Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0029 : BasePool := (.node gPool6p38_pool38Part0021
    gPool6p38_pool38Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0030 : BasePool := (.node gPool6p38_pool38Part0014
    gPool6p38_pool38Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0031 : BasePool := (.leaf ⟨((3335, -7340, 1820), (580,
    -1735, -8060), (7540, 3380, -185)),
    3, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0032 : BasePool := (.leaf ⟨((-7389, -3702, -90), (-2502,
    5139, -5970), (2730, -5310, -5715)), 0,
    1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0033 : BasePool := (.node gPool6p38_pool38Part0031
    gPool6p38_pool38Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0034 : BasePool := (.leaf ⟨((1827, -4014, 6990), (-4350,
    -6525, -2610), (6786, -3102,
    -3555)), 0, 1, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0035 : BasePool := (.leaf ⟨((1971, 270, -8022), (2190,
    -7965, 270), (-7722, -2190,
    -1971)), 0, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0036 : BasePool := (.node gPool6p38_pool38Part0034
    gPool6p38_pool38Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0037 : BasePool := (.node gPool6p38_pool38Part0033
    gPool6p38_pool38Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0038 : BasePool := (.leaf ⟨((-4365, -630, 6990), (-5046,
    6003, -2610),
    (-4878, -5646, -3555)), 0, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0039 : BasePool := (.leaf ⟨((-1485, -6450, 4950), (-7470,
    3069, 1758),
    (-3210, -4158, -6381)), 0, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0040 : BasePool := (.node gPool6p38_pool38Part0038
    gPool6p38_pool38Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0041 : BasePool := (.leaf ⟨((-5085, -6462, -834), (6510,
    -4995,
    -990), (270, -1266, 8163)), 0, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0042 : BasePool := (.leaf ⟨((-2465, -7820, -1040), (7540,
    -2015,
    -2720), (2320, -1760, 7735)), 1, 0, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0043 : BasePool := (.node gPool6p38_pool38Part0041
    gPool6p38_pool38Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0044 : BasePool := (.node gPool6p38_pool38Part0040
    gPool6p38_pool38Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0045 : BasePool := (.node gPool6p38_pool38Part0037
    gPool6p38_pool38Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0046 : BasePool := (.leaf ⟨((5335, 3520,
    -5240), (4640, 2465, 6380), (4280, -7060, -385)), 1, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0047 : BasePool := (.leaf ⟨((2135, -2320, 7640),
    (7760, 2465, -1420), (-1880, 7540, 2815)), 1, 0, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0048 : BasePool := (.node gPool6p38_pool38Part0046
    gPool6p38_pool38Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0049 : BasePool := (.leaf ⟨((-3335, 5620,
    -5060), (-4060, 3335, 6380), (6380, 5060, 1415)), 1, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0050 : BasePool := (.leaf ⟨((-3625, -640, 7400),
    (4640, -6625, 1700), (5800, 4900, 3265)), 1, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0051 : BasePool := (.node gPool6p38_pool38Part0049
    gPool6p38_pool38Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0052 : BasePool := (.node gPool6p38_pool38Part0048
    gPool6p38_pool38Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0053 : BasePool := (.leaf ⟨((6003, 3654,
    -4350), (-5370, 5715, -2610), (1854, 4722, 6525)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0054 : BasePool := (.leaf ⟨((-99, -1782, 8070),
    (6618, -4851, -990), (4950, 6450, 1485)), 0, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0055 : BasePool := (.node gPool6p38_pool38Part0053
    gPool6p38_pool38Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0056 : BasePool := (.leaf ⟨((3789, 3402, -6510),
    (7098, 189, 4230), (1890, -7530, -2835)), 0, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0057 : BasePool := (.leaf ⟨((-4563, -6534, -2190),
    (-3270, 4365, -6210), (6066, -2562, -4995)), 0, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0058 : BasePool := (.node gPool6p38_pool38Part0056
    gPool6p38_pool38Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0059 : BasePool := (.node gPool6p38_pool38Part0055
    gPool6p38_pool38Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0060 : BasePool := (.node gPool6p38_pool38Part0052
    gPool6p38_pool38Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0061 : BasePool := (.node gPool6p38_pool38Part0045
    gPool6p38_pool38Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0062 : BasePool := (.node gPool6p38_pool38Part0030
    gPool6p38_pool38Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0063 : BasePool := (.leaf ⟨((1347, -8154, 90), (-7290,
    -1245, -3690), (3654, 522, -7395)), 0, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0064 : BasePool := (.leaf ⟨((5613, -666, -6030), (90,
    -8205,
    990), (-6066, -738, -5565)), 0, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0065 : BasePool := (.node gPool6p38_pool38Part0063
    gPool6p38_pool38Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0066 : BasePool := (.leaf ⟨((-3027, 4950, -5886), (-7686,
    -1725, 2502), (270, 6390, 5235)), 0, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0067 : BasePool := (.leaf ⟨((-1245, -5310, 6210), (1422,
    6045, 5454), (-8046, 1890, 3)), 0, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0068 : BasePool := (.node gPool6p38_pool38Part0066
    gPool6p38_pool38Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0069 : BasePool := (.node gPool6p38_pool38Part0065
    gPool6p38_pool38Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0070 : BasePool := (.leaf ⟨((-4131, 90, 7158), (-7050,
    -1485, -4050), (1242, -8130, 819)), 0, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0071 : BasePool := (.leaf ⟨((-45, -8190, 1110), (8238,
    45,
    666), (-666, 1110, 8163)), 0, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0072 : BasePool := (.node gPool6p38_pool38Part0070
    gPool6p38_pool38Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0073 : BasePool := (.leaf ⟨((-1053, -7650, -2946), (354,
    2925, -7722), (8190, -1110, -45)), 0, 3, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0074 : BasePool := (.leaf ⟨((-6531, -4050, -3042), (-270,
    5235, -6390), (5058, -4950, -4269)), 0, 3, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0075 : BasePool := (.node gPool6p38_pool38Part0073
    gPool6p38_pool38Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0076 : BasePool := (.node gPool6p38_pool38Part0072
    gPool6p38_pool38Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0077 : BasePool := (.node gPool6p38_pool38Part0069
    gPool6p38_pool38Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0078 : BasePool := (.leaf ⟨((4365, 6930, 1110), (5214,
    -4077, 4950), (4698, -1914, -6525)), 0, 4,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0079 : BasePool := (.leaf ⟨((-5085, -5970, 2610), (6174,
    -3357, 4350), (-2082, 4626, 6525)), 0, 4, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0080 : BasePool := (.node gPool6p38_pool38Part0078
    gPool6p38_pool38Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0081 : BasePool := (.leaf ⟨((-5715, -4830, -3510),
    (-5886,
    5373, 2190), (1002, 4014, -7155)), 0, 4,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0082 : BasePool := (.leaf ⟨((-3459, -7038, -2610), (-738,
    -2541, 7830), (-7470, 3510, 435)), 0, 4, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0083 : BasePool := (.node gPool6p38_pool38Part0081
    gPool6p38_pool38Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0084 : BasePool := (.node gPool6p38_pool38Part0080
    gPool6p38_pool38Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0085 : BasePool := (.leaf ⟨((-6003, -5046, 2610), (-5670,
    5085, -3210), (354, -4122, -7155)),
    0, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0086 : BasePool := (.leaf ⟨((3213, -7434, -1650), (-7530,
    -2835, -1890), (1134, 2238, -7875)), 0,
    4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0087 : BasePool := (.node gPool6p38_pool38Part0085
    gPool6p38_pool38Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0088 : BasePool := (.leaf ⟨((-4365, -5214, 4698), (-6930,
    4077, -1914), (-1110, -4950,
    -6525)), 0, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0089 : BasePool := (.leaf ⟨((-5085, -2610, 5970), (-6510,
    2349, -4518), (-270, -7482,
    -3501)), 0, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0090 : BasePool := (.node gPool6p38_pool38Part0088
    gPool6p38_pool38Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0091 : BasePool := (.node gPool6p38_pool38Part0087
    gPool6p38_pool38Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0092 : BasePool := (.node gPool6p38_pool38Part0084
    gPool6p38_pool38Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0093 : BasePool := (.node gPool6p38_pool38Part0077
    gPool6p38_pool38Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0094 : BasePool := (.leaf ⟨((-1245, -8046, 1422), (6210,
    3,
    5454), (-5310, 1890, 6045)), 0, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0095 : BasePool := (.leaf ⟨((-6525, -4014, -3102),
    (-4350,
    1827, 6786),
    (-2610, 6990, -3555)), 0, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0096 : BasePool := (.node gPool6p38_pool38Part0094
    gPool6p38_pool38Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0097 : BasePool := (.leaf ⟨((-2835, -7290, -2670),
    (-4890,
    -531,
    6642), (-6030, 3858, -4131)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0098 : BasePool := (.leaf ⟨((-4995, -4158, 5106), (-2190,
    -4995,
    -6210), (6210, -5106, 1917)), 0, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0099 : BasePool := (.node gPool6p38_pool38Part0097
    gPool6p38_pool38Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0100 : BasePool := (.node gPool6p38_pool38Part0096
    gPool6p38_pool38Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0101 : BasePool := (.leaf ⟨((435, -8154, 1278),
    (-7830, -3, 2646), (-2610, -1350, -7725)), 0, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0102 : BasePool := (.leaf ⟨((-5565, -5418, 2826),
    (4410, -915, 6930), (-4230, 6174, 3507)), 0, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0103 : BasePool := (.node gPool6p38_pool38Part0101
    gPool6p38_pool38Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0104 : BasePool := (.leaf ⟨((-5565, -738, 6066),
    (-990, 8205, 90), (-6030, -666, -5613)), 0, 5, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0105 : BasePool := (.leaf ⟨((6525, 522, -5046), (4890,
    -2835, 6030), (-1350, -7746, -2547)), 0, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0106 : BasePool := (.node gPool6p38_pool38Part0104
    gPool6p38_pool38Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0107 : BasePool := (.node gPool6p38_pool38Part0103
    gPool6p38_pool38Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0108 : BasePool := (.node gPool6p38_pool38Part0100
    gPool6p38_pool38Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0109 : BasePool := (.leaf ⟨((-7105,
    -4060, 1160), (-3740, 7105, 1960), (-1960, 1160, -7945)), 1, 0, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0110 : BasePool := (.leaf ⟨((2205, -3210,
    7290), (-234, -7587, -3270), (7962, 666, -2115)), 0, 1, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0111 : BasePool := (.node gPool6p38_pool38Part0109
    gPool6p38_pool38Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0112 : BasePool := (.leaf ⟨((-4221,
    -4722, -5310), (1278, 5571, -5970), (6990, -3870, -2115)), 0, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0113 : BasePool := (.leaf ⟨((2205,
    7962, -234), (-7290, 2115, 3270), (3210, -666, 7587)), 0, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0114 : BasePool := (.node gPool6p38_pool38Part0112
    gPool6p38_pool38Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0115 : BasePool := (.node gPool6p38_pool38Part0111
    gPool6p38_pool38Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0116 : BasePool := (.leaf ⟨((-2115, 7218, -3426), (-6990,
    45, 4410), (3870, 4026, 6093)), 0, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0117 : BasePool := (.leaf ⟨((-4995,
    6282, -1974), (-1590, -3555, -7290), (-6390, -4026, 3357)), 0, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0118 : BasePool := (.node gPool6p38_pool38Part0116
    gPool6p38_pool38Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0119 : BasePool := (.leaf ⟨((4365, 3690, 5970), (-1110,
    -6579, 4878), (6930, -3378, -2979)), 0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0120 : BasePool := (.leaf ⟨((-1245, 7974, 1782), (3690,
    2157, -7074), (-7290, -270, -3885)), 0, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0121 : BasePool := (.node gPool6p38_pool38Part0119
    gPool6p38_pool38Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0122 : BasePool := (.node gPool6p38_pool38Part0118
    gPool6p38_pool38Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0123 : BasePool := (.node gPool6p38_pool38Part0115
    gPool6p38_pool38Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0124 : BasePool := (.node gPool6p38_pool38Part0108
    gPool6p38_pool38Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0125 : BasePool := (.node gPool6p38_pool38Part0093
    gPool6p38_pool38Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0126 : BasePool := (.node gPool6p38_pool38Part0062
    gPool6p38_pool38Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0127 : BasePool := (.leaf ⟨((-1927, 7364, -3220), (8036,
    1823, -640), (140,
    -3280, -7585)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0128 : BasePool := (.leaf ⟨((7423, 2164, 2920), (-2764,
    7673, 1340), (-2360, -2180,
    7615)), 1, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0129 : BasePool := (.node gPool6p38_pool38Part0127
    gPool6p38_pool38Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0130 : BasePool := (.leaf ⟨((-7745, -2360, 1660), (-232,
    5249, 6380), (-2876, 5932,
    -4985)), 1, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0131 : BasePool := (.leaf ⟨((4025, -6100, 3860), (-6412,
    -991, 5120), (-3316, -5488,
    -5215)), 1, 1, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0132 : BasePool := (.node gPool6p38_pool38Part0130
    gPool6p38_pool38Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0133 : BasePool := (.node gPool6p38_pool38Part0129
    gPool6p38_pool38Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0134 : BasePool := (.leaf ⟨((-673, -2764, 7760), (-8236,
    377, -580),
    (-160, -7780, -2785)), 1, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0135 : BasePool := (.leaf ⟨((-71, 7972, -2180), (7900,
    -575,
    -2360), (-2428,
    -2104, -7615)), 1, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0136 : BasePool := (.node gPool6p38_pool38Part0134
    gPool6p38_pool38Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0137 : BasePool := (.leaf ⟨((4823, -6136, 2720), (6664,
    4777, -1040),
    (-800, 2800, 7735)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0138 : BasePool := (.leaf ⟨((6433, 844, -5120), (-2156,
    -6983, -3860), (-4720,
    4340, -5215)), 1, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0139 : BasePool := (.node gPool6p38_pool38Part0137
    gPool6p38_pool38Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0140 : BasePool := (.node gPool6p38_pool38Part0136
    gPool6p38_pool38Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0141 : BasePool := (.node gPool6p38_pool38Part0133
    gPool6p38_pool38Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0142 : BasePool := (.leaf ⟨((1721, -7972, 1340), (3620,
    1985, 7160), (-7228, -904, 3905)), 1, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0143 : BasePool := (.leaf ⟨((505, 8140, -1340), (-7732,
    -1,
    -2920), (-2876, 1432, 7615)), 1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0144 : BasePool := (.node gPool6p38_pool38Part0142
    gPool6p38_pool38Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0145 : BasePool := (.leaf ⟨((-641, 8212, -680), (4780,
    -185,
    -6740), (-6712, -916, -4735)), 1, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0146 : BasePool := (.leaf ⟨((-6215, -4820, -2540),
    (-4652,
    2689,
    6280), (-2836, 6152, -4735)), 1, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0147 : BasePool := (.node gPool6p38_pool38Part0145
    gPool6p38_pool38Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0148 : BasePool := (.node gPool6p38_pool38Part0144
    gPool6p38_pool38Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0149 : BasePool := (.leaf ⟨((-3415, -2320, 7160),
    (-7312, -841, -3760), (1784, -7888, -1705)), 1, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0150 : BasePool := (.leaf ⟨((4487, 116, -6940), (4916,
    -5887, 3080), (-4900, -5800, -3265)), 1, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0151 : BasePool := (.node gPool6p38_pool38Part0149
    gPool6p38_pool38Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0152 : BasePool := (.leaf ⟨((-4865, -1160, 6580),
    (-3896, 7105, -1628), (-5428, -4060, -4729)), 1, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0153 : BasePool := (.leaf ⟨((3625, -4640, 5800),
    (-5216, -6185, -1688), (5288, -2920, -5641)), 1, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0154 : BasePool := (.node gPool6p38_pool38Part0152
    gPool6p38_pool38Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0155 : BasePool := (.node gPool6p38_pool38Part0151
    gPool6p38_pool38Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0156 : BasePool := (.node gPool6p38_pool38Part0148
    gPool6p38_pool38Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0157 : BasePool := (.node gPool6p38_pool38Part0141
    gPool6p38_pool38Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0158 : BasePool := (.leaf ⟨((-1247, -6380, 5104), (-8140,
    1415, -220), (-704, -5060, -6497)), 1, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0159 : BasePool := (.leaf ⟨((-4255, -4960, 5060), (-6896,
    4255, -1628), (-1628, -5060, -6329)), 1, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0160 : BasePool := (.node gPool6p38_pool38Part0158
    gPool6p38_pool38Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0161 : BasePool := (.leaf ⟨((1609, -8000, 1312), (4288,
    1975, 6784), (-6880, -640, 4535)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0162 : BasePool := (.leaf ⟨((-5663, -6020, 16), (220,
    -185,
    8260), (-6016, 5660, 287)), 1, 2, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0163 : BasePool := (.node gPool6p38_pool38Part0161
    gPool6p38_pool38Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0164 : BasePool := (.node gPool6p38_pool38Part0160
    gPool6p38_pool38Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0165 : BasePool := (.leaf ⟨((4151, 4400, -5632), (1232,
    5975, 5576), (7040, -3640, 2345)), 1, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0166 : BasePool := (.leaf ⟨((-3199, -6100, 4568), (-3668,
    5575, 4876), (-6680, -140, -4865)), 1, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0167 : BasePool := (.node gPool6p38_pool38Part0165
    gPool6p38_pool38Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0168 : BasePool := (.leaf ⟨((7265, 80, -3940), (-1312,
    7841,
    -2260), (3716, 2612, 6905)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0169 : BasePool := (.leaf ⟨((-7127, -4064, 1000), (-736,
    -727, -8200), (4120, -7160, 265)), 1, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0170 : BasePool := (.node gPool6p38_pool38Part0168
    gPool6p38_pool38Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0171 : BasePool := (.node gPool6p38_pool38Part0167
    gPool6p38_pool38Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0172 : BasePool := (.node gPool6p38_pool38Part0164
    gPool6p38_pool38Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0173 : BasePool := (.leaf ⟨((8057, 1124, 1460), (476,
    5057,
    -6520), (-1780, 6440, 4865)), 1,
    4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0174 : BasePool := (.leaf ⟨((6623, 4736, -1420), (-1264,
    -673, -8140), (-4780, 6740, 185)), 1, 4, 12,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0175 : BasePool := (.node gPool6p38_pool38Part0173
    gPool6p38_pool38Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0176 : BasePool := (.leaf ⟨((-6647, -4904, 280), (4504,
    -5897, 3640), (-1960, 3080, 7415)), 1, 4, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0177 : BasePool := (.leaf ⟨((5953, 3196, -4760), (3196,
    3847, 6580), (4760, -6580, 1535)), 1, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0178 : BasePool := (.node gPool6p38_pool38Part0176
    gPool6p38_pool38Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0179 : BasePool := (.node gPool6p38_pool38Part0175
    gPool6p38_pool38Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0180 : BasePool := (.leaf ⟨((6185, 4760, 2720), (-4760,
    6697, -896), (-2720, -896, 7753)), 1, 6, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0181 : BasePool := (.leaf ⟨((2465, -2668, 7424), (1420,
    7801, 2332), (-7760, 580, 2785)), 1, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0182 : BasePool := (.node gPool6p38_pool38Part0180
    gPool6p38_pool38Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0183 : BasePool := (.leaf ⟨((-4985, 5932, -2876), (-6380,
    -5249, 232), (-1660, 2360, 7745)), 1, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0184 : BasePool := (.leaf ⟨((7585, 1420, -2960), (-2540,
    -2183, -7556), (-2080, 7844, -1567)), 1, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0185 : BasePool := (.node gPool6p38_pool38Part0183
    gPool6p38_pool38Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0186 : BasePool := (.node gPool6p38_pool38Part0182
    gPool6p38_pool38Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0187 : BasePool := (.node gPool6p38_pool38Part0179
    gPool6p38_pool38Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0188 : BasePool := (.node gPool6p38_pool38Part0172
    gPool6p38_pool38Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0189 : BasePool := (.node gPool6p38_pool38Part0157
    gPool6p38_pool38Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0190 : BasePool := (.leaf ⟨((2335, 976, -7868), (-7840,
    1505, -2140), (1180,
    8068, 1351)), 1, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0191 : BasePool := (.leaf ⟨((2465, -7060, -3520), (7540,
    3193, -1124), (2320, -2876,
    7393)), 1, 6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0192 : BasePool := (.node gPool6p38_pool38Part0190
    gPool6p38_pool38Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0193 : BasePool := (.leaf ⟨((6985, 3760, 2320), (4400,
    -6313, -3016), (400, 3784,
    -7337)), 1, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0194 : BasePool := (.leaf ⟨((2465, 4640, 6380), (-1040,
    6817, -4556), (-7820, 556, 2617)),
    1, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0195 : BasePool := (.node gPool6p38_pool38Part0193
    gPool6p38_pool38Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0196 : BasePool := (.node gPool6p38_pool38Part0192
    gPool6p38_pool38Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0197 : BasePool := (.leaf ⟨((2615, -6880, -3760), (-4640,
    -4553, 5104), (-6320,
    496, -5303)), 1, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0198 : BasePool := (.leaf ⟨((1705, 7984, 1288), (-6160,
    2135, -5080), (-5240, 88,
    6391)), 1, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0199 : BasePool := (.node gPool6p38_pool38Part0197
    gPool6p38_pool38Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0200 : BasePool := (.leaf ⟨((5575, 4876, -3668), (-140,
    -4865, -6680), (-6100,
    4568, -3199)), 1, 6, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0201 : BasePool := (.leaf ⟨((-2465, -116, 7888), (3860,
    -7225, 1100), (6880, 4012,
    2209)), 1, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0202 : BasePool := (.node gPool6p38_pool38Part0200
    gPool6p38_pool38Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0203 : BasePool := (.node gPool6p38_pool38Part0199
    gPool6p38_pool38Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0204 : BasePool := (.node gPool6p38_pool38Part0196
    gPool6p38_pool38Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0205 : BasePool := (.leaf ⟨((2687, 2516, -7400), (2516,
    -7687,
    -1700), (-7400, -1700, -3265)), 2, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0206 : BasePool := (.leaf ⟨((-5063, -5684, -3220),
    (-5516,
    1537,
    5960), (-3500, 5800, -4735)), 2, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0207 : BasePool := (.node gPool6p38_pool38Part0205
    gPool6p38_pool38Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0208 : BasePool := (.leaf ⟨((-3335, 7420, 1460), (-4988,
    -959,
    -6520), (-5684, -3512, 4865)), 2, 1, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0209 : BasePool := (.leaf ⟨((5033, 5744, 3160), (-6256,
    3017, 4480),
    (1960, -5120, 6185)), 2, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0210 : BasePool := (.node gPool6p38_pool38Part0208
    gPool6p38_pool38Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0211 : BasePool := (.node gPool6p38_pool38Part0207
    gPool6p38_pool38Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0212 : BasePool := (.leaf ⟨((1337, -4084, 7060), (1484,
    -6913, -4280), (8020, 1960, -385)), 2, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0213 : BasePool := (.leaf ⟨((-71, 7900, -2428), (-7972,
    575,
    2104), (2180, 2360, 7615)), 2, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0214 : BasePool := (.node gPool6p38_pool38Part0212
    gPool6p38_pool38Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0215 : BasePool := (.leaf ⟨((5897, 3080, -4904), (3640,
    -7415,
    -280), (-4504, -1960, -6647)), 2, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0216 : BasePool := (.leaf ⟨((4183, 7120, 344), (3760,
    -1865,
    -7120), (-6056, 3760, -4183)), 2, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0217 : BasePool := (.node gPool6p38_pool38Part0215
    gPool6p38_pool38Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0218 : BasePool := (.node gPool6p38_pool38Part0214
    gPool6p38_pool38Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0219 : BasePool := (.node gPool6p38_pool38Part0211
    gPool6p38_pool38Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0220 : BasePool := (.node gPool6p38_pool38Part0204
    gPool6p38_pool38Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0221 : BasePool := (.leaf ⟨((3905,
    5240, -5060), (-3224, -3905, -6532), (-6532, 5060, 199)), 2, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0222 : BasePool := (.leaf ⟨((343, 8200,
    -976), (-1160, 1015, 8120), (8176, -200, 1193)), 2, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0223 : BasePool := (.node gPool6p38_pool38Part0221
    gPool6p38_pool38Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0224 : BasePool := (.leaf ⟨((4927, -5660,
    3464), (6500, 4985, -1100), (-1336, 3380, 7423)), 2, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0225 : BasePool := (.leaf ⟨((-991, -2260, 7888),
    (7412, -3655, -116), (3520, 7060, 2465)), 2, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0226 : BasePool := (.node gPool6p38_pool38Part0224
    gPool6p38_pool38Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0227 : BasePool := (.node gPool6p38_pool38Part0223
    gPool6p38_pool38Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0228 : BasePool := (.leaf ⟨((-2057, -680,
    7976), (-4840, 6665, -680), (-6376, -4840, -2057)), 2, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0229 : BasePool := (.leaf ⟨((2951, -6100,
    4732), (2132, -4225, -6776), (7420, 3640, 65)), 2, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0230 : BasePool := (.node gPool6p38_pool38Part0228
    gPool6p38_pool38Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0231 : BasePool := (.leaf ⟨((4553, -6880,
    496), (4640, 2615, -6320), (5104, 3760, 5303)), 2, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0232 : BasePool := (.leaf ⟨((223, -4640, 6836),
    (7760, 2465, 1420), (-2836, 6380, 4423)), 2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0233 : BasePool := (.node gPool6p38_pool38Part0231
    gPool6p38_pool38Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0234 : BasePool := (.node gPool6p38_pool38Part0230
    gPool6p38_pool38Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0235 : BasePool := (.node gPool6p38_pool38Part0227
    gPool6p38_pool38Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0236 : BasePool := (.leaf ⟨((-2615, 3760, -6880), (-6224,
    3415, 4232), (4768, 6520, 1751)), 2, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0237 : BasePool := (.leaf ⟨((-3487, 2960, -6884), (-4640,
    -6815, -580), (-5884, 3620, 4537)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0238 : BasePool := (.node gPool6p38_pool38Part0236
    gPool6p38_pool38Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0239 : BasePool := (.leaf ⟨((-4777, -2800, 6136), (1040,
    -7735, -2720), (6664, -800, 4823)), 2, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0240 : BasePool := (.leaf ⟨((-2825, -2360, 7400), (3464,
    6665, 3448), (-6952, 4280, -1289)), 2, 3, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0241 : BasePool := (.node gPool6p38_pool38Part0239
    gPool6p38_pool38Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0242 : BasePool := (.node gPool6p38_pool38Part0238
    gPool6p38_pool38Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0243 : BasePool := (.leaf ⟨((-7511, -2552, -2320), (3080,
    -7465, -1760), (-1552, -2464, 7735)), 2,
    4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0244 : BasePool := (.leaf ⟨((319, -6692, -4840), (4060,
    4345, -5740), (7192, -2156, 3455)), 2, 4, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0245 : BasePool := (.node gPool6p38_pool38Part0243
    gPool6p38_pool38Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0246 : BasePool := (.leaf ⟨((7175, 3500, 2140), (2348,
    -7039, 3640), (3364, -2552, -7105)), 2, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0247 : BasePool := (.leaf ⟨((1537, 7384, 3380), (3016,
    -3713, 6740), (7540, -20, -3385)), 2, 4, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0248 : BasePool := (.node gPool6p38_pool38Part0246
    gPool6p38_pool38Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0249 : BasePool := (.node gPool6p38_pool38Part0245
    gPool6p38_pool38Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0250 : BasePool := (.node gPool6p38_pool38Part0242
    gPool6p38_pool38Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0251 : BasePool := (.node gPool6p38_pool38Part0235
    gPool6p38_pool38Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0252 : BasePool := (.node gPool6p38_pool38Part0220
    gPool6p38_pool38Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0253 : BasePool := (.node gPool6p38_pool38Part0189
    gPool6p38_pool38Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0254 : BasePool := (.node gPool6p38_pool38Part0126
    gPool6p38_pool38Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0255 : BasePool := (.leaf ⟨((5047, 6304, 1760),
    (-6496, 4553, 2320), (800, -2800, 7735)), 2, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0256 : BasePool := (.leaf ⟨((-6185, -2720, 4760), (3808,
    3031, 6680), (-3944, 7192, -1015)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0257 : BasePool := (.node gPool6p38_pool38Part0255
    gPool6p38_pool38Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0258 : BasePool := (.leaf ⟨((2593, 2176, -7540),
    (-6224, 5407, -580), (4780, 5860, 3335)), 2, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0259 : BasePool := (.leaf ⟨((3041, -5488, 5380), (-7360,
    -3745, 340), (2212, -4916, -6265)), 2, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0260 : BasePool := (.node gPool6p38_pool38Part0258
    gPool6p38_pool38Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0261 : BasePool := (.node gPool6p38_pool38Part0257
    gPool6p38_pool38Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0262 : BasePool := (.leaf ⟨((-833, 3544,
    -7420), (6856, 4417, 1340), (4540, -6020, -3385)), 2, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0263 : BasePool := (.leaf ⟨((-4823, 6664, 800),
    (6136, 4777, -2800), (-2720, -1040, -7735)), 2, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0264 : BasePool := (.node gPool6p38_pool38Part0262
    gPool6p38_pool38Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0265 : BasePool := (.leaf ⟨((6049, 2668,
    -4960), (5620, -3335, 5060), (-368, -7076, -4255)), 2, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0266 : BasePool := (.leaf ⟨((3385, -3380,
    6740), (-2092, -7519, -2720), (7244, -592, -3935)), 2, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0267 : BasePool := (.node gPool6p38_pool38Part0265
    gPool6p38_pool38Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0268 : BasePool := (.node gPool6p38_pool38Part0264
    gPool6p38_pool38Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0269 : BasePool := (.node gPool6p38_pool38Part0261
    gPool6p38_pool38Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0270 : BasePool := (.leaf ⟨((-2785, -7780, 160), (580,
    -377,
    -8236), (7760, -2764, 673)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0271 : BasePool := (.leaf ⟨((7295, 1172, -3704), (3860,
    -3079, 6628), (-440, -7580, -3265)), 2, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0272 : BasePool := (.node gPool6p38_pool38Part0270
    gPool6p38_pool38Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0273 : BasePool := (.leaf ⟨((-8135, -1460, 20), (1420,
    -7937, -1816), (340, -1784, 8063)), 2, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0274 : BasePool := (.leaf ⟨((3335,
    -7420, -1460), (4060, 3103, -6496), (6380, 1904, 4897)), 2, 5, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0275 : BasePool := (.node gPool6p38_pool38Part0273
    gPool6p38_pool38Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0276 : BasePool := (.node gPool6p38_pool38Part0272
    gPool6p38_pool38Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0277 : BasePool := (.leaf ⟨((1015, 8200, 200), (-1160,
    343,
    -8176), (-8120, 976, 1193)), 2, 5, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0278 : BasePool := (.leaf ⟨((6985,
    3760, -2320), (4400, -6313, 3016), (-400, -3784, -7337)), 2, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0279 : BasePool := (.node gPool6p38_pool38Part0277
    gPool6p38_pool38Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0280 : BasePool := (.leaf ⟨((2615,
    -6880, 3760), (-4640, -4553, -5104), (6320, -496, -5303)), 2, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0281 : BasePool := (.leaf ⟨((1025, 5912,
    -5684), (-8200, 641, -812), (-140, 5740, 5945)), 2, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0282 : BasePool := (.node gPool6p38_pool38Part0280
    gPool6p38_pool38Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0283 : BasePool := (.node gPool6p38_pool38Part0279
    gPool6p38_pool38Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0284 : BasePool := (.node gPool6p38_pool38Part0276
    gPool6p38_pool38Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0285 : BasePool := (.node gPool6p38_pool38Part0269
    gPool6p38_pool38Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0286 : BasePool := (.leaf ⟨((2785, 3520, -6940), (-7120,
    4127, -764), (3140, 6236, 4423)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0287 : BasePool := (.leaf ⟨((5975, 5552, 1336), (-5200,
    6089, -2048), (-2360, 640, 7895)), 2, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0288 : BasePool := (.node gPool6p38_pool38Part0286
    gPool6p38_pool38Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0289 : BasePool := (.leaf ⟨((3385, -6044, 4508), (-1340,
    -5345, -6160), (7420, 1792, -3169)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0290 : BasePool := (.leaf ⟨((-3455, -6104, -4372),
    (-6440,
    -65, 5180), (-3860, 5572, -4729)), 2, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0291 : BasePool := (.node gPool6p38_pool38Part0289
    gPool6p38_pool38Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0292 : BasePool := (.node gPool6p38_pool38Part0288
    gPool6p38_pool38Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0293 : BasePool := (.leaf ⟨((-2015, -4400, -6700),
    (-8000,
    673, 1964), (-500, 6964, -4423)), 2, 5, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0294 : BasePool := (.leaf ⟨((-2335, 7196, 3328), (3140,
    4025, -6500), (-7280, -572, -3871)), 2, 5, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0295 : BasePool := (.node gPool6p38_pool38Part0293
    gPool6p38_pool38Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0296 : BasePool := (.leaf ⟨((-3415, 7472, 904), (7120,
    3529,
    -2272), (-2440, -160, -7895)), 2, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0297 : BasePool := (.leaf ⟨((-6905, -2612, 3716), (-2260,
    7841, 1312), (-3940, 80, -7265)), 2, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0298 : BasePool := (.node gPool6p38_pool38Part0296
    gPool6p38_pool38Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0299 : BasePool := (.node gPool6p38_pool38Part0295
    gPool6p38_pool38Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0300 : BasePool := (.node gPool6p38_pool38Part0292
    gPool6p38_pool38Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0301 : BasePool := (.leaf ⟨((-1735, 3380, -7340), (5300,
    6143, 1576), (6100, -4376, -3457)),
    2, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0302 : BasePool := (.leaf ⟨((5215, 3316, -5488), (3860,
    4025, 6100), (5120, -6412, 991)), 2, 6, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0303 : BasePool := (.node gPool6p38_pool38Part0301
    gPool6p38_pool38Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0304 : BasePool := (.leaf ⟨((1985, 6236, -5048), (-5860,
    -2425, -5300), (-5480, 4852, 3839)), 2, 6,
    15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0305 : BasePool := (.leaf ⟨((-2465, 7888, 116), (-6880,
    -2209, 4012), (3860, 1100, 7225)), 2, 6, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0306 : BasePool := (.node gPool6p38_pool38Part0304
    gPool6p38_pool38Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0307 : BasePool := (.node gPool6p38_pool38Part0303
    gPool6p38_pool38Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0308 : BasePool := (.leaf ⟨((-185, 7540, 3380), (-7540,
    -1537, 3016), (3380, -3016, 6913)),
    2, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0309 : BasePool := (.leaf ⟨((2807, 5176, -5800), (3976,
    4343, 5800), (6680, -4760, -1015)), 3, 1,
    5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0310 : BasePool := (.node gPool6p38_pool38Part0308
    gPool6p38_pool38Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0311 : BasePool := (.leaf ⟨((-6815, -2320, 4060), (-32,
    7199, 4060), (-4676, 3332, -5945)), 3, 1,
    6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0312 : BasePool := (.leaf ⟨((-3031, 7192, 2720), (-6680,
    -1015, -4760), (-3808, -3944, 6185)), 3, 1, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0313 : BasePool := (.node gPool6p38_pool38Part0311
    gPool6p38_pool38Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0314 : BasePool := (.node gPool6p38_pool38Part0310
    gPool6p38_pool38Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0315 : BasePool := (.node gPool6p38_pool38Part0307
    gPool6p38_pool38Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0316 : BasePool := (.node gPool6p38_pool38Part0300
    gPool6p38_pool38Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0317 : BasePool := (.node gPool6p38_pool38Part0285
    gPool6p38_pool38Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0318 : BasePool := (.leaf ⟨((1721, 7228, 3620), (-1340,
    3905, -7160),
    (-7972, 904, 1985)), 3, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0319 : BasePool := (.leaf ⟨((-3233, 5456, -5300), (-4544,
    3233, 6100), (6100,
    5300, 1735)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0320 : BasePool := (.node gPool6p38_pool38Part0318
    gPool6p38_pool38Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0321 : BasePool := (.leaf ⟨((-6847, -3896, -2500), (904,
    -5503, 6100), (-4540,
    4780, 4985)), 3, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0322 : BasePool := (.leaf ⟨((7337, -584, -3760), (3016,
    -4087, 6520), (-2320, -7160,
    -3415)), 3, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0323 : BasePool := (.node gPool6p38_pool38Part0321
    gPool6p38_pool38Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0324 : BasePool := (.node gPool6p38_pool38Part0320
    gPool6p38_pool38Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0325 : BasePool := (.leaf ⟨((6689, 4852, -160), (4780,
    -6535, 1660),
    (848, -1436, -8095)), 3, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0326 : BasePool := (.leaf ⟨((-6215, -1420, 5260), (3788,
    4609, 5720),
    (-3916, 6712, -2815)), 3, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0327 : BasePool := (.node gPool6p38_pool38Part0325
    gPool6p38_pool38Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0328 : BasePool := (.leaf ⟨((3361, 3380, -6752), (-6548,
    4985,
    -764), (3760, 5660, 4705)), 3, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0329 : BasePool := (.leaf ⟨((-7415, -3640, 280), (-2744,
    5975, 5008),
    (-2408, 4400, -6569)), 3, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0330 : BasePool := (.node gPool6p38_pool38Part0328
    gPool6p38_pool38Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0331 : BasePool := (.node gPool6p38_pool38Part0327
    gPool6p38_pool38Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0332 : BasePool := (.node gPool6p38_pool38Part0324
    gPool6p38_pool38Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0333 : BasePool := (.leaf ⟨((-2687, 7400, -2516),
    (-7400, -3265, -1700), (-2516, 1700, 7687)), 3, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0334 : BasePool := (.leaf ⟨((-4729, 6700, 1028),
    (-6572, -4225, -2696), (-1660, -2360, 7745)), 3, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0335 : BasePool := (.node gPool6p38_pool38Part0333
    gPool6p38_pool38Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0336 : BasePool := (.leaf ⟨((7199, 4060, 32),
    (-3332, 5945, -4676), (-2320, 4060, 6815)), 3, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0337 : BasePool := (.leaf ⟨((2975, 7360, 2300), (-2576,
    -1375, 7732), (7268, -3500, 1799)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0338 : BasePool := (.node gPool6p38_pool38Part0336
    gPool6p38_pool38Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0339 : BasePool := (.node gPool6p38_pool38Part0335
    gPool6p38_pool38Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0340 : BasePool := (.leaf ⟨((2615, 7840, 80),
    (7136, -2345, -3448), (-3248, 1160, -7511)), 3, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0341 : BasePool := (.leaf ⟨((3455, -6440, 3860),
    (6104, -65, -5572), (4372, 5180, 4729)), 3, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0342 : BasePool := (.node gPool6p38_pool38Part0340
    gPool6p38_pool38Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0343 : BasePool := (.leaf ⟨((4577, 6880, 164),
    (3760, -2335, -6980), (-5764, 3940, -4423)), 3, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0344 : BasePool := (.leaf ⟨((2465, -4640, 6380),
    (3536, 6625, 3452), (-7052, 1700, 3961)), 3, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0345 : BasePool := (.node gPool6p38_pool38Part0343
    gPool6p38_pool38Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0346 : BasePool := (.node gPool6p38_pool38Part0342
    gPool6p38_pool38Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0347 : BasePool := (.node gPool6p38_pool38Part0339
    gPool6p38_pool38Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0348 : BasePool := (.node gPool6p38_pool38Part0332
    gPool6p38_pool38Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0349 : BasePool := (.leaf ⟨((185, -8060, 1820), (-4004,
    1505, 7072), (-7228, -1040, -3871)), 3, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0350 : BasePool := (.leaf ⟨((-4105, -7160, 440), (1336,
    -265, 8152), (-7048, 4120, 1289)), 3, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0351 : BasePool := (.node gPool6p38_pool38Part0349
    gPool6p38_pool38Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0352 : BasePool := (.leaf ⟨((-7127, -3520, -2264), (640,
    -5335, 6280), (-4136, 5240, 4873)), 3, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0353 : BasePool := (.leaf ⟨((1601, -6020, 5432), (-7868,
    185, 2524), (-1960, -5660, -5695)), 3, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0354 : BasePool := (.node gPool6p38_pool38Part0352
    gPool6p38_pool38Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0355 : BasePool := (.node gPool6p38_pool38Part0351
    gPool6p38_pool38Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0356 : BasePool := (.leaf ⟨((-4295, 140, 7060), (-2324,
    7775, -1568), (-6668, -2800, -4001)), 3, 3, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0357 : BasePool := (.leaf ⟨((479, -8240, 428), (-8128,
    -545,
    -1396), (1420, -340, -8135)), 3, 3, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0358 : BasePool := (.node gPool6p38_pool38Part0356
    gPool6p38_pool38Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0359 : BasePool := (.leaf ⟨((-2335, -3140, 7280), (7196,
    -4025, 572), (3328, 6500, 3871)), 3, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0360 : BasePool := (.leaf ⟨((-2759, -6388, -4460), (7340,
    -545, -3760), (2612, -5216, 5855)), 3, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0361 : BasePool := (.node gPool6p38_pool38Part0359
    gPool6p38_pool38Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0362 : BasePool := (.node gPool6p38_pool38Part0358
    gPool6p38_pool38Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0363 : BasePool := (.node gPool6p38_pool38Part0355
    gPool6p38_pool38Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0364 : BasePool := (.leaf ⟨((-5953, -2696, 5060), (5704,
    -2047, 5620), (-580, 7540, 3335)),
    3, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0365 : BasePool := (.leaf ⟨((-991, 7888, -2260), (-3520,
    -2465, -7060), (-7412, 116, 3655)), 3, 4,
    8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0366 : BasePool := (.node gPool6p38_pool38Part0364
    gPool6p38_pool38Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0367 : BasePool := (.leaf ⟨((4423, 6236, -3140), (764,
    -4127, -7120), (-6940, 3520, -2785)), 3, 4,
    8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0368 : BasePool := (.leaf ⟨((-4897, 6496, 1460), (1904,
    3103, -7420), (-6380, -4060, -3335)), 3, 4, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0369 : BasePool := (.node gPool6p38_pool38Part0367
    gPool6p38_pool38Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0370 : BasePool := (.node gPool6p38_pool38Part0366
    gPool6p38_pool38Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0371 : BasePool := (.leaf ⟨((1985, 3556, -7192), (4060,
    5945, 4060), (6920, -4508, -319)), 3,
    5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0372 : BasePool := (.leaf ⟨((575, -1208, 8156), (8200,
    -769,
    -692), (860, 8140, 1145)), 3, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0373 : BasePool := (.node gPool6p38_pool38Part0371
    gPool6p38_pool38Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0374 : BasePool := (.leaf ⟨((4985, 4540, -4780), (2500,
    -6847, -3896), (-6100, 904, -5503)), 3, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0375 : BasePool := (.leaf ⟨((2495, -7496, -2428), (-6040,
    -3455, 4460), (-5060, 428, -6521)), 3, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0376 : BasePool := (.node gPool6p38_pool38Part0374
    gPool6p38_pool38Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0377 : BasePool := (.node gPool6p38_pool38Part0373
    gPool6p38_pool38Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0378 : BasePool := (.node gPool6p38_pool38Part0370
    gPool6p38_pool38Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0379 : BasePool := (.node gPool6p38_pool38Part0363
    gPool6p38_pool38Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0380 : BasePool := (.node gPool6p38_pool38Part0348
    gPool6p38_pool38Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0381 : BasePool := (.node gPool6p38_pool38Part0317
    gPool6p38_pool38Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0382 : BasePool := (.leaf ⟨((55, -6976, 4432), (-7360,
    1975,
    3200),
    (-3760, -3968, -6199)), 3, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0383 : BasePool := (.leaf ⟨((265, -8200, 1000), (-5960,
    503,
    5704), (-5720,
    -904, -5897)), 3, 5, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0384 : BasePool := (.node gPool6p38_pool38Part0382
    gPool6p38_pool38Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0385 : BasePool := (.leaf ⟨((575, -4232, 7076), (5800,
    5249,
    2668), (-5860,
    4780, 3335)), 3, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0386 : BasePool := (.leaf ⟨((-385, -812, 8216), (6380,
    5191,
    812), (-5240, 6380,
    385)), 3, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0387 : BasePool := (.node gPool6p38_pool38Part0385
    gPool6p38_pool38Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0388 : BasePool := (.node gPool6p38_pool38Part0384
    gPool6p38_pool38Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0389 : BasePool := (.leaf ⟨((2015, -7820, 1760), (6700,
    647,
    -4796), (4400,
    2596, 6497)), 3, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0390 : BasePool := (.leaf ⟨((4865, 2440, -6220), (5080,
    3647, 5404), (4340, -7004,
    647)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0391 : BasePool := (.node gPool6p38_pool38Part0389
    gPool6p38_pool38Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0392 : BasePool := (.leaf ⟨((-2785, -6320, -4540),
    (-5120,
    -2143, 6124), (-5860,
    4876, -3193)), 3, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0393 : BasePool := (.leaf ⟨((65, -6776, -4732), (-3640,
    4225, -6100), (7420, 2132,
    -2951)), 3, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0394 : BasePool := (.node gPool6p38_pool38Part0392
    gPool6p38_pool38Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0395 : BasePool := (.node gPool6p38_pool38Part0391
    gPool6p38_pool38Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0396 : BasePool := (.node gPool6p38_pool38Part0388
    gPool6p38_pool38Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0397 : BasePool := (.leaf ⟨((-3335, 580, 7540), (-4060,
    6815,
    -2320), (-6380, -4640, -2465)), 1, 0, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0398 : BasePool := (.leaf ⟨((2755, -5510, 5510), (7790,
    1805,
    -2090), (190, 5890, 5795)), 2, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0399 : BasePool := (.node gPool6p38_pool38Part0397
    gPool6p38_pool38Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0400 : BasePool := (.leaf ⟨((1235, 6650, -4750), (-4750,
    -3325,
    -5890), (-6650, 3610, 3325)), 1, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0401 : BasePool := (.leaf ⟨((-7105, 1160, -4060), (2552,
    7511,
    -2320), (3364, -3248, -6815)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0402 : BasePool := (.node gPool6p38_pool38Part0400
    gPool6p38_pool38Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0403 : BasePool := (.node gPool6p38_pool38Part0399
    gPool6p38_pool38Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0404 : BasePool := (.leaf ⟨((-969, 0, 8208), (0,
    8265, 0), (-8208, 0, -969)), 0, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0405 : BasePool := (.leaf ⟨((6815, 3248, -3364), (2320,
    -7511, -2552),
    (-4060, 1160, -7105)), 1, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0406 : BasePool := (.node gPool6p38_pool38Part0404
    gPool6p38_pool38Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0407 : BasePool := (.leaf ⟨((-2465, 2320, 7540), (2320,
    -7337,
    3016), (7540, 3016, 1537)), 1, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0408 : BasePool := (.leaf ⟨((-7105, -4060, 1160), (-3364,
    6815, 3248),
    (-2552, 2320, -7511)), 1, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0409 : BasePool := (.node gPool6p38_pool38Part0407
    gPool6p38_pool38Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0410 : BasePool := (.node gPool6p38_pool38Part0406
    gPool6p38_pool38Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0411 : BasePool := (.node gPool6p38_pool38Part0403
    gPool6p38_pool38Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0412 : BasePool := (.node gPool6p38_pool38Part0396
    gPool6p38_pool38Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0413 : BasePool := (.leaf ⟨((4031, -580,
    -7192), (-4292, -6815, -1856), (-5800, 4640, -3625)), 1, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0414 : BasePool := (.leaf ⟨((-6973, 2470,
    3686), (2090, 7885, -1330), (-3914, -190, -7277)), 3, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0415 : BasePool := (.node gPool6p38_pool38Part0413
    gPool6p38_pool38Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0416 : BasePool := (.leaf ⟨((-4365,
    6930, -1110), (630, -915, -8190), (-6990, -4410, -45)), 0, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0417 : BasePool := (.leaf ⟨((-1985, 1960,
    7780), (-5480, -6185, 160), (5860, -5120, 2785)), 1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0418 : BasePool := (.node gPool6p38_pool38Part0416
    gPool6p38_pool38Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0419 : BasePool := (.node gPool6p38_pool38Part0415
    gPool6p38_pool38Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0420 : BasePool := (.leaf ⟨((-6535, 4820, -1540), (5060,
    6215, -2020), (-20, -2540, -7865)), 1, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0421 : BasePool := (.leaf ⟨((1735, -3380, -7340), (8060,
    185, 1820), (-580, -7540, 3335)), 1, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0422 : BasePool := (.node gPool6p38_pool38Part0420
    gPool6p38_pool38Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0423 : BasePool := (.leaf ⟨((-3335, 7540, 580), (7420,
    3385,
    -1340), (-1460, -20, -8135)), 1, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0424 : BasePool := (.leaf ⟨((-6335, 5080, 1540), (1160,
    -1015, 8120), (5180, 6440, 65)), 1, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0425 : BasePool := (.node gPool6p38_pool38Part0423
    gPool6p38_pool38Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0426 : BasePool := (.node gPool6p38_pool38Part0422
    gPool6p38_pool38Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0427 : BasePool := (.node gPool6p38_pool38Part0419
    gPool6p38_pool38Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0428 : BasePool := (.leaf ⟨((-2815, 1420, 7640), (-7540,
    -2465, -2320), (1880, -7760, 2135)), 3, 0, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0429 : BasePool := (.leaf ⟨((-1677, 3114, -7470), (4410,
    -6045, -3510), (-6786, -4698, -435)), 0, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0430 : BasePool := (.node gPool6p38_pool38Part0428
    gPool6p38_pool38Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0431 : BasePool := (.leaf ⟨((-3335, -1460, 7420), (-580,
    8135, 1340), (-7540, 20, -3385)), 1, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0432 : BasePool := (.leaf ⟨((-2615, 1120, -7760), (4640,
    6815, -580), (6320, -4540, -2785)), 1, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0433 : BasePool := (.node gPool6p38_pool38Part0431
    gPool6p38_pool38Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0434 : BasePool := (.node gPool6p38_pool38Part0430
    gPool6p38_pool38Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0435 : BasePool := (.leaf ⟨((-1505, 4060, -7040), (-2140,
    -7105, -3640), (-7840, 1160, 2345)), 1,
    0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0436 : BasePool := (.leaf ⟨((3455, -2260, -7160), (-3860,
    -7295, 440), (-6440, 3160, -4105)), 2, 0, 6,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0437 : BasePool := (.node gPool6p38_pool38Part0435
    gPool6p38_pool38Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0438 : BasePool := (.leaf ⟨((-65, 280, -8260), (-3640,
    7415,
    280), (7420, 3640, 65)), 2, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0439 : BasePool := (.leaf ⟨((-3555, 2610, -6990), (-5646,
    -6003, 630), (-4878, 5046, 4365)), 0, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0440 : BasePool := (.node gPool6p38_pool38Part0438
    gPool6p38_pool38Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0441 : BasePool := (.node gPool6p38_pool38Part0437
    gPool6p38_pool38Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0442 : BasePool := (.node gPool6p38_pool38Part0434
    gPool6p38_pool38Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0443 : BasePool := (.node gPool6p38_pool38Part0427
    gPool6p38_pool38Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0444 : BasePool := (.node gPool6p38_pool38Part0412
    gPool6p38_pool38Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0445 : BasePool := (.leaf ⟨((-2205, -4590, 6510), (6942,
    2205, 3906), (-3906,
    6510, 3267)), 0, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0446 : BasePool := (.leaf ⟨((3555, -6990, 2610), (-6786,
    -1827, 4350), (-3102, -4014,
    -6525)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0447 : BasePool := (.node gPool6p38_pool38Part0445
    gPool6p38_pool38Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0448 : BasePool := (.leaf ⟨((-2547, 7746, -1350), (-6030,
    -2835, -4890), (-5046,
    -522, 6525)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0449 : BasePool := (.leaf ⟨((-6045, 162, 5634), (1890,
    -7725, 2250), (5310, 2934,
    5613)), 0, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0450 : BasePool := (.node gPool6p38_pool38Part0448
    gPool6p38_pool38Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0451 : BasePool := (.node gPool6p38_pool38Part0447
    gPool6p38_pool38Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0452 : BasePool := (.leaf ⟨((-6435, 1386, -4998), (2730,
    7677, -1386),
    (4410, -2730, -6435)), 0, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0453 : BasePool := (.leaf ⟨((-2115, 3870, 6990), (-7830,
    435, -2610),
    (-1590, -7290, 3555)), 0, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0454 : BasePool := (.node gPool6p38_pool38Part0452
    gPool6p38_pool38Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0455 : BasePool := (.leaf ⟨((2115, -3270, -7290), (5970,
    -4365,
    3690), (-5310, -6210, 1245)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0456 : BasePool := (.leaf ⟨((-4105, 6440, -3160), (7160,
    3455,
    -2260), (-440, -3860, -7295)), 1, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0457 : BasePool := (.node gPool6p38_pool38Part0455
    gPool6p38_pool38Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0458 : BasePool := (.node gPool6p38_pool38Part0454
    gPool6p38_pool38Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0459 : BasePool := (.node gPool6p38_pool38Part0451
    gPool6p38_pool38Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0460 : BasePool := (.leaf ⟨((-7105, -4060,
    1160), (-2140, 1505, -7840), (3640, -7040, -2345)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0461 : BasePool := (.leaf ⟨((-5575, 1700,
    -5860), (6100, 1735, -5300), (140, -7900, -2425)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0462 : BasePool := (.node gPool6p38_pool38Part0460
    gPool6p38_pool38Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0463 : BasePool := (.leaf ⟨((-65, 280,
    8260), (-3640, 7415, -280), (-7420, -3640, 65)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0464 : BasePool := (.leaf ⟨((-2015, 7820, -1760),
    (-7540, -2465, -2320), (-2720, 1040, 7735)), 3, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0465 : BasePool := (.node gPool6p38_pool38Part0463
    gPool6p38_pool38Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0466 : BasePool := (.node gPool6p38_pool38Part0462
    gPool6p38_pool38Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0467 : BasePool := (.leaf ⟨((3069,
    -1758, 7470), (4158, -6381, -3210), (6450, 4950, -1485)), 0, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0468 : BasePool := (.leaf ⟨((-6003, 5046,
    -2610), (630, 4365, 6990), (5646, 4878, -3555)), 0, 1, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0469 : BasePool := (.node gPool6p38_pool38Part0467
    gPool6p38_pool38Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0470 : BasePool := (.leaf ⟨((-5565, 990,
    6030), (738, 8205, -666), (-6066, 90, -5613)), 0, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0471 : BasePool := (.leaf ⟨((3, -1350, 8154),
    (-2646, -7725, -1278), (7830, -2610, -435)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0472 : BasePool := (.node gPool6p38_pool38Part0470
    gPool6p38_pool38Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0473 : BasePool := (.node gPool6p38_pool38Part0469
    gPool6p38_pool38Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0474 : BasePool := (.node gPool6p38_pool38Part0466
    gPool6p38_pool38Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0475 : BasePool := (.node gPool6p38_pool38Part0459
    gPool6p38_pool38Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0476 : BasePool := (.leaf ⟨((6579, -1110, -4878), (3690,
    -4365, 5970), (-3378, -6930, -2979)), 0, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0477 : BasePool := (.leaf ⟨((6051, 1530, -5418), (4950,
    -5235, 4050), (-2682, -6210, -4749)), 0, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0478 : BasePool := (.node gPool6p38_pool38Part0476
    gPool6p38_pool38Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0479 : BasePool := (.leaf ⟨((-2211, 990, -7902), (-6030,
    -5565, 990), (-5202, 6030, 2211)), 0, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0480 : BasePool := (.leaf ⟨((6003, 630, 5646), (-5046,
    4365,
    4878), (-2610, -6990, 3555)), 0, 3, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0481 : BasePool := (.node gPool6p38_pool38Part0479
    gPool6p38_pool38Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0482 : BasePool := (.node gPool6p38_pool38Part0478
    gPool6p38_pool38Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0483 : BasePool := (.leaf ⟨((-1485, -90, 8130), (-5862,
    -5715, -1134), (5634, -5970, 963)), 0, 3,
    15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0484 : BasePool := (.leaf ⟨((99, -1782, -8070), (6618,
    4851,
    -990), (4950, -6450, 1485)), 0, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0485 : BasePool := (.node gPool6p38_pool38Part0483
    gPool6p38_pool38Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0486 : BasePool := (.leaf ⟨((-867, 3006, -7650), (-2610,
    -7395, -2610), (-7794, 2142, 1725)), 0, 4, 5,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0487 : BasePool := (.leaf ⟨((-1725, 7650, 2610), (126,
    -2643, 7830), (8082, 1674, 435)), 0, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0488 : BasePool := (.node gPool6p38_pool38Part0486
    gPool6p38_pool38Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0489 : BasePool := (.node gPool6p38_pool38Part0485
    gPool6p38_pool38Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0490 : BasePool := (.node gPool6p38_pool38Part0482
    gPool6p38_pool38Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0491 : BasePool := (.leaf ⟨((-5715, 1002, -5886), (3510,
    7155, -2190), (4830, -4014,
    -5373)), 0, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0492 : BasePool := (.leaf ⟨((-1485, 1914, -7902), (7830,
    -1827, -1914), (-2190, -7830,
    -1485)), 0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0493 : BasePool := (.node gPool6p38_pool38Part0491
    gPool6p38_pool38Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0494 : BasePool := (.leaf ⟨((45, 666, -8238), (-1110,
    -8163,
    -666), (-8190, 1110,
    45)), 0, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0495 : BasePool := (.leaf ⟨((-1111, 7952, -1960), (7280,
    1865, 3440), (3752, -1264, -7255)),
    1, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0496 : BasePool := (.node gPool6p38_pool38Part0494
    gPool6p38_pool38Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0497 : BasePool := (.node gPool6p38_pool38Part0493
    gPool6p38_pool38Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0498 : BasePool := (.leaf ⟨((263, -8116, -1540), (116,
    -1537, 8120), (-8260, -280,
    65)), 1, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0499 : BasePool := (.leaf ⟨((-4673, 2236, -6440), (-5764,
    2873, 5180), (3640, 7420, -65)), 1,
    1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0500 : BasePool := (.node gPool6p38_pool38Part0498
    gPool6p38_pool38Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0501 : BasePool := (.leaf ⟨((-5953, 2696, 5060), (-5704,
    -2047, -5620), (-580, -7540, 3335)),
    1, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0502 : BasePool := (.leaf ⟨((6457, -4124, 3100), (-3676,
    -193, 7400), (-3620, -7160, -1985)), 1, 1,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0503 : BasePool := (.node gPool6p38_pool38Part0501
    gPool6p38_pool38Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0504 : BasePool := (.node gPool6p38_pool38Part0500
    gPool6p38_pool38Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0505 : BasePool := (.node gPool6p38_pool38Part0497
    gPool6p38_pool38Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0506 : BasePool := (.node gPool6p38_pool38Part0490
    gPool6p38_pool38Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0507 : BasePool := (.node gPool6p38_pool38Part0475
    gPool6p38_pool38Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0508 : BasePool := (.node gPool6p38_pool38Part0444
    gPool6p38_pool38Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0509 : BasePool := (.node gPool6p38_pool38Part0381
    gPool6p38_pool38Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p38_pool38Part0510 : BasePool := (.node gPool6p38_pool38Part0254
    gPool6p38_pool38Part0509)

/-- Generated certificate root. -/
noncomputable def pool38 : BasePool := gPool6p38_pool38Part0510

theorem pool38_ok : poolValid 19 29 dirs19 dirs29 pool38 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
