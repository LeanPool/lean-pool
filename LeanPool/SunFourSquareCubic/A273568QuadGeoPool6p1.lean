/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p1 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool1` for the quad geo pool6p1 case. -/
noncomputable abbrev gPool6p1_pool1Part0000 : BasePool := (.leaf ⟨((1725, 7650, 2610), (-7794,
    867, 2610), (2142, -3006, 7395)), 0, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0001 : BasePool := (.leaf ⟨((7389, -2502, -2730), (-3702,
    -5139,
    -5310), (-90, 5970, -5715)), 0, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0002 : BasePool := (.node gPool6p1_pool1Part0000
    gPool6p1_pool1Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0003 : BasePool := (.leaf ⟨((-4365, -630, -6990), (-5046,
    6003, 2610), (4878, 5646, -3555)), 0, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0004 : BasePool := (.leaf ⟨((-6867, -1494, -4350), (3210,
    -7155, -2610), (-3294, -3858, 6525)), 0, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0005 : BasePool := (.node gPool6p1_pool1Part0003
    gPool6p1_pool1Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0006 : BasePool := (.node gPool6p1_pool1Part0002
    gPool6p1_pool1Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0007 : BasePool := (.leaf ⟨((3501, 2682,
    6990), (-4182, 7101, -630), (-6210, -3270, 4365)), 0, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0008 : BasePool := (.leaf ⟨((7155, 3210,
    -2610), (-1494, 6867, 4350), (3858, -3294, 6525)), 0, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0009 : BasePool := (.node gPool6p1_pool1Part0007
    gPool6p1_pool1Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0010 : BasePool := (.leaf ⟨((2157, 7974,
    -270), (3690, -1245, -7290), (-7074, 1782, -3885)), 0, 4, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0011 : BasePool := (.leaf ⟨((5235, 4950,
    -4050), (-6390, 4269, -3042), (270, 5058, 6531)), 0, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0012 : BasePool := (.node gPool6p1_pool1Part0010
    gPool6p1_pool1Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0013 : BasePool := (.node gPool6p1_pool1Part0009
    gPool6p1_pool1Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0014 : BasePool := (.node gPool6p1_pool1Part0006
    gPool6p1_pool1Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0015 : BasePool := (.leaf ⟨((-7725, -162, -2934), (1890,
    6045,
    -5310), (2250, -5634, -5613)), 0, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0016 : BasePool := (.leaf ⟨((-1245, -8154, 522), (7290,
    -1347,
    -3654), (3690, -90, 7395)), 0, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0017 : BasePool := (.node gPool6p1_pool1Part0015
    gPool6p1_pool1Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0018 : BasePool := (.leaf ⟨((-7155, 1002, 4014), (3510,
    5715,
    4830), (-2190, 5886, -5373)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0019 : BasePool := (.leaf ⟨((2205, 6942, -3906), (-4590,
    -2205, -6510), (-6510, 3906, 3267)), 0, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0020 : BasePool := (.node gPool6p1_pool1Part0018
    gPool6p1_pool1Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0021 : BasePool := (.node gPool6p1_pool1Part0017
    gPool6p1_pool1Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0022 : BasePool := (.leaf ⟨((-1485, -7902, -1914), (2190,
    1485, -7830), (7830, -1914, 1827)), 0, 6, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0023 : BasePool := (.leaf ⟨((435, 3510, 7470), (-7830,
    2541,
    -738), (-2610, -7038, 3459)), 0, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0024 : BasePool := (.node gPool6p1_pool1Part0022
    gPool6p1_pool1Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0025 : BasePool := (.leaf ⟨((-2835, -7746, -522), (-6030,
    2547, -5046), (4890, -1350, -6525)), 0, 6, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0026 : BasePool := (.leaf ⟨((7155, 3858, -1494), (-2610,
    6525,
    4350), (3210, -3294, 6867)), 0, 6, 20,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0027 : BasePool := (.node gPool6p1_pool1Part0025
    gPool6p1_pool1Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0028 : BasePool := (.node gPool6p1_pool1Part0024
    gPool6p1_pool1Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0029 : BasePool := (.node gPool6p1_pool1Part0021
    gPool6p1_pool1Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0030 : BasePool := (.node gPool6p1_pool1Part0014
    gPool6p1_pool1Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0031 : BasePool := (.leaf ⟨((8095, 160, 1660), (-640, 7895,
    2360), (-1540,
    -2440, 7745)), 1, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0032 : BasePool := (.leaf ⟨((6815, 2320, -4060), (2960,
    3415,
    6920), (3620, -7160,
    1985)), 3, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0033 : BasePool := (.node gPool6p1_pool1Part0031
    gPool6p1_pool1Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0034 : BasePool := (.leaf ⟨((7965, -2190, 270), (2178,
    7965,
    354), (-354, -270,
    8253)), 0, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0035 : BasePool := (.leaf ⟨((-7725, 1890, -2250), (162,
    -6045,
    -5634), (-2934, -5310,
    5613)), 0, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0036 : BasePool := (.node gPool6p1_pool1Part0034
    gPool6p1_pool1Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0037 : BasePool := (.node gPool6p1_pool1Part0033
    gPool6p1_pool1Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0038 : BasePool := (.leaf ⟨((7725, 1890, -2250), (2862,
    -3405,
    6966), (666,
    -7290, -3837)), 0, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0039 : BasePool := (.leaf ⟨((-5517, -5970, 1494), (3006,
    -4365, -6342), (5370,
    -3690, 5085)), 0, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0040 : BasePool := (.node gPool6p1_pool1Part0038
    gPool6p1_pool1Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0041 : BasePool := (.leaf ⟨((6237, 3510, -4134), (4134,
    -7155,
    162), (-3510,
    -2190, -7155)), 0, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0042 : BasePool := (.leaf ⟨((6237, -4830, 2466), (-5166,
    -6435, 462), (1650, -1890,
    -7875)), 0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0043 : BasePool := (.node gPool6p1_pool1Part0041
    gPool6p1_pool1Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0044 : BasePool := (.node gPool6p1_pool1Part0040
    gPool6p1_pool1Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0045 : BasePool := (.node gPool6p1_pool1Part0037
    gPool6p1_pool1Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0046 : BasePool := (.leaf ⟨((3459, 7470, -738), (2610,
    -435,
    7830), (7038, -3510, -2541)), 0, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0047 : BasePool := (.leaf ⟨((-2835, -6510, -4230), (-7758,
    2205,
    1806), (-294, 4590, -6867)), 0, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0048 : BasePool := (.node gPool6p1_pool1Part0046
    gPool6p1_pool1Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0049 : BasePool := (.leaf ⟨((-3213, -7530, -1134), (7434,
    -2835, -2238), (1650, -1890, 7875)), 0, 2, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0050 : BasePool := (.leaf ⟨((-4803, 4950, -4554), (4554,
    -1725, -6678), (-4950, -6390, -1725)), 0, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0051 : BasePool := (.node gPool6p1_pool1Part0049
    gPool6p1_pool1Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0052 : BasePool := (.node gPool6p1_pool1Part0048
    gPool6p1_pool1Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0053 : BasePool := (.leaf ⟨((2205, 6510,
    4590), (7758, -2835, 294), (1806, 4230, -6867)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0054 : BasePool := (.leaf ⟨((-3027, 270, -7686),
    (-5886, 5235, 2502), (4950, 6390, -1725)), 0, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0055 : BasePool := (.node gPool6p1_pool1Part0053
    gPool6p1_pool1Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0056 : BasePool := (.leaf ⟨((3123, 2250, 7314),
    (-186, -7875, 2502), (7650, -1110, -2925)), 0, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0057 : BasePool := (.leaf ⟨((-7101, 630, 4182),
    (-3270, 4365, -6210), (-2682, -6990, -3501)), 0, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0058 : BasePool := (.node gPool6p1_pool1Part0056
    gPool6p1_pool1Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0059 : BasePool := (.node gPool6p1_pool1Part0055
    gPool6p1_pool1Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0060 : BasePool := (.node gPool6p1_pool1Part0052
    gPool6p1_pool1Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0061 : BasePool := (.node gPool6p1_pool1Part0045
    gPool6p1_pool1Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0062 : BasePool := (.node gPool6p1_pool1Part0030
    gPool6p1_pool1Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0063 : BasePool := (.leaf ⟨((-6003, 2610, -5046), (-354,
    7155,
    4122), (5670, 3210, -5085)), 0, 3, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0064 : BasePool := (.leaf ⟨((-8163, -1110, -666), (666, 45,
    -8238), (1110, -8190, 45)), 0, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0065 : BasePool := (.node gPool6p1_pool1Part0063
    gPool6p1_pool1Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0066 : BasePool := (.leaf ⟨((6867, -3210, 3294), (-1494,
    -7155, -3858), (4350, 2610, -6525)), 0, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0067 : BasePool := (.leaf ⟨((4323, 3870, 5886), (6786,
    -435,
    -4698), (-1890, 7290, -3405)), 0, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0068 : BasePool := (.node gPool6p1_pool1Part0066
    gPool6p1_pool1Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0069 : BasePool := (.node gPool6p1_pool1Part0065
    gPool6p1_pool1Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0070 : BasePool := (.leaf ⟨((5613, -5634, 2250), (-5310,
    -6045, -1890), (2934, -162, -7725)), 0, 4,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0071 : BasePool := (.leaf ⟨((3699, 7218, 1590), (1218,
    -2349,
    7830), (7290, -3270, -2115)), 0, 4, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0072 : BasePool := (.node gPool6p1_pool1Part0070
    gPool6p1_pool1Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0073 : BasePool := (.leaf ⟨((7533, 2106, -2670), (-1590,
    -3555, -7290), (-3006, 7158, -2835)), 0, 4,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0074 : BasePool := (.leaf ⟨((6003, -3654, 4350), (-1590,
    4995,
    6390), (-5454, -5478, 2925)), 0, 4, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0075 : BasePool := (.node gPool6p1_pool1Part0073
    gPool6p1_pool1Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0076 : BasePool := (.node gPool6p1_pool1Part0072
    gPool6p1_pool1Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0077 : BasePool := (.node gPool6p1_pool1Part0069
    gPool6p1_pool1Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0078 : BasePool := (.leaf ⟨((6435, -4830, -1890), (-5166,
    -6237, -1650), (-462,
    2466, -7875)), 0, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0079 : BasePool := (.leaf ⟨((4365, 5214, 4698), (6930,
    -4077,
    -1914), (1110, 4950,
    -6525)), 0, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0080 : BasePool := (.node gPool6p1_pool1Part0078
    gPool6p1_pool1Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0081 : BasePool := (.leaf ⟨((-1245, -1782, -7974), (-7290,
    3885, 270), (3690, 7074,
    -2157)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0082 : BasePool := (.leaf ⟨((5085, 3210, 5670), (-3690,
    -4509,
    5862), (5370, -6138,
    -1341)), 0, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0083 : BasePool := (.node gPool6p1_pool1Part0081
    gPool6p1_pool1Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0084 : BasePool := (.node gPool6p1_pool1Part0080
    gPool6p1_pool1Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0085 : BasePool := (.leaf ⟨((7395, 2286, -2898), (2610,
    -7827,
    486),
    (-2610, -1350, -7725)), 0, 6, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0086 : BasePool := (.leaf ⟨((-5565, 6066, -738), (6030,
    5613,
    666), (990,
    -90, -8205)), 0, 6, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0087 : BasePool := (.node gPool6p1_pool1Part0085
    gPool6p1_pool1Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0088 : BasePool := (.leaf ⟨((7965, 1530, -1590), (-1590,
    8109,
    -162), (1530,
    462, 8109)), 0, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0089 : BasePool := (.leaf ⟨((3529, 7120, 2272), (7472,
    -3415,
    -904), (160, 2440,
    -7895)), 1, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0090 : BasePool := (.node gPool6p1_pool1Part0088
    gPool6p1_pool1Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0091 : BasePool := (.node gPool6p1_pool1Part0087
    gPool6p1_pool1Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0092 : BasePool := (.node gPool6p1_pool1Part0084
    gPool6p1_pool1Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0093 : BasePool := (.node gPool6p1_pool1Part0077
    gPool6p1_pool1Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0094 : BasePool := (.leaf ⟨((3625, -4640, 5800), (-5536,
    2615, 5552), (-4952, -6320, -1961)), 1, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0095 : BasePool := (.leaf ⟨((-6559, 1820, 4688), (4988,
    3335,
    5684), (-640, 7340, -3745)), 1, 2, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0096 : BasePool := (.node gPool6p1_pool1Part0094
    gPool6p1_pool1Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0097 : BasePool := (.leaf ⟨((6727, 4060, -2564), (-4540,
    6815,
    -1120), (1564, 2320, 7777)), 1, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0098 : BasePool := (.leaf ⟨((-2615, -4640, -6320), (5536,
    3625, -4952),
    (5552, -5800, 1961)), 1, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0099 : BasePool := (.node gPool6p1_pool1Part0097
    gPool6p1_pool1Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0100 : BasePool := (.node gPool6p1_pool1Part0096
    gPool6p1_pool1Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0101 : BasePool := (.leaf ⟨((4255, 5440, 4540), (-7024,
    3935,
    1868), (-932, -4820, 6649)), 1, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0102 : BasePool := (.leaf ⟨((7801, 580, 2668), (-1532,
    7615,
    2824),
    (-2260, -3160, 7295)), 1, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0103 : BasePool := (.node gPool6p1_pool1Part0101
    gPool6p1_pool1Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0104 : BasePool := (.leaf ⟨((-2815, -7540, 1880), (6964,
    -3335,
    -2948), (3448, 580, 7489)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0105 : BasePool := (.leaf ⟨((-3455, -3860, -6440), (-7084,
    4025, 1388),
    (2488, 6100, -4991)), 1, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0106 : BasePool := (.node gPool6p1_pool1Part0104
    gPool6p1_pool1Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0107 : BasePool := (.node gPool6p1_pool1Part0103
    gPool6p1_pool1Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0108 : BasePool := (.node gPool6p1_pool1Part0100
    gPool6p1_pool1Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0109 : BasePool := (.leaf ⟨((127, 3160, 7636), (680,
    -7615, 3140), (8236, 580, -377)), 1, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0110 : BasePool := (.leaf ⟨((8063, -340, 1784), (-20,
    -8135,
    -1460), (1816, 1420, -7937)), 1, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0111 : BasePool := (.node gPool6p1_pool1Part0109
    gPool6p1_pool1Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0112 : BasePool := (.leaf ⟨((6143, 5300, -1576), (3380,
    -1735, 7340), (4376, -6100, -3457)), 1, 2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0113 : BasePool := (.leaf ⟨((-7753, 2720, 896), (-2720,
    -6185, -4760), (-896, -4760, 6697)), 1, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0114 : BasePool := (.node gPool6p1_pool1Part0112
    gPool6p1_pool1Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0115 : BasePool := (.node gPool6p1_pool1Part0111
    gPool6p1_pool1Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0116 : BasePool := (.leaf ⟨((2233, 4060,
    6844), (-7900, 1985, 1400), (-956, -6920, 4417)), 1, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0117 : BasePool := (.leaf ⟨((5761, -4820, 3448),
    (3052, 6535, 4036), (-5080, -1540, 6335)), 1, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0118 : BasePool := (.node gPool6p1_pool1Part0116
    gPool6p1_pool1Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0119 : BasePool := (.leaf ⟨((-4729, 3860,
    -5572), (4372, -3455, -6104), (-5180, -6440, -65)), 1, 2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0120 : BasePool := (.leaf ⟨((7895, -640,
    2360), (-1856, 3625, 7192), (-1592, -7400, 3319)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0121 : BasePool := (.node gPool6p1_pool1Part0119
    gPool6p1_pool1Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0122 : BasePool := (.node gPool6p1_pool1Part0118
    gPool6p1_pool1Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0123 : BasePool := (.node gPool6p1_pool1Part0115
    gPool6p1_pool1Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0124 : BasePool := (.node gPool6p1_pool1Part0108
    gPool6p1_pool1Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0125 : BasePool := (.node gPool6p1_pool1Part0093
    gPool6p1_pool1Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0126 : BasePool := (.node gPool6p1_pool1Part0062
    gPool6p1_pool1Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0127 : BasePool := (.leaf ⟨((-4831, -3520, 5708), (-5008,
    -2785, -5956), (4460, -6940,
    -505)), 1, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0128 : BasePool := (.leaf ⟨((6521, 4460, -2428), (-428,
    -3455,
    -7496), (-5060, 6040,
    -2495)), 1, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0129 : BasePool := (.node gPool6p1_pool1Part0127
    gPool6p1_pool1Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0130 : BasePool := (.leaf ⟨((6313, -4400, 3016), (-3760,
    -6985, -2320), (3784,
    400, -7337)), 1, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0131 : BasePool := (.leaf ⟨((7295, -3160, -2260), (2824,
    7615,
    -1532), (2668, 580,
    7801)), 1, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0132 : BasePool := (.node gPool6p1_pool1Part0130
    gPool6p1_pool1Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0133 : BasePool := (.node gPool6p1_pool1Part0129
    gPool6p1_pool1Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0134 : BasePool := (.leaf ⟨((-6017, 340, 5656), (3500,
    -6265,
    4100), (4456,
    5380, 4417)), 1, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0135 : BasePool := (.leaf ⟨((-4873, -6280, 2264), (-5240,
    5335, 3520), (-4136, 640,
    -7127)), 1, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0136 : BasePool := (.node gPool6p1_pool1Part0134
    gPool6p1_pool1Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0137 : BasePool := (.leaf ⟨((7361, -280, -3748), (3752, 65,
    7364), (-220, -8260,
    185)), 1, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0138 : BasePool := (.leaf ⟨((-4705, 5660, -3760), (-764,
    -4985, -6548), (-6752, -3380,
    3361)), 1, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0139 : BasePool := (.node gPool6p1_pool1Part0137
    gPool6p1_pool1Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0140 : BasePool := (.node gPool6p1_pool1Part0136
    gPool6p1_pool1Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0141 : BasePool := (.node gPool6p1_pool1Part0133
    gPool6p1_pool1Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0142 : BasePool := (.leaf ⟨((4705, -3440, 5860), (6784,
    2785,
    -3812), (-388, 6980, 4409)), 1, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0143 : BasePool := (.leaf ⟨((8233, -680, 256), (-680,
    -6185,
    5440),
    (-256, -5440, -6217)), 1, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0144 : BasePool := (.node gPool6p1_pool1Part0142
    gPool6p1_pool1Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0145 : BasePool := (.leaf ⟨((-6521, 2428, -4460), (5060,
    2495,
    -6040), (-428, -7496, -3455)), 1, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0146 : BasePool := (.leaf ⟨((6239, -3052, -4480), (4340,
    6905,
    1340), (3248, -3364, 6815)), 1, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0147 : BasePool := (.node gPool6p1_pool1Part0145
    gPool6p1_pool1Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0148 : BasePool := (.node gPool6p1_pool1Part0144
    gPool6p1_pool1Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0149 : BasePool := (.leaf ⟨((-7711, 2948, -400),
    (-860, -1145, 8140), (2848, 7636, 1375)), 1, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0150 : BasePool := (.leaf ⟨((-65, 7420, 3640), (-4732,
    2951, -6100), (-6776, -2132, 4225)), 1, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0151 : BasePool := (.node gPool6p1_pool1Part0149
    gPool6p1_pool1Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0152 : BasePool := (.leaf ⟨((-6815, 2320, 4060),
    (4672, 3679, 5740), (-196, 7028, -4345)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0153 : BasePool := (.leaf ⟨((-6623, 1264, 4780), (-4736,
    673, -6740), (-1420, -8140, 185)), 1, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0154 : BasePool := (.node gPool6p1_pool1Part0152
    gPool6p1_pool1Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0155 : BasePool := (.node gPool6p1_pool1Part0151
    gPool6p1_pool1Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0156 : BasePool := (.node gPool6p1_pool1Part0148
    gPool6p1_pool1Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0157 : BasePool := (.node gPool6p1_pool1Part0141
    gPool6p1_pool1Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0158 : BasePool := (.leaf ⟨((-6497, -704, -5060), (5104,
    -1247, -6380), (-220, -8140, 1415)), 1, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0159 : BasePool := (.leaf ⟨((575, -5800, -5860), (4232,
    5249,
    -4780), (7076, -2668, 3335)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0160 : BasePool := (.node gPool6p1_pool1Part0158
    gPool6p1_pool1Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0161 : BasePool := (.leaf ⟨((-8225, -800, -140), (-592,
    6881,
    -4540), (556, -4508, -6905)), 1, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0162 : BasePool := (.leaf ⟨((6457, 4924, 1540), (-4676,
    4543,
    5080), (2180, -4840, 6335)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0163 : BasePool := (.node gPool6p1_pool1Part0161
    gPool6p1_pool1Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0164 : BasePool := (.node gPool6p1_pool1Part0160
    gPool6p1_pool1Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0165 : BasePool := (.leaf ⟨((-6815, -2780, 3760), (-4292,
    1081, -6980), (1856, -7708, -2335)), 1, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0166 : BasePool := (.leaf ⟨((6047, -3196, 4640), (4196,
    7097,
    -580), (-3760, 2780, 6815)), 1, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0167 : BasePool := (.node gPool6p1_pool1Part0165
    gPool6p1_pool1Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0168 : BasePool := (.leaf ⟨((2465, 6380, 4640), (7052,
    -3961,
    1700), (3536, 3452, -6625)), 1, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0169 : BasePool := (.leaf ⟨((-3625, -1000, -7360), (-232,
    8201, -1000), (7424, -232, -3625)), 1, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0170 : BasePool := (.node gPool6p1_pool1Part0168
    gPool6p1_pool1Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0171 : BasePool := (.node gPool6p1_pool1Part0167
    gPool6p1_pool1Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0172 : BasePool := (.node gPool6p1_pool1Part0164
    gPool6p1_pool1Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0173 : BasePool := (.leaf ⟨((6209, 1988, -5080), (-1340,
    -6905, -4340), (-5288, 4084, -4865)), 1,
    4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0174 : BasePool := (.leaf ⟨((-2113, -7816, -1660), (-6184,
    2687, -4780), (5060, 20, -6535)), 1, 4, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0175 : BasePool := (.node gPool6p1_pool1Part0173
    gPool6p1_pool1Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0176 : BasePool := (.leaf ⟨((-4423, 1964, -6700), (6964,
    673,
    -4400), (-500, -8000, -2015)), 1, 4,
    12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0177 : BasePool := (.leaf ⟨((7337, 584, -3760), (-3016,
    -4087,
    -6520), (-2320, 7160, -3415)), 1, 4, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0178 : BasePool := (.node gPool6p1_pool1Part0176
    gPool6p1_pool1Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0179 : BasePool := (.node gPool6p1_pool1Part0175
    gPool6p1_pool1Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0180 : BasePool := (.leaf ⟨((8135, -1180, 860), (-932,
    -449,
    8200), (-1124, -8168, -575)),
    1, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0181 : BasePool := (.leaf ⟨((-7073, -2036, 3760), (-2836,
    7673, -1180), (-3200, -2300, -7265)), 1,
    4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0182 : BasePool := (.node gPool6p1_pool1Part0180
    gPool6p1_pool1Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0183 : BasePool := (.leaf ⟨((-6337, 3416, -4060), (-4984,
    -1663, 6380), (1820, 7340, 3335)),
    1, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0184 : BasePool := (.leaf ⟨((2615, -1120, 7760), (2272,
    -7721,
    -1880), (7504, 2728, -2135)), 1, 4,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0185 : BasePool := (.node gPool6p1_pool1Part0183
    gPool6p1_pool1Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0186 : BasePool := (.node gPool6p1_pool1Part0182
    gPool6p1_pool1Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0187 : BasePool := (.node gPool6p1_pool1Part0179
    gPool6p1_pool1Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0188 : BasePool := (.node gPool6p1_pool1Part0172
    gPool6p1_pool1Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0189 : BasePool := (.node gPool6p1_pool1Part0157
    gPool6p1_pool1Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0190 : BasePool := (.leaf ⟨((2519, 5408, 5720), (2080,
    5335,
    -5960), (-7592, 3256, 265)), 1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0191 : BasePool := (.leaf ⟨((4729, 6628, 1420), (3100,
    -575,
    -7640),
    (-6028, 4904, -2815)), 1, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0192 : BasePool := (.node gPool6p1_pool1Part0190
    gPool6p1_pool1Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0193 : BasePool := (.leaf ⟨((6265, 1180, 5260), (-4508,
    5569,
    4120),
    (-2956, -5992, 4865)), 1, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0194 : BasePool := (.leaf ⟨((-6265, -2956, 4508), (5260,
    -4865, 4120),
    (1180, 5992, 5569)), 1, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0195 : BasePool := (.node gPool6p1_pool1Part0193
    gPool6p1_pool1Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0196 : BasePool := (.node gPool6p1_pool1Part0192
    gPool6p1_pool1Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0197 : BasePool := (.leaf ⟨((7745, -2884, -88), (1540,
    4345,
    -6860), (2440, 6412, 4609)), 1, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0198 : BasePool := (.leaf ⟨((2335, 3940, 6880), (-6980,
    4423,
    -164),
    (-3760, -5764, 4577)), 1, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0199 : BasePool := (.node gPool6p1_pool1Part0197
    gPool6p1_pool1Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0200 : BasePool := (.leaf ⟨((-4985, 1660, -6380), (6500,
    -97,
    -5104), (-1100, -8096, -1247)), 1, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0201 : BasePool := (.leaf ⟨((-6815, 4060, 2320), (-1340,
    2233,
    -7844), (-4480, -6844, -1183)), 1, 6, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0202 : BasePool := (.node gPool6p1_pool1Part0200
    gPool6p1_pool1Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0203 : BasePool := (.node gPool6p1_pool1Part0199
    gPool6p1_pool1Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0204 : BasePool := (.node gPool6p1_pool1Part0196
    gPool6p1_pool1Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0205 : BasePool := (.leaf ⟨((-3455, -7508,
    -56), (5740, -2681, 5308), (-4840, 2180, 6335)), 1, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0206 : BasePool := (.leaf ⟨((1015, 8200, -200),
    (-1160, 343, 8176), (8120, -976, 1193)), 1, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0207 : BasePool := (.node gPool6p1_pool1Part0205
    gPool6p1_pool1Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0208 : BasePool := (.leaf ⟨((4105, 7048, 1336),
    (440, 1289, -8152), (-7160, 4120, 265)), 1, 6, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0209 : BasePool := (.leaf ⟨((7865, 20, 2540), (-2540, 127,
    7864), (-20, -8264, 127)), 1, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0210 : BasePool := (.node gPool6p1_pool1Part0208
    gPool6p1_pool1Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0211 : BasePool := (.node gPool6p1_pool1Part0207
    gPool6p1_pool1Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0212 : BasePool := (.leaf ⟨((6625, -1424, 4732), (640,
    8095, 1540), (-4900, -868, 6599)), 1, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0213 : BasePool := (.leaf ⟨((-5215, -2272, 5996), (-4720,
    -3871,
    -5572), (4340, -6940, 1145)), 1, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0214 : BasePool := (.node gPool6p1_pool1Part0212
    gPool6p1_pool1Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0215 : BasePool := (.leaf ⟨((-5335, -6016, -1912), (640,
    1975, -8000), (6280, -5312, -809)), 1, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0216 : BasePool := (.leaf ⟨((3625, 7192, -1856), (1000,
    -2519,
    -7808), (-7360, 3200, -1975)), 1, 6, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0217 : BasePool := (.node gPool6p1_pool1Part0215
    gPool6p1_pool1Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0218 : BasePool := (.node gPool6p1_pool1Part0214
    gPool6p1_pool1Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0219 : BasePool := (.node gPool6p1_pool1Part0211
    gPool6p1_pool1Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0220 : BasePool := (.node gPool6p1_pool1Part0204
    gPool6p1_pool1Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0221 : BasePool := (.leaf ⟨((-1505,
    -4988, -6416), (4060, 5191, -4988), (7040, -4060, 1505)), 1, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0222 : BasePool := (.leaf ⟨((-6215, -860,
    5380), (-5060, 3937, -5216), (-2020, -7216, -3487)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0223 : BasePool := (.node gPool6p1_pool1Part0221
    gPool6p1_pool1Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0224 : BasePool := (.leaf ⟨((3935,
    7244, -592), (6740, -3385, 3380), (2720, -2092, -7519)), 1, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0225 : BasePool := (.leaf ⟨((3745, 6256,
    3892), (7360, -2975, -2300), (-340, 4508, -6919)), 1, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0226 : BasePool := (.node gPool6p1_pool1Part0224
    gPool6p1_pool1Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0227 : BasePool := (.node gPool6p1_pool1Part0223
    gPool6p1_pool1Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0228 : BasePool := (.leaf ⟨((7265, -1312, 3716), (80, 7841,
    2612), (-3940, -2260, 6905)), 1, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0229 : BasePool := (.leaf ⟨((185,
    -5356, -6292), (-7540, 2465, -2320), (3380, 5792, -4831)), 1, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0230 : BasePool := (.node gPool6p1_pool1Part0228
    gPool6p1_pool1Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0231 : BasePool := (.leaf ⟨((-7585, 2708, 1856), (1420,
    6919,
    -4292), (-2960, -3620, -6815)), 1, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0232 : BasePool := (.leaf ⟨((-1495, -8128, 104), (5440,
    -1079,
    -6128), (6040, -1040, 5545)), 1, 6, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0233 : BasePool := (.node gPool6p1_pool1Part0231
    gPool6p1_pool1Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0234 : BasePool := (.node gPool6p1_pool1Part0230
    gPool6p1_pool1Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0235 : BasePool := (.node gPool6p1_pool1Part0227
    gPool6p1_pool1Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0236 : BasePool := (.leaf ⟨((8105, 1616, -88), (-1040,
    5545,
    6040), (1240, -5912, 5641)), 1, 6, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0237 : BasePool := (.leaf ⟨((-5575, -5860, -1700), (-4964,
    5695, -3352), (3548, -1240, -7361)), 2, 2, 1,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0238 : BasePool := (.node gPool6p1_pool1Part0236
    gPool6p1_pool1Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0239 : BasePool := (.leaf ⟨((4159, 6040, 3812), (1688,
    3455,
    -7316), (-6940, 4460, 505)), 2, 2, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0240 : BasePool := (.leaf ⟨((4831, 3520, 5708), (5008,
    2785,
    -5956), (-4460, 6940, -505)), 2, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0241 : BasePool := (.node gPool6p1_pool1Part0239
    gPool6p1_pool1Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0242 : BasePool := (.node gPool6p1_pool1Part0238
    gPool6p1_pool1Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0243 : BasePool := (.leaf ⟨((-3809, 580, -7312), (-6812,
    -3335, 3284), (-2720, 7540, 2015)), 2, 2,
    2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0244 : BasePool := (.leaf ⟨((-5345, -5060, -3760), (4124,
    -6535, 2932), (-4768, 20, 6751)), 2, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0245 : BasePool := (.node gPool6p1_pool1Part0243
    gPool6p1_pool1Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0246 : BasePool := (.leaf ⟨((6625, 640, -4900), (4144,
    3745,
    6092), (2692, -7340, 2681)), 2, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0247 : BasePool := (.leaf ⟨((4553, -2800, 6304), (-2320,
    -7735, -1760), (6496, -800, -5047)), 2, 2, 2,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0248 : BasePool := (.node gPool6p1_pool1Part0246
    gPool6p1_pool1Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0249 : BasePool := (.node gPool6p1_pool1Part0245
    gPool6p1_pool1Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0250 : BasePool := (.node gPool6p1_pool1Part0242
    gPool6p1_pool1Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0251 : BasePool := (.node gPool6p1_pool1Part0235
    gPool6p1_pool1Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0252 : BasePool := (.node gPool6p1_pool1Part0220
    gPool6p1_pool1Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0253 : BasePool := (.node gPool6p1_pool1Part0189
    gPool6p1_pool1Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0254 : BasePool := (.node gPool6p1_pool1Part0126
    gPool6p1_pool1Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0255 : BasePool := (.leaf ⟨((5887, 4120, -4084),
    (1160, 4865, 6580), (5684, -5260, 2887)), 2, 2, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0256 : BasePool := (.leaf ⟨((-7255, 3440, 1960), (1264,
    -1865, 7952), (3752, 7280, 1111)), 2, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0257 : BasePool := (.node gPool6p1_pool1Part0255
    gPool6p1_pool1Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0258 : BasePool := (.leaf ⟨((-6817, 1040, -4556), (-4640,
    -2465, 6380), (-556, 7820, 2617)), 2, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0259 : BasePool := (.leaf ⟨((6649, -4820, 932), (1868,
    3935,
    7024), (-4540, -5440, 4255)), 2, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0260 : BasePool := (.node gPool6p1_pool1Part0258
    gPool6p1_pool1Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0261 : BasePool := (.node gPool6p1_pool1Part0257
    gPool6p1_pool1Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0262 : BasePool := (.leaf ⟨((-5033, 5080, -4144),
    (-5800, -1015, 5800), (3056, 6440, 4183)), 2, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0263 : BasePool := (.leaf ⟨((-2465, -7760, -1420),
    (7424, -2785, 2332), (-2668, -580, 7801)), 2, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0264 : BasePool := (.node gPool6p1_pool1Part0262
    gPool6p1_pool1Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0265 : BasePool := (.leaf ⟨((2519, 3200, 7192),
    (-7808, 1975, 1856), (-1000, -7360, 3625)), 2, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0266 : BasePool := (.leaf ⟨((-6815, 4060, -2320), (4676,
    5945, -3332), (32, -4060, -7199)), 2, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0267 : BasePool := (.node gPool6p1_pool1Part0265
    gPool6p1_pool1Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0268 : BasePool := (.node gPool6p1_pool1Part0264
    gPool6p1_pool1Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0269 : BasePool := (.node gPool6p1_pool1Part0261
    gPool6p1_pool1Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0270 : BasePool := (.leaf ⟨((5249, 4460,
    -4568), (2668, -6905, -3676), (-5800, 860, -5825)), 2, 2, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0271 : BasePool := (.leaf ⟨((-5641, -2920,
    -5288), (-1688, -6185, 5216), (-5800, 4640, 3625)), 2, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0272 : BasePool := (.node gPool6p1_pool1Part0270
    gPool6p1_pool1Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0273 : BasePool := (.leaf ⟨((449,
    -1180, -8168), (-932, -8135, 1124), (-8200, 860, -575)), 2, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0274 : BasePool := (.leaf ⟨((5945, -4060,
    4060), (4676, 6815, -32), (-3332, 2320, 7199)), 2, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0275 : BasePool := (.node gPool6p1_pool1Part0273
    gPool6p1_pool1Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0276 : BasePool := (.node gPool6p1_pool1Part0272
    gPool6p1_pool1Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0277 : BasePool := (.leaf ⟨((-7489,
    -580, 3448), (2948, 3335, 6964), (-1880, 7540, -2815)), 2, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0278 : BasePool := (.leaf ⟨((1927, -140,
    8036), (-3220, -7585, 640), (7364, -3280, -1823)), 2, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0279 : BasePool := (.node gPool6p1_pool1Part0277
    gPool6p1_pool1Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0280 : BasePool := (.leaf ⟨((-4031,
    1240, -7108), (-7192, -1345, 3844), (-580, 8060, 1735)), 2, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0281 : BasePool := (.leaf ⟨((-6239,
    -4340, 3248), (-3052, 6905, 3364), (-4480, 1340, -6815)), 2, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0282 : BasePool := (.node gPool6p1_pool1Part0280
    gPool6p1_pool1Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0283 : BasePool := (.node gPool6p1_pool1Part0279
    gPool6p1_pool1Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0284 : BasePool := (.node gPool6p1_pool1Part0276
    gPool6p1_pool1Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0285 : BasePool := (.node gPool6p1_pool1Part0269
    gPool6p1_pool1Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0286 : BasePool := (.leaf ⟨((4673, -3640, 5764), (-6440,
    -65,
    5180), (-2236, -7420, -2873)), 2, 2,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0287 : BasePool := (.leaf ⟨((-7255, -1240, 3760), (1576,
    -8105, 368), (3632, 1040, 7351)), 2, 2, 19,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0288 : BasePool := (.node gPool6p1_pool1Part0286
    gPool6p1_pool1Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0289 : BasePool := (.leaf ⟨((3839, 6860, -2552), (-7052,
    2695,
    -3364), (-1960, 3740, 7105)), 2, 3,
    1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0290 : BasePool := (.leaf ⟨((-8191, 1100, 88), (-1012,
    -7225,
    -3884), (-440, -3860, 7295)), 2, 3, 1,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0291 : BasePool := (.node gPool6p1_pool1Part0289
    gPool6p1_pool1Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0292 : BasePool := (.node gPool6p1_pool1Part0288
    gPool6p1_pool1Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0293 : BasePool := (.leaf ⟨((-3265, 440, -7580), (3704,
    7295,
    -1172), (6628, -3860, -3079)),
    2, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0294 : BasePool := (.leaf ⟨((4417, 5380, -4456), (-4100,
    6265,
    3500), (5656, 340, 6017)), 2, 3, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0295 : BasePool := (.node gPool6p1_pool1Part0293
    gPool6p1_pool1Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0296 : BasePool := (.leaf ⟨((-3335, -1460, -7420), (-5684,
    -4865, 3512), (-4988, 6520, 959)), 2, 3,
    3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0297 : BasePool := (.leaf ⟨((-6985, 2960, 3280), (4336,
    3415,
    6152), (848, 6920, -4439)), 2, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0298 : BasePool := (.node gPool6p1_pool1Part0296
    gPool6p1_pool1Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0299 : BasePool := (.node gPool6p1_pool1Part0295
    gPool6p1_pool1Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0300 : BasePool := (.node gPool6p1_pool1Part0292
    gPool6p1_pool1Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0301 : BasePool := (.leaf ⟨((-5887, 1160, -5684), (-4120,
    4865, 5260), (4084, 6580, -2887)),
    2, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0302 : BasePool := (.leaf ⟨((-7967, 1180, 1856), (1340,
    8135,
    580), (-1744, 860, -8033)), 2, 3, 5,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0303 : BasePool := (.node gPool6p1_pool1Part0301
    gPool6p1_pool1Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0304 : BasePool := (.leaf ⟨((8057, -1780, -476), (1460,
    4865,
    6520), (-1124, -6440, 5057)), 2, 3, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0305 : BasePool := (.leaf ⟨((-3385, -4540, -6020), (3364,
    -6815, 3248), (-6748, -1120, 4639)), 2, 3, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0306 : BasePool := (.node gPool6p1_pool1Part0304
    gPool6p1_pool1Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0307 : BasePool := (.node gPool6p1_pool1Part0303
    gPool6p1_pool1Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0308 : BasePool := (.leaf ⟨((5249, -5800, 2668), (4232,
    575,
    -7076), (4780, 5860, 3335)), 2,
    3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0309 : BasePool := (.leaf ⟨((7175, 140, -4100), (1516,
    7585,
    2912), (3812, -3280, 6559)), 2, 3, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0310 : BasePool := (.node gPool6p1_pool1Part0308
    gPool6p1_pool1Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0311 : BasePool := (.leaf ⟨((-841, -7120, -4112), (-7888,
    1865, -1616), (2320, 3760, -6985)), 2, 3,
    7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0312 : BasePool := (.leaf ⟨((6719, -1000, 4708), (4808,
    1025,
    -6644), (220, 8140, 1415)), 2, 3, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0313 : BasePool := (.node gPool6p1_pool1Part0311
    gPool6p1_pool1Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0314 : BasePool := (.node gPool6p1_pool1Part0310
    gPool6p1_pool1Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0315 : BasePool := (.node gPool6p1_pool1Part0307
    gPool6p1_pool1Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0316 : BasePool := (.node gPool6p1_pool1Part0300
    gPool6p1_pool1Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0317 : BasePool := (.node gPool6p1_pool1Part0285
    gPool6p1_pool1Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0318 : BasePool := (.leaf ⟨((-6433, -4720, -2156), (5120,
    -5215,
    -3860), (844, -4340, 6983)), 2, 3, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0319 : BasePool := (.leaf ⟨((6335, 3140, -4280), (2564,
    4025,
    6748),
    (4648, -6500, 2111)), 2, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0320 : BasePool := (.node gPool6p1_pool1Part0318
    gPool6p1_pool1Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0321 : BasePool := (.leaf ⟨((1495, 4960, 6440), (8096,
    -1495,
    -728),
    (728, 6440, -5129)), 2, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0322 : BasePool := (.leaf ⟨((5879, -5800, 328), (-3928,
    -3625,
    6304), (-4280,
    -4640, -5335)), 2, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0323 : BasePool := (.node gPool6p1_pool1Part0321
    gPool6p1_pool1Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0324 : BasePool := (.node gPool6p1_pool1Part0320
    gPool6p1_pool1Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0325 : BasePool := (.leaf ⟨((8159, 1040, -812), (1312,
    -5855,
    5684), (140, -5740, -5945)), 2, 3, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0326 : BasePool := (.leaf ⟨((-4985, -5660, 3380), (-764,
    4705,
    6752),
    (-6548, 3760, -3361)), 2, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0327 : BasePool := (.node gPool6p1_pool1Part0325
    gPool6p1_pool1Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0328 : BasePool := (.leaf ⟨((-505, -6940, -4460), (5956,
    2785,
    -5008), (5708, -3520, 4831)), 2, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0329 : BasePool := (.leaf ⟨((-3745, -640, -7340), (4144,
    6625,
    -2692), (6092, -4900, -2681)), 2, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0330 : BasePool := (.node gPool6p1_pool1Part0328
    gPool6p1_pool1Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0331 : BasePool := (.node gPool6p1_pool1Part0327
    gPool6p1_pool1Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0332 : BasePool := (.node gPool6p1_pool1Part0324
    gPool6p1_pool1Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0333 : BasePool := (.leaf ⟨((7753, -2720,
    896), (-2720, -6185, 4760), (-896, -4760, -6697)), 2, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0334 : BasePool := (.leaf ⟨((-6215, -2540,
    4820), (2836, 4735, 6152), (-4652, 6280, -2689)), 2, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0335 : BasePool := (.node gPool6p1_pool1Part0333
    gPool6p1_pool1Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0336 : BasePool := (.leaf ⟨((-5191,
    5180, -3812), (4988, 6335, 1816), (4060, -1160, -7105)), 2, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0337 : BasePool := (.leaf ⟨((7351, -1040,
    3632), (368, 8105, 1576), (-3760, -1240, 7255)), 2, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0338 : BasePool := (.node gPool6p1_pool1Part0336
    gPool6p1_pool1Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0339 : BasePool := (.node gPool6p1_pool1Part0335
    gPool6p1_pool1Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0340 : BasePool := (.leaf ⟨((-6815, -2960, 3620), (1856,
    -7585, -2708), (4292, -1420, 6919)), 2, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0341 : BasePool := (.leaf ⟨((6497, -220, 5104), (5060,
    1415,
    -6380), (-704, 8140, 1247)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0342 : BasePool := (.node gPool6p1_pool1Part0340
    gPool6p1_pool1Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0343 : BasePool := (.leaf ⟨((-6905, 3940, -2260), (-3716,
    -7265, -1312), (-2612, -80, 7841)), 2, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0344 : BasePool := (.leaf ⟨((-3335, -5060, -5620), (-7076,
    4255, 368), (2668, 4960, -6049)), 2, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0345 : BasePool := (.node gPool6p1_pool1Part0343
    gPool6p1_pool1Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0346 : BasePool := (.node gPool6p1_pool1Part0342
    gPool6p1_pool1Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0347 : BasePool := (.node gPool6p1_pool1Part0339
    gPool6p1_pool1Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0348 : BasePool := (.node gPool6p1_pool1Part0332
    gPool6p1_pool1Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0349 : BasePool := (.leaf ⟨((6185, 4640, 2920), (5216,
    -3625,
    -5288), (-1688, 5800, -5641)),
    2, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0350 : BasePool := (.leaf ⟨((-3935, -1460, -7120), (724,
    -8135, 1268), (-7232, -20, 4001)), 2, 3,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0351 : BasePool := (.node gPool6p1_pool1Part0349
    gPool6p1_pool1Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0352 : BasePool := (.leaf ⟨((3265, 6940, 3080), (-4196,
    -1145,
    7028), (6328, -4340, 3071)), 2, 3,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0353 : BasePool := (.leaf ⟨((3625, 640, 7400), (-7424, 55,
    3632), (232, -8240, 599)), 2, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0354 : BasePool := (.node gPool6p1_pool1Part0352
    gPool6p1_pool1Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0355 : BasePool := (.node gPool6p1_pool1Part0351
    gPool6p1_pool1Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0356 : BasePool := (.leaf ⟨((-3169, -7420, 1792), (-4508,
    3385, 6044), (-6160, 1340, -5345)), 2, 3,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0357 : BasePool := (.leaf ⟨((7687, -3020, -316), (-1420,
    -2815, -7640), (2684, 7160, -3137)), 2, 3, 20,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0358 : BasePool := (.node gPool6p1_pool1Part0356
    gPool6p1_pool1Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0359 : BasePool := (.leaf ⟨((3199, 4168, 6380), (-1160,
    7105,
    -4060), (-7532, 676, 3335)), 2, 4, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0360 : BasePool := (.leaf ⟨((6239, -3052, 4480), (4340,
    6905,
    -1340), (-3248, 3364, 6815)), 2, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0361 : BasePool := (.node gPool6p1_pool1Part0359
    gPool6p1_pool1Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0362 : BasePool := (.node gPool6p1_pool1Part0358
    gPool6p1_pool1Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0363 : BasePool := (.node gPool6p1_pool1Part0355
    gPool6p1_pool1Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0364 : BasePool := (.leaf ⟨((3079, -1172, 7580), (3860,
    7295,
    -440), (-6628, 3704, 3265)),
    2, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0365 : BasePool := (.leaf ⟨((3871, 5572, -4720), (-6940,
    1145,
    -4340), (-2272, 5996, 5215)), 2, 4,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0366 : BasePool := (.node gPool6p1_pool1Part0364
    gPool6p1_pool1Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0367 : BasePool := (.leaf ⟨((-3335, 580, -7540), (-6812,
    -3809, 2720), (-3284, 7312, 2015)), 2,
    4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0368 : BasePool := (.leaf ⟨((-4417, -3544, -6020), (-6856,
    833, 4540), (-1340, 7420, -3385)), 2, 4, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0369 : BasePool := (.node gPool6p1_pool1Part0367
    gPool6p1_pool1Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0370 : BasePool := (.node gPool6p1_pool1Part0366
    gPool6p1_pool1Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0371 : BasePool := (.leaf ⟨((-3641, -7412, -340), (340,
    -545,
    8240), (-7412, 3616, 545)), 2,
    4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0372 : BasePool := (.leaf ⟨((-1849, -7468, -3020), (2260,
    -3455, 7160), (-7732, 776, 2815)), 2, 4,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0373 : BasePool := (.node gPool6p1_pool1Part0371
    gPool6p1_pool1Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0374 : BasePool := (.leaf ⟨((-7105, 3740, 1960), (1508,
    5831,
    -5660), (-3944, -4508, -5695)), 2,
    4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0375 : BasePool := (.leaf ⟨((4417, 2044, 6680), (-3644,
    7417,
    140), (-5960, -3020, 4865)), 2, 4, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0376 : BasePool := (.node gPool6p1_pool1Part0374
    gPool6p1_pool1Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0377 : BasePool := (.node gPool6p1_pool1Part0373
    gPool6p1_pool1Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0378 : BasePool := (.node gPool6p1_pool1Part0370
    gPool6p1_pool1Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0379 : BasePool := (.node gPool6p1_pool1Part0363
    gPool6p1_pool1Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0380 : BasePool := (.node gPool6p1_pool1Part0348
    gPool6p1_pool1Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0381 : BasePool := (.node gPool6p1_pool1Part0317
    gPool6p1_pool1Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0382 : BasePool := (.leaf ⟨((-6313, 4784, -2360), (3184,
    6313, 4280), (4280, 2360, -6665)), 2, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0383 : BasePool := (.leaf ⟨((-4105, 440, -7160), (-7048,
    1289,
    4120), (1336, 8152, -265)), 2, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0384 : BasePool := (.node gPool6p1_pool1Part0382
    gPool6p1_pool1Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0385 : BasePool := (.leaf ⟨((-6457, 4676, -2180), (-4924,
    -4543, 4840), (1540, 5080, 6335)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0386 : BasePool := (.leaf ⟨((5417, 4544, -4280), (1856,
    -6583,
    -4640), (-5960, 2080, -5335)), 2, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0387 : BasePool := (.node gPool6p1_pool1Part0385
    gPool6p1_pool1Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0388 : BasePool := (.node gPool6p1_pool1Part0384
    gPool6p1_pool1Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0389 : BasePool := (.leaf ⟨((-4553, -6896, -160),
    (-5104, 3497, -5480), (4640, -2920, -6185)), 2, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0390 : BasePool := (.leaf ⟨((-6647, -4904, -280),
    (4504, -5897, -3640), (1960, -3080, 7415)), 2, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0391 : BasePool := (.node gPool6p1_pool1Part0389
    gPool6p1_pool1Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0392 : BasePool := (.leaf ⟨((-7969, 2192, -20),
    (2080, 7585, 2540), (692, 2444, -7865)), 2, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0393 : BasePool := (.leaf ⟨((-4295, -140, -7060), (-7052,
    511, 4280), (364, 8248, -385)), 2, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0394 : BasePool := (.node gPool6p1_pool1Part0392
    gPool6p1_pool1Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0395 : BasePool := (.node gPool6p1_pool1Part0391
    gPool6p1_pool1Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0396 : BasePool := (.node gPool6p1_pool1Part0388
    gPool6p1_pool1Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0397 : BasePool := (.leaf ⟨((-6943, 4124,
    -1760), (-2876, -1607, 7580), (3440, 6980, 2785)), 2, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0398 : BasePool := (.leaf ⟨((3647, 7004, 2440),
    (5404, -647, -6220), (-5080, 4340, -4865)), 2, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0399 : BasePool := (.node gPool6p1_pool1Part0397
    gPool6p1_pool1Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0400 : BasePool := (.leaf ⟨((6815, 32, -4676),
    (-2320, 7199, -3332), (4060, 4060, 5945)), 2, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0401 : BasePool := (.leaf ⟨((2465, 7424, 2668), (-1040,
    -2465, 7820), (7820, -2668, 199)), 2, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0402 : BasePool := (.node gPool6p1_pool1Part0400
    gPool6p1_pool1Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0403 : BasePool := (.node gPool6p1_pool1Part0399
    gPool6p1_pool1Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0404 : BasePool := (.leaf ⟨((-4985, -2876,
    -5932), (-1660, 7745, -2360), (6380, -232, -5249)), 2, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0405 : BasePool := (.leaf ⟨((-8095, 1424, 868),
    (640, 6625, -4900), (-1540, -4732, -6599)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0406 : BasePool := (.node gPool6p1_pool1Part0404
    gPool6p1_pool1Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0407 : BasePool := (.leaf ⟨((-6265, 4508,
    2956), (1180, 5569, -5992), (-5260, -4120, -4865)), 2, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0408 : BasePool := (.leaf ⟨((-8135, -20, 1460),
    (-340, 8063, -1784), (-1420, -1816, -7937)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0409 : BasePool := (.node gPool6p1_pool1Part0407
    gPool6p1_pool1Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0410 : BasePool := (.node gPool6p1_pool1Part0406
    gPool6p1_pool1Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0411 : BasePool := (.node gPool6p1_pool1Part0403
    gPool6p1_pool1Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0412 : BasePool := (.node gPool6p1_pool1Part0396
    gPool6p1_pool1Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0413 : BasePool := (.leaf ⟨((2695, 7732, 1124), (-7660,
    2849,
    -1232), (-1540, -640, 8095)), 2, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0414 : BasePool := (.leaf ⟨((3265, 6328, 4196), (-3080,
    -3071,
    7028), (6940, -4340, 1145)), 2, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0415 : BasePool := (.node gPool6p1_pool1Part0413
    gPool6p1_pool1Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0416 : BasePool := (.leaf ⟨((-1145, -5996, -5572), (4340,
    -5215, 4720), (-6940, -2272, 3871)), 2, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0417 : BasePool := (.leaf ⟨((-7945, 248, -2264), (-1160,
    -7511, 3248), (-1960, 3440, 7255)), 2, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0418 : BasePool := (.node gPool6p1_pool1Part0416
    gPool6p1_pool1Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0419 : BasePool := (.node gPool6p1_pool1Part0415
    gPool6p1_pool1Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0420 : BasePool := (.leaf ⟨((-7745, -2876, -232), (-1660,
    4985, -6380), (2360, -5932, -5249)), 2, 6, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0421 : BasePool := (.leaf ⟨((-5855, -3968, -4276), (-3760,
    7199, -1532), (4460, 860, -6905)), 2, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0422 : BasePool := (.node gPool6p1_pool1Part0420
    gPool6p1_pool1Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0423 : BasePool := (.leaf ⟨((2815, 5260, 5720), (-7540,
    377,
    3364), (1880, -6364, 4927)), 2, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0424 : BasePool := (.leaf ⟨((6905, 4172, -1796), (140,
    3071,
    7672), (4540, -6440, 2495)), 2, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0425 : BasePool := (.node gPool6p1_pool1Part0423
    gPool6p1_pool1Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0426 : BasePool := (.node gPool6p1_pool1Part0422
    gPool6p1_pool1Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0427 : BasePool := (.node gPool6p1_pool1Part0419
    gPool6p1_pool1Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0428 : BasePool := (.leaf ⟨((7745, -88, 2884), (2440, 4609,
    -6412), (-1540, 6860, 4345)), 2, 6, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0429 : BasePool := (.leaf ⟨((4985, 6500, -1100), (-5660,
    4927,
    3464), (3380, -1336, 7423)), 2, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0430 : BasePool := (.node gPool6p1_pool1Part0428
    gPool6p1_pool1Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0431 : BasePool := (.leaf ⟨((1505, -976, 8068), (7840,
    2335,
    -1180), (-2140, 7868, 1351)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0432 : BasePool := (.leaf ⟨((3455, 7496, -428), (-6040,
    2495,
    -5060), (-4460, 2428, 6521)), 2, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0433 : BasePool := (.node gPool6p1_pool1Part0431
    gPool6p1_pool1Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0434 : BasePool := (.node gPool6p1_pool1Part0430
    gPool6p1_pool1Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0435 : BasePool := (.leaf ⟨((6985, 2320, -3760), (400,
    -7337,
    -3784), (-4400, 3016, -6313)), 2, 6,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0436 : BasePool := (.leaf ⟨((-575, 4252, 7064), (-7900,
    -2311,
    748), (2360, -6700, 4225)), 2, 6, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0437 : BasePool := (.node gPool6p1_pool1Part0435
    gPool6p1_pool1Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0438 : BasePool := (.leaf ⟨((7415, -1288, -3416), (-3080,
    -6359, -4288), (-1960, 5120, -6185)), 2,
    6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0439 : BasePool := (.leaf ⟨((1865, 7952, 1264), (-7280,
    1111,
    3752), (3440, -1960, 7255)), 2, 6, 12,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0440 : BasePool := (.node gPool6p1_pool1Part0438
    gPool6p1_pool1Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0441 : BasePool := (.node gPool6p1_pool1Part0437
    gPool6p1_pool1Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0442 : BasePool := (.node gPool6p1_pool1Part0434
    gPool6p1_pool1Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0443 : BasePool := (.node gPool6p1_pool1Part0427
    gPool6p1_pool1Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0444 : BasePool := (.node gPool6p1_pool1Part0412
    gPool6p1_pool1Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0445 : BasePool := (.leaf ⟨((7225, 3196, -2428), (3140,
    -7615,
    -680), (-2500, -328, -7871)), 2, 6, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0446 : BasePool := (.leaf ⟨((2465, 3188, 7216), (-6380,
    -3641,
    3788), (4640, -6700, 1375)), 2, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0447 : BasePool := (.node gPool6p1_pool1Part0445
    gPool6p1_pool1Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0448 : BasePool := (.leaf ⟨((-7945, 872, 2104), (1960,
    -1271,
    7928), (1160, 8120, 1015)), 2, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0449 : BasePool := (.leaf ⟨((7465, 3520, 440), (-3520,
    7223,
    1936),
    (440, -1936, 8023)), 2, 6, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0450 : BasePool := (.node gPool6p1_pool1Part0448
    gPool6p1_pool1Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0451 : BasePool := (.node gPool6p1_pool1Part0447
    gPool6p1_pool1Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0452 : BasePool := (.leaf ⟨((-4985, 2500, -6100), (-5860,
    1823, 5536), (3020, 7664, 673)), 2, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0453 : BasePool := (.leaf ⟨((-6665, 4456, -2008), (-4840,
    -5545,
    3760), (680, 4208, 7081)), 2, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0454 : BasePool := (.node gPool6p1_pool1Part0452
    gPool6p1_pool1Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0455 : BasePool := (.leaf ⟨((6335, 1160, -5180), (-4280,
    5887,
    -3916), (3140, 5684, 5113)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0456 : BasePool := (.leaf ⟨((-6905, 4084, 1988), (-4340,
    -4865,
    -5080), (-1340, -5288, 6209)), 2, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0457 : BasePool := (.node gPool6p1_pool1Part0455
    gPool6p1_pool1Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0458 : BasePool := (.node gPool6p1_pool1Part0454
    gPool6p1_pool1Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0459 : BasePool := (.node gPool6p1_pool1Part0451
    gPool6p1_pool1Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0460 : BasePool := (.leaf ⟨((4865, 2744,
    -6092), (2440, -7745, -1540), (-6220, -892, -5369)), 2, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0461 : BasePool := (.leaf ⟨((505, -596,
    8228), (8140, 1375, -400), (-1340, 8128, 671)), 2, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0462 : BasePool := (.node gPool6p1_pool1Part0460
    gPool6p1_pool1Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0463 : BasePool := (.leaf ⟨((-7105, -676,
    4168), (4060, -3335, 6380), (1160, 7532, 3199)), 2, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0464 : BasePool := (.leaf ⟨((4985, 1660, 6380),
    (2876, -7745, -232), (5932, 2360, -5249)), 3, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0465 : BasePool := (.node gPool6p1_pool1Part0463
    gPool6p1_pool1Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0466 : BasePool := (.node gPool6p1_pool1Part0462
    gPool6p1_pool1Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0467 : BasePool := (.leaf ⟨((-8191,
    -1100, -88), (1012, -7225, -3884), (440, -3860, 7295)), 3, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0468 : BasePool := (.leaf ⟨((6559, 1820,
    -4688), (-4988, 3335, -5684), (640, 7340, 3745)), 3, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0469 : BasePool := (.node gPool6p1_pool1Part0467
    gPool6p1_pool1Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0470 : BasePool := (.leaf ⟨((-7511, 3440,
    -248), (3248, 7255, 2264), (1160, 1960, -7945)), 3, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0471 : BasePool := (.leaf ⟨((7687, -1420, -2684),
    (3020, 2815, 7160), (-316, -7640, 3137)), 3, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0472 : BasePool := (.node gPool6p1_pool1Part0470
    gPool6p1_pool1Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0473 : BasePool := (.node gPool6p1_pool1Part0469
    gPool6p1_pool1Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0474 : BasePool := (.node gPool6p1_pool1Part0466
    gPool6p1_pool1Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0475 : BasePool := (.node gPool6p1_pool1Part0459
    gPool6p1_pool1Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0476 : BasePool := (.leaf ⟨((-4897, -6380, 1904), (1460,
    -3335, -7420), (6496, -4060, 3103)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0477 : BasePool := (.leaf ⟨((-1247, 1100, -8096), (6380,
    -4985, -1660), (-5104, -6500, -97)), 3, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0478 : BasePool := (.node gPool6p1_pool1Part0476
    gPool6p1_pool1Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0479 : BasePool := (.leaf ⟨((-1823, -3280, -7364), (-640,
    7585, -3220), (8036, -140, -1927)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0480 : BasePool := (.leaf ⟨((-6815, 4640, 580), (-4304,
    -6625,
    2428), (1828, 1700, 7879)), 3, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0481 : BasePool := (.node gPool6p1_pool1Part0479
    gPool6p1_pool1Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0482 : BasePool := (.node gPool6p1_pool1Part0478
    gPool6p1_pool1Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0483 : BasePool := (.leaf ⟨((-6047, -3760, -4196), (4640,
    -6815, -580), (-3196, -2780, 7097)), 3,
    2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0484 : BasePool := (.leaf ⟨((7255, -3760, 1240), (-496,
    1705,
    8072), (-3928, -7160, 1271)), 3, 2, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0485 : BasePool := (.node gPool6p1_pool1Part0483
    gPool6p1_pool1Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0486 : BasePool := (.leaf ⟨((-6943, -3440, 2876), (-1760,
    -2785, -7580), (4124, -6980, 1607)), 3, 2,
    16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0487 : BasePool := (.leaf ⟨((5761, 4820, 3448), (-3052,
    6535,
    -4036), (-5080, 1540, 6335)), 3, 2, 18,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0488 : BasePool := (.node gPool6p1_pool1Part0486
    gPool6p1_pool1Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0489 : BasePool := (.node gPool6p1_pool1Part0485
    gPool6p1_pool1Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0490 : BasePool := (.node gPool6p1_pool1Part0482
    gPool6p1_pool1Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0491 : BasePool := (.leaf ⟨((2345, 7840, 1160), (-7136,
    2615,
    -3248), (-3448, -80,
    7511)), 3, 2, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0492 : BasePool := (.leaf ⟨((6335, -1160, 5180), (-1816,
    7105,
    3812), (-4988, -4060,
    5191)), 3, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0493 : BasePool := (.node gPool6p1_pool1Part0491
    gPool6p1_pool1Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0494 : BasePool := (.leaf ⟨((-3335, -4060, -6380), (7556,
    -1505, -2992), (308,
    -7040, 4319)), 3, 2, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0495 : BasePool := (.leaf ⟨((5281, -6100, 1792), (-5708,
    -5575, -2156), (2800, 140,
    -7775)), 3, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0496 : BasePool := (.node gPool6p1_pool1Part0494
    gPool6p1_pool1Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0497 : BasePool := (.node gPool6p1_pool1Part0493
    gPool6p1_pool1Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0498 : BasePool := (.leaf ⟨((5879, 2440, -5272), (-1928,
    7895,
    1504),
    (5480, 160, 6185)), 3, 3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0499 : BasePool := (.leaf ⟨((-7295, -2260, 3160), (1964,
    3655,
    7148), (-3352,
    7060, -2689)), 3, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0500 : BasePool := (.node gPool6p1_pool1Part0498
    gPool6p1_pool1Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0501 : BasePool := (.leaf ⟨((-3103, 4060, -6496), (1540,
    -6535, -4820),
    (-7504, -3020, 1697)), 3, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0502 : BasePool := (.leaf ⟨((7937, 1420, -1816), (-1460,
    8135,
    -20), (1784,
    340, 8063)), 3, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0503 : BasePool := (.node gPool6p1_pool1Part0501
    gPool6p1_pool1Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0504 : BasePool := (.node gPool6p1_pool1Part0500
    gPool6p1_pool1Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0505 : BasePool := (.node gPool6p1_pool1Part0497
    gPool6p1_pool1Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0506 : BasePool := (.node gPool6p1_pool1Part0490
    gPool6p1_pool1Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0507 : BasePool := (.node gPool6p1_pool1Part0475
    gPool6p1_pool1Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0508 : BasePool := (.node gPool6p1_pool1Part0444
    gPool6p1_pool1Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0509 : BasePool := (.node gPool6p1_pool1Part0381
    gPool6p1_pool1Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p1_pool1Part0510 : BasePool := (.node gPool6p1_pool1Part0254
    gPool6p1_pool1Part0509)

/-- Generated certificate root. -/
noncomputable def pool1 : BasePool := gPool6p1_pool1Part0510

theorem pool1_ok : poolValid 19 29 dirs19 dirs29 pool1 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
