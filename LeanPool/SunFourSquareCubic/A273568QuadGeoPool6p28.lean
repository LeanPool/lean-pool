/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool6p28 case. -/
noncomputable abbrev gPool6p28_pool28Part0000 : BasePool := (.leaf ⟨((6003, 5646, -630), (-2610,
    3555, 6990), (5046, -4878, 4365)), 0, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0001 : BasePool := (.leaf ⟨((2547, -5046, -6030), (-1350,
    -6525, 4890), (-7746, -522, -2835)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0002 : BasePool := (.node gPool6p28_pool28Part0000
    gPool6p28_pool28Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0003 : BasePool := (.leaf ⟨((-7389, 3702, -90), (2502,
    5139, 5970), (2730, 5310, -5715)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0004 : BasePool := (.leaf ⟨((-435, -7470, -3510), (-6786,
    -1677,
    4410), (-4698, 3114, -6045)), 0, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0005 : BasePool := (.node gPool6p28_pool28Part0003
    gPool6p28_pool28Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0006 : BasePool := (.node gPool6p28_pool28Part0002
    gPool6p28_pool28Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0007 : BasePool := (.leaf ⟨((-621, -8022, -1890),
    (-6678, -621, 4830), (-4830, 1890, -6435)), 0, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0008 : BasePool := (.leaf ⟨((-7101, 1218, -4050),
    (3618, -2349, -7050), (-2190, -7830, 1485)), 0, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0009 : BasePool := (.node gPool6p28_pool28Part0007
    gPool6p28_pool28Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0010 : BasePool := (.leaf ⟨((45, -5886, 5802),
    (-6990, -3123, -3114), (4410, -4890, -4995)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0011 : BasePool := (.leaf ⟨((4365, -4878, 5046),
    (-6990, -3555, 2610), (630, -5646, -6003)), 0, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0012 : BasePool := (.node gPool6p28_pool28Part0010
    gPool6p28_pool28Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0013 : BasePool := (.node gPool6p28_pool28Part0009
    gPool6p28_pool28Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0014 : BasePool := (.node gPool6p28_pool28Part0006
    gPool6p28_pool28Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0015 : BasePool := (.leaf ⟨((8205, 522, 846), (90, -7395,
    3690), (990, -3654, -7347)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0016 : BasePool := (.leaf ⟨((-2835,
    2670, -7290), (-6030, 4131, 3858), (4890, 6642, 531)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0017 : BasePool := (.node gPool6p28_pool28Part0015
    gPool6p28_pool28Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0018 : BasePool := (.leaf ⟨((-1725,
    -7686, 2502), (4950, -3027, -5886), (6390, 270, 5235)), 0, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0019 : BasePool := (.leaf ⟨((-5715, 1758,
    -5706), (-5310, 2115, 5970), (2730, 7794, -333)), 0, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0020 : BasePool := (.node gPool6p28_pool28Part0018
    gPool6p28_pool28Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0021 : BasePool := (.node gPool6p28_pool28Part0017
    gPool6p28_pool28Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0022 : BasePool := (.leaf ⟨((-2115, 5970, 5310), (3870,
    5571, -4722), (-6990, 1278, -4221)), 0, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0023 : BasePool := (.leaf ⟨((-1245, -1782, 7974), (-7290,
    3885, -270), (-3690, -7074, -2157)), 0, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0024 : BasePool := (.node gPool6p28_pool28Part0022
    gPool6p28_pool28Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0025 : BasePool := (.leaf ⟨((-7875, 186, -2502), (-2250,
    3123, 7314), (1110, 7650, -2925)), 0, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0026 : BasePool := (.leaf ⟨((4365, -6210, 3270), (6990,
    3501, -2682), (630, 4182, 7101)), 0, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0027 : BasePool := (.node gPool6p28_pool28Part0025
    gPool6p28_pool28Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0028 : BasePool := (.node gPool6p28_pool28Part0024
    gPool6p28_pool28Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0029 : BasePool := (.node gPool6p28_pool28Part0021
    gPool6p28_pool28Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0030 : BasePool := (.node gPool6p28_pool28Part0014
    gPool6p28_pool28Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0031 : BasePool := (.leaf ⟨((7965, -1914, -1098), (1530,
    1827, 7914), (-1590, -7830, 2115)),
    0, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0032 : BasePool := (.leaf ⟨((5235, -5274, -3618), (-1530,
    3507, -7326), (6210, 5310, 1245)), 0, 6,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0033 : BasePool := (.node gPool6p28_pool28Part0031
    gPool6p28_pool28Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0034 : BasePool := (.leaf ⟨((-435, 6786, -4698), (7470,
    -1677, -3114), (-3510, -4410, -6045)), 0,
    6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0035 : BasePool := (.leaf ⟨((-4995, 6066, 2562), (-2190,
    -4563, 6534), (6210, 3270, 4365)), 0, 6, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0036 : BasePool := (.node gPool6p28_pool28Part0034
    gPool6p28_pool28Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0037 : BasePool := (.node gPool6p28_pool28Part0033
    gPool6p28_pool28Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0038 : BasePool := (.leaf ⟨((435, -8154, -1278), (-7830,
    -3,
    -2646), (2610, 1350, -7725)),
    0, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0039 : BasePool := (.leaf ⟨((3357, 4026, -6390), (7290,
    -3555, 1590), (-1974, -6282, -4995)), 0,
    1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0040 : BasePool := (.node gPool6p28_pool28Part0038
    gPool6p28_pool28Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0041 : BasePool := (.leaf ⟨((435, 7830, -2610), (8154,
    -3,
    1350), (1278, -2646, -7725)), 0, 1,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0042 : BasePool := (.leaf ⟨((2349, -7218, -3270), (-1218,
    -3699, 7290), (-7830, -1590, -2115)), 0, 1, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0043 : BasePool := (.node gPool6p28_pool28Part0041
    gPool6p28_pool28Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0044 : BasePool := (.node gPool6p28_pool28Part0040
    gPool6p28_pool28Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0045 : BasePool := (.node gPool6p28_pool28Part0037
    gPool6p28_pool28Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0046 : BasePool := (.leaf ⟨((-3, 8046, 1890), (6210,
    -1245,
    5310), (5454, 1422,
    -6045)), 0, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0047 : BasePool := (.leaf ⟨((-7101, 4182, 630), (-2682,
    -3501, -6990), (-3270, -6210,
    4365)), 0, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0048 : BasePool := (.node gPool6p28_pool28Part0046
    gPool6p28_pool28Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0049 : BasePool := (.leaf ⟨((2835, 7530, 1890), (7434,
    -3213, 1650), (2238, 1134,
    -7875)), 0, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0050 : BasePool := (.leaf ⟨((-531, 6642, 4890), (3858,
    -4131, 6030), (7290, 2670,
    -2835)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0051 : BasePool := (.node gPool6p28_pool28Part0049
    gPool6p28_pool28Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0052 : BasePool := (.node gPool6p28_pool28Part0048
    gPool6p28_pool28Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0053 : BasePool := (.leaf ⟨((6003, 354, 5670), (2610,
    7155,
    -3210),
    (-5046, 4122, 5085)), 0, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0054 : BasePool := (.leaf ⟨((-3357, -7290, 1974), (4026,
    -3555, -6282),
    (6390, -1590, 4995)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0055 : BasePool := (.node gPool6p28_pool28Part0053
    gPool6p28_pool28Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0056 : BasePool := (.leaf ⟨((-435, 2610, -7830), (-1278,
    7725, 2646),
    (8154, 1350, -3)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0057 : BasePool := (.leaf ⟨((-6003, 1590, -5454), (3654,
    -4995, -5478), (-4350,
    -6390, 2925)), 0, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0058 : BasePool := (.node gPool6p28_pool28Part0056
    gPool6p28_pool28Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0059 : BasePool := (.node gPool6p28_pool28Part0055
    gPool6p28_pool28Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0060 : BasePool := (.node gPool6p28_pool28Part0052
    gPool6p28_pool28Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0061 : BasePool := (.node gPool6p28_pool28Part0045
    gPool6p28_pool28Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0062 : BasePool := (.node gPool6p28_pool28Part0030
    gPool6p28_pool28Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0063 : BasePool := (.leaf ⟨((-6531, 4590,
    2142), (-4590, -3885, -5670), (-2142, -5670, 5619)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0064 : BasePool := (.leaf ⟨((-2643, 7830,
    126), (1674, 435, 8082), (7650, 2610, -1725)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0065 : BasePool := (.node gPool6p28_pool28Part0063
    gPool6p28_pool28Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0066 : BasePool := (.leaf ⟨((-1725, 2610,
    -7650), (8082, 435, -1674), (-126, -7830, -2643)), 0, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0067 : BasePool := (.leaf ⟨((5613, 5310, -2934),
    (5634, -6045, -162), (-2250, -1890, -7725)), 0, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0068 : BasePool := (.node gPool6p28_pool28Part0066
    gPool6p28_pool28Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0069 : BasePool := (.node gPool6p28_pool28Part0065
    gPool6p28_pool28Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0070 : BasePool := (.leaf ⟨((-6861,
    3870, -2502), (2610, -435, -7830), (-3798, -7290, -861)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0071 : BasePool := (.leaf ⟨((7587,
    -3210, -666), (234, 2205, -7962), (3270, 7290, 2115)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0072 : BasePool := (.node gPool6p28_pool28Part0070
    gPool6p28_pool28Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0073 : BasePool := (.leaf ⟨((-2835,
    -4890, 6030), (522, -6525, -5046), (7746, -1350, 2547)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0074 : BasePool := (.leaf ⟨((-7827, 2610,
    486), (2286, 7395, -2898), (-1350, -2610, -7725)), 0, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0075 : BasePool := (.node gPool6p28_pool28Part0073
    gPool6p28_pool28Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0076 : BasePool := (.node gPool6p28_pool28Part0072
    gPool6p28_pool28Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0077 : BasePool := (.node gPool6p28_pool28Part0069
    gPool6p28_pool28Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0078 : BasePool := (.leaf ⟨((4131, 6642, 2670), (-3858,
    -531, 7290), (6030, -4890, 2835)), 0, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0079 : BasePool := (.leaf ⟨((3459, 738, 7470), (-7038,
    -2541, 3510), (2610, -7830, -435)), 0, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0080 : BasePool := (.node gPool6p28_pool28Part0078
    gPool6p28_pool28Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0081 : BasePool := (.leaf ⟨((3357, 6174, 4350), (-5970,
    5085, -2610), (-4626, -2082, 6525)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0082 : BasePool := (.leaf ⟨((819, 7158, -4050), (-1242,
    4131, 7050), (8130, -90, 1485)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0083 : BasePool := (.node gPool6p28_pool28Part0081
    gPool6p28_pool28Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0084 : BasePool := (.node gPool6p28_pool28Part0080
    gPool6p28_pool28Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0085 : BasePool := (.leaf ⟨((915, 8190, -630), (8190,
    -861,
    702), (630, -702, -8211)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0086 : BasePool := (.leaf ⟨((-45, -7218, 4026), (6990,
    2115,
    3870), (-4410, 3426, 6093)), 0, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0087 : BasePool := (.node gPool6p28_pool28Part0085
    gPool6p28_pool28Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0088 : BasePool := (.leaf ⟨((45, -7722, -2946), (1110,
    2925,
    -7650), (8190, -354, 1053)), 0, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0089 : BasePool := (.leaf ⟨((-3885,
    1782, -7074), (7290, 1245, -3690), (270, -7974, -2157)), 0, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0090 : BasePool := (.node gPool6p28_pool28Part0088
    gPool6p28_pool28Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0091 : BasePool := (.node gPool6p28_pool28Part0087
    gPool6p28_pool28Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0092 : BasePool := (.node gPool6p28_pool28Part0084
    gPool6p28_pool28Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0093 : BasePool := (.node gPool6p28_pool28Part0077
    gPool6p28_pool28Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0094 : BasePool := (.leaf ⟨((-2115, 5310, -5970), (6990,
    4221, 1278), (3870, -4722, -5571)), 0, 5,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0095 : BasePool := (.leaf ⟨((2115, 7914, -1098), (7830,
    -1827, 1914), (1590, -1530, -7965)), 0, 5, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0096 : BasePool := (.node gPool6p28_pool28Part0094
    gPool6p28_pool28Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0097 : BasePool := (.leaf ⟨((-6435, 1890, -4830), (-4830,
    621, 6678), (1890, 8022, 621)), 0, 5, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0098 : BasePool := (.leaf ⟨((5235, -6390, -270), (4950,
    4269, -5058), (4050, 3042, 6531)), 0, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0099 : BasePool := (.node gPool6p28_pool28Part0097
    gPool6p28_pool28Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0100 : BasePool := (.node gPool6p28_pool28Part0096
    gPool6p28_pool28Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0101 : BasePool := (.leaf ⟨((-435, -4698, 6786), (-3510,
    -6045, -4410), (7470, -3114, -1677)), 0,
    5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0102 : BasePool := (.leaf ⟨((2835, -7434, -2238), (-7530,
    -3213, 1134), (-1890, 1650, -7875)), 0, 6,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0103 : BasePool := (.node gPool6p28_pool28Part0101
    gPool6p28_pool28Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0104 : BasePool := (.leaf ⟨((5235, 6210, -1530), (-4050,
    4749, 5418), (4950, -2682, 6051)), 0, 6,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0105 : BasePool := (.leaf ⟨((-5715, 90, -5970), (2730,
    7389,
    -2502), (5310, -3702, -5139)), 0, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0106 : BasePool := (.node gPool6p28_pool28Part0104
    gPool6p28_pool28Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0107 : BasePool := (.node gPool6p28_pool28Part0103
    gPool6p28_pool28Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0108 : BasePool := (.node gPool6p28_pool28Part0100
    gPool6p28_pool28Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0109 : BasePool := (.leaf ⟨((-2835, 3006, -7158), (2670,
    7533, 2106), (7290, -1590,
    -3555)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0110 : BasePool := (.leaf ⟨((5235, -2502, 5886), (6390,
    1725, -4950), (270, 7686, 3027)),
    0, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0111 : BasePool := (.node gPool6p28_pool28Part0109
    gPool6p28_pool28Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0112 : BasePool := (.leaf ⟨((45, 7722, -2946), (-1110,
    2925,
    7650), (8190, 354, 1053)), 0,
    6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0113 : BasePool := (.leaf ⟨((-3265, 7580, 440), (6628,
    3079,
    -3860), (-3704, -1172, -7295)), 1, 1, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0114 : BasePool := (.node gPool6p28_pool28Part0112
    gPool6p28_pool28Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0115 : BasePool := (.node gPool6p28_pool28Part0111
    gPool6p28_pool28Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0116 : BasePool := (.leaf ⟨((7367, -2044, 3140), (3556,
    1633, -7280), (1180, 7840, 2335)),
    1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0117 : BasePool := (.leaf ⟨((-4255, 5060, -4960), (1628,
    6329, 5060), (6896, 1628, -4255)), 1, 1, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0118 : BasePool := (.node gPool6p28_pool28Part0116
    gPool6p28_pool28Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0119 : BasePool := (.leaf ⟨((-5951, 2332, -5240), (-2020,
    6215, 5060), (5368, 4924, -3905)), 1, 1,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0120 : BasePool := (.leaf ⟨((1375, 6700, -4640), (-7988,
    2041, 580), (1616, 4388, 6815)), 1, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0121 : BasePool := (.node gPool6p28_pool28Part0119
    gPool6p28_pool28Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0122 : BasePool := (.node gPool6p28_pool28Part0118
    gPool6p28_pool28Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0123 : BasePool := (.node gPool6p28_pool28Part0115
    gPool6p28_pool28Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0124 : BasePool := (.node gPool6p28_pool28Part0108
    gPool6p28_pool28Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0125 : BasePool := (.node gPool6p28_pool28Part0093
    gPool6p28_pool28Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0126 : BasePool := (.node gPool6p28_pool28Part0062
    gPool6p28_pool28Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0127 : BasePool := (.leaf ⟨((-2057, 4024, -6920), (7624,
    -1193, -2960), (-2440, -7120, -3415)), 1, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0128 : BasePool := (.leaf ⟨((4729, -1628, 6580), (4060,
    7105, -1160), (-5428, 3896, 4865)), 1, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0129 : BasePool := (.node gPool6p28_pool28Part0127
    gPool6p28_pool28Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0130 : BasePool := (.leaf ⟨((3871, 3328, -6500),
    (-7280, 2335, -3140), (572, 7196, 4025)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0131 : BasePool := (.leaf ⟨((-1823, -7364, 3280), (-8036,
    1927, -140), (-640, -3220, -7585)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0132 : BasePool := (.node gPool6p28_pool28Part0130
    gPool6p28_pool28Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0133 : BasePool := (.node gPool6p28_pool28Part0129
    gPool6p28_pool28Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0134 : BasePool := (.leaf ⟨((1537, 8116, 280),
    (-116, -263, 8260), (8120, -1540, 65)), 1, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0135 : BasePool := (.leaf ⟨((-8063, 1816, -20), (-1784,
    -7937, -1460), (-340, -1420, 8135)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0136 : BasePool := (.node gPool6p28_pool28Part0134
    gPool6p28_pool28Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0137 : BasePool := (.leaf ⟨((967, -7244, -3860),
    (3244, -3233, 6880), (-7540, -2320, 2465)), 1, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0138 : BasePool := (.leaf ⟨((7721, -2272, 1880),
    (-1120, 2615, 7760), (-2728, -7504, 2135)), 1, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0139 : BasePool := (.node gPool6p28_pool28Part0137
    gPool6p28_pool28Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0140 : BasePool := (.node gPool6p28_pool28Part0136
    gPool6p28_pool28Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0141 : BasePool := (.node gPool6p28_pool28Part0133
    gPool6p28_pool28Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0142 : BasePool := (.leaf ⟨((4001, 6668, -2800), (7060,
    -4295, -140), (-1568, -2324, -7775)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0143 : BasePool := (.leaf ⟨((1991, -6412, 4820), (6580,
    -1535, -4760), (4588, 4984, 4735)), 1, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0144 : BasePool := (.node gPool6p28_pool28Part0142
    gPool6p28_pool28Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0145 : BasePool := (.leaf ⟨((-673, -8140, -1264), (-6740,
    -185, 4780), (-4736, 1420, -6623)), 1, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0146 : BasePool := (.leaf ⟨((6535, -5060, -20), (4124,
    5345,
    -4768), (2932, 3760, 6751)), 1, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0147 : BasePool := (.node gPool6p28_pool28Part0145
    gPool6p28_pool28Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0148 : BasePool := (.node gPool6p28_pool28Part0144
    gPool6p28_pool28Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0149 : BasePool := (.leaf ⟨((-2617, 7820, -556), (6380,
    2465, 4640), (4556, 1040, -6817)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0150 : BasePool := (.leaf ⟨((1111, -7280, -3752), (7952,
    1865, -1264), (1960, -3440, 7255)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0151 : BasePool := (.node gPool6p28_pool28Part0149
    gPool6p28_pool28Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0152 : BasePool := (.leaf ⟨((-5063, 3220, -5684), (-3500,
    4735, 5800), (5516, 5960, -1537)), 1, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0153 : BasePool := (.leaf ⟨((7225, -3140, 2500), (3196,
    7615, 328), (-2428, 680, 7871)), 1, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0154 : BasePool := (.node gPool6p28_pool28Part0152
    gPool6p28_pool28Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0155 : BasePool := (.node gPool6p28_pool28Part0151
    gPool6p28_pool28Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0156 : BasePool := (.node gPool6p28_pool28Part0148
    gPool6p28_pool28Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0157 : BasePool := (.node gPool6p28_pool28Part0141
    gPool6p28_pool28Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0158 : BasePool := (.leaf ⟨((5191, -5180, -3812), (4988,
    6335, -1816), (4060, -1160, 7105)),
    1, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0159 : BasePool := (.leaf ⟨((185, -7540, 3380), (5356,
    -2465, -5792), (6292, 2320, 4831)), 1, 2,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0160 : BasePool := (.node gPool6p28_pool28Part0158
    gPool6p28_pool28Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0161 : BasePool := (.leaf ⟨((2783, -6160, -4756), (640,
    5215, -6380), (7756, 1780, 2233)), 1, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0162 : BasePool := (.leaf ⟨((1375, -6860, -4400), (4564,
    4345, -5348), (6752, -1540, 4511)), 1, 2, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0163 : BasePool := (.node gPool6p28_pool28Part0161
    gPool6p28_pool28Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0164 : BasePool := (.node gPool6p28_pool28Part0160
    gPool6p28_pool28Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0165 : BasePool := (.leaf ⟨((4487, -6940, 116), (4900,
    3265,
    5800), (-4916, -3080, 5887)),
    1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0166 : BasePool := (.leaf ⟨((3961, -6380, -3452), (7052,
    2465, 3536), (-1700, -4640, 6625)), 1, 2,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0167 : BasePool := (.node gPool6p28_pool28Part0165
    gPool6p28_pool28Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0168 : BasePool := (.leaf ⟨((5503, 4780, -3896), (-6100,
    4985, -2500), (904, 4540, 6847)), 1, 2,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0169 : BasePool := (.leaf ⟨((4409, -5860, 3812), (388,
    4705,
    6784), (-6980, -3440, 2785)), 1, 2, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0170 : BasePool := (.node gPool6p28_pool28Part0168
    gPool6p28_pool28Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0171 : BasePool := (.node gPool6p28_pool28Part0167
    gPool6p28_pool28Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0172 : BasePool := (.node gPool6p28_pool28Part0164
    gPool6p28_pool28Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0173 : BasePool := (.leaf ⟨((4487, -4900, 4916), (6940,
    3265, -3080), (-116, 5800,
    5887)), 1, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0174 : BasePool := (.leaf ⟨((2401, 7900, -368), (-7868,
    2425, 724), (800, 140, 8225)), 1,
    3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0175 : BasePool := (.node gPool6p28_pool28Part0173
    gPool6p28_pool28Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0176 : BasePool := (.leaf ⟨((545, 7340, -3760), (-6796,
    -1735, -4372), (-4672, 3380, 5921)),
    1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0177 : BasePool := (.leaf ⟨((5047, -1760, 6304), (-800,
    7735, 2800), (-6496, -2320, 4553)), 1, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0178 : BasePool := (.node gPool6p28_pool28Part0176
    gPool6p28_pool28Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0179 : BasePool := (.node gPool6p28_pool28Part0175
    gPool6p28_pool28Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0180 : BasePool := (.leaf ⟨((-2695, -7660, -1540),
    (-3244,
    -385, 7592), (-7108, 3080,
    -2881)), 1, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0181 : BasePool := (.leaf ⟨((3655, 7060, 2260), (116,
    2465,
    -7888), (-7412, 3520, 991)),
    1, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0182 : BasePool := (.node gPool6p28_pool28Part0180
    gPool6p28_pool28Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0183 : BasePool := (.leaf ⟨((-4511, 1540, -6752), (5348,
    -4345, -4564), (-4400, -6860,
    1375)), 1, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0184 : BasePool := (.leaf ⟨((7039, -3500, -2552), (-2348,
    -7175, 3364), (-3640, -2140,
    -7105)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0185 : BasePool := (.node gPool6p28_pool28Part0183
    gPool6p28_pool28Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0186 : BasePool := (.node gPool6p28_pool28Part0182
    gPool6p28_pool28Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0187 : BasePool := (.node gPool6p28_pool28Part0179
    gPool6p28_pool28Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0188 : BasePool := (.node gPool6p28_pool28Part0172
    gPool6p28_pool28Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0189 : BasePool := (.node gPool6p28_pool28Part0157
    gPool6p28_pool28Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0190 : BasePool := (.leaf ⟨((3713, -1000, 7316),
    (6280, 4735, -2540), (-3884, 6700, 2887)), 1, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0191 : BasePool := (.leaf ⟨((-4417, 6920, 956), (1400,
    1985, -7900), (-6844, -4060, -2233)), 1, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0192 : BasePool := (.node gPool6p28_pool28Part0190
    gPool6p28_pool28Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0193 : BasePool := (.leaf ⟨((1079, -5440, 6128),
    (8128, 1495, -104), (-1040, 6040, 5545)), 1, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0194 : BasePool := (.leaf ⟨((-7417, 3020, -2044), (-140,
    -4865, -6680), (-3644, -5960, 4417)), 1, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0195 : BasePool := (.node gPool6p28_pool28Part0193
    gPool6p28_pool28Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0196 : BasePool := (.node gPool6p28_pool28Part0192
    gPool6p28_pool28Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0197 : BasePool := (.leaf ⟨((-2759, 7780,
    412), (7612, 2785, -1616), (-1660, -160, -8095)), 1, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0198 : BasePool := (.leaf ⟨((4609, -6860, 88),
    (-6412, -4345, -2884), (2440, 1540, -7745)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0199 : BasePool := (.node gPool6p28_pool28Part0197
    gPool6p28_pool28Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0200 : BasePool := (.leaf ⟨((7337, -2320,
    -3016), (-400, -6985, 4400), (-3784, -3760, -6313)), 1, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0201 : BasePool := (.leaf ⟨((2111, 4280,
    -6748), (4648, -6335, -2564), (-6500, -3140, -4025)), 1, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0202 : BasePool := (.node gPool6p28_pool28Part0200
    gPool6p28_pool28Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0203 : BasePool := (.node gPool6p28_pool28Part0199
    gPool6p28_pool28Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0204 : BasePool := (.node gPool6p28_pool28Part0196
    gPool6p28_pool28Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0205 : BasePool := (.leaf ⟨((-503, -5960, 5704), (-8200,
    -265, -1000), (904, -5720, -5897)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0206 : BasePool := (.leaf ⟨((3455, -5740, -4840), (2156,
    -4345, 6692), (-7192, -4060, -319)), 1, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0207 : BasePool := (.node gPool6p28_pool28Part0205
    gPool6p28_pool28Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0208 : BasePool := (.leaf ⟨((-5887, 3080, 4916), (-5800,
    -3265, -4900), (116, -6940, 4487)), 1, 3, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0209 : BasePool := (.leaf ⟨((4159, -3812, 6040), (6940,
    505,
    -4460), (1688, 7316, 3455)), 1, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0210 : BasePool := (.node gPool6p28_pool28Part0208
    gPool6p28_pool28Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0211 : BasePool := (.node gPool6p28_pool28Part0207
    gPool6p28_pool28Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0212 : BasePool := (.leaf ⟨((-2345, -7040, 3640), (5632,
    -4151, -4400), (5576, 1232, 5975)), 1, 4,
    5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0213 : BasePool := (.leaf ⟨((4105, 3160, -6440), (-5992,
    -2569, -5080), (-3944, 7192, 1015)), 1, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0214 : BasePool := (.node gPool6p28_pool28Part0212
    gPool6p28_pool28Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0215 : BasePool := (.leaf ⟨((-3593, -6776, -3080),
    (-6776,
    4393, -1760), (3080, 1760, -7465)), 1, 4,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0216 : BasePool := (.leaf ⟨((-2233, 7844, 1340), (-6844,
    -1183, -4480), (-4060, -2320, 6815)), 1, 4, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0217 : BasePool := (.node gPool6p28_pool28Part0215
    gPool6p28_pool28Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0218 : BasePool := (.node gPool6p28_pool28Part0214
    gPool6p28_pool28Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0219 : BasePool := (.node gPool6p28_pool28Part0211
    gPool6p28_pool28Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0220 : BasePool := (.node gPool6p28_pool28Part0204
    gPool6p28_pool28Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0221 : BasePool := (.leaf ⟨((3487, -5216, 5380), (7216,
    3937, -860), (-2020,
    5060, 6215)), 1, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0222 : BasePool := (.leaf ⟨((-6983, 844, -4340), (2156,
    -6433, -4720), (-3860, -5120,
    5215)), 1, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0223 : BasePool := (.node gPool6p28_pool28Part0221
    gPool6p28_pool28Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0224 : BasePool := (.leaf ⟨((-5767, -844, -5860), (5044,
    3583, -5480), (3100,
    -7400, -1985)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0225 : BasePool := (.leaf ⟨((-5951, 5368, 2020), (-5240,
    -3905, -5060), (-2332,
    -4924, 6215)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0226 : BasePool := (.node gPool6p28_pool28Part0224
    gPool6p28_pool28Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0227 : BasePool := (.node gPool6p28_pool28Part0223
    gPool6p28_pool28Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0228 : BasePool := (.leaf ⟨((-671, 8128, -1340), (400,
    1375,
    8140),
    (8228, 596, -505)), 1, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0229 : BasePool := (.leaf ⟨((-3455, -4460, 6040), (428,
    6521, 5060), (-7496,
    2428, -2495)), 1, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0230 : BasePool := (.node gPool6p28_pool28Part0228
    gPool6p28_pool28Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0231 : BasePool := (.leaf ⟨((-185, -6020, -5660), (7868,
    1601, -1960),
    (2524, -5432, 5695)), 1, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0232 : BasePool := (.leaf ⟨((-2233, -4756, 6380), (-7756,
    2783, -640),
    (-1780, -6160, -5215)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0233 : BasePool := (.node gPool6p28_pool28Part0231
    gPool6p28_pool28Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0234 : BasePool := (.node gPool6p28_pool28Part0230
    gPool6p28_pool28Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0235 : BasePool := (.node gPool6p28_pool28Part0227
    gPool6p28_pool28Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0236 : BasePool := (.leaf ⟨((3455, -6040, 4460),
    (-1688, 4159, 6940), (-7316, -3812, 505)), 1, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0237 : BasePool := (.leaf ⟨((1865, -7120, -3760),
    (-7888, -841, -2320), (1616, 4112, -6985)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0238 : BasePool := (.node gPool6p28_pool28Part0236
    gPool6p28_pool28Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0239 : BasePool := (.leaf ⟨((6905, -3940,
    -2260), (-3548, -2111, -7160), (2836, 6952, -3455)), 1, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0240 : BasePool := (.leaf ⟨((-4537, -5884,
    3620), (-6884, 3487, -2960), (580, -4640, -6815)), 1, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0241 : BasePool := (.node gPool6p28_pool28Part0239
    gPool6p28_pool28Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0242 : BasePool := (.node gPool6p28_pool28Part0238
    gPool6p28_pool28Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0243 : BasePool := (.leaf ⟨((-5545, -6040, 1040), (-5912,
    5641, 1240), (-1616, 88, -8105)), 1, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0244 : BasePool := (.leaf ⟨((-1567, 7556, 2960), (-7844,
    -2183, 1420), (2080, -2540, 7585)), 1, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0245 : BasePool := (.node gPool6p28_pool28Part0243
    gPool6p28_pool28Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0246 : BasePool := (.leaf ⟨((5335, -4280, -4640), (5960,
    5417, 1856), (2080, -4544, 6583)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0247 : BasePool := (.leaf ⟨((-65, -7364, -3752), (-8260,
    185, -220), (280, 3748, -7361)), 1, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0248 : BasePool := (.node gPool6p28_pool28Part0246
    gPool6p28_pool28Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0249 : BasePool := (.node gPool6p28_pool28Part0245
    gPool6p28_pool28Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0250 : BasePool := (.node gPool6p28_pool28Part0242
    gPool6p28_pool28Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0251 : BasePool := (.node gPool6p28_pool28Part0235
    gPool6p28_pool28Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0252 : BasePool := (.node gPool6p28_pool28Part0220
    gPool6p28_pool28Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0253 : BasePool := (.node gPool6p28_pool28Part0189
    gPool6p28_pool28Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0254 : BasePool := (.node gPool6p28_pool28Part0126
    gPool6p28_pool28Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0255 : BasePool := (.leaf ⟨((2465, -5524, -5632), (-7540,
    -3385, 20),
    (-2320, 5132, -6049)), 1, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0256 : BasePool := (.leaf ⟨((-6335, 4036, 3448), (-1540,
    -6535, 4820),
    (5080, 3052, 5761)), 1, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0257 : BasePool := (.node gPool6p28_pool28Part0255
    gPool6p28_pool28Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0258 : BasePool := (.leaf ⟨((-2975, -4508, 6256), (-2300,
    6919, 3892),
    (-7360, -340, -3745)), 1, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0259 : BasePool := (.leaf ⟨((185, -7540, 3380), (-7540,
    -1537, -3016),
    (3380, -3016, -6913)), 1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0260 : BasePool := (.node gPool6p28_pool28Part0258
    gPool6p28_pool28Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0261 : BasePool := (.node gPool6p28_pool28Part0257
    gPool6p28_pool28Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0262 : BasePool := (.leaf ⟨((-1735, 1700, -7900), (7900,
    -1343, -2024), (-1700, -7976, -1343)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0263 : BasePool := (.leaf ⟨((-3265, -6940, 3080), (4900,
    -4487, -4916), (5800, -116, 5887)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0264 : BasePool := (.node gPool6p28_pool28Part0262
    gPool6p28_pool28Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0265 : BasePool := (.leaf ⟨((3415, 7312, -1784),
    (-2320, -841, -7888), (-7160, 3760, 1705)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0266 : BasePool := (.leaf ⟨((-2785, 1616, -7612),
    (160, 8095, 1660), (7780, 412, -2759)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0267 : BasePool := (.node gPool6p28_pool28Part0265
    gPool6p28_pool28Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0268 : BasePool := (.node gPool6p28_pool28Part0264
    gPool6p28_pool28Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0269 : BasePool := (.node gPool6p28_pool28Part0261
    gPool6p28_pool28Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0270 : BasePool := (.leaf ⟨((-6535,
    1436, -4852), (-1660, -8095, -160), (-4780, 848, 6689)), 1, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0271 : BasePool := (.leaf ⟨((-4255,
    -7024, 932), (-5440, 3935, 4820), (-4540, 1868, -6649)), 1, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0272 : BasePool := (.node gPool6p28_pool28Part0270
    gPool6p28_pool28Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0273 : BasePool := (.leaf ⟨((505,
    5956, -5708), (-6940, -2785, -3520), (-4460, 5008, 4831)), 1, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0274 : BasePool := (.leaf ⟨((-185, 8260,
    220), (5660, 287, -6016), (-6020, 16, -5663)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0275 : BasePool := (.node gPool6p28_pool28Part0273
    gPool6p28_pool28Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0276 : BasePool := (.node gPool6p28_pool28Part0272
    gPool6p28_pool28Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0277 : BasePool := (.leaf ⟨((-3935,
    724, -7232), (1460, 8135, 20), (7120, -1268, -4001)), 1, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0278 : BasePool := (.leaf ⟨((2135, 7640,
    -2320), (-5080, -553, -6496), (-6160, 3104, 4553)), 1, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0279 : BasePool := (.node gPool6p28_pool28Part0277
    gPool6p28_pool28Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0280 : BasePool := (.leaf ⟨((385,
    -7976, -2132), (-1960, 1985, -7780), (8020, 868, -1799)), 1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0281 : BasePool := (.leaf ⟨((2815, 6964,
    3448), (-7540, 3335, -580), (-1880, -2948, 7489)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0282 : BasePool := (.node gPool6p28_pool28Part0280
    gPool6p28_pool28Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0283 : BasePool := (.node gPool6p28_pool28Part0279
    gPool6p28_pool28Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0284 : BasePool := (.node gPool6p28_pool28Part0276
    gPool6p28_pool28Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0285 : BasePool := (.node gPool6p28_pool28Part0269
    gPool6p28_pool28Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0286 : BasePool := (.leaf ⟨((1985, 6920, -4060), (1400,
    -4417, -6844), (-7900, 956, -2233)), 1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0287 : BasePool := (.leaf ⟨((505, -8228, -596), (1340,
    671,
    -8128), (8140, 400, 1375)), 1, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0288 : BasePool := (.node gPool6p28_pool28Part0286
    gPool6p28_pool28Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0289 : BasePool := (.leaf ⟨((4345, -5348, 4564), (1540,
    -4511, -6752), (6860, 4400, -1375)), 1, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0290 : BasePool := (.leaf ⟨((65, 6440, 5180), (3640,
    -4673,
    5764), (7420, 2236, -2873)), 1, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0291 : BasePool := (.node gPool6p28_pool28Part0289
    gPool6p28_pool28Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0292 : BasePool := (.node gPool6p28_pool28Part0288
    gPool6p28_pool28Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0293 : BasePool := (.leaf ⟨((-1535, -4760, 6580), (4760,
    -5953, -3196), (6580, 3196, 3847)), 1, 6, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0294 : BasePool := (.leaf ⟨((1697, 6496, -4820), (7504,
    -3103, -1540), (-3020, -4060, -6535)), 4, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0295 : BasePool := (.node gPool6p28_pool28Part0293
    gPool6p28_pool28Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0296 : BasePool := (.leaf ⟨((-2551, -6968, 3640), (3640,
    2345, 7040), (-6968, 3776, 2345)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0297 : BasePool := (.leaf ⟨((-1975, -8000, 640), (5312,
    -809, 6280), (-6016, 1912, 5335)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0298 : BasePool := (.node gPool6p28_pool28Part0296
    gPool6p28_pool28Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0299 : BasePool := (.node gPool6p28_pool28Part0295
    gPool6p28_pool28Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0300 : BasePool := (.node gPool6p28_pool28Part0292
    gPool6p28_pool28Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0301 : BasePool := (.leaf ⟨((4777, -6664, 1040), (6136,
    4823, 2720), (-2800, -800, 7735)),
    4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0302 : BasePool := (.leaf ⟨((-2759, -7612, -1660),
    (-7780,
    2785, 160), (412, 1616, -8095)), 4, 1,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0303 : BasePool := (.node gPool6p28_pool28Part0301
    gPool6p28_pool28Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0304 : BasePool := (.leaf ⟨((4417, -6844, 1400), (-956,
    -2233, -7900), (6920, 4060, -1985)), 4,
    1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0305 : BasePool := (.leaf ⟨((-7127, 2264, -3520), (4136,
    4873, -5240), (640, -6280, -5335)), 4, 1, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0306 : BasePool := (.node gPool6p28_pool28Part0304
    gPool6p28_pool28Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0307 : BasePool := (.node gPool6p28_pool28Part0303
    gPool6p28_pool28Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0308 : BasePool := (.leaf ⟨((-6239, 3248, 4340), (-4480,
    -6815, -1340), (3052, -3364,
    6905)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0309 : BasePool := (.leaf ⟨((-641, 5912, -5740), (8200,
    1025, 140), (812, -5684, -5945)),
    4, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0310 : BasePool := (.node gPool6p28_pool28Part0308
    gPool6p28_pool28Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0311 : BasePool := (.leaf ⟨((-7585, 3220, 640), (3188,
    7609,
    -500), (-784, -212, -8225)),
    4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0312 : BasePool := (.leaf ⟨((-4735, 3220, -5960), (6548,
    4039, -3020), (1736, -6452, -4865)), 4,
    1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0313 : BasePool := (.node gPool6p28_pool28Part0311
    gPool6p28_pool28Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0314 : BasePool := (.node gPool6p28_pool28Part0310
    gPool6p28_pool28Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0315 : BasePool := (.node gPool6p28_pool28Part0307
    gPool6p28_pool28Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0316 : BasePool := (.node gPool6p28_pool28Part0300
    gPool6p28_pool28Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0317 : BasePool := (.node gPool6p28_pool28Part0285
    gPool6p28_pool28Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0318 : BasePool := (.leaf ⟨((-2687, -7816, 20), (-6184,
    2113,
    -5060), (4780, -1660, -6535)), 4, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0319 : BasePool := (.leaf ⟨((223, 7760, -2836), (4640,
    -2465,
    -6380), (-6836, -1420, -4423)), 4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0320 : BasePool := (.node gPool6p28_pool28Part0318
    gPool6p28_pool28Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0321 : BasePool := (.leaf ⟨((-577, -8060, -1736), (8060,
    -185, -1820), (1736, -1820, 7873)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0322 : BasePool := (.leaf ⟨((-5975, 2360, -5200), (1336,
    7895,
    2048), (5552, 640, -6089)), 4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0323 : BasePool := (.node gPool6p28_pool28Part0321
    gPool6p28_pool28Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0324 : BasePool := (.node gPool6p28_pool28Part0320
    gPool6p28_pool28Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0325 : BasePool := (.leaf ⟨((-4705, 5860, -3440),
    (-6404, -2425, 4628), (2272, 5300, 5921)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0326 : BasePool := (.leaf ⟨((-6847, 4540, 904), (-2500,
    -4985, 6100), (3896, 4780, 5503)), 4, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0327 : BasePool := (.node gPool6p28_pool28Part0325
    gPool6p28_pool28Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0328 : BasePool := (.leaf ⟨((4001, 7060, -1568), (6668,
    -4295, -2324), (-2800, -140, -7775)), 4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0329 : BasePool := (.leaf ⟨((-2311, 7900, 748), (-4252,
    -575,
    -7064), (-6700, -2360, 4225)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0330 : BasePool := (.node gPool6p28_pool28Part0328
    gPool6p28_pool28Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0331 : BasePool := (.node gPool6p28_pool28Part0327
    gPool6p28_pool28Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0332 : BasePool := (.node gPool6p28_pool28Part0324
    gPool6p28_pool28Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0333 : BasePool := (.leaf ⟨((-3335, 1460,
    -7420), (5684, -4865, -3512), (-4988, -6520, 959)), 4, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0334 : BasePool := (.leaf ⟨((-319, -6920,
    -4508), (-7192, -1985, 3556), (-4060, 4060, -5945)), 4, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0335 : BasePool := (.node gPool6p28_pool28Part0333
    gPool6p28_pool28Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0336 : BasePool := (.leaf ⟨((-3199,
    -6680, -3668), (4568, -4865, 4876), (-6100, -140, 5575)), 4, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0337 : BasePool := (.leaf ⟨((-5063, 5684,
    -3220), (5516, 1537, -5960), (-3500, -5800, -4735)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0338 : BasePool := (.node gPool6p28_pool28Part0336
    gPool6p28_pool28Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0339 : BasePool := (.node gPool6p28_pool28Part0335
    gPool6p28_pool28Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0340 : BasePool := (.leaf ⟨((5129, 6328, -1400), (-1400,
    2825, 7640), (6328, -4504, 2825)), 4, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0341 : BasePool := (.leaf ⟨((-4537, 1516, -6740), (1684,
    8063, 680), (6700, -1000, -4735)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0342 : BasePool := (.node gPool6p28_pool28Part0340
    gPool6p28_pool28Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0343 : BasePool := (.leaf ⟨((3713, -3884, 6280), (-7316,
    -2887, 2540), (1000, -6700, -4735)), 4, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0344 : BasePool := (.leaf ⟨((4553, 6496, 2320), (-3104,
    -553, 7640), (6160, -5080, 2135)), 4, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0345 : BasePool := (.node gPool6p28_pool28Part0343
    gPool6p28_pool28Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0346 : BasePool := (.node gPool6p28_pool28Part0342
    gPool6p28_pool28Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0347 : BasePool := (.node gPool6p28_pool28Part0339
    gPool6p28_pool28Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0348 : BasePool := (.node gPool6p28_pool28Part0332
    gPool6p28_pool28Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0349 : BasePool := (.leaf ⟨((-127, 8236, -680), (7636,
    377,
    3140), (3160, -580, -7615)), 4,
    4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0350 : BasePool := (.leaf ⟨((4183, -4144, -5800), (3056,
    -5033, 5800), (-6440, -5080, -1015)), 4, 4,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0351 : BasePool := (.node gPool6p28_pool28Part0349
    gPool6p28_pool28Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0352 : BasePool := (.leaf ⟨((-3199, -4568, 6100), (-6680,
    4865, 140), (-3668, -4876, -5575)), 4,
    4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0353 : BasePool := (.leaf ⟨((2785, -5860, 5120), (4540,
    -3193, -6124), (6320, 4876, 2143)), 4, 5, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0354 : BasePool := (.node gPool6p28_pool28Part0352
    gPool6p28_pool28Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0355 : BasePool := (.node gPool6p28_pool28Part0351
    gPool6p28_pool28Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0356 : BasePool := (.leaf ⟨((55, 8144, -1408), (-8240,
    -55,
    -640), (-640, 1408, 8119)), 4,
    5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0357 : BasePool := (.leaf ⟨((-1735, 580, -8060), (1700,
    -8033, -944), (-7900, -1856, 1567)), 4, 5, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0358 : BasePool := (.node gPool6p28_pool28Part0356
    gPool6p28_pool28Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0359 : BasePool := (.leaf ⟨((-385, -3080, 7660), (5240,
    -6017, -2156), (6380, 4756, 2233)), 4, 5, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0360 : BasePool := (.leaf ⟨((2785, 5120, -5860), (6320,
    2143, 4876), (4540, -6124, -3193)), 4, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0361 : BasePool := (.node gPool6p28_pool28Part0359
    gPool6p28_pool28Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0362 : BasePool := (.node gPool6p28_pool28Part0358
    gPool6p28_pool28Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0363 : BasePool := (.node gPool6p28_pool28Part0355
    gPool6p28_pool28Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0364 : BasePool := (.leaf ⟨((7735, -2320, 1760), (2800,
    4553, -6304), (800, 6496, 5047)), 4,
    6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0365 : BasePool := (.leaf ⟨((2335, -3760, 6980), (6880,
    4577, 164), (-3940, 5764, 4423)), 4, 6, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0366 : BasePool := (.node gPool6p28_pool28Part0364
    gPool6p28_pool28Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0367 : BasePool := (.leaf ⟨((4025, 6748, -2564), (6500,
    -2111, 4648), (3140, -4280, -6335)), 4, 6,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0368 : BasePool := (.leaf ⟨((-2425, -7868, 724), (7900,
    -2401, 368), (-140, 800, 8225)), 4, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0369 : BasePool := (.node gPool6p28_pool28Part0367
    gPool6p28_pool28Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0370 : BasePool := (.node gPool6p28_pool28Part0366
    gPool6p28_pool28Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0371 : BasePool := (.leaf ⟨((4865, 6220, 2440), (-4340,
    647,
    7004), (5080, -5404, 3647)), 4, 6, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0372 : BasePool := (.leaf ⟨((3265, -5800, -4900), (3080,
    5887, -4916), (6940, 116, 4487)), 4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0373 : BasePool := (.node gPool6p28_pool28Part0371
    gPool6p28_pool28Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0374 : BasePool := (.leaf ⟨((3415, -2320, 7160), (-3760,
    -7337, -584), (6520, -3016, -4087)), 4, 6, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0375 : BasePool := (.leaf ⟨((575, 5608, -6044), (5800,
    4031,
    4292), (5860, -4540, -3655)), 4, 6, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0376 : BasePool := (.node gPool6p28_pool28Part0374
    gPool6p28_pool28Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0377 : BasePool := (.node gPool6p28_pool28Part0373
    gPool6p28_pool28Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0378 : BasePool := (.node gPool6p28_pool28Part0370
    gPool6p28_pool28Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0379 : BasePool := (.node gPool6p28_pool28Part0363
    gPool6p28_pool28Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0380 : BasePool := (.node gPool6p28_pool28Part0348
    gPool6p28_pool28Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0381 : BasePool := (.node gPool6p28_pool28Part0317
    gPool6p28_pool28Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0382 : BasePool := (.leaf ⟨((-7105, 2552, -3364), (1160,
    7511, 3248), (4060, 2320, -6815)), 1, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0383 : BasePool := (.leaf ⟨((-4959, 6612, 0), (-4788,
    -3591,
    5700), (4560, 3420, 5985)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0384 : BasePool := (.node gPool6p28_pool28Part0382
    gPool6p28_pool28Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0385 : BasePool := (.leaf ⟨((5887, 5800, -116), (1160,
    -1015,
    8120), (5684, -5800, -1537)), 1, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0386 : BasePool := (.leaf ⟨((1235, -7714, -2698), (190,
    2755, -7790),
    (8170, 1102, 589)), 1, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0387 : BasePool := (.node gPool6p28_pool28Part0385
    gPool6p28_pool28Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0388 : BasePool := (.node gPool6p28_pool28Part0384
    gPool6p28_pool28Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0389 : BasePool := (.leaf ⟨((-2755, -6346, -4522), (5510,
    1805,
    -5890), (5510, -4978, 3629)), 1, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0390 : BasePool := (.leaf ⟨((5795, 3382, -4826), (-2090,
    -5149,
    -6118), (-5510, 5510, -2755)), 4, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0391 : BasePool := (.node gPool6p28_pool28Part0389
    gPool6p28_pool28Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0392 : BasePool := (.leaf ⟨((-2835, -7290, -2670),
    (-1890,
    3405, -7290), (7530, -1890, -2835)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0393 : BasePool := (.leaf ⟨((-5715, -5310, 2730), (3510,
    -6045, -4410), (4830, -1890, 6435)), 0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0394 : BasePool := (.node gPool6p28_pool28Part0392
    gPool6p28_pool28Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0395 : BasePool := (.node gPool6p28_pool28Part0391
    gPool6p28_pool28Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0396 : BasePool := (.node gPool6p28_pool28Part0388
    gPool6p28_pool28Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0397 : BasePool := (.leaf ⟨((4535,
    -6880, -640), (4640, 2465, 6380), (-5120, -3860, 5215)), 1, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0398 : BasePool := (.leaf ⟨((-2015, -4400,
    6700), (5200, -5975, -2360), (6100, 3640, 4225)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0399 : BasePool := (.node gPool6p28_pool28Part0397
    gPool6p28_pool28Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0400 : BasePool := (.leaf ⟨((-1535,
    6580, -4760), (140, 4865, 6680), (8120, 1160, -1015)), 1, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0401 : BasePool := (.leaf ⟨((1735, 7900,
    -1700), (-5300, 2425, 5860), (6100, -140, 5575)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0402 : BasePool := (.node gPool6p28_pool28Part0400
    gPool6p28_pool28Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0403 : BasePool := (.node gPool6p28_pool28Part0399
    gPool6p28_pool28Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0404 : BasePool := (.leaf ⟨((-4735, -6280, 2540), (-5960,
    5335, 2080), (-3220, -640, -7585)), 1, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0405 : BasePool := (.leaf ⟨((3655, 5860, 4540), (7060,
    -4295, -140), (2260, 3940, -6905)), 1, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0406 : BasePool := (.node gPool6p28_pool28Part0404
    gPool6p28_pool28Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0407 : BasePool := (.leaf ⟨((4995, 6210, -2190), (6390,
    -5235, -270), (-1590, -1530, -7965)), 0, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0408 : BasePool := (.leaf ⟨((2717, -6194, 4750), (-494,
    4883, 6650), (-7790, -2470, 1235)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0409 : BasePool := (.node gPool6p28_pool28Part0407
    gPool6p28_pool28Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0410 : BasePool := (.node gPool6p28_pool28Part0406
    gPool6p28_pool28Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0411 : BasePool := (.node gPool6p28_pool28Part0403
    gPool6p28_pool28Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0412 : BasePool := (.node gPool6p28_pool28Part0396
    gPool6p28_pool28Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0413 : BasePool := (.leaf ⟨((-5855, -4460, 3760), (5740,
    -3455, 4840), (-1040, 6040, 5545)),
    1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0414 : BasePool := (.leaf ⟨((2785, -6320, 4540), (7760,
    2615, -1120), (-580, 4640, 6815)), 1, 0,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0415 : BasePool := (.node gPool6p28_pool28Part0413
    gPool6p28_pool28Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0416 : BasePool := (.leaf ⟨((-5215, -4340, 4720), (-1780,
    -4865, -6440), (6160, -5080, 2135)),
    4, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0417 : BasePool := (.leaf ⟨((6335, 4840, -2180), (4280,
    -6665, -2360), (-3140, 680, -7615)), 4, 0,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0418 : BasePool := (.node gPool6p28_pool28Part0416
    gPool6p28_pool28Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0419 : BasePool := (.node gPool6p28_pool28Part0415
    gPool6p28_pool28Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0420 : BasePool := (.leaf ⟨((5715, 5310, 2730), (-1758,
    -2115, 7794), (5706, -5970,
    -333)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0421 : BasePool := (.leaf ⟨((6861, -3798, -2610), (2502,
    -861, 7830), (-3870, -7290,
    435)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0422 : BasePool := (.node gPool6p28_pool28Part0420
    gPool6p28_pool28Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0423 : BasePool := (.leaf ⟨((-45, -6990, -4410), (-5886,
    3123, -4890), (5802, 3114,
    -4995)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0424 : BasePool := (.leaf ⟨((7725, -1350, -2610), (486,
    7827, -2610), (2898, 2286,
    7395)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0425 : BasePool := (.node gPool6p28_pool28Part0423
    gPool6p28_pool28Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0426 : BasePool := (.node gPool6p28_pool28Part0422
    gPool6p28_pool28Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0427 : BasePool := (.node gPool6p28_pool28Part0419
    gPool6p28_pool28Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0428 : BasePool := (.leaf ⟨((1485, 8130, -90), (-4050,
    819,
    7158),
    (7050, -1242, 4131)), 0, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0429 : BasePool := (.leaf ⟨((-7875, 1650, -1890), (-1134,
    3213, 7530),
    (2238, 7434, -2835)), 0, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0430 : BasePool := (.node gPool6p28_pool28Part0428
    gPool6p28_pool28Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0431 : BasePool := (.leaf ⟨((1725, 7650, -2610), (126,
    2643,
    7830),
    (8082, -1674, 435)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0432 : BasePool := (.leaf ⟨((1485, -3210, -7470), (-7578,
    2205, -2454), (2946,
    7290, -2547)), 0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0433 : BasePool := (.node gPool6p28_pool28Part0431
    gPool6p28_pool28Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0434 : BasePool := (.node gPool6p28_pool28Part0430
    gPool6p28_pool28Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0435 : BasePool := (.leaf ⟨((1725, -2610, -7650), (-2142,
    7395,
    -3006), (7794, 2610, 867)), 0, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0436 : BasePool := (.leaf ⟨((3213, -7530, 1134), (-7434,
    -2835, 2238),
    (-1650, -1890, -7875)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0437 : BasePool := (.node gPool6p28_pool28Part0435
    gPool6p28_pool28Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0438 : BasePool := (.leaf ⟨((-4131, -7050, 1242), (-90,
    1485,
    8130), (-7158, 4050, -819)), 0, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0439 : BasePool := (.leaf ⟨((-6867, 4350, 1494), (3294,
    6525, -3858),
    (-3210, -2610, -7155)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0440 : BasePool := (.node gPool6p28_pool28Part0438
    gPool6p28_pool28Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0441 : BasePool := (.node gPool6p28_pool28Part0437
    gPool6p28_pool28Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0442 : BasePool := (.node gPool6p28_pool28Part0434
    gPool6p28_pool28Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0443 : BasePool := (.node gPool6p28_pool28Part0427
    gPool6p28_pool28Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0444 : BasePool := (.node gPool6p28_pool28Part0412
    gPool6p28_pool28Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0445 : BasePool := (.leaf ⟨((-6003,
    2610, 5046), (5646, 3555, 4878), (-630, 6990, -4365)), 0, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0446 : BasePool := (.leaf ⟨((-4323, 1890,
    -6786), (5886, -3405, -4698), (-3870, -7290, 435)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0447 : BasePool := (.node gPool6p28_pool28Part0445
    gPool6p28_pool28Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0448 : BasePool := (.leaf ⟨((4995,
    -6510, -990), (-594, -1683, 8070), (-6558, -4806, -1485)), 0, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0449 : BasePool := (.leaf ⟨((-483, 5994,
    5670), (5670, -3885, 4590), (5994, 4158, -3885)), 0, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0450 : BasePool := (.node gPool6p28_pool28Part0448
    gPool6p28_pool28Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0451 : BasePool := (.node gPool6p28_pool28Part0447
    gPool6p28_pool28Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0452 : BasePool := (.leaf ⟨((-3555, 7290, -1590), (4026,
    3357, 6390), (6282, 1974, -4995)), 0, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0453 : BasePool := (.leaf ⟨((4749, 5418, 4050), (-2682,
    6051, -4950), (-6210, 1530, 5235)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0454 : BasePool := (.node gPool6p28_pool28Part0452
    gPool6p28_pool28Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0455 : BasePool := (.leaf ⟨((3405, -7290, 1890), (-6966,
    -3837, -2250), (2862, -666, -7725)), 0, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0456 : BasePool := (.leaf ⟨((-3267, 3906, 6510), (-6510,
    2205, -4590), (-3906, -6942, 2205)), 0, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0457 : BasePool := (.node gPool6p28_pool28Part0455
    gPool6p28_pool28Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0458 : BasePool := (.node gPool6p28_pool28Part0454
    gPool6p28_pool28Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0459 : BasePool := (.node gPool6p28_pool28Part0451
    gPool6p28_pool28Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0460 : BasePool := (.leaf ⟨((-435, 6786, 4698), (7470,
    -1677, 3114), (3510, 4410, -6045)),
    0, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0461 : BasePool := (.leaf ⟨((-4995, -4698, -4614),
    (-4890,
    6525, -1350), (4410, 1914, -6723)), 0,
    5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0462 : BasePool := (.node gPool6p28_pool28Part0460
    gPool6p28_pool28Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0463 : BasePool := (.leaf ⟨((915, 7686, -2898), (630,
    -2973,
    -7686), (-8190, 630, -915)), 0,
    6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0464 : BasePool := (.leaf ⟨((2925, 7722, 354), (-1110,
    45,
    8190), (7650, -2946, 1053)), 0, 6, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0465 : BasePool := (.node gPool6p28_pool28Part0463
    gPool6p28_pool28Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0466 : BasePool := (.node gPool6p28_pool28Part0462
    gPool6p28_pool28Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0467 : BasePool := (.leaf ⟨((-1725, -6678, 4554), (6390,
    1725, 4950), (-4950, 4554, 4803)),
    0, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0468 : BasePool := (.leaf ⟨((45, 8238, 666), (-8190, -45,
    1110), (1110, -666, 8163)), 0, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0469 : BasePool := (.node gPool6p28_pool28Part0467
    gPool6p28_pool28Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0470 : BasePool := (.leaf ⟨((-2209, -4012, -6880), (1100,
    -7225, 3860), (-7888, 116, 2465)), 1, 1,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0471 : BasePool := (.leaf ⟨((-967, 4820, 6644), (6220,
    -3935, 3760), (5356, 5440, -3167)), 1, 2, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0472 : BasePool := (.node gPool6p28_pool28Part0470
    gPool6p28_pool28Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0473 : BasePool := (.node gPool6p28_pool28Part0469
    gPool6p28_pool28Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0474 : BasePool := (.node gPool6p28_pool28Part0466
    gPool6p28_pool28Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0475 : BasePool := (.node gPool6p28_pool28Part0459
    gPool6p28_pool28Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0476 : BasePool := (.leaf ⟨((-3415, 7160, -2320), (-1784,
    1705, 7888),
    (7312, 3760, 841)), 1, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0477 : BasePool := (.leaf ⟨((-4105, 7160, 440), (-1336,
    -265, -8152), (-7048,
    -4120, 1289)), 1, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0478 : BasePool := (.node gPool6p28_pool28Part0476
    gPool6p28_pool28Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0479 : BasePool := (.leaf ⟨((6689, -4852, -160), (-4780,
    -6535, -1660),
    (848, 1436, -8095)), 1, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0480 : BasePool := (.leaf ⟨((-1183, 7844, -2320), (6844,
    2233, 4060), (4480,
    -1340, -6815)), 1, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0481 : BasePool := (.node gPool6p28_pool28Part0479
    gPool6p28_pool28Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0482 : BasePool := (.node gPool6p28_pool28Part0478
    gPool6p28_pool28Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0483 : BasePool := (.leaf ⟨((-3193, -4876, -5860), (6124,
    2143,
    -5120), (4540, -6320, 2785)), 1, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0484 : BasePool := (.leaf ⟨((-6215, -3788, 3916), (-1420,
    -4609,
    -6712), (5260, -5720, 2815)), 1, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0485 : BasePool := (.node gPool6p28_pool28Part0483
    gPool6p28_pool28Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0486 : BasePool := (.leaf ⟨((65, 5180, 6440), (7420,
    -2873,
    2236), (3640, 5764, -4673)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0487 : BasePool := (.leaf ⟨((-4225, 3944, -5908), (3640,
    7105, 2140),
    (6100, -1508, -5369)), 1, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0488 : BasePool := (.node gPool6p28_pool28Part0486
    gPool6p28_pool28Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0489 : BasePool := (.node gPool6p28_pool28Part0485
    gPool6p28_pool28Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0490 : BasePool := (.node gPool6p28_pool28Part0482
    gPool6p28_pool28Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0491 : BasePool := (.leaf ⟨((1375, 4564, -6752),
    (6860, -4345, -1540), (-4400, -5348, -4511)), 1, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0492 : BasePool := (.leaf ⟨((6665, -3448, 3464),
    (-4280, -1289, 6952), (-2360, -7400, -2825)), 1, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0493 : BasePool := (.node gPool6p28_pool28Part0491
    gPool6p28_pool28Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0494 : BasePool := (.leaf ⟨((-2335, 5564,
    5648), (-3940, 4295, -5860), (-6880, -4348, 1439)), 1, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0495 : BasePool := (.leaf ⟨((4865, 6092, 2744),
    (6220, -5369, 892), (2440, 1540, -7745)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0496 : BasePool := (.node gPool6p28_pool28Part0494
    gPool6p28_pool28Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0497 : BasePool := (.node gPool6p28_pool28Part0493
    gPool6p28_pool28Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0498 : BasePool := (.leaf ⟨((-6601, 4960,
    -368), (1568, 1495, -7976), (-4720, -6440, -2135)), 4, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0499 : BasePool := (.leaf ⟨((185, -5660,
    -6020), (-2524, 5695, -5432), (7868, 1960, -1601)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0500 : BasePool := (.node gPool6p28_pool28Part0498
    gPool6p28_pool28Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0501 : BasePool := (.leaf ⟨((4729,
    5180, -4372), (5572, 65, 6104), (3860, -6440, -3455)), 4, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0502 : BasePool := (.leaf ⟨((6625, 4640,
    1700), (-4304, 6815, -1828), (-2428, 580, 7879)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0503 : BasePool := (.node gPool6p28_pool28Part0501
    gPool6p28_pool28Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0504 : BasePool := (.node gPool6p28_pool28Part0500
    gPool6p28_pool28Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0505 : BasePool := (.node gPool6p28_pool28Part0497
    gPool6p28_pool28Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0506 : BasePool := (.node gPool6p28_pool28Part0490
    gPool6p28_pool28Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0507 : BasePool := (.node gPool6p28_pool28Part0475
    gPool6p28_pool28Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0508 : BasePool := (.node gPool6p28_pool28Part0444
    gPool6p28_pool28Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0509 : BasePool := (.node gPool6p28_pool28Part0381
    gPool6p28_pool28Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28Part0510 : BasePool := (.node gPool6p28_pool28Part0254
    gPool6p28_pool28Part0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool6p28_pool28Part0510

theorem pool28_ok : poolValid 19 29 dirs19 dirs29 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
