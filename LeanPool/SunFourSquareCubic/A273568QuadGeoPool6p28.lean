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
noncomputable abbrev gPool6p28_pool28_part_0000 : BasePool := (.leaf ⟨((6003, 5646, -630), (-2610,
    3555, 6990), (5046, -4878, 4365)), 0, 4, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0001 : BasePool := (.leaf ⟨((2547, -5046, -6030), (-1350,
    -6525, 4890), (-7746, -522, -2835)), 0, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0002 : BasePool := (.node gPool6p28_pool28_part_0000
    gPool6p28_pool28_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0003 : BasePool := (.leaf ⟨((-7389, 3702, -90), (2502,
    5139, 5970), (2730, 5310, -5715)), 0, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0004 : BasePool := (.leaf ⟨((-435, -7470, -3510), (-6786,
    -1677,
    4410), (-4698, 3114, -6045)), 0, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0005 : BasePool := (.node gPool6p28_pool28_part_0003
    gPool6p28_pool28_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0006 : BasePool := (.node gPool6p28_pool28_part_0002
    gPool6p28_pool28_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0007 : BasePool := (.leaf ⟨((-621, -8022, -1890),
    (-6678, -621, 4830), (-4830, 1890, -6435)), 0, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0008 : BasePool := (.leaf ⟨((-7101, 1218, -4050),
    (3618, -2349, -7050), (-2190, -7830, 1485)), 0, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0009 : BasePool := (.node gPool6p28_pool28_part_0007
    gPool6p28_pool28_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0010 : BasePool := (.leaf ⟨((45, -5886, 5802),
    (-6990, -3123, -3114), (4410, -4890, -4995)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0011 : BasePool := (.leaf ⟨((4365, -4878, 5046),
    (-6990, -3555, 2610), (630, -5646, -6003)), 0, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0012 : BasePool := (.node gPool6p28_pool28_part_0010
    gPool6p28_pool28_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0013 : BasePool := (.node gPool6p28_pool28_part_0009
    gPool6p28_pool28_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0014 : BasePool := (.node gPool6p28_pool28_part_0006
    gPool6p28_pool28_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0015 : BasePool := (.leaf ⟨((8205, 522, 846), (90, -7395,
    3690), (990, -3654, -7347)), 0, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0016 : BasePool := (.leaf ⟨((-2835,
    2670, -7290), (-6030, 4131, 3858), (4890, 6642, 531)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0017 : BasePool := (.node gPool6p28_pool28_part_0015
    gPool6p28_pool28_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0018 : BasePool := (.leaf ⟨((-1725,
    -7686, 2502), (4950, -3027, -5886), (6390, 270, 5235)), 0, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0019 : BasePool := (.leaf ⟨((-5715, 1758,
    -5706), (-5310, 2115, 5970), (2730, 7794, -333)), 0, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0020 : BasePool := (.node gPool6p28_pool28_part_0018
    gPool6p28_pool28_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0021 : BasePool := (.node gPool6p28_pool28_part_0017
    gPool6p28_pool28_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0022 : BasePool := (.leaf ⟨((-2115, 5970, 5310), (3870,
    5571, -4722), (-6990, 1278, -4221)), 0, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0023 : BasePool := (.leaf ⟨((-1245, -1782, 7974), (-7290,
    3885, -270), (-3690, -7074, -2157)), 0, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0024 : BasePool := (.node gPool6p28_pool28_part_0022
    gPool6p28_pool28_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0025 : BasePool := (.leaf ⟨((-7875, 186, -2502), (-2250,
    3123, 7314), (1110, 7650, -2925)), 0, 5, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0026 : BasePool := (.leaf ⟨((4365, -6210, 3270), (6990,
    3501, -2682), (630, 4182, 7101)), 0, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0027 : BasePool := (.node gPool6p28_pool28_part_0025
    gPool6p28_pool28_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0028 : BasePool := (.node gPool6p28_pool28_part_0024
    gPool6p28_pool28_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0029 : BasePool := (.node gPool6p28_pool28_part_0021
    gPool6p28_pool28_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0030 : BasePool := (.node gPool6p28_pool28_part_0014
    gPool6p28_pool28_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0031 : BasePool := (.leaf ⟨((7965, -1914, -1098), (1530,
    1827, 7914), (-1590, -7830, 2115)),
    0, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0032 : BasePool := (.leaf ⟨((5235, -5274, -3618), (-1530,
    3507, -7326), (6210, 5310, 1245)), 0, 6,
    11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0033 : BasePool := (.node gPool6p28_pool28_part_0031
    gPool6p28_pool28_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0034 : BasePool := (.leaf ⟨((-435, 6786, -4698), (7470,
    -1677, -3114), (-3510, -4410, -6045)), 0,
    6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0035 : BasePool := (.leaf ⟨((-4995, 6066, 2562), (-2190,
    -4563, 6534), (6210, 3270, 4365)), 0, 6, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0036 : BasePool := (.node gPool6p28_pool28_part_0034
    gPool6p28_pool28_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0037 : BasePool := (.node gPool6p28_pool28_part_0033
    gPool6p28_pool28_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0038 : BasePool := (.leaf ⟨((435, -8154, -1278), (-7830,
    -3,
    -2646), (2610, 1350, -7725)),
    0, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0039 : BasePool := (.leaf ⟨((3357, 4026, -6390), (7290,
    -3555, 1590), (-1974, -6282, -4995)), 0,
    1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0040 : BasePool := (.node gPool6p28_pool28_part_0038
    gPool6p28_pool28_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0041 : BasePool := (.leaf ⟨((435, 7830, -2610), (8154,
    -3,
    1350), (1278, -2646, -7725)), 0, 1,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0042 : BasePool := (.leaf ⟨((2349, -7218, -3270), (-1218,
    -3699, 7290), (-7830, -1590, -2115)), 0, 1, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0043 : BasePool := (.node gPool6p28_pool28_part_0041
    gPool6p28_pool28_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0044 : BasePool := (.node gPool6p28_pool28_part_0040
    gPool6p28_pool28_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0045 : BasePool := (.node gPool6p28_pool28_part_0037
    gPool6p28_pool28_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0046 : BasePool := (.leaf ⟨((-3, 8046, 1890), (6210,
    -1245,
    5310), (5454, 1422,
    -6045)), 0, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0047 : BasePool := (.leaf ⟨((-7101, 4182, 630), (-2682,
    -3501, -6990), (-3270, -6210,
    4365)), 0, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0048 : BasePool := (.node gPool6p28_pool28_part_0046
    gPool6p28_pool28_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0049 : BasePool := (.leaf ⟨((2835, 7530, 1890), (7434,
    -3213, 1650), (2238, 1134,
    -7875)), 0, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0050 : BasePool := (.leaf ⟨((-531, 6642, 4890), (3858,
    -4131, 6030), (7290, 2670,
    -2835)), 0, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0051 : BasePool := (.node gPool6p28_pool28_part_0049
    gPool6p28_pool28_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0052 : BasePool := (.node gPool6p28_pool28_part_0048
    gPool6p28_pool28_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0053 : BasePool := (.leaf ⟨((6003, 354, 5670), (2610,
    7155,
    -3210),
    (-5046, 4122, 5085)), 0, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0054 : BasePool := (.leaf ⟨((-3357, -7290, 1974), (4026,
    -3555, -6282),
    (6390, -1590, 4995)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0055 : BasePool := (.node gPool6p28_pool28_part_0053
    gPool6p28_pool28_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0056 : BasePool := (.leaf ⟨((-435, 2610, -7830), (-1278,
    7725, 2646),
    (8154, 1350, -3)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0057 : BasePool := (.leaf ⟨((-6003, 1590, -5454), (3654,
    -4995, -5478), (-4350,
    -6390, 2925)), 0, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0058 : BasePool := (.node gPool6p28_pool28_part_0056
    gPool6p28_pool28_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0059 : BasePool := (.node gPool6p28_pool28_part_0055
    gPool6p28_pool28_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0060 : BasePool := (.node gPool6p28_pool28_part_0052
    gPool6p28_pool28_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0061 : BasePool := (.node gPool6p28_pool28_part_0045
    gPool6p28_pool28_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0062 : BasePool := (.node gPool6p28_pool28_part_0030
    gPool6p28_pool28_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0063 : BasePool := (.leaf ⟨((-6531, 4590,
    2142), (-4590, -3885, -5670), (-2142, -5670, 5619)), 0, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0064 : BasePool := (.leaf ⟨((-2643, 7830,
    126), (1674, 435, 8082), (7650, 2610, -1725)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0065 : BasePool := (.node gPool6p28_pool28_part_0063
    gPool6p28_pool28_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0066 : BasePool := (.leaf ⟨((-1725, 2610,
    -7650), (8082, 435, -1674), (-126, -7830, -2643)), 0, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0067 : BasePool := (.leaf ⟨((5613, 5310, -2934),
    (5634, -6045, -162), (-2250, -1890, -7725)), 0, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0068 : BasePool := (.node gPool6p28_pool28_part_0066
    gPool6p28_pool28_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0069 : BasePool := (.node gPool6p28_pool28_part_0065
    gPool6p28_pool28_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0070 : BasePool := (.leaf ⟨((-6861,
    3870, -2502), (2610, -435, -7830), (-3798, -7290, -861)), 0, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0071 : BasePool := (.leaf ⟨((7587,
    -3210, -666), (234, 2205, -7962), (3270, 7290, 2115)), 0, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0072 : BasePool := (.node gPool6p28_pool28_part_0070
    gPool6p28_pool28_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0073 : BasePool := (.leaf ⟨((-2835,
    -4890, 6030), (522, -6525, -5046), (7746, -1350, 2547)), 0, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0074 : BasePool := (.leaf ⟨((-7827, 2610,
    486), (2286, 7395, -2898), (-1350, -2610, -7725)), 0, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0075 : BasePool := (.node gPool6p28_pool28_part_0073
    gPool6p28_pool28_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0076 : BasePool := (.node gPool6p28_pool28_part_0072
    gPool6p28_pool28_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0077 : BasePool := (.node gPool6p28_pool28_part_0069
    gPool6p28_pool28_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0078 : BasePool := (.leaf ⟨((4131, 6642, 2670), (-3858,
    -531, 7290), (6030, -4890, 2835)), 0, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0079 : BasePool := (.leaf ⟨((3459, 738, 7470), (-7038,
    -2541, 3510), (2610, -7830, -435)), 0, 4, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0080 : BasePool := (.node gPool6p28_pool28_part_0078
    gPool6p28_pool28_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0081 : BasePool := (.leaf ⟨((3357, 6174, 4350), (-5970,
    5085, -2610), (-4626, -2082, 6525)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0082 : BasePool := (.leaf ⟨((819, 7158, -4050), (-1242,
    4131, 7050), (8130, -90, 1485)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0083 : BasePool := (.node gPool6p28_pool28_part_0081
    gPool6p28_pool28_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0084 : BasePool := (.node gPool6p28_pool28_part_0080
    gPool6p28_pool28_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0085 : BasePool := (.leaf ⟨((915, 8190, -630), (8190,
    -861,
    702), (630, -702, -8211)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0086 : BasePool := (.leaf ⟨((-45, -7218, 4026), (6990,
    2115,
    3870), (-4410, 3426, 6093)), 0, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0087 : BasePool := (.node gPool6p28_pool28_part_0085
    gPool6p28_pool28_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0088 : BasePool := (.leaf ⟨((45, -7722, -2946), (1110,
    2925,
    -7650), (8190, -354, 1053)), 0, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0089 : BasePool := (.leaf ⟨((-3885,
    1782, -7074), (7290, 1245, -3690), (270, -7974, -2157)), 0, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0090 : BasePool := (.node gPool6p28_pool28_part_0088
    gPool6p28_pool28_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0091 : BasePool := (.node gPool6p28_pool28_part_0087
    gPool6p28_pool28_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0092 : BasePool := (.node gPool6p28_pool28_part_0084
    gPool6p28_pool28_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0093 : BasePool := (.node gPool6p28_pool28_part_0077
    gPool6p28_pool28_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0094 : BasePool := (.leaf ⟨((-2115, 5310, -5970), (6990,
    4221, 1278), (3870, -4722, -5571)), 0, 5,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0095 : BasePool := (.leaf ⟨((2115, 7914, -1098), (7830,
    -1827, 1914), (1590, -1530, -7965)), 0, 5, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0096 : BasePool := (.node gPool6p28_pool28_part_0094
    gPool6p28_pool28_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0097 : BasePool := (.leaf ⟨((-6435, 1890, -4830), (-4830,
    621, 6678), (1890, 8022, 621)), 0, 5, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0098 : BasePool := (.leaf ⟨((5235, -6390, -270), (4950,
    4269, -5058), (4050, 3042, 6531)), 0, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0099 : BasePool := (.node gPool6p28_pool28_part_0097
    gPool6p28_pool28_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0100 : BasePool := (.node gPool6p28_pool28_part_0096
    gPool6p28_pool28_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0101 : BasePool := (.leaf ⟨((-435, -4698, 6786), (-3510,
    -6045, -4410), (7470, -3114, -1677)), 0,
    5, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0102 : BasePool := (.leaf ⟨((2835, -7434, -2238), (-7530,
    -3213, 1134), (-1890, 1650, -7875)), 0, 6,
    3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0103 : BasePool := (.node gPool6p28_pool28_part_0101
    gPool6p28_pool28_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0104 : BasePool := (.leaf ⟨((5235, 6210, -1530), (-4050,
    4749, 5418), (4950, -2682, 6051)), 0, 6,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0105 : BasePool := (.leaf ⟨((-5715, 90, -5970), (2730,
    7389,
    -2502), (5310, -3702, -5139)), 0, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0106 : BasePool := (.node gPool6p28_pool28_part_0104
    gPool6p28_pool28_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0107 : BasePool := (.node gPool6p28_pool28_part_0103
    gPool6p28_pool28_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0108 : BasePool := (.node gPool6p28_pool28_part_0100
    gPool6p28_pool28_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0109 : BasePool := (.leaf ⟨((-2835, 3006, -7158), (2670,
    7533, 2106), (7290, -1590,
    -3555)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0110 : BasePool := (.leaf ⟨((5235, -2502, 5886), (6390,
    1725, -4950), (270, 7686, 3027)),
    0, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0111 : BasePool := (.node gPool6p28_pool28_part_0109
    gPool6p28_pool28_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0112 : BasePool := (.leaf ⟨((45, 7722, -2946), (-1110,
    2925,
    7650), (8190, 354, 1053)), 0,
    6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0113 : BasePool := (.leaf ⟨((-3265, 7580, 440), (6628,
    3079,
    -3860), (-3704, -1172, -7295)), 1, 1, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0114 : BasePool := (.node gPool6p28_pool28_part_0112
    gPool6p28_pool28_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0115 : BasePool := (.node gPool6p28_pool28_part_0111
    gPool6p28_pool28_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0116 : BasePool := (.leaf ⟨((7367, -2044, 3140), (3556,
    1633, -7280), (1180, 7840, 2335)),
    1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0117 : BasePool := (.leaf ⟨((-4255, 5060, -4960), (1628,
    6329, 5060), (6896, 1628, -4255)), 1, 1, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0118 : BasePool := (.node gPool6p28_pool28_part_0116
    gPool6p28_pool28_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0119 : BasePool := (.leaf ⟨((-5951, 2332, -5240), (-2020,
    6215, 5060), (5368, 4924, -3905)), 1, 1,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0120 : BasePool := (.leaf ⟨((1375, 6700, -4640), (-7988,
    2041, 580), (1616, 4388, 6815)), 1, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0121 : BasePool := (.node gPool6p28_pool28_part_0119
    gPool6p28_pool28_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0122 : BasePool := (.node gPool6p28_pool28_part_0118
    gPool6p28_pool28_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0123 : BasePool := (.node gPool6p28_pool28_part_0115
    gPool6p28_pool28_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0124 : BasePool := (.node gPool6p28_pool28_part_0108
    gPool6p28_pool28_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0125 : BasePool := (.node gPool6p28_pool28_part_0093
    gPool6p28_pool28_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0126 : BasePool := (.node gPool6p28_pool28_part_0062
    gPool6p28_pool28_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0127 : BasePool := (.leaf ⟨((-2057, 4024, -6920), (7624,
    -1193, -2960), (-2440, -7120, -3415)), 1, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0128 : BasePool := (.leaf ⟨((4729, -1628, 6580), (4060,
    7105, -1160), (-5428, 3896, 4865)), 1, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0129 : BasePool := (.node gPool6p28_pool28_part_0127
    gPool6p28_pool28_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0130 : BasePool := (.leaf ⟨((3871, 3328, -6500),
    (-7280, 2335, -3140), (572, 7196, 4025)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0131 : BasePool := (.leaf ⟨((-1823, -7364, 3280), (-8036,
    1927, -140), (-640, -3220, -7585)), 1, 1, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0132 : BasePool := (.node gPool6p28_pool28_part_0130
    gPool6p28_pool28_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0133 : BasePool := (.node gPool6p28_pool28_part_0129
    gPool6p28_pool28_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0134 : BasePool := (.leaf ⟨((1537, 8116, 280),
    (-116, -263, 8260), (8120, -1540, 65)), 1, 1, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0135 : BasePool := (.leaf ⟨((-8063, 1816, -20), (-1784,
    -7937, -1460), (-340, -1420, 8135)), 1, 1, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0136 : BasePool := (.node gPool6p28_pool28_part_0134
    gPool6p28_pool28_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0137 : BasePool := (.leaf ⟨((967, -7244, -3860),
    (3244, -3233, 6880), (-7540, -2320, 2465)), 1, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0138 : BasePool := (.leaf ⟨((7721, -2272, 1880),
    (-1120, 2615, 7760), (-2728, -7504, 2135)), 1, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0139 : BasePool := (.node gPool6p28_pool28_part_0137
    gPool6p28_pool28_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0140 : BasePool := (.node gPool6p28_pool28_part_0136
    gPool6p28_pool28_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0141 : BasePool := (.node gPool6p28_pool28_part_0133
    gPool6p28_pool28_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0142 : BasePool := (.leaf ⟨((4001, 6668, -2800), (7060,
    -4295, -140), (-1568, -2324, -7775)), 1, 1, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0143 : BasePool := (.leaf ⟨((1991, -6412, 4820), (6580,
    -1535, -4760), (4588, 4984, 4735)), 1, 1, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0144 : BasePool := (.node gPool6p28_pool28_part_0142
    gPool6p28_pool28_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0145 : BasePool := (.leaf ⟨((-673, -8140, -1264), (-6740,
    -185, 4780), (-4736, 1420, -6623)), 1, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0146 : BasePool := (.leaf ⟨((6535, -5060, -20), (4124,
    5345,
    -4768), (2932, 3760, 6751)), 1, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0147 : BasePool := (.node gPool6p28_pool28_part_0145
    gPool6p28_pool28_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0148 : BasePool := (.node gPool6p28_pool28_part_0144
    gPool6p28_pool28_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0149 : BasePool := (.leaf ⟨((-2617, 7820, -556), (6380,
    2465, 4640), (4556, 1040, -6817)), 1, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0150 : BasePool := (.leaf ⟨((1111, -7280, -3752), (7952,
    1865, -1264), (1960, -3440, 7255)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0151 : BasePool := (.node gPool6p28_pool28_part_0149
    gPool6p28_pool28_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0152 : BasePool := (.leaf ⟨((-5063, 3220, -5684), (-3500,
    4735, 5800), (5516, 5960, -1537)), 1, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0153 : BasePool := (.leaf ⟨((7225, -3140, 2500), (3196,
    7615, 328), (-2428, 680, 7871)), 1, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0154 : BasePool := (.node gPool6p28_pool28_part_0152
    gPool6p28_pool28_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0155 : BasePool := (.node gPool6p28_pool28_part_0151
    gPool6p28_pool28_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0156 : BasePool := (.node gPool6p28_pool28_part_0148
    gPool6p28_pool28_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0157 : BasePool := (.node gPool6p28_pool28_part_0141
    gPool6p28_pool28_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0158 : BasePool := (.leaf ⟨((5191, -5180, -3812), (4988,
    6335, -1816), (4060, -1160, 7105)),
    1, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0159 : BasePool := (.leaf ⟨((185, -7540, 3380), (5356,
    -2465, -5792), (6292, 2320, 4831)), 1, 2,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0160 : BasePool := (.node gPool6p28_pool28_part_0158
    gPool6p28_pool28_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0161 : BasePool := (.leaf ⟨((2783, -6160, -4756), (640,
    5215, -6380), (7756, 1780, 2233)), 1, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0162 : BasePool := (.leaf ⟨((1375, -6860, -4400), (4564,
    4345, -5348), (6752, -1540, 4511)), 1, 2, 14,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0163 : BasePool := (.node gPool6p28_pool28_part_0161
    gPool6p28_pool28_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0164 : BasePool := (.node gPool6p28_pool28_part_0160
    gPool6p28_pool28_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0165 : BasePool := (.leaf ⟨((4487, -6940, 116), (4900,
    3265,
    5800), (-4916, -3080, 5887)),
    1, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0166 : BasePool := (.leaf ⟨((3961, -6380, -3452), (7052,
    2465, 3536), (-1700, -4640, 6625)), 1, 2,
    15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0167 : BasePool := (.node gPool6p28_pool28_part_0165
    gPool6p28_pool28_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0168 : BasePool := (.leaf ⟨((5503, 4780, -3896), (-6100,
    4985, -2500), (904, 4540, 6847)), 1, 2,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0169 : BasePool := (.leaf ⟨((4409, -5860, 3812), (388,
    4705,
    6784), (-6980, -3440, 2785)), 1, 2, 19,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0170 : BasePool := (.node gPool6p28_pool28_part_0168
    gPool6p28_pool28_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0171 : BasePool := (.node gPool6p28_pool28_part_0167
    gPool6p28_pool28_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0172 : BasePool := (.node gPool6p28_pool28_part_0164
    gPool6p28_pool28_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0173 : BasePool := (.leaf ⟨((4487, -4900, 4916), (6940,
    3265, -3080), (-116, 5800,
    5887)), 1, 2, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0174 : BasePool := (.leaf ⟨((2401, 7900, -368), (-7868,
    2425, 724), (800, 140, 8225)), 1,
    3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0175 : BasePool := (.node gPool6p28_pool28_part_0173
    gPool6p28_pool28_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0176 : BasePool := (.leaf ⟨((545, 7340, -3760), (-6796,
    -1735, -4372), (-4672, 3380, 5921)),
    1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0177 : BasePool := (.leaf ⟨((5047, -1760, 6304), (-800,
    7735, 2800), (-6496, -2320, 4553)), 1, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0178 : BasePool := (.node gPool6p28_pool28_part_0176
    gPool6p28_pool28_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0179 : BasePool := (.node gPool6p28_pool28_part_0175
    gPool6p28_pool28_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0180 : BasePool := (.leaf ⟨((-2695, -7660, -1540),
    (-3244,
    -385, 7592), (-7108, 3080,
    -2881)), 1, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0181 : BasePool := (.leaf ⟨((3655, 7060, 2260), (116,
    2465,
    -7888), (-7412, 3520, 991)),
    1, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0182 : BasePool := (.node gPool6p28_pool28_part_0180
    gPool6p28_pool28_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0183 : BasePool := (.leaf ⟨((-4511, 1540, -6752), (5348,
    -4345, -4564), (-4400, -6860,
    1375)), 1, 3, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0184 : BasePool := (.leaf ⟨((7039, -3500, -2552), (-2348,
    -7175, 3364), (-3640, -2140,
    -7105)), 1, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0185 : BasePool := (.node gPool6p28_pool28_part_0183
    gPool6p28_pool28_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0186 : BasePool := (.node gPool6p28_pool28_part_0182
    gPool6p28_pool28_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0187 : BasePool := (.node gPool6p28_pool28_part_0179
    gPool6p28_pool28_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0188 : BasePool := (.node gPool6p28_pool28_part_0172
    gPool6p28_pool28_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0189 : BasePool := (.node gPool6p28_pool28_part_0157
    gPool6p28_pool28_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0190 : BasePool := (.leaf ⟨((3713, -1000, 7316),
    (6280, 4735, -2540), (-3884, 6700, 2887)), 1, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0191 : BasePool := (.leaf ⟨((-4417, 6920, 956), (1400,
    1985, -7900), (-6844, -4060, -2233)), 1, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0192 : BasePool := (.node gPool6p28_pool28_part_0190
    gPool6p28_pool28_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0193 : BasePool := (.leaf ⟨((1079, -5440, 6128),
    (8128, 1495, -104), (-1040, 6040, 5545)), 1, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0194 : BasePool := (.leaf ⟨((-7417, 3020, -2044), (-140,
    -4865, -6680), (-3644, -5960, 4417)), 1, 3, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0195 : BasePool := (.node gPool6p28_pool28_part_0193
    gPool6p28_pool28_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0196 : BasePool := (.node gPool6p28_pool28_part_0192
    gPool6p28_pool28_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0197 : BasePool := (.leaf ⟨((-2759, 7780,
    412), (7612, 2785, -1616), (-1660, -160, -8095)), 1, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0198 : BasePool := (.leaf ⟨((4609, -6860, 88),
    (-6412, -4345, -2884), (2440, 1540, -7745)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0199 : BasePool := (.node gPool6p28_pool28_part_0197
    gPool6p28_pool28_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0200 : BasePool := (.leaf ⟨((7337, -2320,
    -3016), (-400, -6985, 4400), (-3784, -3760, -6313)), 1, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0201 : BasePool := (.leaf ⟨((2111, 4280,
    -6748), (4648, -6335, -2564), (-6500, -3140, -4025)), 1, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0202 : BasePool := (.node gPool6p28_pool28_part_0200
    gPool6p28_pool28_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0203 : BasePool := (.node gPool6p28_pool28_part_0199
    gPool6p28_pool28_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0204 : BasePool := (.node gPool6p28_pool28_part_0196
    gPool6p28_pool28_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0205 : BasePool := (.leaf ⟨((-503, -5960, 5704), (-8200,
    -265, -1000), (904, -5720, -5897)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0206 : BasePool := (.leaf ⟨((3455, -5740, -4840), (2156,
    -4345, 6692), (-7192, -4060, -319)), 1, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0207 : BasePool := (.node gPool6p28_pool28_part_0205
    gPool6p28_pool28_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0208 : BasePool := (.leaf ⟨((-5887, 3080, 4916), (-5800,
    -3265, -4900), (116, -6940, 4487)), 1, 3, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0209 : BasePool := (.leaf ⟨((4159, -3812, 6040), (6940,
    505,
    -4460), (1688, 7316, 3455)), 1, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0210 : BasePool := (.node gPool6p28_pool28_part_0208
    gPool6p28_pool28_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0211 : BasePool := (.node gPool6p28_pool28_part_0207
    gPool6p28_pool28_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0212 : BasePool := (.leaf ⟨((-2345, -7040, 3640), (5632,
    -4151, -4400), (5576, 1232, 5975)), 1, 4,
    5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0213 : BasePool := (.leaf ⟨((4105, 3160, -6440), (-5992,
    -2569, -5080), (-3944, 7192, 1015)), 1, 4, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0214 : BasePool := (.node gPool6p28_pool28_part_0212
    gPool6p28_pool28_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0215 : BasePool := (.leaf ⟨((-3593, -6776, -3080),
    (-6776,
    4393, -1760), (3080, 1760, -7465)), 1, 4,
    5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0216 : BasePool := (.leaf ⟨((-2233, 7844, 1340), (-6844,
    -1183, -4480), (-4060, -2320, 6815)), 1, 4, 6,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0217 : BasePool := (.node gPool6p28_pool28_part_0215
    gPool6p28_pool28_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0218 : BasePool := (.node gPool6p28_pool28_part_0214
    gPool6p28_pool28_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0219 : BasePool := (.node gPool6p28_pool28_part_0211
    gPool6p28_pool28_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0220 : BasePool := (.node gPool6p28_pool28_part_0204
    gPool6p28_pool28_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0221 : BasePool := (.leaf ⟨((3487, -5216, 5380), (7216,
    3937, -860), (-2020,
    5060, 6215)), 1, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0222 : BasePool := (.leaf ⟨((-6983, 844, -4340), (2156,
    -6433, -4720), (-3860, -5120,
    5215)), 1, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0223 : BasePool := (.node gPool6p28_pool28_part_0221
    gPool6p28_pool28_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0224 : BasePool := (.leaf ⟨((-5767, -844, -5860), (5044,
    3583, -5480), (3100,
    -7400, -1985)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0225 : BasePool := (.leaf ⟨((-5951, 5368, 2020), (-5240,
    -3905, -5060), (-2332,
    -4924, 6215)), 1, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0226 : BasePool := (.node gPool6p28_pool28_part_0224
    gPool6p28_pool28_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0227 : BasePool := (.node gPool6p28_pool28_part_0223
    gPool6p28_pool28_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0228 : BasePool := (.leaf ⟨((-671, 8128, -1340), (400,
    1375,
    8140),
    (8228, 596, -505)), 1, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0229 : BasePool := (.leaf ⟨((-3455, -4460, 6040), (428,
    6521, 5060), (-7496,
    2428, -2495)), 1, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0230 : BasePool := (.node gPool6p28_pool28_part_0228
    gPool6p28_pool28_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0231 : BasePool := (.leaf ⟨((-185, -6020, -5660), (7868,
    1601, -1960),
    (2524, -5432, 5695)), 1, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0232 : BasePool := (.leaf ⟨((-2233, -4756, 6380), (-7756,
    2783, -640),
    (-1780, -6160, -5215)), 1, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0233 : BasePool := (.node gPool6p28_pool28_part_0231
    gPool6p28_pool28_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0234 : BasePool := (.node gPool6p28_pool28_part_0230
    gPool6p28_pool28_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0235 : BasePool := (.node gPool6p28_pool28_part_0227
    gPool6p28_pool28_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0236 : BasePool := (.leaf ⟨((3455, -6040, 4460),
    (-1688, 4159, 6940), (-7316, -3812, 505)), 1, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0237 : BasePool := (.leaf ⟨((1865, -7120, -3760),
    (-7888, -841, -2320), (1616, 4112, -6985)), 1, 4, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0238 : BasePool := (.node gPool6p28_pool28_part_0236
    gPool6p28_pool28_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0239 : BasePool := (.leaf ⟨((6905, -3940,
    -2260), (-3548, -2111, -7160), (2836, 6952, -3455)), 1, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0240 : BasePool := (.leaf ⟨((-4537, -5884,
    3620), (-6884, 3487, -2960), (580, -4640, -6815)), 1, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0241 : BasePool := (.node gPool6p28_pool28_part_0239
    gPool6p28_pool28_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0242 : BasePool := (.node gPool6p28_pool28_part_0238
    gPool6p28_pool28_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0243 : BasePool := (.leaf ⟨((-5545, -6040, 1040), (-5912,
    5641, 1240), (-1616, 88, -8105)), 1, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0244 : BasePool := (.leaf ⟨((-1567, 7556, 2960), (-7844,
    -2183, 1420), (2080, -2540, 7585)), 1, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0245 : BasePool := (.node gPool6p28_pool28_part_0243
    gPool6p28_pool28_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0246 : BasePool := (.leaf ⟨((5335, -4280, -4640), (5960,
    5417, 1856), (2080, -4544, 6583)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0247 : BasePool := (.leaf ⟨((-65, -7364, -3752), (-8260,
    185, -220), (280, 3748, -7361)), 1, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0248 : BasePool := (.node gPool6p28_pool28_part_0246
    gPool6p28_pool28_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0249 : BasePool := (.node gPool6p28_pool28_part_0245
    gPool6p28_pool28_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0250 : BasePool := (.node gPool6p28_pool28_part_0242
    gPool6p28_pool28_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0251 : BasePool := (.node gPool6p28_pool28_part_0235
    gPool6p28_pool28_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0252 : BasePool := (.node gPool6p28_pool28_part_0220
    gPool6p28_pool28_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0253 : BasePool := (.node gPool6p28_pool28_part_0189
    gPool6p28_pool28_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0254 : BasePool := (.node gPool6p28_pool28_part_0126
    gPool6p28_pool28_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0255 : BasePool := (.leaf ⟨((2465, -5524, -5632), (-7540,
    -3385, 20),
    (-2320, 5132, -6049)), 1, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0256 : BasePool := (.leaf ⟨((-6335, 4036, 3448), (-1540,
    -6535, 4820),
    (5080, 3052, 5761)), 1, 5, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0257 : BasePool := (.node gPool6p28_pool28_part_0255
    gPool6p28_pool28_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0258 : BasePool := (.leaf ⟨((-2975, -4508, 6256), (-2300,
    6919, 3892),
    (-7360, -340, -3745)), 1, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0259 : BasePool := (.leaf ⟨((185, -7540, 3380), (-7540,
    -1537, -3016),
    (3380, -3016, -6913)), 1, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0260 : BasePool := (.node gPool6p28_pool28_part_0258
    gPool6p28_pool28_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0261 : BasePool := (.node gPool6p28_pool28_part_0257
    gPool6p28_pool28_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0262 : BasePool := (.leaf ⟨((-1735, 1700, -7900), (7900,
    -1343, -2024), (-1700, -7976, -1343)), 1, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0263 : BasePool := (.leaf ⟨((-3265, -6940, 3080), (4900,
    -4487, -4916), (5800, -116, 5887)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0264 : BasePool := (.node gPool6p28_pool28_part_0262
    gPool6p28_pool28_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0265 : BasePool := (.leaf ⟨((3415, 7312, -1784),
    (-2320, -841, -7888), (-7160, 3760, 1705)), 1, 5, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0266 : BasePool := (.leaf ⟨((-2785, 1616, -7612),
    (160, 8095, 1660), (7780, 412, -2759)), 1, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0267 : BasePool := (.node gPool6p28_pool28_part_0265
    gPool6p28_pool28_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0268 : BasePool := (.node gPool6p28_pool28_part_0264
    gPool6p28_pool28_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0269 : BasePool := (.node gPool6p28_pool28_part_0261
    gPool6p28_pool28_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0270 : BasePool := (.leaf ⟨((-6535,
    1436, -4852), (-1660, -8095, -160), (-4780, 848, 6689)), 1, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0271 : BasePool := (.leaf ⟨((-4255,
    -7024, 932), (-5440, 3935, 4820), (-4540, 1868, -6649)), 1, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0272 : BasePool := (.node gPool6p28_pool28_part_0270
    gPool6p28_pool28_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0273 : BasePool := (.leaf ⟨((505,
    5956, -5708), (-6940, -2785, -3520), (-4460, 5008, 4831)), 1, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0274 : BasePool := (.leaf ⟨((-185, 8260,
    220), (5660, 287, -6016), (-6020, 16, -5663)), 1, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0275 : BasePool := (.node gPool6p28_pool28_part_0273
    gPool6p28_pool28_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0276 : BasePool := (.node gPool6p28_pool28_part_0272
    gPool6p28_pool28_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0277 : BasePool := (.leaf ⟨((-3935,
    724, -7232), (1460, 8135, 20), (7120, -1268, -4001)), 1, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0278 : BasePool := (.leaf ⟨((2135, 7640,
    -2320), (-5080, -553, -6496), (-6160, 3104, 4553)), 1, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0279 : BasePool := (.node gPool6p28_pool28_part_0277
    gPool6p28_pool28_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0280 : BasePool := (.leaf ⟨((385,
    -7976, -2132), (-1960, 1985, -7780), (8020, 868, -1799)), 1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0281 : BasePool := (.leaf ⟨((2815, 6964,
    3448), (-7540, 3335, -580), (-1880, -2948, 7489)), 1, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0282 : BasePool := (.node gPool6p28_pool28_part_0280
    gPool6p28_pool28_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0283 : BasePool := (.node gPool6p28_pool28_part_0279
    gPool6p28_pool28_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0284 : BasePool := (.node gPool6p28_pool28_part_0276
    gPool6p28_pool28_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0285 : BasePool := (.node gPool6p28_pool28_part_0269
    gPool6p28_pool28_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0286 : BasePool := (.leaf ⟨((1985, 6920, -4060), (1400,
    -4417, -6844), (-7900, 956, -2233)), 1, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0287 : BasePool := (.leaf ⟨((505, -8228, -596), (1340,
    671,
    -8128), (8140, 400, 1375)), 1, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0288 : BasePool := (.node gPool6p28_pool28_part_0286
    gPool6p28_pool28_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0289 : BasePool := (.leaf ⟨((4345, -5348, 4564), (1540,
    -4511, -6752), (6860, 4400, -1375)), 1, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0290 : BasePool := (.leaf ⟨((65, 6440, 5180), (3640,
    -4673,
    5764), (7420, 2236, -2873)), 1, 6, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0291 : BasePool := (.node gPool6p28_pool28_part_0289
    gPool6p28_pool28_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0292 : BasePool := (.node gPool6p28_pool28_part_0288
    gPool6p28_pool28_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0293 : BasePool := (.leaf ⟨((-1535, -4760, 6580), (4760,
    -5953, -3196), (6580, 3196, 3847)), 1, 6, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0294 : BasePool := (.leaf ⟨((1697, 6496, -4820), (7504,
    -3103, -1540), (-3020, -4060, -6535)), 4, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0295 : BasePool := (.node gPool6p28_pool28_part_0293
    gPool6p28_pool28_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0296 : BasePool := (.leaf ⟨((-2551, -6968, 3640), (3640,
    2345, 7040), (-6968, 3776, 2345)), 4, 1, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0297 : BasePool := (.leaf ⟨((-1975, -8000, 640), (5312,
    -809, 6280), (-6016, 1912, 5335)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0298 : BasePool := (.node gPool6p28_pool28_part_0296
    gPool6p28_pool28_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0299 : BasePool := (.node gPool6p28_pool28_part_0295
    gPool6p28_pool28_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0300 : BasePool := (.node gPool6p28_pool28_part_0292
    gPool6p28_pool28_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0301 : BasePool := (.leaf ⟨((4777, -6664, 1040), (6136,
    4823, 2720), (-2800, -800, 7735)),
    4, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0302 : BasePool := (.leaf ⟨((-2759, -7612, -1660),
    (-7780,
    2785, 160), (412, 1616, -8095)), 4, 1,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0303 : BasePool := (.node gPool6p28_pool28_part_0301
    gPool6p28_pool28_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0304 : BasePool := (.leaf ⟨((4417, -6844, 1400), (-956,
    -2233, -7900), (6920, 4060, -1985)), 4,
    1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0305 : BasePool := (.leaf ⟨((-7127, 2264, -3520), (4136,
    4873, -5240), (640, -6280, -5335)), 4, 1, 14,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0306 : BasePool := (.node gPool6p28_pool28_part_0304
    gPool6p28_pool28_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0307 : BasePool := (.node gPool6p28_pool28_part_0303
    gPool6p28_pool28_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0308 : BasePool := (.leaf ⟨((-6239, 3248, 4340), (-4480,
    -6815, -1340), (3052, -3364,
    6905)), 4, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0309 : BasePool := (.leaf ⟨((-641, 5912, -5740), (8200,
    1025, 140), (812, -5684, -5945)),
    4, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0310 : BasePool := (.node gPool6p28_pool28_part_0308
    gPool6p28_pool28_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0311 : BasePool := (.leaf ⟨((-7585, 3220, 640), (3188,
    7609,
    -500), (-784, -212, -8225)),
    4, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0312 : BasePool := (.leaf ⟨((-4735, 3220, -5960), (6548,
    4039, -3020), (1736, -6452, -4865)), 4,
    1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0313 : BasePool := (.node gPool6p28_pool28_part_0311
    gPool6p28_pool28_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0314 : BasePool := (.node gPool6p28_pool28_part_0310
    gPool6p28_pool28_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0315 : BasePool := (.node gPool6p28_pool28_part_0307
    gPool6p28_pool28_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0316 : BasePool := (.node gPool6p28_pool28_part_0300
    gPool6p28_pool28_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0317 : BasePool := (.node gPool6p28_pool28_part_0285
    gPool6p28_pool28_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0318 : BasePool := (.leaf ⟨((-2687, -7816, 20), (-6184,
    2113,
    -5060), (4780, -1660, -6535)), 4, 1, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0319 : BasePool := (.leaf ⟨((223, 7760, -2836), (4640,
    -2465,
    -6380), (-6836, -1420, -4423)), 4, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0320 : BasePool := (.node gPool6p28_pool28_part_0318
    gPool6p28_pool28_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0321 : BasePool := (.leaf ⟨((-577, -8060, -1736), (8060,
    -185, -1820), (1736, -1820, 7873)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0322 : BasePool := (.leaf ⟨((-5975, 2360, -5200), (1336,
    7895,
    2048), (5552, 640, -6089)), 4, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0323 : BasePool := (.node gPool6p28_pool28_part_0321
    gPool6p28_pool28_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0324 : BasePool := (.node gPool6p28_pool28_part_0320
    gPool6p28_pool28_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0325 : BasePool := (.leaf ⟨((-4705, 5860, -3440),
    (-6404, -2425, 4628), (2272, 5300, 5921)), 4, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0326 : BasePool := (.leaf ⟨((-6847, 4540, 904), (-2500,
    -4985, 6100), (3896, 4780, 5503)), 4, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0327 : BasePool := (.node gPool6p28_pool28_part_0325
    gPool6p28_pool28_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0328 : BasePool := (.leaf ⟨((4001, 7060, -1568), (6668,
    -4295, -2324), (-2800, -140, -7775)), 4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0329 : BasePool := (.leaf ⟨((-2311, 7900, 748), (-4252,
    -575,
    -7064), (-6700, -2360, 4225)), 4, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0330 : BasePool := (.node gPool6p28_pool28_part_0328
    gPool6p28_pool28_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0331 : BasePool := (.node gPool6p28_pool28_part_0327
    gPool6p28_pool28_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0332 : BasePool := (.node gPool6p28_pool28_part_0324
    gPool6p28_pool28_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0333 : BasePool := (.leaf ⟨((-3335, 1460,
    -7420), (5684, -4865, -3512), (-4988, -6520, 959)), 4, 3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0334 : BasePool := (.leaf ⟨((-319, -6920,
    -4508), (-7192, -1985, 3556), (-4060, 4060, -5945)), 4, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0335 : BasePool := (.node gPool6p28_pool28_part_0333
    gPool6p28_pool28_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0336 : BasePool := (.leaf ⟨((-3199,
    -6680, -3668), (4568, -4865, 4876), (-6100, -140, 5575)), 4, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0337 : BasePool := (.leaf ⟨((-5063, 5684,
    -3220), (5516, 1537, -5960), (-3500, -5800, -4735)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0338 : BasePool := (.node gPool6p28_pool28_part_0336
    gPool6p28_pool28_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0339 : BasePool := (.node gPool6p28_pool28_part_0335
    gPool6p28_pool28_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0340 : BasePool := (.leaf ⟨((5129, 6328, -1400), (-1400,
    2825, 7640), (6328, -4504, 2825)), 4, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0341 : BasePool := (.leaf ⟨((-4537, 1516, -6740), (1684,
    8063, 680), (6700, -1000, -4735)), 4, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0342 : BasePool := (.node gPool6p28_pool28_part_0340
    gPool6p28_pool28_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0343 : BasePool := (.leaf ⟨((3713, -3884, 6280), (-7316,
    -2887, 2540), (1000, -6700, -4735)), 4, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0344 : BasePool := (.leaf ⟨((4553, 6496, 2320), (-3104,
    -553, 7640), (6160, -5080, 2135)), 4, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0345 : BasePool := (.node gPool6p28_pool28_part_0343
    gPool6p28_pool28_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0346 : BasePool := (.node gPool6p28_pool28_part_0342
    gPool6p28_pool28_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0347 : BasePool := (.node gPool6p28_pool28_part_0339
    gPool6p28_pool28_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0348 : BasePool := (.node gPool6p28_pool28_part_0332
    gPool6p28_pool28_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0349 : BasePool := (.leaf ⟨((-127, 8236, -680), (7636,
    377,
    3140), (3160, -580, -7615)), 4,
    4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0350 : BasePool := (.leaf ⟨((4183, -4144, -5800), (3056,
    -5033, 5800), (-6440, -5080, -1015)), 4, 4,
    16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0351 : BasePool := (.node gPool6p28_pool28_part_0349
    gPool6p28_pool28_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0352 : BasePool := (.leaf ⟨((-3199, -4568, 6100), (-6680,
    4865, 140), (-3668, -4876, -5575)), 4,
    4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0353 : BasePool := (.leaf ⟨((2785, -5860, 5120), (4540,
    -3193, -6124), (6320, 4876, 2143)), 4, 5, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0354 : BasePool := (.node gPool6p28_pool28_part_0352
    gPool6p28_pool28_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0355 : BasePool := (.node gPool6p28_pool28_part_0351
    gPool6p28_pool28_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0356 : BasePool := (.leaf ⟨((55, 8144, -1408), (-8240,
    -55,
    -640), (-640, 1408, 8119)), 4,
    5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0357 : BasePool := (.leaf ⟨((-1735, 580, -8060), (1700,
    -8033, -944), (-7900, -1856, 1567)), 4, 5, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0358 : BasePool := (.node gPool6p28_pool28_part_0356
    gPool6p28_pool28_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0359 : BasePool := (.leaf ⟨((-385, -3080, 7660), (5240,
    -6017, -2156), (6380, 4756, 2233)), 4, 5, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0360 : BasePool := (.leaf ⟨((2785, 5120, -5860), (6320,
    2143, 4876), (4540, -6124, -3193)), 4, 6, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0361 : BasePool := (.node gPool6p28_pool28_part_0359
    gPool6p28_pool28_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0362 : BasePool := (.node gPool6p28_pool28_part_0358
    gPool6p28_pool28_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0363 : BasePool := (.node gPool6p28_pool28_part_0355
    gPool6p28_pool28_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0364 : BasePool := (.leaf ⟨((7735, -2320, 1760), (2800,
    4553, -6304), (800, 6496, 5047)), 4,
    6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0365 : BasePool := (.leaf ⟨((2335, -3760, 6980), (6880,
    4577, 164), (-3940, 5764, 4423)), 4, 6, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0366 : BasePool := (.node gPool6p28_pool28_part_0364
    gPool6p28_pool28_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0367 : BasePool := (.leaf ⟨((4025, 6748, -2564), (6500,
    -2111, 4648), (3140, -4280, -6335)), 4, 6,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0368 : BasePool := (.leaf ⟨((-2425, -7868, 724), (7900,
    -2401, 368), (-140, 800, 8225)), 4, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0369 : BasePool := (.node gPool6p28_pool28_part_0367
    gPool6p28_pool28_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0370 : BasePool := (.node gPool6p28_pool28_part_0366
    gPool6p28_pool28_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0371 : BasePool := (.leaf ⟨((4865, 6220, 2440), (-4340,
    647,
    7004), (5080, -5404, 3647)), 4, 6, 13,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0372 : BasePool := (.leaf ⟨((3265, -5800, -4900), (3080,
    5887, -4916), (6940, 116, 4487)), 4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0373 : BasePool := (.node gPool6p28_pool28_part_0371
    gPool6p28_pool28_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0374 : BasePool := (.leaf ⟨((3415, -2320, 7160), (-3760,
    -7337, -584), (6520, -3016, -4087)), 4, 6, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0375 : BasePool := (.leaf ⟨((575, 5608, -6044), (5800,
    4031,
    4292), (5860, -4540, -3655)), 4, 6, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0376 : BasePool := (.node gPool6p28_pool28_part_0374
    gPool6p28_pool28_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0377 : BasePool := (.node gPool6p28_pool28_part_0373
    gPool6p28_pool28_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0378 : BasePool := (.node gPool6p28_pool28_part_0370
    gPool6p28_pool28_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0379 : BasePool := (.node gPool6p28_pool28_part_0363
    gPool6p28_pool28_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0380 : BasePool := (.node gPool6p28_pool28_part_0348
    gPool6p28_pool28_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0381 : BasePool := (.node gPool6p28_pool28_part_0317
    gPool6p28_pool28_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0382 : BasePool := (.leaf ⟨((-7105, 2552, -3364), (1160,
    7511, 3248), (4060, 2320, -6815)), 1, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0383 : BasePool := (.leaf ⟨((-4959, 6612, 0), (-4788,
    -3591,
    5700), (4560, 3420, 5985)), 0, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0384 : BasePool := (.node gPool6p28_pool28_part_0382
    gPool6p28_pool28_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0385 : BasePool := (.leaf ⟨((5887, 5800, -116), (1160,
    -1015,
    8120), (5684, -5800, -1537)), 1, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0386 : BasePool := (.leaf ⟨((1235, -7714, -2698), (190,
    2755, -7790),
    (8170, 1102, 589)), 1, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0387 : BasePool := (.node gPool6p28_pool28_part_0385
    gPool6p28_pool28_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0388 : BasePool := (.node gPool6p28_pool28_part_0384
    gPool6p28_pool28_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0389 : BasePool := (.leaf ⟨((-2755, -6346, -4522), (5510,
    1805,
    -5890), (5510, -4978, 3629)), 1, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0390 : BasePool := (.leaf ⟨((5795, 3382, -4826), (-2090,
    -5149,
    -6118), (-5510, 5510, -2755)), 4, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0391 : BasePool := (.node gPool6p28_pool28_part_0389
    gPool6p28_pool28_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0392 : BasePool := (.leaf ⟨((-2835, -7290, -2670),
    (-1890,
    3405, -7290), (7530, -1890, -2835)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0393 : BasePool := (.leaf ⟨((-5715, -5310, 2730), (3510,
    -6045, -4410), (4830, -1890, 6435)), 0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0394 : BasePool := (.node gPool6p28_pool28_part_0392
    gPool6p28_pool28_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0395 : BasePool := (.node gPool6p28_pool28_part_0391
    gPool6p28_pool28_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0396 : BasePool := (.node gPool6p28_pool28_part_0388
    gPool6p28_pool28_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0397 : BasePool := (.leaf ⟨((4535,
    -6880, -640), (4640, 2465, 6380), (-5120, -3860, 5215)), 1, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0398 : BasePool := (.leaf ⟨((-2015, -4400,
    6700), (5200, -5975, -2360), (6100, 3640, 4225)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0399 : BasePool := (.node gPool6p28_pool28_part_0397
    gPool6p28_pool28_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0400 : BasePool := (.leaf ⟨((-1535,
    6580, -4760), (140, 4865, 6680), (8120, 1160, -1015)), 1, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0401 : BasePool := (.leaf ⟨((1735, 7900,
    -1700), (-5300, 2425, 5860), (6100, -140, 5575)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0402 : BasePool := (.node gPool6p28_pool28_part_0400
    gPool6p28_pool28_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0403 : BasePool := (.node gPool6p28_pool28_part_0399
    gPool6p28_pool28_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0404 : BasePool := (.leaf ⟨((-4735, -6280, 2540), (-5960,
    5335, 2080), (-3220, -640, -7585)), 1, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0405 : BasePool := (.leaf ⟨((3655, 5860, 4540), (7060,
    -4295, -140), (2260, 3940, -6905)), 1, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0406 : BasePool := (.node gPool6p28_pool28_part_0404
    gPool6p28_pool28_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0407 : BasePool := (.leaf ⟨((4995, 6210, -2190), (6390,
    -5235, -270), (-1590, -1530, -7965)), 0, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0408 : BasePool := (.leaf ⟨((2717, -6194, 4750), (-494,
    4883, 6650), (-7790, -2470, 1235)), 4, 1, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0409 : BasePool := (.node gPool6p28_pool28_part_0407
    gPool6p28_pool28_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0410 : BasePool := (.node gPool6p28_pool28_part_0406
    gPool6p28_pool28_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0411 : BasePool := (.node gPool6p28_pool28_part_0403
    gPool6p28_pool28_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0412 : BasePool := (.node gPool6p28_pool28_part_0396
    gPool6p28_pool28_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0413 : BasePool := (.leaf ⟨((-5855, -4460, 3760), (5740,
    -3455, 4840), (-1040, 6040, 5545)),
    1, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0414 : BasePool := (.leaf ⟨((2785, -6320, 4540), (7760,
    2615, -1120), (-580, 4640, 6815)), 1, 0,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0415 : BasePool := (.node gPool6p28_pool28_part_0413
    gPool6p28_pool28_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0416 : BasePool := (.leaf ⟨((-5215, -4340, 4720), (-1780,
    -4865, -6440), (6160, -5080, 2135)),
    4, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0417 : BasePool := (.leaf ⟨((6335, 4840, -2180), (4280,
    -6665, -2360), (-3140, 680, -7615)), 4, 0,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0418 : BasePool := (.node gPool6p28_pool28_part_0416
    gPool6p28_pool28_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0419 : BasePool := (.node gPool6p28_pool28_part_0415
    gPool6p28_pool28_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0420 : BasePool := (.leaf ⟨((5715, 5310, 2730), (-1758,
    -2115, 7794), (5706, -5970,
    -333)), 0, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0421 : BasePool := (.leaf ⟨((6861, -3798, -2610), (2502,
    -861, 7830), (-3870, -7290,
    435)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0422 : BasePool := (.node gPool6p28_pool28_part_0420
    gPool6p28_pool28_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0423 : BasePool := (.leaf ⟨((-45, -6990, -4410), (-5886,
    3123, -4890), (5802, 3114,
    -4995)), 0, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0424 : BasePool := (.leaf ⟨((7725, -1350, -2610), (486,
    7827, -2610), (2898, 2286,
    7395)), 0, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0425 : BasePool := (.node gPool6p28_pool28_part_0423
    gPool6p28_pool28_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0426 : BasePool := (.node gPool6p28_pool28_part_0422
    gPool6p28_pool28_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0427 : BasePool := (.node gPool6p28_pool28_part_0419
    gPool6p28_pool28_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0428 : BasePool := (.leaf ⟨((1485, 8130, -90), (-4050,
    819,
    7158),
    (7050, -1242, 4131)), 0, 6, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0429 : BasePool := (.leaf ⟨((-7875, 1650, -1890), (-1134,
    3213, 7530),
    (2238, 7434, -2835)), 0, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0430 : BasePool := (.node gPool6p28_pool28_part_0428
    gPool6p28_pool28_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0431 : BasePool := (.leaf ⟨((1725, 7650, -2610), (126,
    2643,
    7830),
    (8082, -1674, 435)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0432 : BasePool := (.leaf ⟨((1485, -3210, -7470), (-7578,
    2205, -2454), (2946,
    7290, -2547)), 0, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0433 : BasePool := (.node gPool6p28_pool28_part_0431
    gPool6p28_pool28_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0434 : BasePool := (.node gPool6p28_pool28_part_0430
    gPool6p28_pool28_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0435 : BasePool := (.leaf ⟨((1725, -2610, -7650), (-2142,
    7395,
    -3006), (7794, 2610, 867)), 0, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0436 : BasePool := (.leaf ⟨((3213, -7530, 1134), (-7434,
    -2835, 2238),
    (-1650, -1890, -7875)), 0, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0437 : BasePool := (.node gPool6p28_pool28_part_0435
    gPool6p28_pool28_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0438 : BasePool := (.leaf ⟨((-4131, -7050, 1242), (-90,
    1485,
    8130), (-7158, 4050, -819)), 0, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0439 : BasePool := (.leaf ⟨((-6867, 4350, 1494), (3294,
    6525, -3858),
    (-3210, -2610, -7155)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0440 : BasePool := (.node gPool6p28_pool28_part_0438
    gPool6p28_pool28_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0441 : BasePool := (.node gPool6p28_pool28_part_0437
    gPool6p28_pool28_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0442 : BasePool := (.node gPool6p28_pool28_part_0434
    gPool6p28_pool28_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0443 : BasePool := (.node gPool6p28_pool28_part_0427
    gPool6p28_pool28_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0444 : BasePool := (.node gPool6p28_pool28_part_0412
    gPool6p28_pool28_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0445 : BasePool := (.leaf ⟨((-6003,
    2610, 5046), (5646, 3555, 4878), (-630, 6990, -4365)), 0, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0446 : BasePool := (.leaf ⟨((-4323, 1890,
    -6786), (5886, -3405, -4698), (-3870, -7290, 435)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0447 : BasePool := (.node gPool6p28_pool28_part_0445
    gPool6p28_pool28_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0448 : BasePool := (.leaf ⟨((4995,
    -6510, -990), (-594, -1683, 8070), (-6558, -4806, -1485)), 0, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0449 : BasePool := (.leaf ⟨((-483, 5994,
    5670), (5670, -3885, 4590), (5994, 4158, -3885)), 0, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0450 : BasePool := (.node gPool6p28_pool28_part_0448
    gPool6p28_pool28_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0451 : BasePool := (.node gPool6p28_pool28_part_0447
    gPool6p28_pool28_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0452 : BasePool := (.leaf ⟨((-3555, 7290, -1590), (4026,
    3357, 6390), (6282, 1974, -4995)), 0, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0453 : BasePool := (.leaf ⟨((4749, 5418, 4050), (-2682,
    6051, -4950), (-6210, 1530, 5235)), 0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0454 : BasePool := (.node gPool6p28_pool28_part_0452
    gPool6p28_pool28_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0455 : BasePool := (.leaf ⟨((3405, -7290, 1890), (-6966,
    -3837, -2250), (2862, -666, -7725)), 0, 4, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0456 : BasePool := (.leaf ⟨((-3267, 3906, 6510), (-6510,
    2205, -4590), (-3906, -6942, 2205)), 0, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0457 : BasePool := (.node gPool6p28_pool28_part_0455
    gPool6p28_pool28_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0458 : BasePool := (.node gPool6p28_pool28_part_0454
    gPool6p28_pool28_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0459 : BasePool := (.node gPool6p28_pool28_part_0451
    gPool6p28_pool28_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0460 : BasePool := (.leaf ⟨((-435, 6786, 4698), (7470,
    -1677, 3114), (3510, 4410, -6045)),
    0, 5, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0461 : BasePool := (.leaf ⟨((-4995, -4698, -4614),
    (-4890,
    6525, -1350), (4410, 1914, -6723)), 0,
    5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0462 : BasePool := (.node gPool6p28_pool28_part_0460
    gPool6p28_pool28_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0463 : BasePool := (.leaf ⟨((915, 7686, -2898), (630,
    -2973,
    -7686), (-8190, 630, -915)), 0,
    6, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0464 : BasePool := (.leaf ⟨((2925, 7722, 354), (-1110,
    45,
    8190), (7650, -2946, 1053)), 0, 6, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0465 : BasePool := (.node gPool6p28_pool28_part_0463
    gPool6p28_pool28_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0466 : BasePool := (.node gPool6p28_pool28_part_0462
    gPool6p28_pool28_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0467 : BasePool := (.leaf ⟨((-1725, -6678, 4554), (6390,
    1725, 4950), (-4950, 4554, 4803)),
    0, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0468 : BasePool := (.leaf ⟨((45, 8238, 666), (-8190, -45,
    1110), (1110, -666, 8163)), 0, 6, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0469 : BasePool := (.node gPool6p28_pool28_part_0467
    gPool6p28_pool28_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0470 : BasePool := (.leaf ⟨((-2209, -4012, -6880), (1100,
    -7225, 3860), (-7888, 116, 2465)), 1, 1,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0471 : BasePool := (.leaf ⟨((-967, 4820, 6644), (6220,
    -3935, 3760), (5356, 5440, -3167)), 1, 2, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0472 : BasePool := (.node gPool6p28_pool28_part_0470
    gPool6p28_pool28_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0473 : BasePool := (.node gPool6p28_pool28_part_0469
    gPool6p28_pool28_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0474 : BasePool := (.node gPool6p28_pool28_part_0466
    gPool6p28_pool28_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0475 : BasePool := (.node gPool6p28_pool28_part_0459
    gPool6p28_pool28_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0476 : BasePool := (.leaf ⟨((-3415, 7160, -2320), (-1784,
    1705, 7888),
    (7312, 3760, 841)), 1, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0477 : BasePool := (.leaf ⟨((-4105, 7160, 440), (-1336,
    -265, -8152), (-7048,
    -4120, 1289)), 1, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0478 : BasePool := (.node gPool6p28_pool28_part_0476
    gPool6p28_pool28_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0479 : BasePool := (.leaf ⟨((6689, -4852, -160), (-4780,
    -6535, -1660),
    (848, 1436, -8095)), 1, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0480 : BasePool := (.leaf ⟨((-1183, 7844, -2320), (6844,
    2233, 4060), (4480,
    -1340, -6815)), 1, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0481 : BasePool := (.node gPool6p28_pool28_part_0479
    gPool6p28_pool28_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0482 : BasePool := (.node gPool6p28_pool28_part_0478
    gPool6p28_pool28_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0483 : BasePool := (.leaf ⟨((-3193, -4876, -5860), (6124,
    2143,
    -5120), (4540, -6320, 2785)), 1, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0484 : BasePool := (.leaf ⟨((-6215, -3788, 3916), (-1420,
    -4609,
    -6712), (5260, -5720, 2815)), 1, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0485 : BasePool := (.node gPool6p28_pool28_part_0483
    gPool6p28_pool28_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0486 : BasePool := (.leaf ⟨((65, 5180, 6440), (7420,
    -2873,
    2236), (3640, 5764, -4673)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0487 : BasePool := (.leaf ⟨((-4225, 3944, -5908), (3640,
    7105, 2140),
    (6100, -1508, -5369)), 1, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0488 : BasePool := (.node gPool6p28_pool28_part_0486
    gPool6p28_pool28_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0489 : BasePool := (.node gPool6p28_pool28_part_0485
    gPool6p28_pool28_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0490 : BasePool := (.node gPool6p28_pool28_part_0482
    gPool6p28_pool28_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0491 : BasePool := (.leaf ⟨((1375, 4564, -6752),
    (6860, -4345, -1540), (-4400, -5348, -4511)), 1, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0492 : BasePool := (.leaf ⟨((6665, -3448, 3464),
    (-4280, -1289, 6952), (-2360, -7400, -2825)), 1, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0493 : BasePool := (.node gPool6p28_pool28_part_0491
    gPool6p28_pool28_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0494 : BasePool := (.leaf ⟨((-2335, 5564,
    5648), (-3940, 4295, -5860), (-6880, -4348, 1439)), 1, 6, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0495 : BasePool := (.leaf ⟨((4865, 6092, 2744),
    (6220, -5369, 892), (2440, 1540, -7745)), 1, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0496 : BasePool := (.node gPool6p28_pool28_part_0494
    gPool6p28_pool28_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0497 : BasePool := (.node gPool6p28_pool28_part_0493
    gPool6p28_pool28_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0498 : BasePool := (.leaf ⟨((-6601, 4960,
    -368), (1568, 1495, -7976), (-4720, -6440, -2135)), 4, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0499 : BasePool := (.leaf ⟨((185, -5660,
    -6020), (-2524, 5695, -5432), (7868, 1960, -1601)), 4, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0500 : BasePool := (.node gPool6p28_pool28_part_0498
    gPool6p28_pool28_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0501 : BasePool := (.leaf ⟨((4729,
    5180, -4372), (5572, 65, 6104), (3860, -6440, -3455)), 4, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0502 : BasePool := (.leaf ⟨((6625, 4640,
    1700), (-4304, 6815, -1828), (-2428, 580, 7879)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0503 : BasePool := (.node gPool6p28_pool28_part_0501
    gPool6p28_pool28_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0504 : BasePool := (.node gPool6p28_pool28_part_0500
    gPool6p28_pool28_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0505 : BasePool := (.node gPool6p28_pool28_part_0497
    gPool6p28_pool28_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0506 : BasePool := (.node gPool6p28_pool28_part_0490
    gPool6p28_pool28_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0507 : BasePool := (.node gPool6p28_pool28_part_0475
    gPool6p28_pool28_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0508 : BasePool := (.node gPool6p28_pool28_part_0444
    gPool6p28_pool28_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0509 : BasePool := (.node gPool6p28_pool28_part_0381
    gPool6p28_pool28_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p28_pool28_part_0510 : BasePool := (.node gPool6p28_pool28_part_0254
    gPool6p28_pool28_part_0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool6p28_pool28_part_0510

theorem pool28_ok : poolValid 19 29 dirs19 dirs29 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
