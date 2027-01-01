/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable5

/-! # Quad Geo Pool5p41 -/

@[expose] public section

namespace Sun273568.Quad.Geo5
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool41` for the quad geo pool5p41 case. -/
noncomputable abbrev gPool5p41_pool41_part_0000 : BasePool := (.leaf ⟨((3325, 3116, -4712), (4180,
    -5035, -380), (-3800, -2812, -4541)), 3, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0001 : BasePool := (.leaf ⟨((905, -5090, 4030), (6410,
    55,
    -1370), (1030, 4130, 4985)), 4, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0002 : BasePool := (.node gPool5p41_pool41_part_0000
    gPool5p41_pool41_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0003 : BasePool := (.leaf ⟨((2115, -5112, -3516), (-4920,
    -3645, 2340), (-3780, 1884, -5013)), 0, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0004 : BasePool := (.leaf ⟨((3627, -5460, 36), (5364,
    3555,
    -1248), (1020, 720, 6435)), 0, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0005 : BasePool := (.node gPool5p41_pool41_part_0003
    gPool5p41_pool41_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0006 : BasePool := (.node gPool5p41_pool41_part_0002
    gPool5p41_pool41_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0007 : BasePool := (.leaf ⟨((4395, 180, 4860), (2772,
    -5475, -2304), (3996, 3600, -3747)), 0, 2, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0008 : BasePool := (.leaf ⟨((5209, -3962, 370), (2570,
    3815,
    4670), (-3038, -3566, 4585)), 1, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0009 : BasePool := (.node gPool5p41_pool41_part_0007
    gPool5p41_pool41_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0010 : BasePool := (.leaf ⟨((6295, -146, 1822), (-1730,
    -2585, 5770), (590, -6022, -2521)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0011 : BasePool := (.leaf ⟨((695, -4702, 4514), (6110,
    -1111,
    -2098), (2270, 4430, 4265)), 1, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0012 : BasePool := (.node gPool5p41_pool41_part_0010
    gPool5p41_pool41_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0013 : BasePool := (.node gPool5p41_pool41_part_0009
    gPool5p41_pool41_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0014 : BasePool := (.node gPool5p41_pool41_part_0006
    gPool5p41_pool41_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0015 : BasePool := (.leaf ⟨((-6361, 202,
    -1570), (1030, 5465, -3470), (1202, -3614, -5335)), 3, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0016 : BasePool := (.leaf ⟨((6089, -2198,
    -1030), (-1910, -6055, 1630), (-1498, -1214, -6265)), 3, 1, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0017 : BasePool := (.node gPool5p41_pool41_part_0015
    gPool5p41_pool41_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0018 : BasePool := (.leaf ⟨((4519,
    -4690, 742), (1358, 295, -6406), (4550, 4570, 1175)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0019 : BasePool := (.leaf ⟨((-3305, 1010,
    -5570), (-2350, 5623, 2414), (5150, 3214, -2473)), 3, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0020 : BasePool := (.node gPool5p41_pool41_part_0018
    gPool5p41_pool41_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0021 : BasePool := (.node gPool5p41_pool41_part_0017
    gPool5p41_pool41_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0022 : BasePool := (.leaf ⟨((-1175, 5942, 2506), (-4550,
    -2569, 3958), (4570, -1030, 4585)), 3, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0023 : BasePool := (.leaf ⟨((5095, -2290, -3430), (2878,
    5879, 350), (2954, -1778, 5575)), 4, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0024 : BasePool := (.node gPool5p41_pool41_part_0022
    gPool5p41_pool41_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0025 : BasePool := (.leaf ⟨((-5207, -250, 3974), (-1850,
    5945, -2050), (-3526, -2750, -4793)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0026 : BasePool := (.leaf ⟨((-679, -6230, -1922), (-1478,
    -1735, 6146), (-6350, 1070, -1225)), 4, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0027 : BasePool := (.node gPool5p41_pool41_part_0025
    gPool5p41_pool41_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0028 : BasePool := (.node gPool5p41_pool41_part_0024
    gPool5p41_pool41_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0029 : BasePool := (.node gPool5p41_pool41_part_0021
    gPool5p41_pool41_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0030 : BasePool := (.node gPool5p41_pool41_part_0014
    gPool5p41_pool41_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0031 : BasePool := (.leaf ⟨((5255, -3410, 1930), (-3890,
    -4153, 3254), (-470, -3754,
    -5353)), 4, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0032 : BasePool := (.leaf ⟨((599, -770, 6482), (-3682,
    5335,
    974), (-5390, -3730, 55)), 3,
    2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0033 : BasePool := (.node gPool5p41_pool41_part_0031
    gPool5p41_pool41_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0034 : BasePool := (.leaf ⟨((1045, -5396, -3572), (4180,
    3325, -3800), (4940, -1672, 3971)),
    1, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0035 : BasePool := (.leaf ⟨((3815, 70, -5330), (-5174,
    1625,
    -3682), (1282, 6350, 1001)), 4, 2, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0036 : BasePool := (.node gPool5p41_pool41_part_0034
    gPool5p41_pool41_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0037 : BasePool := (.node gPool5p41_pool41_part_0033
    gPool5p41_pool41_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0038 : BasePool := (.leaf ⟨((-2935, 3170, -4930), (-1454,
    -5735, -2822), (-5678, -170,
    3271)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0039 : BasePool := (.leaf ⟨((2345, 790, -6070), (6110,
    -695,
    2270), (-370, -6470, -985)), 3,
    0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0040 : BasePool := (.node gPool5p41_pool41_part_0038
    gPool5p41_pool41_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0041 : BasePool := (.leaf ⟨((2263, -6134, -470), (-2134,
    -313, -6190), (5770, 2290, -2105)),
    1, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0042 : BasePool := (.leaf ⟨((5335, -1570, -3470), (1202,
    6361, -1030), (3614, 202, 5465)), 3, 1,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0043 : BasePool := (.node gPool5p41_pool41_part_0041
    gPool5p41_pool41_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0044 : BasePool := (.node gPool5p41_pool41_part_0040
    gPool5p41_pool41_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0045 : BasePool := (.node gPool5p41_pool41_part_0037
    gPool5p41_pool41_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0046 : BasePool := (.leaf ⟨((3815, -70, 5330), (-218,
    -6551,
    70), (5326, -218,
    -3815)), 1, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0047 : BasePool := (.leaf ⟨((3625, -3430, -4250), (2534,
    5575, -2338), (4838, -350,
    4409)), 3, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0048 : BasePool := (.node gPool5p41_pool41_part_0046
    gPool5p41_pool41_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0049 : BasePool := (.leaf ⟨((695, -5990, -2570), (-1850,
    2297, -5854), (6250,
    1346, -1447)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0050 : BasePool := (.leaf ⟨((-55, 3730, 5390), (5770,
    2585,
    -1730), (-3110, 4730,
    -3305)), 3, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0051 : BasePool := (.node gPool5p41_pool41_part_0049
    gPool5p41_pool41_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0052 : BasePool := (.node gPool5p41_pool41_part_0048
    gPool5p41_pool41_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0053 : BasePool := (.leaf ⟨((2205, 5580, -2640), (-4908,
    3285, 2844),
    (3744, 1020, 5283)), 0, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0054 : BasePool := (.leaf ⟨((-919, -6442, -790), (6490,
    -905, -170), (58, -806,
    6505)), 1, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0055 : BasePool := (.node gPool5p41_pool41_part_0053
    gPool5p41_pool41_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0056 : BasePool := (.leaf ⟨((1895, -2890, 5570), (5090,
    -2695, -3130), (3670, 5230,
    1465)), 1, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0057 : BasePool := (.leaf ⟨((1177, 2486, 5950), (-6314,
    1673, 550), (-1310, -5830, 2695)),
    3, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0058 : BasePool := (.node gPool5p41_pool41_part_0056
    gPool5p41_pool41_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0059 : BasePool := (.node gPool5p41_pool41_part_0055
    gPool5p41_pool41_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0060 : BasePool := (.node gPool5p41_pool41_part_0052
    gPool5p41_pool41_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0061 : BasePool := (.node gPool5p41_pool41_part_0045
    gPool5p41_pool41_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0062 : BasePool := (.node gPool5p41_pool41_part_0030
    gPool5p41_pool41_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0063 : BasePool := (.leaf ⟨((-3001, -4682, 3470), (5770,
    -2935, 1030), (818, 3526, 5465)), 3, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0064 : BasePool := (.leaf ⟨((1735, 6146, -1478), (-1070,
    -1225,
    -6350), (-6230, 1922, 679)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0065 : BasePool := (.node gPool5p41_pool41_part_0063
    gPool5p41_pool41_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0066 : BasePool := (.leaf ⟨((2235, 720, 6120), (-720,
    -6435,
    1020), (6120, -1020, -2115)), 0, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0067 : BasePool := (.leaf ⟨((-1349, 5168, -3800), (1520,
    -3515,
    -5320), (-6232, -1976, -475)), 3, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0068 : BasePool := (.node gPool5p41_pool41_part_0066
    gPool5p41_pool41_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0069 : BasePool := (.node gPool5p41_pool41_part_0065
    gPool5p41_pool41_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0070 : BasePool := (.leaf ⟨((-3515, 3344, 4408),
    (-1520, -5605, 3040), (5320, 608, 3781)), 3, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0071 : BasePool := (.leaf ⟨((-4345, -4010, -2830),
    (-1310,
    -2695, 5830), (-4730, 4430, 985)), 3, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0072 : BasePool := (.node gPool5p41_pool41_part_0070
    gPool5p41_pool41_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0073 : BasePool := (.leaf ⟨((3655, 1870, 5110), (4730,
    -4135, -1870), (2690, 4730, -3655)), 1, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0074 : BasePool := (.leaf ⟨((-3065, 3430, -4670), (530,
    -5095,
    -4090), (-5770, -2290, 2105)), 1, 0, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0075 : BasePool := (.node gPool5p41_pool41_part_0073
    gPool5p41_pool41_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0076 : BasePool := (.node gPool5p41_pool41_part_0072
    gPool5p41_pool41_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0077 : BasePool := (.node gPool5p41_pool41_part_0069
    gPool5p41_pool41_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0078 : BasePool := (.leaf ⟨((6525, 180,
    -600), (-372, 6165, -2196), (504, 2220, 6147)), 0, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0079 : BasePool := (.leaf ⟨((-4989, 180, -4248),
    (3060, -4395, -3780), (-2952, -4860, 3261)), 0, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0080 : BasePool := (.node gPool5p41_pool41_part_0078
    gPool5p41_pool41_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0081 : BasePool := (.leaf ⟨((3645, -1080,
    5340), (5448, 765, -3564), (-36, 6420, 1323)), 0, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0082 : BasePool := (.leaf ⟨((-4345, 2830, -4010),
    (4730, 985, -4430), (-1310, -5830, -2695)), 4, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0083 : BasePool := (.node gPool5p41_pool41_part_0081
    gPool5p41_pool41_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0084 : BasePool := (.node gPool5p41_pool41_part_0080
    gPool5p41_pool41_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0085 : BasePool := (.leaf ⟨((-2115,
    -4920, 3780), (5112, -3645, -1884), (3516, 2340, 5013)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0086 : BasePool := (.leaf ⟨((-3577, 3170,
    -4486), (2510, 5705, 2030), (4886, -610, -4327)), 1, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0087 : BasePool := (.node gPool5p41_pool41_part_0085
    gPool5p41_pool41_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0088 : BasePool := (.leaf ⟨((2455, 310,
    6070), (-1030, 6473, 86), (-5990, -986, 2473)), 1, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0089 : BasePool := (.leaf ⟨((425, -6022, -2554),
    (6250, 1129, -1622), (1930, -2330, 5815)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0090 : BasePool := (.node gPool5p41_pool41_part_0088
    gPool5p41_pool41_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0091 : BasePool := (.node gPool5p41_pool41_part_0087
    gPool5p41_pool41_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0092 : BasePool := (.node gPool5p41_pool41_part_0084
    gPool5p41_pool41_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0093 : BasePool := (.node gPool5p41_pool41_part_0077
    gPool5p41_pool41_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0094 : BasePool := (.leaf ⟨((1895, 1030, -6190), (-5914,
    2455, -1402), (2098, 5990, 1639)), 3, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0095 : BasePool := (.leaf ⟨((-407, 4130, 5074), (-4130,
    -4105, 3010), (5074, -3010, 2857)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0096 : BasePool := (.node gPool5p41_pool41_part_0094
    gPool5p41_pool41_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0097 : BasePool := (.leaf ⟨((3815, -4130, -3370), (-4306,
    55, -4942), (3142, 5090, -2681)), 3, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0098 : BasePool := (.leaf ⟨((3047, -1310, 5654), (-4670,
    -4345, 1510), (3446, -4730, -2953)), 3, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0099 : BasePool := (.node gPool5p41_pool41_part_0097
    gPool5p41_pool41_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0100 : BasePool := (.node gPool5p41_pool41_part_0096
    gPool5p41_pool41_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0101 : BasePool := (.leaf ⟨((905, -4670, -4510), (5090,
    3337, -2434), (4030, -3166, 4087)), 3, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0102 : BasePool := (.leaf ⟨((2855, 2506, 5342), (1030,
    -6055, 2290), (5810, -158, -3031)), 3, 6, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0103 : BasePool := (.node gPool5p41_pool41_part_0101
    gPool5p41_pool41_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0104 : BasePool := (.leaf ⟨((-3913, -2834, -4430), (3934,
    2087, -4810), (3490, -5530, 455)), 4, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0105 : BasePool := (.leaf ⟨((-3865, 1930, 4930), (5066,
    -425, 4138), (1538, 6250, -1241)), 4, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0106 : BasePool := (.node gPool5p41_pool41_part_0104
    gPool5p41_pool41_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0107 : BasePool := (.node gPool5p41_pool41_part_0103
    gPool5p41_pool41_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0108 : BasePool := (.node gPool5p41_pool41_part_0100
    gPool5p41_pool41_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0109 : BasePool := (.leaf ⟨((6505, 530, -610), (-734,
    5945,
    -2662), (338, 2710, 5959)), 4,
    2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0110 : BasePool := (.leaf ⟨((2423, 4690, 3886), (-4690,
    4105, -2030), (-3886, -2030, 4873)), 4, 3, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0111 : BasePool := (.node gPool5p41_pool41_part_0109
    gPool5p41_pool41_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0112 : BasePool := (.leaf ⟨((2087, 4810, 3934), (-5530,
    -455, 3490), (2834, -4430, 3913)), 4, 3, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0113 : BasePool := (.leaf ⟨((-5671, 1030, -3122), (1322,
    -4985, -4046), (-3010, -4130, 4105)), 4, 3, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0114 : BasePool := (.node gPool5p41_pool41_part_0112
    gPool5p41_pool41_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0115 : BasePool := (.node gPool5p41_pool41_part_0111
    gPool5p41_pool41_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0116 : BasePool := (.leaf ⟨((5095, 2954, -2878), (3430,
    -5575, 350), (-2290, -1778, -5879)),
    4, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0117 : BasePool := (.leaf ⟨((4345, 1790, -4570), (2830,
    4073, 4286), (4010, -4814, 1927)), 4, 6,
    17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0118 : BasePool := (.node gPool5p41_pool41_part_0116
    gPool5p41_pool41_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0119 : BasePool := (.leaf ⟨((3575, 4430, -3250), (5486,
    -2665, 2402), (302, -4030, -5161)), 1, 3,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0120 : BasePool := (.leaf ⟨((-1045, 1444, 6308), (380,
    -6365, 1520), (6460, 608, 931)), 3, 6, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0121 : BasePool := (.node gPool5p41_pool41_part_0119
    gPool5p41_pool41_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0122 : BasePool := (.node gPool5p41_pool41_part_0118
    gPool5p41_pool41_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0123 : BasePool := (.node gPool5p41_pool41_part_0115
    gPool5p41_pool41_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0124 : BasePool := (.node gPool5p41_pool41_part_0108
    gPool5p41_pool41_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0125 : BasePool := (.node gPool5p41_pool41_part_0093
    gPool5p41_pool41_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0126 : BasePool := (.node gPool5p41_pool41_part_0062
    gPool5p41_pool41_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0127 : BasePool := (.leaf ⟨((1655, -1190, -6230), (4690,
    -4105, 2030), (-4270, -4970, -185)), 4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0128 : BasePool := (.leaf ⟨((5733, 2880, 1344), (-1344,
    -315,
    6408), (2880, -5880, 315)), 0, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0129 : BasePool := (.node gPool5p41_pool41_part_0127
    gPool5p41_pool41_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0130 : BasePool := (.leaf ⟨((-3815, -2570, -4670), (2314,
    4375,
    -4298), (4802, -4150, -1639)), 1, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0131 : BasePool := (.leaf ⟨((1735, 4030, 4870), (-4594,
    -2665,
    3842), (4342, -4430, 2119)), 1, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0132 : BasePool := (.node gPool5p41_pool41_part_0130
    gPool5p41_pool41_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0133 : BasePool := (.node gPool5p41_pool41_part_0129
    gPool5p41_pool41_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0134 : BasePool := (.leaf ⟨((-1625, 6350, 70), (-3682,
    -1001, 5330), (5174, 1282, 3815)), 3, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0135 : BasePool := (.leaf ⟨((-6263, 1370, 1366), (1930,
    4745,
    4090), (-134, 4310, -4937)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0136 : BasePool := (.node gPool5p41_pool41_part_0134
    gPool5p41_pool41_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0137 : BasePool := (.leaf ⟨((4615, -4282, -1826), (1430,
    3751, -5182), (4430, 3250, 3575)), 3, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0138 : BasePool := (.leaf ⟨((4579, -3040, 3572), (2128,
    5795,
    2204), (-4180, -380, 5035)), 4, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0139 : BasePool := (.node gPool5p41_pool41_part_0137
    gPool5p41_pool41_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0140 : BasePool := (.node gPool5p41_pool41_part_0136
    gPool5p41_pool41_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0141 : BasePool := (.node gPool5p41_pool41_part_0133
    gPool5p41_pool41_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0142 : BasePool := (.leaf ⟨((-4055, 4150,
    -3050), (-5150, -3305, 2350), (-50, 3850, 5305)), 1, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0143 : BasePool := (.leaf ⟨((4579, 3040, -3572),
    (-2128, 5795, 2204), (4180, -380, 5035)), 1, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0144 : BasePool := (.node gPool5p41_pool41_part_0142
    gPool5p41_pool41_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0145 : BasePool := (.leaf ⟨((-1225, 1070, 6350),
    (-6146, 1735, -1478), (-1922, -6230, 679)), 1, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0146 : BasePool := (.leaf ⟨((-3305, -4730, -3110),
    (-5350, 1433, 3506), (-1850, 4306, -4583)), 1, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0147 : BasePool := (.node gPool5p41_pool41_part_0145
    gPool5p41_pool41_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0148 : BasePool := (.node gPool5p41_pool41_part_0144
    gPool5p41_pool41_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0149 : BasePool := (.leaf ⟨((-4391,
    -4090, -2638), (4838, -4055, -1766), (-530, -3130, 5735)), 4, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0150 : BasePool := (.leaf ⟨((2665,
    -1126, 5882), (5830, -985, -2830), (1370, 6382, 601)), 4, 5, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0151 : BasePool := (.node gPool5p41_pool41_part_0149
    gPool5p41_pool41_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0152 : BasePool := (.leaf ⟨((55,
    -250, -6550), (-3110, -5767, 194), (-5770, 3106, -167)), 4, 5, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0153 : BasePool := (.leaf ⟨((-3515, -3344,
    -4408), (1520, -5605, 3040), (-5320, 608, 3781)), 2, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0154 : BasePool := (.node gPool5p41_pool41_part_0152
    gPool5p41_pool41_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0155 : BasePool := (.node gPool5p41_pool41_part_0151
    gPool5p41_pool41_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0156 : BasePool := (.node gPool5p41_pool41_part_0148
    gPool5p41_pool41_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0157 : BasePool := (.node gPool5p41_pool41_part_0141
    gPool5p41_pool41_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0158 : BasePool := (.leaf ⟨((6075, 2424, 432), (-1800,
    5157,
    -3624), (-1680, 3240, 5445)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0159 : BasePool := (.leaf ⟨((4871, 3878, 2050), (4010,
    -2695, -4430), (-1778, 4546, -4375)), 2, 1, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0160 : BasePool := (.node gPool5p41_pool41_part_0158
    gPool5p41_pool41_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0161 : BasePool := (.leaf ⟨((-4681, -4558, -530), (-530,
    -215, 6530), (-4558, 4706, -215)), 2, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0162 : BasePool := (.leaf ⟨((-3383, -5294, -1870), (706,
    -2567, 5990), (-5570, 2890, 1895)), 2, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0163 : BasePool := (.node gPool5p41_pool41_part_0161
    gPool5p41_pool41_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0164 : BasePool := (.node gPool5p41_pool41_part_0160
    gPool5p41_pool41_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0165 : BasePool := (.leaf ⟨((-4249, -3370, 3682), (4682,
    -1015, 4474), (-1730, 5530, 3065)), 2, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0166 : BasePool := (.leaf ⟨((4121, 4310, 2722), (278,
    3305,
    -5654), (-5090, 3670, 1895)), 2, 3, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0167 : BasePool := (.node gPool5p41_pool41_part_0165
    gPool5p41_pool41_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0168 : BasePool := (.leaf ⟨((3305, 4310, 3670), (-5350,
    3767, 394), (-1850, -3194, 5417)), 2, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0169 : BasePool := (.leaf ⟨((5255, 3890, -470), (-3410,
    4153, -3754), (-1930, 3254, 5353)), 2, 6, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0170 : BasePool := (.node gPool5p41_pool41_part_0168
    gPool5p41_pool41_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0171 : BasePool := (.node gPool5p41_pool41_part_0167
    gPool5p41_pool41_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0172 : BasePool := (.node gPool5p41_pool41_part_0164
    gPool5p41_pool41_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0173 : BasePool := (.leaf ⟨((233, -1370, -6406), (6550,
    -55,
    250), (-106, -6410, 1367)), 3, 2, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0174 : BasePool := (.leaf ⟨((1687, -6166, 1450), (-5866,
    -2087, -2050), (2390, -770, -6055)), 3, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0175 : BasePool := (.node gPool5p41_pool41_part_0173
    gPool5p41_pool41_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0176 : BasePool := (.leaf ⟨((-2855, 638, 5866), (910,
    -6391,
    1138), (5830, 1310, 2695)), 3, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0177 : BasePool := (.leaf ⟨((5221, 1472, -3680), (-1472,
    6371, 460), (3680, 460, 5405)), 3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0178 : BasePool := (.node gPool5p41_pool41_part_0176
    gPool5p41_pool41_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0179 : BasePool := (.node gPool5p41_pool41_part_0175
    gPool5p41_pool41_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0180 : BasePool := (.leaf ⟨((-4615, -4030, -2330), (1430,
    1895, -6110), (4430, -4810, -455)), 2, 0, 7,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0181 : BasePool := (.leaf ⟨((-1749, -6300, 468), (2340,
    -195, 6120), (-5868, 1800, 2301)), 0, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0182 : BasePool := (.node gPool5p41_pool41_part_0180
    gPool5p41_pool41_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0183 : BasePool := (.leaf ⟨((-2665, -1370, -5830), (4430,
    -4745, -910), (-4030, -4310, 2855)), 3, 0, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0184 : BasePool := (.leaf ⟨((1771, -3772, 5060), (5428,
    -1771, -3220), (3220, 5060, 2645)), 4, 1, 20,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0185 : BasePool := (.node gPool5p41_pool41_part_0183
    gPool5p41_pool41_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0186 : BasePool := (.node gPool5p41_pool41_part_0182
    gPool5p41_pool41_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0187 : BasePool := (.node gPool5p41_pool41_part_0179
    gPool5p41_pool41_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0188 : BasePool := (.node gPool5p41_pool41_part_0172
    gPool5p41_pool41_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0189 : BasePool := (.node gPool5p41_pool41_part_0157
    gPool5p41_pool41_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0190 : BasePool := (.leaf ⟨((-5405, 3680, -460), (-3680,
    -5221,
    1472), (460, 1472, 6371)), 4, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0191 : BasePool := (.leaf ⟨((2603, 380, -6004), (2660,
    5795,
    1520),
    (5396, -3040, 2147)), 1, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0192 : BasePool := (.node gPool5p41_pool41_part_0190
    gPool5p41_pool41_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0193 : BasePool := (.leaf ⟨((-1975, 6050, -1570), (-70,
    1625, 6350),
    (6250, 1930, -425)), 1, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0194 : BasePool := (.leaf ⟨((1735, -1070, -6230), (-4870,
    -4345, -610),
    (-4030, 4790, -1945)), 1, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0195 : BasePool := (.node gPool5p41_pool41_part_0193
    gPool5p41_pool41_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0196 : BasePool := (.node gPool5p41_pool41_part_0192
    gPool5p41_pool41_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0197 : BasePool := (.leaf ⟨((4105, 3010, -4130), (-5110,
    2345, -3370), (-70, 5330, 3815)), 1, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0198 : BasePool := (.leaf ⟨((1225, -6070, 2150), (-6350,
    -775,
    1430), (-1070, -2350, -6025)), 4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0199 : BasePool := (.node gPool5p41_pool41_part_0197
    gPool5p41_pool41_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0200 : BasePool := (.leaf ⟨((-3305, -3110, 4730), (5390,
    -55,
    3730), (-1730, 5770, 2585)), 2, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0201 : BasePool := (.leaf ⟨((-3305, -590, 5630), (1210,
    6295, 1370),
    (-5530, 1730, -3065)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0202 : BasePool := (.node gPool5p41_pool41_part_0200
    gPool5p41_pool41_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0203 : BasePool := (.node gPool5p41_pool41_part_0199
    gPool5p41_pool41_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0204 : BasePool := (.node gPool5p41_pool41_part_0196
    gPool5p41_pool41_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0205 : BasePool := (.leaf ⟨((-3305, -3170, -4690),
    (-3670, -2935, 4570), (-4310, 4930, -295)), 2, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0206 : BasePool := (.leaf ⟨((-3655, 4730, -2690),
    (-1870, -4135, -4730), (-5110, -1870, 3655)), 2, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0207 : BasePool := (.node gPool5p41_pool41_part_0205
    gPool5p41_pool41_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0208 : BasePool := (.leaf ⟨((-2855, -910,
    -5830), (-4310, 4745, 1370), (4030, 4430, -2665)), 4, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0209 : BasePool := (.leaf ⟨((1557, 6300, -924),
    (-5124, 675, -4032), (-3780, 1680, 5085)), 0, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0210 : BasePool := (.node gPool5p41_pool41_part_0208
    gPool5p41_pool41_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0211 : BasePool := (.node gPool5p41_pool41_part_0207
    gPool5p41_pool41_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0212 : BasePool := (.leaf ⟨((6165,
    -1980, 1020), (1668, 2115, -5976), (1476, 5880, 2493)), 0, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0213 : BasePool := (.leaf ⟨((-387, -3060,
    5784), (2316, 5355, 2988), (-6120, 2220, 765)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0214 : BasePool := (.node gPool5p41_pool41_part_0212
    gPool5p41_pool41_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0215 : BasePool := (.leaf ⟨((-4059, -2520,
    -4488), (-600, -5445, 3600), (-5112, 2640, 3141)), 0, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0216 : BasePool := (.leaf ⟨((2883, -1980, -5544),
    (4356, -3435, 3492), (-3960, -5220, -195)), 0, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0217 : BasePool := (.node gPool5p41_pool41_part_0215
    gPool5p41_pool41_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0218 : BasePool := (.node gPool5p41_pool41_part_0214
    gPool5p41_pool41_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0219 : BasePool := (.node gPool5p41_pool41_part_0211
    gPool5p41_pool41_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0220 : BasePool := (.node gPool5p41_pool41_part_0204
    gPool5p41_pool41_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0221 : BasePool := (.leaf ⟨((-2085, 1080, -6120), (2808,
    -5595, -1944), (-5544, -3240, 1317)), 0, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0222 : BasePool := (.leaf ⟨((-2855, 5830, -910), (-4030,
    -2665, -4430), (-4310, -1370, 4745)), 2, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0223 : BasePool := (.node gPool5p41_pool41_part_0221
    gPool5p41_pool41_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0224 : BasePool := (.leaf ⟨((1625, 70, -6350), (-6050,
    -1975, -1570), (-1930, 6250, -425)), 4, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0225 : BasePool := (.leaf ⟨((-4221, 972, -4920), (3828,
    4779, -2340), (3240, -4380, -3645)), 0, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0226 : BasePool := (.node gPool5p41_pool41_part_0224
    gPool5p41_pool41_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0227 : BasePool := (.node gPool5p41_pool41_part_0223
    gPool5p41_pool41_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0228 : BasePool := (.leaf ⟨((3627, -5364, 1020), (5460,
    3555, -720), (36, 1248, 6435)), 0, 1, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0229 : BasePool := (.leaf ⟨((3555, 5040, -2220), (3936,
    -477, 5220), (3852, -4164, -3285)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0230 : BasePool := (.node gPool5p41_pool41_part_0228
    gPool5p41_pool41_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0231 : BasePool := (.leaf ⟨((4611, -3240, 3348), (3240,
    -1155, -5580), (3348, 5580, 789)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0232 : BasePool := (.leaf ⟨((-5973, -1836, -1980),
    (-2700,
    4125, 4320), (36, 4752, -4515)), 0, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0233 : BasePool := (.node gPool5p41_pool41_part_0231
    gPool5p41_pool41_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0234 : BasePool := (.node gPool5p41_pool41_part_0230
    gPool5p41_pool41_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0235 : BasePool := (.node gPool5p41_pool41_part_0227
    gPool5p41_pool41_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0236 : BasePool := (.leaf ⟨((3771, -5328, 600), (-4272,
    -3429, -3600), (3240, 1680, -5445)),
    0, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0237 : BasePool := (.leaf ⟨((-4635, 4464, -1248), (-1680,
    27, 6336), (4320, 4800, 1125)), 0, 5, 8,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0238 : BasePool := (.node gPool5p41_pool41_part_0236
    gPool5p41_pool41_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0239 : BasePool := (.leaf ⟨((-1125, -1248, 6336), (-4320,
    -4635, -1680), (4800, -4464, -27)), 0, 5,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0240 : BasePool := (.leaf ⟨((-3645, 5448, -36), (1080,
    765,
    6420), (5340, 3564, -1323)), 0, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0241 : BasePool := (.node gPool5p41_pool41_part_0239
    gPool5p41_pool41_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0242 : BasePool := (.node gPool5p41_pool41_part_0238
    gPool5p41_pool41_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0243 : BasePool := (.leaf ⟨((1755, -2424, -5832), (-3960,
    4293, -2976), (4920, 4320, -315)), 0, 5,
    16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0244 : BasePool := (.leaf ⟨((-5495, -1190, -3370), (3490,
    -455, -5530), (770, -6430, 1015)), 2, 0, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0245 : BasePool := (.node gPool5p41_pool41_part_0243
    gPool5p41_pool41_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0246 : BasePool := (.leaf ⟨((4265, -4870, 1030), (4430,
    3095, -3710), (2270, 3110, 5305)), 2, 0, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0247 : BasePool := (.leaf ⟨((-695, -3250, -5650), (-6250,
    1945, -350), (1850, 5350, -3305)), 4, 0, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0248 : BasePool := (.node gPool5p41_pool41_part_0246
    gPool5p41_pool41_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0249 : BasePool := (.node gPool5p41_pool41_part_0245
    gPool5p41_pool41_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0250 : BasePool := (.node gPool5p41_pool41_part_0242
    gPool5p41_pool41_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0251 : BasePool := (.node gPool5p41_pool41_part_0235
    gPool5p41_pool41_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0252 : BasePool := (.node gPool5p41_pool41_part_0220
    gPool5p41_pool41_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0253 : BasePool := (.node gPool5p41_pool41_part_0189
    gPool5p41_pool41_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0254 : BasePool := (.node gPool5p41_pool41_part_0126
    gPool5p41_pool41_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0255 : BasePool := (.leaf ⟨((-4437, -2220, 4284),
    (4716, -765, 4488), (-1020, 6120, 2115)), 0, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0256 : BasePool := (.leaf ⟨((-4515, 4320, -1980), (1296,
    3747, 5220), (4572, 3204, -3435)), 0, 4, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0257 : BasePool := (.node gPool5p41_pool41_part_0255
    gPool5p41_pool41_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0258 : BasePool := (.leaf ⟨((939, 1548, 6300), (3852,
    4989, -1800), (-5220, 3960, -195)), 0, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0259 : BasePool := (.leaf ⟨((5733, -1344, 2880), (-2880,
    315,
    5880), (-1344, -6408, -315)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0260 : BasePool := (.node gPool5p41_pool41_part_0258
    gPool5p41_pool41_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0261 : BasePool := (.node gPool5p41_pool41_part_0257
    gPool5p41_pool41_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0262 : BasePool := (.leaf ⟨((6165, -1020, 1980),
    (-1476, 2493, 5880), (-1668, -5976, 2115)), 0, 4, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0263 : BasePool := (.leaf ⟨((-3435, 2988, -4716),
    (-180, 5475, 3600), (5580, 2016, -2787)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0264 : BasePool := (.node gPool5p41_pool41_part_0262
    gPool5p41_pool41_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0265 : BasePool := (.leaf ⟨((-6263, -734, -1790),
    (866, -6487, -370), (-1730, -590, 6295)), 1, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0266 : BasePool := (.leaf ⟨((-4153, -3754, 3410), (-3254,
    5353, 1930), (-3890, -470, -5255)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0267 : BasePool := (.node gPool5p41_pool41_part_0265
    gPool5p41_pool41_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0268 : BasePool := (.node gPool5p41_pool41_part_0264
    gPool5p41_pool41_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0269 : BasePool := (.node gPool5p41_pool41_part_0261
    gPool5p41_pool41_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0270 : BasePool := (.leaf ⟨((-953, 4846,
    -4310), (-446, 4297, 4930), (6470, 1010, -295)), 1, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0271 : BasePool := (.leaf ⟨((3271, -2822, 4930),
    (170, 5735, 3170), (-5678, -1454, 2935)), 1, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0272 : BasePool := (.node gPool5p41_pool41_part_0270
    gPool5p41_pool41_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0273 : BasePool := (.leaf ⟨((-4039, -2902, -4270),
    (-790, 5705, -3130), (5102, -1414, -3865)), 1, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0274 : BasePool := (.leaf ⟨((-569, -2942, 5830), (1070,
    -5815, -2830), (6442, 706, 985)), 1, 1, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0275 : BasePool := (.node gPool5p41_pool41_part_0273
    gPool5p41_pool41_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0276 : BasePool := (.node gPool5p41_pool41_part_0272
    gPool5p41_pool41_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0277 : BasePool := (.leaf ⟨((6553, -146, 70),
    (146, 4103, -5110), (70, 5110, 4105)), 1, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0278 : BasePool := (.leaf ⟨((-4583, 4306, -1850), (3506,
    1433, -5350), (-3110, -4730, -3305)), 1, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0279 : BasePool := (.node gPool5p41_pool41_part_0277
    gPool5p41_pool41_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0280 : BasePool := (.leaf ⟨((-1609, -5362, 3410),
    (6350, -1225, 1070), (-238, 3566, 5495)), 1, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0281 : BasePool := (.leaf ⟨((-55, 1370, 6410), (-1594,
    6215, -1342), (-6358, -1570, 281)), 1, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0282 : BasePool := (.node gPool5p41_pool41_part_0280
    gPool5p41_pool41_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0283 : BasePool := (.node gPool5p41_pool41_part_0279
    gPool5p41_pool41_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0284 : BasePool := (.node gPool5p41_pool41_part_0276
    gPool5p41_pool41_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0285 : BasePool := (.node gPool5p41_pool41_part_0269
    gPool5p41_pool41_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0286 : BasePool := (.leaf ⟨((5161, 2710, 2998), (502,
    -5255,
    3886), (4010, -2830, -4345)), 1, 2, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0287 : BasePool := (.leaf ⟨((-2407, 530, 6074), (2350,
    -5945, 1450), (5626, 2710, 1993)), 1, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0288 : BasePool := (.node gPool5p41_pool41_part_0286
    gPool5p41_pool41_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0289 : BasePool := (.leaf ⟨((-2681, 3370, 4942), (3142,
    -3815, 4306), (5090, 4130, -55)), 1, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0290 : BasePool := (.leaf ⟨((3817,
    610, -5294), (-3730, -4345, -3190), (-3806, 4870, -2183)), 1, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0291 : BasePool := (.node gPool5p41_pool41_part_0289
    gPool5p41_pool41_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0292 : BasePool := (.node gPool5p41_pool41_part_0288
    gPool5p41_pool41_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0293 : BasePool := (.leaf ⟨((-5705, 2170, -2390), (3226,
    3655, -4382), (-118, -4990, -4249)), 1, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0294 : BasePool := (.leaf ⟨((-2537, -350, 6034), (5810,
    -1945, 2330), (1666, 6250, 1063)), 1, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0295 : BasePool := (.node gPool5p41_pool41_part_0293
    gPool5p41_pool41_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0296 : BasePool := (.leaf ⟨((-3863, 4930, -1934), (5150,
    4055, 50), (1234, -1490, -6263)), 1, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0297 : BasePool := (.leaf ⟨((2951, 4550, -3682), (-5782,
    1625, -2626), (-910, 4430, 4745)), 1, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0298 : BasePool := (.node gPool5p41_pool41_part_0296
    gPool5p41_pool41_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0299 : BasePool := (.node gPool5p41_pool41_part_0295
    gPool5p41_pool41_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0300 : BasePool := (.node gPool5p41_pool41_part_0292
    gPool5p41_pool41_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0301 : BasePool := (.leaf ⟨((3223, 3850, -4214), (-5530,
    3305, -1210), (1414, 4150, 4873)), 1, 3,
    1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0302 : BasePool := (.leaf ⟨((-905, 1030, -6410), (1654,
    6295, 778), (6278, -1510, -1129)), 1, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0303 : BasePool := (.node gPool5p41_pool41_part_0301
    gPool5p41_pool41_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0304 : BasePool := (.leaf ⟨((1801, 1030, -6218), (-5482,
    -2935, -2074), (-3110, 5770, 55)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0305 : BasePool := (.leaf ⟨((1591, -6350, -338), (-1762,
    -775, 6266), (-6110, -1430, -1895)), 1, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0306 : BasePool := (.node gPool5p41_pool41_part_0304
    gPool5p41_pool41_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0307 : BasePool := (.node gPool5p41_pool41_part_0303
    gPool5p41_pool41_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0308 : BasePool := (.leaf ⟨((3817, 3730, -3806), (610,
    4345,
    4870), (5294, -3190, 2183)), 1, 3, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0309 : BasePool := (.leaf ⟨((3479, -4690, 2978), (5522,
    3305, -1246), (-610, 3170, 5705)), 1, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0310 : BasePool := (.node gPool5p41_pool41_part_0308
    gPool5p41_pool41_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0311 : BasePool := (.leaf ⟨((-2633, 1570, 5794), (-2830,
    5255, -2710), (-5294, -3590, -1433)), 1, 3, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0312 : BasePool := (.leaf ⟨((4375, -4430, 2050), (-4546,
    -2695, 3878), (-1778, -4010, -4871)), 1, 3, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0313 : BasePool := (.node gPool5p41_pool41_part_0311
    gPool5p41_pool41_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0314 : BasePool := (.node gPool5p41_pool41_part_0310
    gPool5p41_pool41_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0315 : BasePool := (.node gPool5p41_pool41_part_0307
    gPool5p41_pool41_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0316 : BasePool := (.node gPool5p41_pool41_part_0300
    gPool5p41_pool41_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0317 : BasePool := (.node gPool5p41_pool41_part_0285
    gPool5p41_pool41_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0318 : BasePool := (.leaf ⟨((1799, -5782, 2510), (6250,
    1975, 70),
    (-818, 2374, 6055)), 1, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0319 : BasePool := (.leaf ⟨((-6265, 470, -1870), (1802,
    3689, -5110), (686,
    -5398, -3655)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0320 : BasePool := (.node gPool5p41_pool41_part_0318
    gPool5p41_pool41_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0321 : BasePool := (.leaf ⟨((3817, -3806, 3730), (5294,
    2183, -3190), (610,
    4870, 4345)), 1, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0322 : BasePool := (.leaf ⟨((1465, 3130, -5570), (-202,
    -5689, -3250), (-6386, 898,
    -1175)), 1, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0323 : BasePool := (.node gPool5p41_pool41_part_0321
    gPool5p41_pool41_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0324 : BasePool := (.node gPool5p41_pool41_part_0320
    gPool5p41_pool41_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0325 : BasePool := (.leaf ⟨((4633, -2294, 4030), (-2294,
    3817, 4810),
    (-4030, -4810, 1895)), 1, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0326 : BasePool := (.leaf ⟨((-1465, -838, -6334), (-3670,
    -5209, 1538),
    (-5230, 3890, 695)), 1, 5, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0327 : BasePool := (.node gPool5p41_pool41_part_0325
    gPool5p41_pool41_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0328 : BasePool := (.leaf ⟨((-5945, 2662, -734), (2710,
    5959, -338),
    (530, -610, -6505)), 1, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0329 : BasePool := (.leaf ⟨((-1655, 5698, -2786), (4690,
    -839, -4502), (-4270,
    -3130, -3865)), 1, 5, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0330 : BasePool := (.node gPool5p41_pool41_part_0328
    gPool5p41_pool41_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0331 : BasePool := (.node gPool5p41_pool41_part_0327
    gPool5p41_pool41_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0332 : BasePool := (.node gPool5p41_pool41_part_0324
    gPool5p41_pool41_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0333 : BasePool := (.leaf ⟨((-2105, -470, 6190), (-5770,
    -2263, -2134), (2290, -6134, 313)), 1, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0334 : BasePool := (.leaf ⟨((5255, -1930, 3410), (470,
    -5353,
    -3754), (3890, 3254, -4153)), 1, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0335 : BasePool := (.node gPool5p41_pool41_part_0333
    gPool5p41_pool41_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0336 : BasePool := (.leaf ⟨((-2665, 3842, -4594), (4430,
    -2119, -4342), (-4030, -4870, -1735)), 1, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0337 : BasePool := (.leaf ⟨((-1945, -2086, -5902),
    (-2330,
    -5495, 2710), (-5810, 2902, 889)), 1, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0338 : BasePool := (.node gPool5p41_pool41_part_0336
    gPool5p41_pool41_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0339 : BasePool := (.node gPool5p41_pool41_part_0335
    gPool5p41_pool41_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0340 : BasePool := (.leaf ⟨((-1465, 1982, 6074),
    (-5570, -3449, -218), (3130, -5210, 2455)), 1, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0341 : BasePool := (.leaf ⟨((3415, 2434, 5038), (530,
    5735, -3130), (-5570, 2038, 2791)), 1, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0342 : BasePool := (.node gPool5p41_pool41_part_0340
    gPool5p41_pool41_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0343 : BasePool := (.leaf ⟨((-985, -1126, -6382),
    (5830, 2665, -1370), (2830, -5882, 601)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0344 : BasePool := (.leaf ⟨((-1769, 2350, 5858), (5458,
    3625, 194), (-3170, 4930, -2935)), 2, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0345 : BasePool := (.node gPool5p41_pool41_part_0343
    gPool5p41_pool41_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0346 : BasePool := (.node gPool5p41_pool41_part_0342
    gPool5p41_pool41_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0347 : BasePool := (.node gPool5p41_pool41_part_0339
    gPool5p41_pool41_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0348 : BasePool := (.node gPool5p41_pool41_part_0332
    gPool5p41_pool41_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0349 : BasePool := (.leaf ⟨((-4103, -3470, -3754), (3250,
    1945, -5350), (3946, -5210, 503)), 2, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0350 : BasePool := (.leaf ⟨((1625, -70, -6350), (5174,
    3815,
    1282), (3682, -5330, 1001)), 2, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0351 : BasePool := (.node gPool5p41_pool41_part_0349
    gPool5p41_pool41_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0352 : BasePool := (.leaf ⟨((-2519, -3470, 4958), (142,
    5335, 3806), (-6050, 1570, -1975)), 2, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0353 : BasePool := (.leaf ⟨((-313, -1030, 6466), (-6490,
    905, -170), (-866, -6410, -1063)), 2, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0354 : BasePool := (.node gPool5p41_pool41_part_0352
    gPool5p41_pool41_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0355 : BasePool := (.node gPool5p41_pool41_part_0351
    gPool5p41_pool41_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0356 : BasePool := (.leaf ⟨((2087, -4810, 3934), (5530,
    -455, -3490), (2834, 4430, 3913)), 2, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0357 : BasePool := (.leaf ⟨((2711, -4030, 4402), (4402,
    4615, 1514), (-4030, 2330, 4615)), 2, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0358 : BasePool := (.node gPool5p41_pool41_part_0356
    gPool5p41_pool41_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0359 : BasePool := (.leaf ⟨((695, 2270, -6110), (-4514,
    -4265, -2098), (-4702, 4430, 1111)), 2, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0360 : BasePool := (.leaf ⟨((3655, 1570, 5210), (5294,
    425,
    -3842), (-1258, 6350, -1031)), 2, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0361 : BasePool := (.node gPool5p41_pool41_part_0359
    gPool5p41_pool41_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0362 : BasePool := (.node gPool5p41_pool41_part_0358
    gPool5p41_pool41_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0363 : BasePool := (.node gPool5p41_pool41_part_0355
    gPool5p41_pool41_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0364 : BasePool := (.leaf ⟨((-2105, 1630, 5990), (-5234,
    2935, -2638), (-3338, -5630, 359)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0365 : BasePool := (.leaf ⟨((1639, -4670, 4298), (4802,
    3815, 2314), (-4150, 2570, 4375)), 2, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0366 : BasePool := (.node gPool5p41_pool41_part_0364
    gPool5p41_pool41_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0367 : BasePool := (.leaf ⟨((-5353, 530, -3746), (-1010,
    -6455, 530), (-3646, 1010, 5353)), 2, 3, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0368 : BasePool := (.leaf ⟨((-4615, 4430, -1430), (-1826,
    -3575, -5182), (-4282, -3250, 3751)), 2, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0369 : BasePool := (.node gPool5p41_pool41_part_0367
    gPool5p41_pool41_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0370 : BasePool := (.node gPool5p41_pool41_part_0366
    gPool5p41_pool41_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0371 : BasePool := (.leaf ⟨((2519, -5530, 2458), (3242,
    -1015, -5606), (5110, 3370, 2345)), 2, 3, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0372 : BasePool := (.leaf ⟨((-985, 4430, -4730), (-5762,
    1591, 2690), (2966, 4562, 3655)), 2, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0373 : BasePool := (.node gPool5p41_pool41_part_0371
    gPool5p41_pool41_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0374 : BasePool := (.leaf ⟨((-295, 1010, -6470), (5518,
    -3449, -790), (-3526, -5482, -695)), 2, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0375 : BasePool := (.leaf ⟨((-5447, 3346, -1450), (-3646,
    -5047, 2050), (-70, 2510, 6055)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0376 : BasePool := (.node gPool5p41_pool41_part_0374
    gPool5p41_pool41_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0377 : BasePool := (.node gPool5p41_pool41_part_0373
    gPool5p41_pool41_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0378 : BasePool := (.node gPool5p41_pool41_part_0370
    gPool5p41_pool41_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0379 : BasePool := (.node gPool5p41_pool41_part_0363
    gPool5p41_pool41_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0380 : BasePool := (.node gPool5p41_pool41_part_0348
    gPool5p41_pool41_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0381 : BasePool := (.node gPool5p41_pool41_part_0317
    gPool5p41_pool41_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0382 : BasePool := (.leaf ⟨((4249, 118, -4990), (2390,
    5705,
    2170), (4382,
    -3226, 3655)), 2, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0383 : BasePool := (.leaf ⟨((1897, 5254, -3430), (5146,
    -3353, -2290), (-3590, -2030,
    -5095)), 2, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0384 : BasePool := (.node gPool5p41_pool41_part_0382
    gPool5p41_pool41_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0385 : BasePool := (.leaf ⟨((-4409, -1238, -4690),
    (-3590,
    5095, 2030), (3262,
    3934, -4105)), 2, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0386 : BasePool := (.leaf ⟨((-313, -6466, 1030), (866,
    -1063, -6410), (6490, -170,
    905)), 2, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0387 : BasePool := (.node gPool5p41_pool41_part_0385
    gPool5p41_pool41_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0388 : BasePool := (.node gPool5p41_pool41_part_0384
    gPool5p41_pool41_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0389 : BasePool := (.leaf ⟨((2809, -5762, 1370), (-2290,
    -2455, -5630),
    (5462, 1934, -3065)), 2, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0390 : BasePool := (.leaf ⟨((1511, -2998, -5630), (-4310,
    -4745, 1370),
    (-4702, 3386, -3065)), 2, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0391 : BasePool := (.node gPool5p41_pool41_part_0389
    gPool5p41_pool41_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0392 : BasePool := (.leaf ⟨((4375, 2050, 4430), (-1778,
    -4871,
    4010), (4546, -3878, -2695)), 2, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0393 : BasePool := (.leaf ⟨((-2233, 1606, 5950), (-4906,
    3367,
    -2750), (-3730, -5390, 55)), 4, 1, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0394 : BasePool := (.node gPool5p41_pool41_part_0392
    gPool5p41_pool41_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0395 : BasePool := (.node gPool5p41_pool41_part_0391
    gPool5p41_pool41_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0396 : BasePool := (.node gPool5p41_pool41_part_0388
    gPool5p41_pool41_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0397 : BasePool := (.leaf ⟨((-4391, -2638,
    -4090), (-530, 5735, -3130), (4838, -1766, -4055)), 4, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0398 : BasePool := (.leaf ⟨((-6473, 86, -1030),
    (986, 2473, -5990), (310, -6070, -2455)), 4, 1, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0399 : BasePool := (.node gPool5p41_pool41_part_0397
    gPool5p41_pool41_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0400 : BasePool := (.leaf ⟨((-3001, 5770, -818),
    (-4682, -2935, -3526), (-3470, -1030, 5465)), 4, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0401 : BasePool := (.leaf ⟨((-985, -6470, 370),
    (3494, -215, 5542), (-5458, 1030, 3481)), 4, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0402 : BasePool := (.node gPool5p41_pool41_part_0400
    gPool5p41_pool41_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0403 : BasePool := (.node gPool5p41_pool41_part_0399
    gPool5p41_pool41_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0404 : BasePool := (.leaf ⟨((-55, 3730,
    -5390), (974, 5335, 3682), (6482, -770, -599)), 4, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0405 : BasePool := (.leaf ⟨((-3863, 5150, -1234),
    (-4930, -4055, -1490), (-1934, 50, 6263)), 4, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0406 : BasePool := (.node gPool5p41_pool41_part_0404
    gPool5p41_pool41_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0407 : BasePool := (.leaf ⟨((-5689, 3130, 898),
    (-202, 1465, -6386), (-3250, -5570, -1175)), 4, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0408 : BasePool := (.leaf ⟨((-905, 170, -6490), (806,
    6505, 58), (6442, -790, -919)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0409 : BasePool := (.node gPool5p41_pool41_part_0407
    gPool5p41_pool41_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0410 : BasePool := (.node gPool5p41_pool41_part_0406
    gPool5p41_pool41_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0411 : BasePool := (.node gPool5p41_pool41_part_0403
    gPool5p41_pool41_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0412 : BasePool := (.node gPool5p41_pool41_part_0396
    gPool5p41_pool41_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0413 : BasePool := (.leaf ⟨((-5927, -790, -2686), (-790,
    6505, -170), (2686, 170, -5977)), 4, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0414 : BasePool := (.leaf ⟨((-2393, 590, 6074), (-5150,
    3305, -2350), (-3274, -5630, -743)), 4, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0415 : BasePool := (.node gPool5p41_pool41_part_0413
    gPool5p41_pool41_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0416 : BasePool := (.leaf ⟨((-5209, 3670, -1538), (838,
    -1465, -6334), (-3890, -5230, 695)), 4, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0417 : BasePool := (.leaf ⟨((2633, 2830, -5294), (-1570,
    -5255, -3590), (-5794, 2710, -1433)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0418 : BasePool := (.node gPool5p41_pool41_part_0416
    gPool5p41_pool41_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0419 : BasePool := (.node gPool5p41_pool41_part_0415
    gPool5p41_pool41_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0420 : BasePool := (.leaf ⟨((3095, -3110, 4870), (5770,
    1367, -2794), (310, 5606, 3383)), 4, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0421 : BasePool := (.leaf ⟨((3815, -218, 5326), (-70,
    -6551,
    -218), (5330, 70, -3815)), 4, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0422 : BasePool := (.node gPool5p41_pool41_part_0420
    gPool5p41_pool41_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0423 : BasePool := (.leaf ⟨((-6505, 58, -806), (790,
    -919,
    -6442), (-170, -6490, 905)), 4, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0424 : BasePool := (.leaf ⟨((-6025, -26, -2582), (2570,
    -695, -5990), (-250, -6518, 649)), 4, 6, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0425 : BasePool := (.node gPool5p41_pool41_part_0423
    gPool5p41_pool41_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0426 : BasePool := (.node gPool5p41_pool41_part_0422
    gPool5p41_pool41_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0427 : BasePool := (.node gPool5p41_pool41_part_0419
    gPool5p41_pool41_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0428 : BasePool := (.leaf ⟨((-6295, 1822, -146), (-590,
    -2521, -6022), (-1730, -5770, 2585)), 4, 6, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0429 : BasePool := (.leaf ⟨((-3305, -4150, -3850),
    (-1210,
    4873, -4214), (5530, -1414, -3223)), 4, 6, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0430 : BasePool := (.node gPool5p41_pool41_part_0428
    gPool5p41_pool41_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0431 : BasePool := (.leaf ⟨((4715, -3220, 3220), (644,
    -4117, -5060), (4508, 3956, -2645)), 2, 4, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0432 : BasePool := (.leaf ⟨((2205, 5760, -2220), (2880,
    -3045, -5040), (-5460, 720, -3555)), 0, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0433 : BasePool := (.node gPool5p41_pool41_part_0431
    gPool5p41_pool41_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0434 : BasePool := (.node gPool5p41_pool41_part_0430
    gPool5p41_pool41_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0435 : BasePool := (.leaf ⟨((2455, 310, -6070), (-5410,
    3095, -2030), (2770, 5770, 1415)), 2, 0,
    19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0436 : BasePool := (.leaf ⟨((215, 530, 6530), (1030,
    -6455,
    490), (6470, 1010, -295)), 1, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0437 : BasePool := (.node gPool5p41_pool41_part_0435
    gPool5p41_pool41_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0438 : BasePool := (.leaf ⟨((-1895, -6110, 1430), (-4810,
    455, -4430), (4030, -2330, -4615)), 2, 0, 3,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0439 : BasePool := (.leaf ⟨((2105, -2290, 5770), (-4090,
    -5095, -530), (4670, -3430, -3065)), 2, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0440 : BasePool := (.node gPool5p41_pool41_part_0438
    gPool5p41_pool41_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0441 : BasePool := (.node gPool5p41_pool41_part_0437
    gPool5p41_pool41_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0442 : BasePool := (.node gPool5p41_pool41_part_0434
    gPool5p41_pool41_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0443 : BasePool := (.node gPool5p41_pool41_part_0427
    gPool5p41_pool41_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0444 : BasePool := (.node gPool5p41_pool41_part_0412
    gPool5p41_pool41_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0445 : BasePool := (.leaf ⟨((765, 6120, -2220), (-4488,
    2115, 4284),
    (4716, 1020, 4437)), 0, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0446 : BasePool := (.leaf ⟨((-2115, -5112, 3516), (4920,
    -3645, -2340), (3780,
    1884, 5013)), 0, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0447 : BasePool := (.node gPool5p41_pool41_part_0445
    gPool5p41_pool41_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0448 : BasePool := (.leaf ⟨((-3929, 4990, -1622), (622,
    2455, 6046), (5210,
    3470, -1945)), 1, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0449 : BasePool := (.leaf ⟨((-313, -6490, 866), (-1030,
    905,
    6410), (-6466, 170,
    -1063)), 1, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0450 : BasePool := (.node gPool5p41_pool41_part_0448
    gPool5p41_pool41_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0451 : BasePool := (.node gPool5p41_pool41_part_0447
    gPool5p41_pool41_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0452 : BasePool := (.leaf ⟨((-695, 5230, -3890), (6334,
    1465, 838), (1538,
    -3670, -5209)), 1, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0453 : BasePool := (.leaf ⟨((-1609, 6350, -238), (5362,
    1225, -3566), (-3410,
    -1070, -5495)), 1, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0454 : BasePool := (.node gPool5p41_pool41_part_0452
    gPool5p41_pool41_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0455 : BasePool := (.leaf ⟨((-4105, -70, 5110), (4886,
    -1975, 3898),
    (1498, 6250, 1289)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0456 : BasePool := (.leaf ⟨((775, -1430, 6350), (-3446,
    5335, 1622), (-5522,
    -3530, -121)), 2, 2, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0457 : BasePool := (.node gPool5p41_pool41_part_0455
    gPool5p41_pool41_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0458 : BasePool := (.node gPool5p41_pool41_part_0454
    gPool5p41_pool41_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0459 : BasePool := (.node gPool5p41_pool41_part_0451
    gPool5p41_pool41_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0460 : BasePool := (.leaf ⟨((-4073, -5090, 686), (-2450,
    2695, 5450), (-4514, 3130, -3577)), 2, 2, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0461 : BasePool := (.leaf ⟨((1591, -6350, 338), (-1762,
    -775,
    -6266), (6110, 1430, -1895)), 2, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0462 : BasePool := (.node gPool5p41_pool41_part_0460
    gPool5p41_pool41_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0463 : BasePool := (.leaf ⟨((-1337, 1030, -6334), (-3850,
    -5305, -50), (-5134, 3710, 1687)), 2, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0464 : BasePool := (.leaf ⟨((5801, -2890, 982), (-118,
    1895,
    6274), (-3050, -5570, 1625)), 2, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0465 : BasePool := (.node gPool5p41_pool41_part_0463
    gPool5p41_pool41_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0466 : BasePool := (.node gPool5p41_pool41_part_0462
    gPool5p41_pool41_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0467 : BasePool := (.leaf ⟨((1063, -2330, -6034),
    (-6250, -1945, -350), (-1666, 5810, -2537)), 2, 3, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0468 : BasePool := (.leaf ⟨((3065, 5630, -1370),
    (4702, -1511, 4310), (3386, -2998, -4745)), 2, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0469 : BasePool := (.node gPool5p41_pool41_part_0467
    gPool5p41_pool41_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0470 : BasePool := (.leaf ⟨((1625, 4550,
    -4430), (-5782, 2951, 910), (2626, 3682, 4745)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0471 : BasePool := (.leaf ⟨((985, 6070, 2270),
    (-5398, 2039, -3110), (-3586, -1402, 5305)), 2, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0472 : BasePool := (.node gPool5p41_pool41_part_0470
    gPool5p41_pool41_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0473 : BasePool := (.node gPool5p41_pool41_part_0469
    gPool5p41_pool41_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0474 : BasePool := (.node gPool5p41_pool41_part_0466
    gPool5p41_pool41_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0475 : BasePool := (.node gPool5p41_pool41_part_0459
    gPool5p41_pool41_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0476 : BasePool := (.leaf ⟨((-4985, 4030, 1370), (3922,
    3529, 3890), (1654, 3778, -5095)), 2, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0477 : BasePool := (.leaf ⟨((1625, 1930, -6050), (3754,
    4745, 2522), (5122, -4090, 71)), 4, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0478 : BasePool := (.node gPool5p41_pool41_part_0476
    gPool5p41_pool41_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0479 : BasePool := (.leaf ⟨((-2569, -4550, 3958), (-5942,
    1175, -2506), (1030, -4570, -4585)), 4, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0480 : BasePool := (.leaf ⟨((-599, 770, 6482), (-3682,
    5335,
    -974), (-5390, -3730, -55)), 4, 3, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0481 : BasePool := (.node gPool5p41_pool41_part_0479
    gPool5p41_pool41_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0482 : BasePool := (.node gPool5p41_pool41_part_0478
    gPool5p41_pool41_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0483 : BasePool := (.leaf ⟨((2935, 5482, 2074), (-1030,
    -1801, 6218), (5770, -3110, 55)), 1, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0484 : BasePool := (.leaf ⟨((6365, 1520, -380), (1216,
    -5795, -2812), (-988, 2660, -5909)), 2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0485 : BasePool := (.node gPool5p41_pool41_part_0483
    gPool5p41_pool41_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0486 : BasePool := (.leaf ⟨((-3415, 4970, -2570), (-3766,
    185, 5362), (4138, 4270, 2759)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0487 : BasePool := (.leaf ⟨((5801,
    3050, 118), (-982, 1625, 6274), (2890, -5570, 1895)), 2, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0488 : BasePool := (.node gPool5p41_pool41_part_0486
    gPool5p41_pool41_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0489 : BasePool := (.node gPool5p41_pool41_part_0485
    gPool5p41_pool41_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0490 : BasePool := (.node gPool5p41_pool41_part_0482
    gPool5p41_pool41_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0491 : BasePool := (.leaf ⟨((55, 5770, 3110), (2074,
    2935,
    -5482), (-6218, 1030, -1801)), 2, 3, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0492 : BasePool := (.leaf ⟨((3817, -3806, -3730), (5294,
    2183, 3190), (-610, -4870, 4345)), 2, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0493 : BasePool := (.node gPool5p41_pool41_part_0491
    gPool5p41_pool41_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0494 : BasePool := (.leaf ⟨((505, 4510, 4730), (-3278,
    4279,
    -3730), (-5654, -2078, 2585)), 2, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0495 : BasePool := (.leaf ⟨((2585, 4730, -3730), (1730,
    3305, 5390), (5770, -3110, 55)), 1, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0496 : BasePool := (.node gPool5p41_pool41_part_0494
    gPool5p41_pool41_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0497 : BasePool := (.node gPool5p41_pool41_part_0493
    gPool5p41_pool41_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0498 : BasePool := (.leaf ⟨((6295, 1790, -370), (-1510,
    4345, -4670), (-1030, 4570, 4585)), 4, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0499 : BasePool := (.leaf ⟨((-27, 1680, -6336), (4464,
    -4635, -1248), (-4800, -4320, -1125)), 0, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0500 : BasePool := (.node gPool5p41_pool41_part_0498
    gPool5p41_pool41_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0501 : BasePool := (.leaf ⟨((-1749, -6300, -468), (2340,
    -195, -6120), (5868, -1800, 2301)), 0, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0502 : BasePool := (.leaf ⟨((-6265, 470, 1870), (1630,
    -2105, 5990), (1030, 6190, 1895)), 2, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0503 : BasePool := (.node gPool5p41_pool41_part_0501
    gPool5p41_pool41_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0504 : BasePool := (.node gPool5p41_pool41_part_0500
    gPool5p41_pool41_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0505 : BasePool := (.node gPool5p41_pool41_part_0497
    gPool5p41_pool41_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0506 : BasePool := (.node gPool5p41_pool41_part_0490
    gPool5p41_pool41_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0507 : BasePool := (.node gPool5p41_pool41_part_0475
    gPool5p41_pool41_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0508 : BasePool := (.node gPool5p41_pool41_part_0444
    gPool5p41_pool41_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0509 : BasePool := (.node gPool5p41_pool41_part_0381
    gPool5p41_pool41_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool5p41_pool41_part_0510 : BasePool := (.node gPool5p41_pool41_part_0254
    gPool5p41_pool41_part_0509)

/-- Generated certificate root. -/
noncomputable def pool41 : BasePool := gPool5p41_pool41_part_0510

theorem pool41_ok : poolValid 19 23 dirs19 dirs23 pool41 = true := by
  decide +kernel

end Sun273568.Quad.Geo5
