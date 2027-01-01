/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p60 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool60` for the quad geo pool3p60 case. -/
noncomputable abbrev gPool3p60_pool60_part_0000 : BasePool := (.leaf ⟨((-1825, 5770, -4250), (-6826,
    -2735, -782), (-2182, 3730, 6001)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0001 : BasePool := (.leaf ⟨((-799, -3218, 6610), (7310,
    -1055,
    370), (782, 6574, 3295)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0002 : BasePool := (.node gPool3p60_pool60_part_0000
    gPool3p60_pool60_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0003 : BasePool := (.leaf ⟨((-2465, 986, -6902), (2030,
    7105,
    290), (6670, -1798, -2639)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0004 : BasePool := (.leaf ⟨((3247, 4930, -4454), (-6050,
    145, -4250),
    (-2746, 5510, 4097)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0005 : BasePool := (.node gPool3p60_pool60_part_0003
    gPool3p60_pool60_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0006 : BasePool := (.node gPool3p60_pool60_part_0002
    gPool3p60_pool60_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0007 : BasePool := (.leaf ⟨((2735, -3730, 5770), (6334,
    3775,
    -562), (-2662, 5150, 4591)), 2, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0008 : BasePool := (.leaf ⟨((2465, 986, -6902), (-6230,
    -2975, -2650),
    (-3130, 6698, -161)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0009 : BasePool := (.node gPool3p60_pool60_part_0007
    gPool3p60_pool60_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0010 : BasePool := (.leaf ⟨((-4369, 5542, -2210), (-3190,
    145, 6670),
    (5042, 4894, 2305)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0011 : BasePool := (.leaf ⟨((5999, -230, 4318), (-3818,
    3185, 5474), (-2030,
    -6670, 2465)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0012 : BasePool := (.node gPool3p60_pool60_part_0010
    gPool3p60_pool60_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0013 : BasePool := (.node gPool3p60_pool60_part_0009
    gPool3p60_pool60_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0014 : BasePool := (.node gPool3p60_pool60_part_0006
    gPool3p60_pool60_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0015 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-1234,
    5455,
    -4838), (-6862, 790, 2641)), 4, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0016 : BasePool := (.leaf ⟨((4895, -3410, 4370), (-2890,
    -6545,
    -1870), (4730, -470, -5665)), 3, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0017 : BasePool := (.node gPool3p60_pool60_part_0015
    gPool3p60_pool60_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0018 : BasePool := (.leaf ⟨((-1711, 2030, -6902), (-6398,
    2815, 2414), (3290, 6530, 1105)), 2, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0019 : BasePool := (.leaf ⟨((-3775, -4730, 4250), (106,
    4895,
    5542), (-6358, 2890, -2431)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0020 : BasePool := (.node gPool3p60_pool60_part_0018
    gPool3p60_pool60_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0021 : BasePool := (.node gPool3p60_pool60_part_0017
    gPool3p60_pool60_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0022 : BasePool := (.leaf ⟨((-7105, -1798, 986),
    (290, 2639, 6902), (-2030, 6670, -2465)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0023 : BasePool := (.leaf ⟨((-3285, -5220, -4080), (1380,
    3915, -6120), (6480, -3480, -765)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0024 : BasePool := (.node gPool3p60_pool60_part_0022
    gPool3p60_pool60_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0025 : BasePool := (.leaf ⟨((2595, -6120, -3240), (6840,
    2805, 180), (1080, -3060, 6645)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0026 : BasePool := (.leaf ⟨((-6001, 782, -4250), (-4318,
    -799,
    5950), (170, 7310, 1105)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0027 : BasePool := (.node gPool3p60_pool60_part_0025
    gPool3p60_pool60_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0028 : BasePool := (.node gPool3p60_pool60_part_0024
    gPool3p60_pool60_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0029 : BasePool := (.node gPool3p60_pool60_part_0021
    gPool3p60_pool60_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0030 : BasePool := (.node gPool3p60_pool60_part_0014
    gPool3p60_pool60_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0031 : BasePool := (.leaf ⟨((-5355,
    -3648, -3564), (-4080, 6165, -180), (3060, 1836, -6477)), 0, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0032 : BasePool := (.leaf ⟨((1105,
    -7310, -170), (7190, 1055, 1370), (-1330, -370, 7265)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0033 : BasePool := (.node gPool3p60_pool60_part_0031
    gPool3p60_pool60_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0034 : BasePool := (.leaf ⟨((4255,
    5930, -1190), (5630, -4415, -1870), (-2210, 170, -7055)), 3, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0035 : BasePool := (.leaf ⟨((5665, 4370,
    1870), (4730, -4895, -2890), (-470, 3410, -6545)), 3, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0036 : BasePool := (.node gPool3p60_pool60_part_0034
    gPool3p60_pool60_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0037 : BasePool := (.node gPool3p60_pool60_part_0033
    gPool3p60_pool60_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0038 : BasePool := (.leaf ⟨((-4705, -5390, -1870),
    (-3190,
    4495, -4930), (4730, -2330, -5185)), 3, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0039 : BasePool := (.leaf ⟨((5133, 5220, 1044), (2844,
    -3915, 5592), (4500, -3480, -4725)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0040 : BasePool := (.node gPool3p60_pool60_part_0038
    gPool3p60_pool60_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0041 : BasePool := (.leaf ⟨((6699, 2160, 2268), (0, 5355,
    -5100), (-3132, 4620, 4851)), 0, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0042 : BasePool := (.leaf ⟨((5235,
    4284, -2988), (5220, -4437, 2784), (-180, -4080, -6165)), 0, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0043 : BasePool := (.node gPool3p60_pool60_part_0041
    gPool3p60_pool60_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0044 : BasePool := (.node gPool3p60_pool60_part_0040
    gPool3p60_pool60_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0045 : BasePool := (.node gPool3p60_pool60_part_0037
    gPool3p60_pool60_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0046 : BasePool := (.leaf ⟨((1035, -6888, -2484), (-7320,
    -1035, -180), (-180, 2484, -6963)), 0, 5, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0047 : BasePool := (.leaf ⟨((-5355, -4500, -2400),
    (-3060,
    5619, -3708), (4080, -1692, -5931)), 0, 5, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0048 : BasePool := (.node gPool3p60_pool60_part_0046
    gPool3p60_pool60_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0049 : BasePool := (.leaf ⟨((-6525, -576, -3432), (0,
    7293,
    -1224), (3480, -1080, -6435)), 0, 6, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0050 : BasePool := (.leaf ⟨((2465, -6970, 170), (6670,
    2305,
    -2210), (2030, 890, 7055)), 1, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0051 : BasePool := (.node gPool3p60_pool60_part_0049
    gPool3p60_pool60_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0052 : BasePool := (.node gPool3p60_pool60_part_0048
    gPool3p60_pool60_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0053 : BasePool := (.leaf ⟨((-145, -7030, -2290), (-4930,
    -1615, 5270), (-5510, 1630, -4655)), 1,
    0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0054 : BasePool := (.leaf ⟨((-385, -3170, -6670), (470,
    6655, -3190), (7370, -590, -145)), 3, 0, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0055 : BasePool := (.node gPool3p60_pool60_part_0053
    gPool3p60_pool60_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0056 : BasePool := (.leaf ⟨((3505, -5710, -3130), (-5510,
    -4495, 2030), (-3470, 1370, -6385)), 4, 0,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0057 : BasePool := (.leaf ⟨((-2805, 5580, -3960), (6732,
    1485, -2676), (-1224, -4620, -5643)), 0, 3, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0058 : BasePool := (.node gPool3p60_pool60_part_0056
    gPool3p60_pool60_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0059 : BasePool := (.node gPool3p60_pool60_part_0055
    gPool3p60_pool60_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0060 : BasePool := (.node gPool3p60_pool60_part_0052
    gPool3p60_pool60_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0061 : BasePool := (.node gPool3p60_pool60_part_0045
    gPool3p60_pool60_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0062 : BasePool := (.node gPool3p60_pool60_part_0030
    gPool3p60_pool60_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0063 : BasePool := (.leaf ⟨((-4365, -5796, -1428),
    (-3780,
    4053,
    -4896), (4620, -2160, -5355)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0064 : BasePool := (.leaf ⟨((6645, 3060, 1080), (2700,
    -6579, 2028),
    (1800, -1428, -7029)), 0, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0065 : BasePool := (.node gPool3p60_pool60_part_0063
    gPool3p60_pool60_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0066 : BasePool := (.leaf ⟨((1245, -3960, -6120), (6840,
    2781,
    -408), (2520, -5592, 4131)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0067 : BasePool := (.leaf ⟨((1245, 3960, 6120), (-6840,
    2781, -408),
    (-2520, -5592, 4131)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0068 : BasePool := (.node gPool3p60_pool60_part_0066
    gPool3p60_pool60_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0069 : BasePool := (.node gPool3p60_pool60_part_0065
    gPool3p60_pool60_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0070 : BasePool := (.leaf ⟨((-6385, -2030, -3130),
    (-1370,
    -4495, 5710), (-3470, 5510, 3505)), 3, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0071 : BasePool := (.leaf ⟨((-2465, 6230, 3130), (-4930,
    -3905,
    3890), (4930, -790, 5455)), 3, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0072 : BasePool := (.node gPool3p60_pool60_part_0070
    gPool3p60_pool60_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0073 : BasePool := (.leaf ⟨((5643, 1224, 4620), (3960,
    2805,
    -5580), (-2676, 6732, 1485)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0074 : BasePool := (.leaf ⟨((3285, 2784, 6012), (4080,
    4437,
    -4284),
    (-5220, 5220, 435)), 0, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0075 : BasePool := (.node gPool3p60_pool60_part_0073
    gPool3p60_pool60_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0076 : BasePool := (.node gPool3p60_pool60_part_0072
    gPool3p60_pool60_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0077 : BasePool := (.node gPool3p60_pool60_part_0069
    gPool3p60_pool60_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0078 : BasePool := (.leaf ⟨((497, 6170, 4046), (3590,
    -3745, 5270), (6446, 1610, -3247)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0079 : BasePool := (.leaf ⟨((6463, 3250, 1534), (2210,
    -1105,
    -6970), (-2834, 6550, -1937)), 1, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0080 : BasePool := (.node gPool3p60_pool60_part_0078
    gPool3p60_pool60_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0081 : BasePool := (.leaf ⟨((6895, 1870, -1910), (2446,
    -6545, 2422), (-1078, -2890, -6721)), 1, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0082 : BasePool := (.leaf ⟨((2017, 2410, 6694), (-7030,
    1745,
    1490), (-1094, -6770, 2767)), 1, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0083 : BasePool := (.node gPool3p60_pool60_part_0081
    gPool3p60_pool60_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0084 : BasePool := (.node gPool3p60_pool60_part_0080
    gPool3p60_pool60_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0085 : BasePool := (.leaf ⟨((5887, 3970, -2066),
    (-290, 3745, 6370), (4466, -4990, 3137)), 1, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0086 : BasePool := (.leaf ⟨((-5887, -1450, -4234), (3290,
    -6145, -2470), (-3034, -3850, 5537)), 1, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0087 : BasePool := (.node gPool3p60_pool60_part_0085
    gPool3p60_pool60_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0088 : BasePool := (.leaf ⟨((4369, 2410, 5458),
    (5542, -4145, -2606), (2210, 5630, -4255)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0089 : BasePool := (.leaf ⟨((1105, -2414, -6902),
    (6530, -2815, 2030), (-3290, -6398, 1711)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0090 : BasePool := (.node gPool3p60_pool60_part_0088
    gPool3p60_pool60_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0091 : BasePool := (.node gPool3p60_pool60_part_0087
    gPool3p60_pool60_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0092 : BasePool := (.node gPool3p60_pool60_part_0084
    gPool3p60_pool60_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0093 : BasePool := (.node gPool3p60_pool60_part_0077
    gPool3p60_pool60_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0094 : BasePool := (.leaf ⟨((385, -1466, -7238), (-7370,
    385, -470), (470, 7238, -1441)), 1, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0095 : BasePool := (.leaf ⟨((4145, 5630, -2410), (-6050,
    3313, -2666), (-950, 3466, 6463)), 1, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0096 : BasePool := (.node gPool3p60_pool60_part_0094
    gPool3p60_pool60_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0097 : BasePool := (.leaf ⟨((-4255, -5458, 2606), (2210,
    -4369, -5542), (5630, -2410, 4145)), 1, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0098 : BasePool := (.leaf ⟨((625, 7282, 1126), (-5650,
    1199,
    -4618), (-4730, -470, 5665)), 1, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0099 : BasePool := (.node gPool3p60_pool60_part_0097
    gPool3p60_pool60_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0100 : BasePool := (.node gPool3p60_pool60_part_0096
    gPool3p60_pool60_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0101 : BasePool := (.leaf ⟨((-1855, 6110, -3730), (-7150,
    -1393, 1274), (350, 3926, 6257)), 1, 6,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0102 : BasePool := (.leaf ⟨((-2465, -5678, -4046),
    (-2030,
    -3521, 6178), (-6670, 3170, -385)), 1, 6, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0103 : BasePool := (.node gPool3p60_pool60_part_0101
    gPool3p60_pool60_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0104 : BasePool := (.leaf ⟨((-6335, -3746, -722), (-2030,
    4495, -5510), (3230, -4522, -4879)), 1, 6,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0105 : BasePool := (.leaf ⟨((4079, -5878, 1870), (2410,
    -545, -6970), (5678, 4454, 1615)), 2, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0106 : BasePool := (.node gPool3p60_pool60_part_0104
    gPool3p60_pool60_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0107 : BasePool := (.node gPool3p60_pool60_part_0103
    gPool3p60_pool60_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0108 : BasePool := (.node gPool3p60_pool60_part_0100
    gPool3p60_pool60_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0109 : BasePool := (.leaf ⟨((929, -7078, 1930), (-4390,
    -2095, -5570), (5878, -446,
    -4465)), 2, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0110 : BasePool := (.leaf ⟨((-7055, -1190, -1870),
    (-2198,
    4561, 5390), (286, 5698,
    -4705)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0111 : BasePool := (.node gPool3p60_pool60_part_0109
    gPool3p60_pool60_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0112 : BasePool := (.leaf ⟨((-6305, -3170, 2210), (2014,
    -6305, -3298), (3298,
    -2210, 6239)), 2, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0113 : BasePool := (.leaf ⟨((-463, 7190, 1666), (-4250,
    1105, -5950), (-6034, -1330,
    4063)), 2, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0114 : BasePool := (.node gPool3p60_pool60_part_0112
    gPool3p60_pool60_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0115 : BasePool := (.node gPool3p60_pool60_part_0111
    gPool3p60_pool60_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0116 : BasePool := (.leaf ⟨((3023, -5350, 4114), (4730,
    4895, 2890),
    (-4814, 1450, 5423)), 2, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0117 : BasePool := (.leaf ⟨((2689, -6650, -1798), (6698,
    2975, -986), (1610,
    -1270, 7105)), 2, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0118 : BasePool := (.node gPool3p60_pool60_part_0116
    gPool3p60_pool60_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0119 : BasePool := (.leaf ⟨((833, -1870, -7106), (-7150,
    -1855, -350),
    (-1694, 6910, -2017)), 2, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0120 : BasePool := (.leaf ⟨((2639, -6070, 3298), (6902,
    2465, -986), (-290,
    3430, 6545)), 2, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0121 : BasePool := (.node gPool3p60_pool60_part_0119
    gPool3p60_pool60_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0122 : BasePool := (.node gPool3p60_pool60_part_0118
    gPool3p60_pool60_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0123 : BasePool := (.node gPool3p60_pool60_part_0115
    gPool3p60_pool60_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0124 : BasePool := (.node gPool3p60_pool60_part_0108
    gPool3p60_pool60_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0125 : BasePool := (.node gPool3p60_pool60_part_0093
    gPool3p60_pool60_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0126 : BasePool := (.node gPool3p60_pool60_part_0062
    gPool3p60_pool60_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0127 : BasePool := (.leaf ⟨((-1903,
    5150, 4954), (-4370, -4895, 3410), (5654, -2050, 4303)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0128 : BasePool := (.leaf ⟨((1679, -6490,
    -3122), (-7078, -895, -1946), (1330, 3430, -6415)), 2, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0129 : BasePool := (.node gPool3p60_pool60_part_0127
    gPool3p60_pool60_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0130 : BasePool := (.leaf ⟨((4321,
    2350, 5522), (3422, 4625, -4646), (-4930, 5270, 1615)), 2, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0131 : BasePool := (.leaf ⟨((-2975, -6770,
    50), (6766, -2975, -238), (238, -50, 7391)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0132 : BasePool := (.node gPool3p60_pool60_part_0130
    gPool3p60_pool60_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0133 : BasePool := (.node gPool3p60_pool60_part_0129
    gPool3p60_pool60_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0134 : BasePool := (.leaf ⟨((145,
    -5510, -4930), (4250, 4097, -4454), (6050, -2746, 3247)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0135 : BasePool := (.leaf ⟨((4705, 5698,
    -286), (5390, -4561, -2198), (-1870, 1190, -7055)), 2, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0136 : BasePool := (.node gPool3p60_pool60_part_0134
    gPool3p60_pool60_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0137 : BasePool := (.leaf ⟨((-2465,
    -5678, 4046), (-2030, -3521, -6178), (6670, -3170, -385)), 2, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0138 : BasePool := (.leaf ⟨((-6305,
    -3590, 1430), (-1210, 4433, 5794), (-3670, 4706, -4367)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0139 : BasePool := (.node gPool3p60_pool60_part_0137
    gPool3p60_pool60_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0140 : BasePool := (.node gPool3p60_pool60_part_0136
    gPool3p60_pool60_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0141 : BasePool := (.node gPool3p60_pool60_part_0133
    gPool3p60_pool60_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0142 : BasePool := (.leaf ⟨((-1855, 6650, 2650), (-4010,
    -3233, 5306), (5930, -106, 4417)), 2, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0143 : BasePool := (.leaf ⟨((4655, 4994, 2842), (-1630,
    4655, -5510), (-5510, 2842, 4031)), 2, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0144 : BasePool := (.node gPool3p60_pool60_part_0142
    gPool3p60_pool60_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0145 : BasePool := (.leaf ⟨((-6655, -2878, -1454),
    (-2290,
    1871, 6778), (-2270, 6550, -2575)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0146 : BasePool := (.leaf ⟨((-545, 2254, 7022), (2030,
    6815,
    -2030), (-7090, 1778, -1121)), 2, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0147 : BasePool := (.node gPool3p60_pool60_part_0145
    gPool3p60_pool60_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0148 : BasePool := (.node gPool3p60_pool60_part_0144
    gPool3p60_pool60_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0149 : BasePool := (.leaf ⟨((-2305, 6662, -2234), (-890,
    -2609, -6862), (-6970, -1870, 1615)), 2,
    5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0150 : BasePool := (.leaf ⟨((-7055, -2210, 170), (2210,
    -7057, -26), (170, 26, 7393)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0151 : BasePool := (.node gPool3p60_pool60_part_0149
    gPool3p60_pool60_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0152 : BasePool := (.leaf ⟨((2465, -6862, 1234), (-4930,
    -2641, -4838), (4930, 790, -5455)), 2, 5, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0153 : BasePool := (.leaf ⟨((-3505, 4874, 4318), (-5930,
    -4415, 170), (2690, -3382, 6001)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0154 : BasePool := (.node gPool3p60_pool60_part_0152
    gPool3p60_pool60_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0155 : BasePool := (.node gPool3p60_pool60_part_0151
    gPool3p60_pool60_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0156 : BasePool := (.node gPool3p60_pool60_part_0148
    gPool3p60_pool60_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0157 : BasePool := (.node gPool3p60_pool60_part_0141
    gPool3p60_pool60_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0158 : BasePool := (.leaf ⟨((1055, 6914, -2402), (-4930,
    2465, 4930), (5410, 898,
    4961)), 2, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0159 : BasePool := (.leaf ⟨((65, -7306, -1142), (2470,
    -1055, 6890), (-6970, -442, 2431)),
    2, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0160 : BasePool := (.node gPool3p60_pool60_part_0158
    gPool3p60_pool60_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0161 : BasePool := (.leaf ⟨((145, -6554, 3422), (7370,
    -145,
    -590), (590, 3422, 6529)), 2,
    6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0162 : BasePool := (.leaf ⟨((-271, -5678, 4730), (-6830,
    -1615, -2330), (2822, -4454, -5185)), 3, 1,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0163 : BasePool := (.node gPool3p60_pool60_part_0161
    gPool3p60_pool60_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0164 : BasePool := (.node gPool3p60_pool60_part_0160
    gPool3p60_pool60_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0165 : BasePool := (.leaf ⟨((-1055, 7310, 370), (-3218,
    -799, 6610), (6574, 782, 3295)),
    3, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0166 : BasePool := (.leaf ⟨((-2095, 4390, 5570), (7078,
    929,
    1930), (446, 5878, -4465)), 3, 1, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0167 : BasePool := (.node gPool3p60_pool60_part_0165
    gPool3p60_pool60_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0168 : BasePool := (.leaf ⟨((-4097, -2746, -5510), (4454,
    3247, -4930), (4250, -6050, -145)), 3, 1,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0169 : BasePool := (.leaf ⟨((-2975, 6650, 1270), (6698,
    2689, 1610), (986, 1798, -7105)), 3, 1, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0170 : BasePool := (.node gPool3p60_pool60_part_0168
    gPool3p60_pool60_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0171 : BasePool := (.node gPool3p60_pool60_part_0167
    gPool3p60_pool60_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0172 : BasePool := (.node gPool3p60_pool60_part_0164
    gPool3p60_pool60_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0173 : BasePool := (.leaf ⟨((2465, 6070, -3430), (6902,
    -2639, 290), (-986, -3298,
    -6545)), 3, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0174 : BasePool := (.leaf ⟨((-6655, -1430, -2890),
    (-3194,
    2015, 6358), (-442, 6970,
    -2431)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0175 : BasePool := (.node gPool3p60_pool60_part_0173
    gPool3p60_pool60_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0176 : BasePool := (.leaf ⟨((6641, 3190, 638), (2662,
    -4495,
    -5234), (-1870, 4930,
    -5185)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0177 : BasePool := (.leaf ⟨((-97, 7390, 254), (-7250,
    -145,
    1450), (1454, -230, 7247)), 3,
    2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0178 : BasePool := (.node gPool3p60_pool60_part_0176
    gPool3p60_pool60_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0179 : BasePool := (.node gPool3p60_pool60_part_0175
    gPool3p60_pool60_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0180 : BasePool := (.leaf ⟨((-673, -5510, 4886), (2330,
    4495, 5390), (-6986, 2030,
    1327)), 3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0181 : BasePool := (.leaf ⟨((2129, -5990, -3778), (5878,
    3695, -2546), (3950, -2270,
    5825)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0182 : BasePool := (.node gPool3p60_pool60_part_0180
    gPool3p60_pool60_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0183 : BasePool := (.leaf ⟨((1615, -6970, 1870), (4454,
    -545, -5878), (5678, 2410,
    4079)), 3, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0184 : BasePool := (.leaf ⟨((-2305, 6670, 2210), (3470,
    3103, -5746), (-6110, -754,
    -4097)), 3, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0185 : BasePool := (.node gPool3p60_pool60_part_0183
    gPool3p60_pool60_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0186 : BasePool := (.node gPool3p60_pool60_part_0182
    gPool3p60_pool60_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0187 : BasePool := (.node gPool3p60_pool60_part_0179
    gPool3p60_pool60_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0188 : BasePool := (.node gPool3p60_pool60_part_0172
    gPool3p60_pool60_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0189 : BasePool := (.node gPool3p60_pool60_part_0157
    gPool3p60_pool60_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0190 : BasePool := (.leaf ⟨((-7105, -1670, 1190),
    (1450, -1057, 7174), (-1450, 7126, 1343)), 3, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0191 : BasePool := (.leaf ⟨((-4465, 5614, -1798), (3170,
    385, -6670), (-4970, -4798, -2639)), 3, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0192 : BasePool := (.node gPool3p60_pool60_part_0190
    gPool3p60_pool60_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0193 : BasePool := (.leaf ⟨((-4495, -1682, -5626),
    (-5710, -401, 4682), (-1370, 7190, -1055)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0194 : BasePool := (.leaf ⟨((-3745, 4054, 4922),
    (-6170, -3745, -1610), (1610, -4922, 5279)), 3, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0195 : BasePool := (.node gPool3p60_pool60_part_0193
    gPool3p60_pool60_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0196 : BasePool := (.node gPool3p60_pool60_part_0192
    gPool3p60_pool60_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0197 : BasePool := (.leaf ⟨((-5455,
    -4094, 2858), (-3470, 65, -6530), (3590, -6158, -1969)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0198 : BasePool := (.leaf ⟨((-545, -2254,
    -7022), (-2030, 6815, -2030), (7090, 1778, -1121)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0199 : BasePool := (.node gPool3p60_pool60_part_0197
    gPool3p60_pool60_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0200 : BasePool := (.leaf ⟨((-2305,
    -6662, 2234), (890, -2609, -6862), (6970, -1870, 1615)), 3, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0201 : BasePool := (.leaf ⟨((4895, -5150,
    -2050), (-4370, -1903, -5654), (3410, 4954, -4303)), 3, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0202 : BasePool := (.node gPool3p60_pool60_part_0200
    gPool3p60_pool60_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0203 : BasePool := (.node gPool3p60_pool60_part_0199
    gPool3p60_pool60_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0204 : BasePool := (.node gPool3p60_pool60_part_0196
    gPool3p60_pool60_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0205 : BasePool := (.leaf ⟨((-145, 7366, 638), (-7030,
    -335,
    2270), (2290, -562, 7009)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0206 : BasePool := (.leaf ⟨((-191, -5038, -5410), (-2750,
    -4975, 4730), (-6862, 2134, -1745)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0207 : BasePool := (.node gPool3p60_pool60_part_0205
    gPool3p60_pool60_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0208 : BasePool := (.leaf ⟨((2833, 6830, -106), (-5230,
    2095, -4790), (-4394, 1910, 5633)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0209 : BasePool := (.leaf ⟨((-5105, -1930, -4990),
    (-1546,
    7135, -1178), (5122, 230, -5329)), 4, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0210 : BasePool := (.node gPool3p60_pool60_part_0208
    gPool3p60_pool60_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0211 : BasePool := (.node gPool3p60_pool60_part_0207
    gPool3p60_pool60_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0212 : BasePool := (.leaf ⟨((271, -7390, -22), (3422,
    145,
    -6554), (6550, 230, 3425)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0213 : BasePool := (.leaf ⟨((4433, 1210, 5794), (3590,
    -6305, -1430), (4706, 3670, -4367)), 4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0214 : BasePool := (.node gPool3p60_pool60_part_0212
    gPool3p60_pool60_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0215 : BasePool := (.leaf ⟨((-3425, 230, -6550), (1814,
    7135, -698), (6298, -1930, -3361)), 4, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0216 : BasePool := (.leaf ⟨((-5615, -2470, 4130), (-314,
    -6145, -4102), (4802, -3290, 4561)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0217 : BasePool := (.node gPool3p60_pool60_part_0215
    gPool3p60_pool60_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0218 : BasePool := (.node gPool3p60_pool60_part_0214
    gPool3p60_pool60_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0219 : BasePool := (.node gPool3p60_pool60_part_0211
    gPool3p60_pool60_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0220 : BasePool := (.node gPool3p60_pool60_part_0204
    gPool3p60_pool60_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0221 : BasePool := (.leaf ⟨((3313, 5630, -3466), (6050,
    -4145, -950), (-2666, -2410,
    -6463)), 4, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0222 : BasePool := (.leaf ⟨((2465, 6670, -2030), (-5474,
    3185, 3818), (4318, 230, 5999)),
    4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0223 : BasePool := (.node gPool3p60_pool60_part_0221
    gPool3p60_pool60_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0224 : BasePool := (.leaf ⟨((527, -2570, -6914), (-6970,
    2095, -1310), (2414, 6610,
    -2273)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0225 : BasePool := (.leaf ⟨((-1711, -2030, -6902), (3598,
    -6385, 986), (-6230, -3130,
    2465)), 4, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0226 : BasePool := (.node gPool3p60_pool60_part_0224
    gPool3p60_pool60_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0227 : BasePool := (.node gPool3p60_pool60_part_0223
    gPool3p60_pool60_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0228 : BasePool := (.leaf ⟨((-5215, -3230, -4130),
    (-2974,
    -2975, 6082),
    (-4318, 5950, 799)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0229 : BasePool := (.leaf ⟨((-2161, 6970, 1198), (-6698,
    -1615, -2686),
    (-2270, -1870, 6785)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0230 : BasePool := (.node gPool3p60_pool60_part_0228
    gPool3p60_pool60_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0231 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6386,
    3695, -502),
    (-2798, -4090, 5489)), 4, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0232 : BasePool := (.leaf ⟨((5537, 2470, 4234), (-3850,
    6145, 1450),
    (-3034, -3290, 5887)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0233 : BasePool := (.node gPool3p60_pool60_part_0231
    gPool3p60_pool60_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0234 : BasePool := (.node gPool3p60_pool60_part_0230
    gPool3p60_pool60_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0235 : BasePool := (.node gPool3p60_pool60_part_0227
    gPool3p60_pool60_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0236 : BasePool := (.leaf ⟨((1615, -6970, -1870),
    (-2234, -2305, 6662), (-6862, -890, -2609)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0237 : BasePool := (.leaf ⟨((2465, -6230, 3130),
    (-986, 2975, 6698), (-6902, -2650, 161)), 4, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0238 : BasePool := (.node gPool3p60_pool60_part_0236
    gPool3p60_pool60_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0239 : BasePool := (.leaf ⟨((4895, 2890, -4730),
    (1450, 5423, 4814), (5350, -4114, 3023)), 4, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0240 : BasePool := (.leaf ⟨((3505, -6358, 1406), (6490,
    3281, -1342), (530, 1870, 7135)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0241 : BasePool := (.node gPool3p60_pool60_part_0239
    gPool3p60_pool60_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0242 : BasePool := (.node gPool3p60_pool60_part_0238
    gPool3p60_pool60_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0243 : BasePool := (.leaf ⟨((6785, 2914, -398),
    (2270, -5825, -3950), (-1870, 3502, -6239)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0244 : BasePool := (.leaf ⟨((5825, 4186, 1798), (-230,
    3185, -6670), (-4550, 5198, 2639)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0245 : BasePool := (.node gPool3p60_pool60_part_0243
    gPool3p60_pool60_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0246 : BasePool := (.leaf ⟨((1055, -6914, -2402), (4930,
    2465, -4930), (5410, -898, 4961)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0247 : BasePool := (.leaf ⟨((-145, -5774, 4618), (6670,
    -2095,
    -2410), (3190, 4118, 5249)), 4, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0248 : BasePool := (.node gPool3p60_pool60_part_0246
    gPool3p60_pool60_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0249 : BasePool := (.node gPool3p60_pool60_part_0245
    gPool3p60_pool60_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0250 : BasePool := (.node gPool3p60_pool60_part_0242
    gPool3p60_pool60_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0251 : BasePool := (.node gPool3p60_pool60_part_0235
    gPool3p60_pool60_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0252 : BasePool := (.node gPool3p60_pool60_part_0220
    gPool3p60_pool60_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0253 : BasePool := (.node gPool3p60_pool60_part_0189
    gPool3p60_pool60_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0254 : BasePool := (.node gPool3p60_pool60_part_0126
    gPool3p60_pool60_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0255 : BasePool := (.leaf ⟨((1855, 6650, -2650), (-4570,
    -1007, -5726), (-5510, 3074, 3857)), 4, 5, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0256 : BasePool := (.leaf ⟨((-3535, -4838, -4334), (6170,
    -959, -3962), (2030, -5510, 4495)), 4, 5, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0257 : BasePool := (.node gPool3p60_pool60_part_0255
    gPool3p60_pool60_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0258 : BasePool := (.leaf ⟨((3775, -6334, -562), (3730,
    2735, -5770), (5150, 2662, 4591)), 4, 5, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0259 : BasePool := (.leaf ⟨((6545, 2422, 2446), (2890,
    -6721, -1078), (1870, 1910, -6895)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0260 : BasePool := (.node gPool3p60_pool60_part_0258
    gPool3p60_pool60_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0261 : BasePool := (.node gPool3p60_pool60_part_0257
    gPool3p60_pool60_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0262 : BasePool := (.leaf ⟨((785, 1666, 7162), (-6770,
    2975,
    50), (-2870, -6562, 1841)), 4, 6, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0263 : BasePool := (.leaf ⟨((6655, 2834, 1538), (-3170,
    5105, 4310), (590, -4538, 5809)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0264 : BasePool := (.node gPool3p60_pool60_part_0262
    gPool3p60_pool60_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0265 : BasePool := (.leaf ⟨((-5345, -5110, -70), (1190,
    -1343, 7174), (-4970, 5174, 1793)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0266 : BasePool := (.leaf ⟨((-3295, 6610, 370), (-6530,
    -3313, 1034), (1090, 134, 7313)), 4, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0267 : BasePool := (.node gPool3p60_pool60_part_0265
    gPool3p60_pool60_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0268 : BasePool := (.node gPool3p60_pool60_part_0264
    gPool3p60_pool60_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0269 : BasePool := (.node gPool3p60_pool60_part_0261
    gPool3p60_pool60_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0270 : BasePool := (.leaf ⟨((4495, 3190, 4930), (4930,
    -5423, -986), (3190, 3886, -5423)),
    1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0271 : BasePool := (.leaf ⟨((-3285, 5220, 4080), (-1380,
    3915, -6120), (-6480, -3480, -765)), 0, 0,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0272 : BasePool := (.node gPool3p60_pool60_part_0270
    gPool3p60_pool60_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0273 : BasePool := (.leaf ⟨((5665, 4370, -1870), (4730,
    -4895, 2890), (470, -3410, -6545)), 4, 0,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0274 : BasePool := (.leaf ⟨((-2575, -4550, 5230), (-2270,
    5825, 3950), (-6550, -230, -3425)), 4, 0, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0275 : BasePool := (.node gPool3p60_pool60_part_0273
    gPool3p60_pool60_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0276 : BasePool := (.node gPool3p60_pool60_part_0272
    gPool3p60_pool60_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0277 : BasePool := (.leaf ⟨((4495, 4930, 3190), (-5234,
    5185, -638), (-2662, -1870, 6641)),
    1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0278 : BasePool := (.leaf ⟨((-6895, 1910, -1870), (-2650,
    -4207, 5474), (350, 5774, 4607)), 1, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0279 : BasePool := (.node gPool3p60_pool60_part_0277
    gPool3p60_pool60_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0280 : BasePool := (.leaf ⟨((-6545, -986, -3298), (-3430,
    2465, 6070), (290, 6902, -2639)), 2, 5, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0281 : BasePool := (.leaf ⟨((-7265, 1370, 170), (1286,
    6385,
    3502), (502, 3470, -6511)), 4, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0282 : BasePool := (.node gPool3p60_pool60_part_0280
    gPool3p60_pool60_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0283 : BasePool := (.node gPool3p60_pool60_part_0279
    gPool3p60_pool60_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0284 : BasePool := (.node gPool3p60_pool60_part_0276
    gPool3p60_pool60_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0285 : BasePool := (.node gPool3p60_pool60_part_0269
    gPool3p60_pool60_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0286 : BasePool := (.leaf ⟨((-7055, 170, 2210), (-1930,
    -4097, -5846), (1090, -6154,
    3953)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0287 : BasePool := (.leaf ⟨((4145, 5542, -2606), (2410,
    -4369, -5458), (-5630, 2210,
    -4255)), 4, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0288 : BasePool := (.node gPool3p60_pool60_part_0286
    gPool3p60_pool60_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0289 : BasePool := (.leaf ⟨((7135, 530, -1870), (230,
    -7295,
    -1190), (-1930, 1090,
    -7055)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0290 : BasePool := (.leaf ⟨((4145, -2606, 5542), (-5630,
    -4255, 2210), (2410, -5458,
    -4369)), 4, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0291 : BasePool := (.node gPool3p60_pool60_part_0289
    gPool3p60_pool60_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0292 : BasePool := (.node gPool3p60_pool60_part_0288
    gPool3p60_pool60_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0293 : BasePool := (.leaf ⟨((2801, 6650, -1618), (3382,
    175,
    6574), (5950,
    -3230, -2975)), 1, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0294 : BasePool := (.leaf ⟨((5455, -4990, 170), (3590,
    3745,
    -5270), (3470, 3970,
    5185)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0295 : BasePool := (.node gPool3p60_pool60_part_0293
    gPool3p60_pool60_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0296 : BasePool := (.leaf ⟨((-1485, -5580, -4620),
    (-6732,
    2805, -1224), (2676,
    3960, -5643)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0297 : BasePool := (.leaf ⟨((5663, 4250, -2134), (3290,
    -1105, 6530), (3434, -5950,
    -2737)), 1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0298 : BasePool := (.node gPool3p60_pool60_part_0296
    gPool3p60_pool60_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0299 : BasePool := (.node gPool3p60_pool60_part_0295
    gPool3p60_pool60_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0300 : BasePool := (.node gPool3p60_pool60_part_0292
    gPool3p60_pool60_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0301 : BasePool := (.leaf ⟨((4751, 5230, 2182), (-4318,
    5185,
    -3026), (-3670, 670, 6385)), 4, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0302 : BasePool := (.leaf ⟨((4495, -3190, -4930), (-4930,
    -5423,
    -986), (-3190, 3886, -5423)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0303 : BasePool := (.node gPool3p60_pool60_part_0301
    gPool3p60_pool60_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0304 : BasePool := (.leaf ⟨((-2465, 4118, -5626), (-4930,
    -5249, -1682), (-4930, 3190, 4495)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0305 : BasePool := (.leaf ⟨((3695, 5990, -2270), (1490,
    1745,
    7030), (6230, -3970, -335)), 2, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0306 : BasePool := (.node gPool3p60_pool60_part_0304
    gPool3p60_pool60_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0307 : BasePool := (.node gPool3p60_pool60_part_0303
    gPool3p60_pool60_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0308 : BasePool := (.leaf ⟨((-1615, 5270, -4930),
    (1630, -4655, -5510), (-7030, -2290, -145)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0309 : BasePool := (.leaf ⟨((-5665, 470, -4730),
    (-1870, 6545, 2890), (4370, 3410, -4895)), 2, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0310 : BasePool := (.node gPool3p60_pool60_part_0308
    gPool3p60_pool60_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0311 : BasePool := (.leaf ⟨((4495, 5510, 2030),
    (-1090, 3295, -6530), (-5770, 3670, 2815)), 4, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0312 : BasePool := (.leaf ⟨((4779, -1380, 5472),
    (-1860, -7155, -180), (5328, -1260, -4971)), 0, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0313 : BasePool := (.node gPool3p60_pool60_part_0311
    gPool3p60_pool60_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0314 : BasePool := (.node gPool3p60_pool60_part_0310
    gPool3p60_pool60_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0315 : BasePool := (.node gPool3p60_pool60_part_0307
    gPool3p60_pool60_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0316 : BasePool := (.node gPool3p60_pool60_part_0300
    gPool3p60_pool60_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0317 : BasePool := (.node gPool3p60_pool60_part_0285
    gPool3p60_pool60_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0318 : BasePool := (.leaf ⟨((4275, -5916, -1188), (-5700,
    -4437, 1584), (-1980, 0, -7125)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0319 : BasePool := (.leaf ⟨((-2815, -3670, -5770),
    (-6530,
    3295, 1090), (2030, 5510, -4495)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0320 : BasePool := (.node gPool3p60_pool60_part_0318
    gPool3p60_pool60_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0321 : BasePool := (.leaf ⟨((-1827, -3480, 6264), (-2136,
    6435, 2952), (-6840, -1080, -2595)), 0, 2, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0322 : BasePool := (.leaf ⟨((4779, 1380, -5472), (1860,
    -7155, -180), (-5328, -1260, -4971)), 0, 3, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0323 : BasePool := (.node gPool3p60_pool60_part_0321
    gPool3p60_pool60_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0324 : BasePool := (.node gPool3p60_pool60_part_0320
    gPool3p60_pool60_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0325 : BasePool := (.leaf ⟨((1395, -4500, -5700), (7020,
    -651, 2232), (-1860, -5832, 4149)),
    0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0326 : BasePool := (.leaf ⟨((-6315, -3456, 1692), (720,
    2133, 7044), (-3780, 6180, -1485)), 0, 5,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0327 : BasePool := (.node gPool3p60_pool60_part_0325
    gPool3p60_pool60_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0328 : BasePool := (.leaf ⟨((-2975, -5006, 4558), (3230,
    -5425, -3850), (5950, 442, 4369)), 1,
    6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0329 : BasePool := (.leaf ⟨((6767, 1010, 2806), (670,
    -7295,
    1010), (2906, -670, -6767)), 2, 2, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0330 : BasePool := (.node gPool3p60_pool60_part_0328
    gPool3p60_pool60_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0331 : BasePool := (.node gPool3p60_pool60_part_0327
    gPool3p60_pool60_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0332 : BasePool := (.node gPool3p60_pool60_part_0324
    gPool3p60_pool60_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0333 : BasePool := (.leaf ⟨((-401, 5710, 4682), (1682,
    -4495, 5626), (7190, 1370,
    -1055)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0334 : BasePool := (.leaf ⟨((7265, 1330, 370), (-994,
    6415,
    -3542), (-958, 3430, 6481)),
    4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0335 : BasePool := (.node gPool3p60_pool60_part_0333
    gPool3p60_pool60_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0336 : BasePool := (.leaf ⟨((-6001, -3890, 1882), (782,
    -4145, -6074), (4250, -4730,
    3775)), 4, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0337 : BasePool := (.leaf ⟨((2209, -6370, 3038), (-3038,
    2015, 6434), (-6370, -3170,
    -2015)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0338 : BasePool := (.node gPool3p60_pool60_part_0336
    gPool3p60_pool60_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0339 : BasePool := (.node gPool3p60_pool60_part_0335
    gPool3p60_pool60_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0340 : BasePool := (.leaf ⟨((-1055, -6574, 3218), (370,
    -3295, -6610),
    (7310, -782, 799)), 4, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0341 : BasePool := (.leaf ⟨((-6895, -1310, -2330), (350,
    -6833, 2806), (-2650,
    2506, 6433)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0342 : BasePool := (.node gPool3p60_pool60_part_0340
    gPool3p60_pool60_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0343 : BasePool := (.leaf ⟨((1615, 7106, -1258), (1630,
    -1615, -7030),
    (-7030, 1258, -1919)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0344 : BasePool := (.leaf ⟨((-405, 6048, 4236), (-6480,
    -2325, 2700), (3540,
    -3564, 5427)), 0, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0345 : BasePool := (.node gPool3p60_pool60_part_0343
    gPool3p60_pool60_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0346 : BasePool := (.node gPool3p60_pool60_part_0342
    gPool3p60_pool60_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0347 : BasePool := (.node gPool3p60_pool60_part_0339
    gPool3p60_pool60_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0348 : BasePool := (.node gPool3p60_pool60_part_0332
    gPool3p60_pool60_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0349 : BasePool := (.leaf ⟨((-1951, 2210, -6782),
    (-782, -7055, -2074), (-7090, 170, 2095)), 2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0350 : BasePool := (.leaf ⟨((2735, -5930, 3470), (-3730,
    1855, 6110), (-5770, -4010, -2305)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0351 : BasePool := (.node gPool3p60_pool60_part_0349
    gPool3p60_pool60_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0352 : BasePool := (.leaf ⟨((1825, 4006, 5942),
    (-5770, -2815, 3670), (4250, -5542, 2431)), 2, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0353 : BasePool := (.leaf ⟨((-7105, 1798, -986),
    (-290, 2639, 6902), (2030, 6670, -2465)), 4, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0354 : BasePool := (.node gPool3p60_pool60_part_0352
    gPool3p60_pool60_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0355 : BasePool := (.node gPool3p60_pool60_part_0351
    gPool3p60_pool60_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0356 : BasePool := (.leaf ⟨((2975, 6230,
    -2650), (-986, -2465, -6902), (-6698, 3130, -161)), 1, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0357 : BasePool := (.leaf ⟨((3505, 5710,
    3130), (5510, -4495, 2030), (3470, 1370, -6385)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0358 : BasePool := (.node gPool3p60_pool60_part_0356
    gPool3p60_pool60_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0359 : BasePool := (.leaf ⟨((5665, -4370,
    -1870), (-4730, -4895, -2890), (470, 3410, -6545)), 2, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0360 : BasePool := (.leaf ⟨((-2815, 3670,
    5770), (6530, 3295, 1090), (-2030, 5510, -4495)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0361 : BasePool := (.node gPool3p60_pool60_part_0359
    gPool3p60_pool60_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0362 : BasePool := (.node gPool3p60_pool60_part_0358
    gPool3p60_pool60_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0363 : BasePool := (.node gPool3p60_pool60_part_0355
    gPool3p60_pool60_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0364 : BasePool := (.leaf ⟨((-2805, -5580, 3960), (-6732,
    1485, -2676), (1224, -4620, -5643)), 0, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0365 : BasePool := (.leaf ⟨((-4437, -5700, 1584), (-5916,
    4275, -1188), (0, -1980, -7125)), 0, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0366 : BasePool := (.node gPool3p60_pool60_part_0364
    gPool3p60_pool60_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0367 : BasePool := (.leaf ⟨((6645, -3060, -1080), (-2700,
    -6579, 2028), (-1800, -1428, -7029)), 0, 5, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0368 : BasePool := (.leaf ⟨((-5355, 4500, 2400), (3060,
    5619, -3708), (-4080, -1692, -5931)), 0, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0369 : BasePool := (.node gPool3p60_pool60_part_0367
    gPool3p60_pool60_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0370 : BasePool := (.node gPool3p60_pool60_part_0366
    gPool3p60_pool60_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0371 : BasePool := (.leaf ⟨((2975, -5950, 3230), (-1270,
    2975, 6650), (-6650, -3230, 175)),
    1, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0372 : BasePool := (.leaf ⟨((-2465, -6230, -3130), (4930,
    -3905, 3890), (-4930, -790, 5455)), 2, 0,
    17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0373 : BasePool := (.node gPool3p60_pool60_part_0371
    gPool3p60_pool60_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0374 : BasePool := (.leaf ⟨((2133, 7044, -720), (6180,
    -1485, 3780), (3456, -1692, -6315)), 0,
    1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0375 : BasePool := (.leaf ⟨((-3915, 6120, -1380), (-2088,
    -2805, -6516), (-5916, -3060, 3213)), 0, 3,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0376 : BasePool := (.node gPool3p60_pool60_part_0374
    gPool3p60_pool60_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0377 : BasePool := (.node gPool3p60_pool60_part_0373
    gPool3p60_pool60_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0378 : BasePool := (.node gPool3p60_pool60_part_0370
    gPool3p60_pool60_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0379 : BasePool := (.node gPool3p60_pool60_part_0363
    gPool3p60_pool60_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0380 : BasePool := (.node gPool3p60_pool60_part_0348
    gPool3p60_pool60_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0381 : BasePool := (.node gPool3p60_pool60_part_0317
    gPool3p60_pool60_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0382 : BasePool := (.leaf ⟨((6453, -3240, 1596), (-3096,
    -6645, -972), (1860, 180, -7155)), 0, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0383 : BasePool := (.leaf ⟨((-7265, -1370, -170), (-1286,
    6385,
    3502), (-502, 3470, -6511)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0384 : BasePool := (.node gPool3p60_pool60_part_0382
    gPool3p60_pool60_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0385 : BasePool := (.leaf ⟨((-5215, 3230, 4130), (2974,
    -2975,
    6082), (4318, 5950, 799)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0386 : BasePool := (.leaf ⟨((-4145, 4270, 4390), (-274,
    -5425, 5018),
    (6118, 2650, 3199)), 1, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0387 : BasePool := (.node gPool3p60_pool60_part_0385
    gPool3p60_pool60_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0388 : BasePool := (.node gPool3p60_pool60_part_0384
    gPool3p60_pool60_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0389 : BasePool := (.leaf ⟨((2465, 6230, -3130), (986,
    2975,
    6698), (6902, -2650, 161)), 1, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0390 : BasePool := (.leaf ⟨((3313, -5630, 3466), (-6050,
    -4145, -950),
    (2666, -2410, -6463)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0391 : BasePool := (.node gPool3p60_pool60_part_0389
    gPool3p60_pool60_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0392 : BasePool := (.leaf ⟨((1855, -6650, 2650), (4570,
    -1007,
    -5726), (5510, 3074, 3857)), 1, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0393 : BasePool := (.leaf ⟨((3425, -6298, 1814), (-6550,
    -3361, 698),
    (230, -1930, -7135)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0394 : BasePool := (.node gPool3p60_pool60_part_0392
    gPool3p60_pool60_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0395 : BasePool := (.node gPool3p60_pool60_part_0391
    gPool3p60_pool60_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0396 : BasePool := (.node gPool3p60_pool60_part_0388
    gPool3p60_pool60_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0397 : BasePool := (.leaf ⟨((-4097, 4654, -4030),
    (5746, 1153, -4510), (-2210, -5630, -4255)), 2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0398 : BasePool := (.leaf ⟨((-1055, 6070, -4090),
    (7286, 1265, -2), (698, -4030, -6161)), 2, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0399 : BasePool := (.node gPool3p60_pool60_part_0397
    gPool3p60_pool60_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0400 : BasePool := (.leaf ⟨((-3631, 6110, -2042),
    (-2158, 1055, 6994), (6070, 4030, 1265)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0401 : BasePool := (.leaf ⟨((-7009, -2290, 562), (638,
    -145, 7366), (-2270, 7030, 335)), 2, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0402 : BasePool := (.node gPool3p60_pool60_part_0400
    gPool3p60_pool60_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0403 : BasePool := (.node gPool3p60_pool60_part_0399
    gPool3p60_pool60_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0404 : BasePool := (.leaf ⟨((-2095, 5774,
    -4118), (-6670, -145, 3190), (2410, 4618, 5249)), 2, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0405 : BasePool := (.leaf ⟨((1105, -6902, 2414),
    (-3590, -2639, -5902), (6370, -290, -3745)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0406 : BasePool := (.node gPool3p60_pool60_part_0404
    gPool3p60_pool60_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0407 : BasePool := (.leaf ⟨((1825, 4250,
    5770), (-5942, -2431, 3670), (4006, -5542, 2815)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0408 : BasePool := (.leaf ⟨((2111, 3430, -6202),
    (-6902, 2465, -986), (1610, 6070, 3905)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0409 : BasePool := (.node gPool3p60_pool60_part_0407
    gPool3p60_pool60_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0410 : BasePool := (.node gPool3p60_pool60_part_0406
    gPool3p60_pool60_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0411 : BasePool := (.node gPool3p60_pool60_part_0403
    gPool3p60_pool60_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0412 : BasePool := (.node gPool3p60_pool60_part_0396
    gPool3p60_pool60_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0413 : BasePool := (.leaf ⟨((-607, -7226, 1450), (26,
    -1457,
    -7250), (7370, -590, 145)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0414 : BasePool := (.leaf ⟨((-1217,
    -7006, 2030), (7294, -1183, 290), (50, 2050, 7105)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0415 : BasePool := (.node gPool3p60_pool60_part_0413
    gPool3p60_pool60_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0416 : BasePool := (.leaf ⟨((-145,
    -4250, -6050), (3190, 5423, -3886), (6670, -2686, 1727)), 4, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0417 : BasePool := (.leaf ⟨((895, 4922,
    -5446), (5110, 3521, 4022), (5270, -4250, -2975)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0418 : BasePool := (.node gPool3p60_pool60_part_0416
    gPool3p60_pool60_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0419 : BasePool := (.node gPool3p60_pool60_part_0415
    gPool3p60_pool60_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0420 : BasePool := (.leaf ⟨((-2465, 5678, 4046), (2030,
    -3521, 6178), (6670, 3170, -385)), 4, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0421 : BasePool := (.leaf ⟨((2595, 6120, 3240), (-6840,
    2805, 180), (-1080, -3060, 6645)), 0, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0422 : BasePool := (.node gPool3p60_pool60_part_0420
    gPool3p60_pool60_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0423 : BasePool := (.leaf ⟨((5133, -5220, -1044), (-2844,
    -3915, 5592), (-4500, -3480, -4725)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0424 : BasePool := (.leaf ⟨((-3647, 5950, 2446), (-5230,
    -1105, -5110), (-3746, -4250, 4753)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0425 : BasePool := (.node gPool3p60_pool60_part_0423
    gPool3p60_pool60_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0426 : BasePool := (.node gPool3p60_pool60_part_0422
    gPool3p60_pool60_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0427 : BasePool := (.node gPool3p60_pool60_part_0419
    gPool3p60_pool60_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0428 : BasePool := (.leaf ⟨((5105, 3170, 4310), (-2834,
    6655, -1538), (-4538, -590, 5809)), 1, 3,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0429 : BasePool := (.leaf ⟨((145, 1450, -7250), (-230,
    -7247, -1454), (-7390, 254, -97)), 1, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0430 : BasePool := (.node gPool3p60_pool60_part_0428
    gPool3p60_pool60_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0431 : BasePool := (.leaf ⟨((-4495, -406, -5858), (2330,
    -6895, -1310), (-5390, -2642, 4319)), 2, 5, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0432 : BasePool := (.leaf ⟨((-2575, -5230, 4550), (6550,
    -3425, -230), (2270, 3950, 5825)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0433 : BasePool := (.node gPool3p60_pool60_part_0431
    gPool3p60_pool60_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0434 : BasePool := (.node gPool3p60_pool60_part_0430
    gPool3p60_pool60_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0435 : BasePool := (.leaf ⟨((-2575, 5230, -4550), (-6550,
    -3425, -230), (-2270, 3950, 5825)), 4, 0,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0436 : BasePool := (.leaf ⟨((-2805, 180, -6840), (3060,
    -6579, -1428), (-6120, -3372, 2421)), 0, 6, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0437 : BasePool := (.node gPool3p60_pool60_part_0435
    gPool3p60_pool60_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0438 : BasePool := (.leaf ⟨((-527, 6970, -2414), (2570,
    -2095, -6610), (-6914, -1310, -2273)), 1, 3,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0439 : BasePool := (.leaf ⟨((385, -3170, 6670), (-5614,
    -4465, -1798), (4798, -4970, -2639)), 1, 3, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0440 : BasePool := (.node gPool3p60_pool60_part_0438
    gPool3p60_pool60_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0441 : BasePool := (.node gPool3p60_pool60_part_0437
    gPool3p60_pool60_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0442 : BasePool := (.node gPool3p60_pool60_part_0434
    gPool3p60_pool60_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0443 : BasePool := (.node gPool3p60_pool60_part_0427
    gPool3p60_pool60_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0444 : BasePool := (.node gPool3p60_pool60_part_0412
    gPool3p60_pool60_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0445 : BasePool := (.leaf ⟨((-2815, 2030, -6530), (-526,
    -7105,
    -1982), (-6818, -290, 2849)), 2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0446 : BasePool := (.leaf ⟨((-2273, -6610, -2414),
    (-1310,
    -2095,
    6970), (-6914, 2570, -527)), 3, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0447 : BasePool := (.node gPool3p60_pool60_part_0445
    gPool3p60_pool60_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0448 : BasePool := (.leaf ⟨((6699, -2160, -2268), (0,
    5355,
    -5100), (3132, 4620, 4851)), 0, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0449 : BasePool := (.leaf ⟨((-65, 6530, -3470), (6970,
    -1105, -2210),
    (-2470, -3290, -6145)), 3, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0450 : BasePool := (.node gPool3p60_pool60_part_0448
    gPool3p60_pool60_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0451 : BasePool := (.node gPool3p60_pool60_part_0447
    gPool3p60_pool60_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0452 : BasePool := (.leaf ⟨((3213, -5100, 4284), (84,
    -4725, -5688), (6660, 2520, -1995)), 0, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0453 : BasePool := (.leaf ⟨((4275, 5916, 1188), (5700,
    -4437,
    1584), (1980, 0, -7125)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0454 : BasePool := (.node gPool3p60_pool60_part_0452
    gPool3p60_pool60_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0455 : BasePool := (.leaf ⟨((-4655, 3430, -4610), (3674,
    -2785,
    -5782), (-4418, -5930, 49)), 1, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0456 : BasePool := (.leaf ⟨((4895, -2890, 4730), (-1450,
    5423, 4814),
    (-5350, -4114, 3023)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0457 : BasePool := (.node gPool3p60_pool60_part_0455
    gPool3p60_pool60_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0458 : BasePool := (.node gPool3p60_pool60_part_0454
    gPool3p60_pool60_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0459 : BasePool := (.node gPool3p60_pool60_part_0451
    gPool3p60_pool60_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0460 : BasePool := (.leaf ⟨((4063, -5950, -1666),
    (4270, 4145, -4390), (4466, 1450, 5713)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0461 : BasePool := (.leaf ⟨((-5777, -4510, 986), (-3890,
    3905, -4930), (2486, -4370, -5423)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0462 : BasePool := (.node gPool3p60_pool60_part_0460
    gPool3p60_pool60_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0463 : BasePool := (.leaf ⟨((-4437, 5700, -1584),
    (5916, 4275, -1188), (0, -1980, -7125)), 0, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0464 : BasePool := (.leaf ⟨((4433, -1210, -5794), (-3590,
    -6305, -1430), (-4706, 3670, -4367)), 1, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0465 : BasePool := (.node gPool3p60_pool60_part_0463
    gPool3p60_pool60_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0466 : BasePool := (.node gPool3p60_pool60_part_0462
    gPool3p60_pool60_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0467 : BasePool := (.leaf ⟨((-3425, -230,
    6550), (-1814, 7135, -698), (-6298, -1930, -3361)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0468 : BasePool := (.leaf ⟨((2465, -6670,
    2030), (5474, 3185, 3818), (-4318, 230, 5999)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0469 : BasePool := (.node gPool3p60_pool60_part_0467
    gPool3p60_pool60_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0470 : BasePool := (.leaf ⟨((-97, -7390,
    -254), (7250, -145, 1450), (-1454, -230, 7247)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0471 : BasePool := (.leaf ⟨((671, -3850, -6278),
    (-7322, -1025, -154), (-790, 6230, -3905)), 2, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0472 : BasePool := (.node gPool3p60_pool60_part_0470
    gPool3p60_pool60_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0473 : BasePool := (.node gPool3p60_pool60_part_0469
    gPool3p60_pool60_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0474 : BasePool := (.node gPool3p60_pool60_part_0466
    gPool3p60_pool60_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0475 : BasePool := (.node gPool3p60_pool60_part_0459
    gPool3p60_pool60_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0476 : BasePool := (.leaf ⟨((1035, 6888, 2484), (7320,
    -1035, -180), (180, 2484, -6963)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0477 : BasePool := (.leaf ⟨((-65, -6970, -2470), (-6530,
    -1105, 3290), (-3470, 2210, -6145)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0478 : BasePool := (.node gPool3p60_pool60_part_0476
    gPool3p60_pool60_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0479 : BasePool := (.leaf ⟨((2785, 4522, 5146), (-3430,
    5729, -3178), (-5930, -1190, 4255)), 1, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0480 : BasePool := (.leaf ⟨((2465, 2798, 6386), (-4930,
    5489, -502), (-4930, -4090, 3695)), 1, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0481 : BasePool := (.node gPool3p60_pool60_part_0479
    gPool3p60_pool60_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0482 : BasePool := (.node gPool3p60_pool60_part_0478
    gPool3p60_pool60_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0483 : BasePool := (.leaf ⟨((-4255, 5458, -2606), (-2210,
    -4369, -5542), (-5630, -2410, 4145)), 4, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0484 : BasePool := (.leaf ⟨((2465, -2798, -6386), (4930,
    5489, -502), (4930, -4090, 3695)), 4, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0485 : BasePool := (.node gPool3p60_pool60_part_0483
    gPool3p60_pool60_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0486 : BasePool := (.leaf ⟨((145, 4250, 6050), (-5510,
    4097,
    -2746), (-4930, -4454, 3247)), 4, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0487 : BasePool := (.leaf ⟨((-405, -6048, -4236), (6480,
    -2325, 2700), (-3540, -3564, 5427)), 0, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0488 : BasePool := (.node gPool3p60_pool60_part_0486
    gPool3p60_pool60_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0489 : BasePool := (.node gPool3p60_pool60_part_0485
    gPool3p60_pool60_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0490 : BasePool := (.node gPool3p60_pool60_part_0482
    gPool3p60_pool60_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0491 : BasePool := (.leaf ⟨((-7105, -986, 1798), (2030,
    -2465, 6670), (-290, 6902, 2639)),
    4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0492 : BasePool := (.leaf ⟨((145, 6050, 4250), (-4930,
    3247,
    -4454), (-5510, -2746, 4097)), 4, 5, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0493 : BasePool := (.node gPool3p60_pool60_part_0491
    gPool3p60_pool60_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0494 : BasePool := (.leaf ⟨((527, -7310, 986), (2414,
    1105,
    6902), (-6970, -170, 2465)), 3, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0495 : BasePool := (.leaf ⟨((-2015, 6970, -1430), (-6370,
    -1105, 3590), (3170, 2210, 6305)), 1, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0496 : BasePool := (.node gPool3p60_pool60_part_0494
    gPool3p60_pool60_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0497 : BasePool := (.node gPool3p60_pool60_part_0493
    gPool3p60_pool60_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0498 : BasePool := (.leaf ⟨((-5643, -2676, 3960), (-4620,
    1485, -5580), (1224, -6732, -2805)), 0,
    4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0499 : BasePool := (.leaf ⟨((2133, -7044, 720), (-6180,
    -1485, 3780), (-3456, -1692, -6315)), 0, 4,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0500 : BasePool := (.node gPool3p60_pool60_part_0498
    gPool3p60_pool60_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0501 : BasePool := (.leaf ⟨((435, -1044, 7308), (180,
    -7317,
    -1056), (7380, 240, -405)), 0, 5,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0502 : BasePool := (.leaf ⟨((-3915, 4296, -4572), (-3480,
    2997, 5796), (5220, 5220, 435)), 0, 5, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0503 : BasePool := (.node gPool3p60_pool60_part_0501
    gPool3p60_pool60_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0504 : BasePool := (.node gPool3p60_pool60_part_0500
    gPool3p60_pool60_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0505 : BasePool := (.node gPool3p60_pool60_part_0497
    gPool3p60_pool60_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0506 : BasePool := (.node gPool3p60_pool60_part_0490
    gPool3p60_pool60_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0507 : BasePool := (.node gPool3p60_pool60_part_0475
    gPool3p60_pool60_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0508 : BasePool := (.node gPool3p60_pool60_part_0444
    gPool3p60_pool60_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0509 : BasePool := (.node gPool3p60_pool60_part_0381
    gPool3p60_pool60_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60_part_0510 : BasePool := (.node gPool3p60_pool60_part_0254
    gPool3p60_pool60_part_0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool3p60_pool60_part_0510

theorem pool60_ok : poolValid 17 29 dirs17 dirs29 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
