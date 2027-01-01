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
noncomputable abbrev gPool3p60_pool60Part0000 : BasePool := (.leaf ⟨((-1825, 5770, -4250), (-6826,
    -2735, -782), (-2182, 3730, 6001)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0001 : BasePool := (.leaf ⟨((-799, -3218, 6610), (7310,
    -1055,
    370), (782, 6574, 3295)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0002 : BasePool := (.node gPool3p60_pool60Part0000
    gPool3p60_pool60Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0003 : BasePool := (.leaf ⟨((-2465, 986, -6902), (2030,
    7105,
    290), (6670, -1798, -2639)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0004 : BasePool := (.leaf ⟨((3247, 4930, -4454), (-6050,
    145, -4250),
    (-2746, 5510, 4097)), 1, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0005 : BasePool := (.node gPool3p60_pool60Part0003
    gPool3p60_pool60Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0006 : BasePool := (.node gPool3p60_pool60Part0002
    gPool3p60_pool60Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0007 : BasePool := (.leaf ⟨((2735, -3730, 5770), (6334,
    3775,
    -562), (-2662, 5150, 4591)), 2, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0008 : BasePool := (.leaf ⟨((2465, 986, -6902), (-6230,
    -2975, -2650),
    (-3130, 6698, -161)), 2, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0009 : BasePool := (.node gPool3p60_pool60Part0007
    gPool3p60_pool60Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0010 : BasePool := (.leaf ⟨((-4369, 5542, -2210), (-3190,
    145, 6670),
    (5042, 4894, 2305)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0011 : BasePool := (.leaf ⟨((5999, -230, 4318), (-3818,
    3185, 5474), (-2030,
    -6670, 2465)), 4, 3, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0012 : BasePool := (.node gPool3p60_pool60Part0010
    gPool3p60_pool60Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0013 : BasePool := (.node gPool3p60_pool60Part0009
    gPool3p60_pool60Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0014 : BasePool := (.node gPool3p60_pool60Part0006
    gPool3p60_pool60Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0015 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-1234,
    5455,
    -4838), (-6862, 790, 2641)), 4, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0016 : BasePool := (.leaf ⟨((4895, -3410, 4370), (-2890,
    -6545,
    -1870), (4730, -470, -5665)), 3, 0, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0017 : BasePool := (.node gPool3p60_pool60Part0015
    gPool3p60_pool60Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0018 : BasePool := (.leaf ⟨((-1711, 2030, -6902), (-6398,
    2815, 2414), (3290, 6530, 1105)), 2, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0019 : BasePool := (.leaf ⟨((-3775, -4730, 4250), (106,
    4895,
    5542), (-6358, 2890, -2431)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0020 : BasePool := (.node gPool3p60_pool60Part0018
    gPool3p60_pool60Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0021 : BasePool := (.node gPool3p60_pool60Part0017
    gPool3p60_pool60Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0022 : BasePool := (.leaf ⟨((-7105, -1798, 986),
    (290, 2639, 6902), (-2030, 6670, -2465)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0023 : BasePool := (.leaf ⟨((-3285, -5220, -4080), (1380,
    3915, -6120), (6480, -3480, -765)), 0, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0024 : BasePool := (.node gPool3p60_pool60Part0022
    gPool3p60_pool60Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0025 : BasePool := (.leaf ⟨((2595, -6120, -3240), (6840,
    2805, 180), (1080, -3060, 6645)), 0, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0026 : BasePool := (.leaf ⟨((-6001, 782, -4250), (-4318,
    -799,
    5950), (170, 7310, 1105)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0027 : BasePool := (.node gPool3p60_pool60Part0025
    gPool3p60_pool60Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0028 : BasePool := (.node gPool3p60_pool60Part0024
    gPool3p60_pool60Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0029 : BasePool := (.node gPool3p60_pool60Part0021
    gPool3p60_pool60Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0030 : BasePool := (.node gPool3p60_pool60Part0014
    gPool3p60_pool60Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0031 : BasePool := (.leaf ⟨((-5355,
    -3648, -3564), (-4080, 6165, -180), (3060, 1836, -6477)), 0, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0032 : BasePool := (.leaf ⟨((1105,
    -7310, -170), (7190, 1055, 1370), (-1330, -370, 7265)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0033 : BasePool := (.node gPool3p60_pool60Part0031
    gPool3p60_pool60Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0034 : BasePool := (.leaf ⟨((4255,
    5930, -1190), (5630, -4415, -1870), (-2210, 170, -7055)), 3, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0035 : BasePool := (.leaf ⟨((5665, 4370,
    1870), (4730, -4895, -2890), (-470, 3410, -6545)), 3, 0, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0036 : BasePool := (.node gPool3p60_pool60Part0034
    gPool3p60_pool60Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0037 : BasePool := (.node gPool3p60_pool60Part0033
    gPool3p60_pool60Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0038 : BasePool := (.leaf ⟨((-4705, -5390, -1870),
    (-3190,
    4495, -4930), (4730, -2330, -5185)), 3, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0039 : BasePool := (.leaf ⟨((5133, 5220, 1044), (2844,
    -3915, 5592), (4500, -3480, -4725)), 0, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0040 : BasePool := (.node gPool3p60_pool60Part0038
    gPool3p60_pool60Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0041 : BasePool := (.leaf ⟨((6699, 2160, 2268), (0, 5355,
    -5100), (-3132, 4620, 4851)), 0, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0042 : BasePool := (.leaf ⟨((5235,
    4284, -2988), (5220, -4437, 2784), (-180, -4080, -6165)), 0, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0043 : BasePool := (.node gPool3p60_pool60Part0041
    gPool3p60_pool60Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0044 : BasePool := (.node gPool3p60_pool60Part0040
    gPool3p60_pool60Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0045 : BasePool := (.node gPool3p60_pool60Part0037
    gPool3p60_pool60Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0046 : BasePool := (.leaf ⟨((1035, -6888, -2484), (-7320,
    -1035, -180), (-180, 2484, -6963)), 0, 5, 9,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0047 : BasePool := (.leaf ⟨((-5355, -4500, -2400),
    (-3060,
    5619, -3708), (4080, -1692, -5931)), 0, 5, 17,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0048 : BasePool := (.node gPool3p60_pool60Part0046
    gPool3p60_pool60Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0049 : BasePool := (.leaf ⟨((-6525, -576, -3432), (0,
    7293,
    -1224), (3480, -1080, -6435)), 0, 6, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0050 : BasePool := (.leaf ⟨((2465, -6970, 170), (6670,
    2305,
    -2210), (2030, 890, 7055)), 1, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0051 : BasePool := (.node gPool3p60_pool60Part0049
    gPool3p60_pool60Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0052 : BasePool := (.node gPool3p60_pool60Part0048
    gPool3p60_pool60Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0053 : BasePool := (.leaf ⟨((-145, -7030, -2290), (-4930,
    -1615, 5270), (-5510, 1630, -4655)), 1,
    0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0054 : BasePool := (.leaf ⟨((-385, -3170, -6670), (470,
    6655, -3190), (7370, -590, -145)), 3, 0, 10,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0055 : BasePool := (.node gPool3p60_pool60Part0053
    gPool3p60_pool60Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0056 : BasePool := (.leaf ⟨((3505, -5710, -3130), (-5510,
    -4495, 2030), (-3470, 1370, -6385)), 4, 0,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0057 : BasePool := (.leaf ⟨((-2805, 5580, -3960), (6732,
    1485, -2676), (-1224, -4620, -5643)), 0, 3, 17,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0058 : BasePool := (.node gPool3p60_pool60Part0056
    gPool3p60_pool60Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0059 : BasePool := (.node gPool3p60_pool60Part0055
    gPool3p60_pool60Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0060 : BasePool := (.node gPool3p60_pool60Part0052
    gPool3p60_pool60Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0061 : BasePool := (.node gPool3p60_pool60Part0045
    gPool3p60_pool60Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0062 : BasePool := (.node gPool3p60_pool60Part0030
    gPool3p60_pool60Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0063 : BasePool := (.leaf ⟨((-4365, -5796, -1428),
    (-3780,
    4053,
    -4896), (4620, -2160, -5355)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0064 : BasePool := (.leaf ⟨((6645, 3060, 1080), (2700,
    -6579, 2028),
    (1800, -1428, -7029)), 0, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0065 : BasePool := (.node gPool3p60_pool60Part0063
    gPool3p60_pool60Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0066 : BasePool := (.leaf ⟨((1245, -3960, -6120), (6840,
    2781,
    -408), (2520, -5592, 4131)), 0, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0067 : BasePool := (.leaf ⟨((1245, 3960, 6120), (-6840,
    2781, -408),
    (-2520, -5592, 4131)), 0, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0068 : BasePool := (.node gPool3p60_pool60Part0066
    gPool3p60_pool60Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0069 : BasePool := (.node gPool3p60_pool60Part0065
    gPool3p60_pool60Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0070 : BasePool := (.leaf ⟨((-6385, -2030, -3130),
    (-1370,
    -4495, 5710), (-3470, 5510, 3505)), 3, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0071 : BasePool := (.leaf ⟨((-2465, 6230, 3130), (-4930,
    -3905,
    3890), (4930, -790, 5455)), 3, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0072 : BasePool := (.node gPool3p60_pool60Part0070
    gPool3p60_pool60Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0073 : BasePool := (.leaf ⟨((5643, 1224, 4620), (3960,
    2805,
    -5580), (-2676, 6732, 1485)), 0, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0074 : BasePool := (.leaf ⟨((3285, 2784, 6012), (4080,
    4437,
    -4284),
    (-5220, 5220, 435)), 0, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0075 : BasePool := (.node gPool3p60_pool60Part0073
    gPool3p60_pool60Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0076 : BasePool := (.node gPool3p60_pool60Part0072
    gPool3p60_pool60Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0077 : BasePool := (.node gPool3p60_pool60Part0069
    gPool3p60_pool60Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0078 : BasePool := (.leaf ⟨((497, 6170, 4046), (3590,
    -3745, 5270), (6446, 1610, -3247)), 1, 2, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0079 : BasePool := (.leaf ⟨((6463, 3250, 1534), (2210,
    -1105,
    -6970), (-2834, 6550, -1937)), 1, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0080 : BasePool := (.node gPool3p60_pool60Part0078
    gPool3p60_pool60Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0081 : BasePool := (.leaf ⟨((6895, 1870, -1910), (2446,
    -6545, 2422), (-1078, -2890, -6721)), 1, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0082 : BasePool := (.leaf ⟨((2017, 2410, 6694), (-7030,
    1745,
    1490), (-1094, -6770, 2767)), 1, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0083 : BasePool := (.node gPool3p60_pool60Part0081
    gPool3p60_pool60Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0084 : BasePool := (.node gPool3p60_pool60Part0080
    gPool3p60_pool60Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0085 : BasePool := (.leaf ⟨((5887, 3970, -2066),
    (-290, 3745, 6370), (4466, -4990, 3137)), 1, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0086 : BasePool := (.leaf ⟨((-5887, -1450, -4234), (3290,
    -6145, -2470), (-3034, -3850, 5537)), 1, 3, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0087 : BasePool := (.node gPool3p60_pool60Part0085
    gPool3p60_pool60Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0088 : BasePool := (.leaf ⟨((4369, 2410, 5458),
    (5542, -4145, -2606), (2210, 5630, -4255)), 1, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0089 : BasePool := (.leaf ⟨((1105, -2414, -6902),
    (6530, -2815, 2030), (-3290, -6398, 1711)), 1, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0090 : BasePool := (.node gPool3p60_pool60Part0088
    gPool3p60_pool60Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0091 : BasePool := (.node gPool3p60_pool60Part0087
    gPool3p60_pool60Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0092 : BasePool := (.node gPool3p60_pool60Part0084
    gPool3p60_pool60Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0093 : BasePool := (.node gPool3p60_pool60Part0077
    gPool3p60_pool60Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0094 : BasePool := (.leaf ⟨((385, -1466, -7238), (-7370,
    385, -470), (470, 7238, -1441)), 1, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0095 : BasePool := (.leaf ⟨((4145, 5630, -2410), (-6050,
    3313, -2666), (-950, 3466, 6463)), 1, 5, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0096 : BasePool := (.node gPool3p60_pool60Part0094
    gPool3p60_pool60Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0097 : BasePool := (.leaf ⟨((-4255, -5458, 2606), (2210,
    -4369, -5542), (5630, -2410, 4145)), 1, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0098 : BasePool := (.leaf ⟨((625, 7282, 1126), (-5650,
    1199,
    -4618), (-4730, -470, 5665)), 1, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0099 : BasePool := (.node gPool3p60_pool60Part0097
    gPool3p60_pool60Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0100 : BasePool := (.node gPool3p60_pool60Part0096
    gPool3p60_pool60Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0101 : BasePool := (.leaf ⟨((-1855, 6110, -3730), (-7150,
    -1393, 1274), (350, 3926, 6257)), 1, 6,
    7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0102 : BasePool := (.leaf ⟨((-2465, -5678, -4046),
    (-2030,
    -3521, 6178), (-6670, 3170, -385)), 1, 6, 10,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0103 : BasePool := (.node gPool3p60_pool60Part0101
    gPool3p60_pool60Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0104 : BasePool := (.leaf ⟨((-6335, -3746, -722), (-2030,
    4495, -5510), (3230, -4522, -4879)), 1, 6,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0105 : BasePool := (.leaf ⟨((4079, -5878, 1870), (2410,
    -545, -6970), (5678, 4454, 1615)), 2, 1, 1,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0106 : BasePool := (.node gPool3p60_pool60Part0104
    gPool3p60_pool60Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0107 : BasePool := (.node gPool3p60_pool60Part0103
    gPool3p60_pool60Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0108 : BasePool := (.node gPool3p60_pool60Part0100
    gPool3p60_pool60Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0109 : BasePool := (.leaf ⟨((929, -7078, 1930), (-4390,
    -2095, -5570), (5878, -446,
    -4465)), 2, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0110 : BasePool := (.leaf ⟨((-7055, -1190, -1870),
    (-2198,
    4561, 5390), (286, 5698,
    -4705)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0111 : BasePool := (.node gPool3p60_pool60Part0109
    gPool3p60_pool60Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0112 : BasePool := (.leaf ⟨((-6305, -3170, 2210), (2014,
    -6305, -3298), (3298,
    -2210, 6239)), 2, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0113 : BasePool := (.leaf ⟨((-463, 7190, 1666), (-4250,
    1105, -5950), (-6034, -1330,
    4063)), 2, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0114 : BasePool := (.node gPool3p60_pool60Part0112
    gPool3p60_pool60Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0115 : BasePool := (.node gPool3p60_pool60Part0111
    gPool3p60_pool60Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0116 : BasePool := (.leaf ⟨((3023, -5350, 4114), (4730,
    4895, 2890),
    (-4814, 1450, 5423)), 2, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0117 : BasePool := (.leaf ⟨((2689, -6650, -1798), (6698,
    2975, -986), (1610,
    -1270, 7105)), 2, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0118 : BasePool := (.node gPool3p60_pool60Part0116
    gPool3p60_pool60Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0119 : BasePool := (.leaf ⟨((833, -1870, -7106), (-7150,
    -1855, -350),
    (-1694, 6910, -2017)), 2, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0120 : BasePool := (.leaf ⟨((2639, -6070, 3298), (6902,
    2465, -986), (-290,
    3430, 6545)), 2, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0121 : BasePool := (.node gPool3p60_pool60Part0119
    gPool3p60_pool60Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0122 : BasePool := (.node gPool3p60_pool60Part0118
    gPool3p60_pool60Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0123 : BasePool := (.node gPool3p60_pool60Part0115
    gPool3p60_pool60Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0124 : BasePool := (.node gPool3p60_pool60Part0108
    gPool3p60_pool60Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0125 : BasePool := (.node gPool3p60_pool60Part0093
    gPool3p60_pool60Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0126 : BasePool := (.node gPool3p60_pool60Part0062
    gPool3p60_pool60Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0127 : BasePool := (.leaf ⟨((-1903,
    5150, 4954), (-4370, -4895, 3410), (5654, -2050, 4303)), 2, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0128 : BasePool := (.leaf ⟨((1679, -6490,
    -3122), (-7078, -895, -1946), (1330, 3430, -6415)), 2, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0129 : BasePool := (.node gPool3p60_pool60Part0127
    gPool3p60_pool60Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0130 : BasePool := (.leaf ⟨((4321,
    2350, 5522), (3422, 4625, -4646), (-4930, 5270, 1615)), 2, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0131 : BasePool := (.leaf ⟨((-2975, -6770,
    50), (6766, -2975, -238), (238, -50, 7391)), 2, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0132 : BasePool := (.node gPool3p60_pool60Part0130
    gPool3p60_pool60Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0133 : BasePool := (.node gPool3p60_pool60Part0129
    gPool3p60_pool60Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0134 : BasePool := (.leaf ⟨((145,
    -5510, -4930), (4250, 4097, -4454), (6050, -2746, 3247)), 2, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0135 : BasePool := (.leaf ⟨((4705, 5698,
    -286), (5390, -4561, -2198), (-1870, 1190, -7055)), 2, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0136 : BasePool := (.node gPool3p60_pool60Part0134
    gPool3p60_pool60Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0137 : BasePool := (.leaf ⟨((-2465,
    -5678, 4046), (-2030, -3521, -6178), (6670, -3170, -385)), 2, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0138 : BasePool := (.leaf ⟨((-6305,
    -3590, 1430), (-1210, 4433, 5794), (-3670, 4706, -4367)), 2, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0139 : BasePool := (.node gPool3p60_pool60Part0137
    gPool3p60_pool60Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0140 : BasePool := (.node gPool3p60_pool60Part0136
    gPool3p60_pool60Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0141 : BasePool := (.node gPool3p60_pool60Part0133
    gPool3p60_pool60Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0142 : BasePool := (.leaf ⟨((-1855, 6650, 2650), (-4010,
    -3233, 5306), (5930, -106, 4417)), 2, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0143 : BasePool := (.leaf ⟨((4655, 4994, 2842), (-1630,
    4655, -5510), (-5510, 2842, 4031)), 2, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0144 : BasePool := (.node gPool3p60_pool60Part0142
    gPool3p60_pool60Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0145 : BasePool := (.leaf ⟨((-6655, -2878, -1454),
    (-2290,
    1871, 6778), (-2270, 6550, -2575)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0146 : BasePool := (.leaf ⟨((-545, 2254, 7022), (2030,
    6815,
    -2030), (-7090, 1778, -1121)), 2, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0147 : BasePool := (.node gPool3p60_pool60Part0145
    gPool3p60_pool60Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0148 : BasePool := (.node gPool3p60_pool60Part0144
    gPool3p60_pool60Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0149 : BasePool := (.leaf ⟨((-2305, 6662, -2234), (-890,
    -2609, -6862), (-6970, -1870, 1615)), 2,
    5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0150 : BasePool := (.leaf ⟨((-7055, -2210, 170), (2210,
    -7057, -26), (170, 26, 7393)), 2, 5, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0151 : BasePool := (.node gPool3p60_pool60Part0149
    gPool3p60_pool60Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0152 : BasePool := (.leaf ⟨((2465, -6862, 1234), (-4930,
    -2641, -4838), (4930, 790, -5455)), 2, 5, 17,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0153 : BasePool := (.leaf ⟨((-3505, 4874, 4318), (-5930,
    -4415, 170), (2690, -3382, 6001)), 2, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0154 : BasePool := (.node gPool3p60_pool60Part0152
    gPool3p60_pool60Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0155 : BasePool := (.node gPool3p60_pool60Part0151
    gPool3p60_pool60Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0156 : BasePool := (.node gPool3p60_pool60Part0148
    gPool3p60_pool60Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0157 : BasePool := (.node gPool3p60_pool60Part0141
    gPool3p60_pool60Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0158 : BasePool := (.leaf ⟨((1055, 6914, -2402), (-4930,
    2465, 4930), (5410, 898,
    4961)), 2, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0159 : BasePool := (.leaf ⟨((65, -7306, -1142), (2470,
    -1055, 6890), (-6970, -442, 2431)),
    2, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0160 : BasePool := (.node gPool3p60_pool60Part0158
    gPool3p60_pool60Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0161 : BasePool := (.leaf ⟨((145, -6554, 3422), (7370,
    -145,
    -590), (590, 3422, 6529)), 2,
    6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0162 : BasePool := (.leaf ⟨((-271, -5678, 4730), (-6830,
    -1615, -2330), (2822, -4454, -5185)), 3, 1,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0163 : BasePool := (.node gPool3p60_pool60Part0161
    gPool3p60_pool60Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0164 : BasePool := (.node gPool3p60_pool60Part0160
    gPool3p60_pool60Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0165 : BasePool := (.leaf ⟨((-1055, 7310, 370), (-3218,
    -799, 6610), (6574, 782, 3295)),
    3, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0166 : BasePool := (.leaf ⟨((-2095, 4390, 5570), (7078,
    929,
    1930), (446, 5878, -4465)), 3, 1, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0167 : BasePool := (.node gPool3p60_pool60Part0165
    gPool3p60_pool60Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0168 : BasePool := (.leaf ⟨((-4097, -2746, -5510), (4454,
    3247, -4930), (4250, -6050, -145)), 3, 1,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0169 : BasePool := (.leaf ⟨((-2975, 6650, 1270), (6698,
    2689, 1610), (986, 1798, -7105)), 3, 1, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0170 : BasePool := (.node gPool3p60_pool60Part0168
    gPool3p60_pool60Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0171 : BasePool := (.node gPool3p60_pool60Part0167
    gPool3p60_pool60Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0172 : BasePool := (.node gPool3p60_pool60Part0164
    gPool3p60_pool60Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0173 : BasePool := (.leaf ⟨((2465, 6070, -3430), (6902,
    -2639, 290), (-986, -3298,
    -6545)), 3, 1, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0174 : BasePool := (.leaf ⟨((-6655, -1430, -2890),
    (-3194,
    2015, 6358), (-442, 6970,
    -2431)), 3, 2, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0175 : BasePool := (.node gPool3p60_pool60Part0173
    gPool3p60_pool60Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0176 : BasePool := (.leaf ⟨((6641, 3190, 638), (2662,
    -4495,
    -5234), (-1870, 4930,
    -5185)), 3, 2, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0177 : BasePool := (.leaf ⟨((-97, 7390, 254), (-7250,
    -145,
    1450), (1454, -230, 7247)), 3,
    2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0178 : BasePool := (.node gPool3p60_pool60Part0176
    gPool3p60_pool60Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0179 : BasePool := (.node gPool3p60_pool60Part0175
    gPool3p60_pool60Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0180 : BasePool := (.leaf ⟨((-673, -5510, 4886), (2330,
    4495, 5390), (-6986, 2030,
    1327)), 3, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0181 : BasePool := (.leaf ⟨((2129, -5990, -3778), (5878,
    3695, -2546), (3950, -2270,
    5825)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0182 : BasePool := (.node gPool3p60_pool60Part0180
    gPool3p60_pool60Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0183 : BasePool := (.leaf ⟨((1615, -6970, 1870), (4454,
    -545, -5878), (5678, 2410,
    4079)), 3, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0184 : BasePool := (.leaf ⟨((-2305, 6670, 2210), (3470,
    3103, -5746), (-6110, -754,
    -4097)), 3, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0185 : BasePool := (.node gPool3p60_pool60Part0183
    gPool3p60_pool60Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0186 : BasePool := (.node gPool3p60_pool60Part0182
    gPool3p60_pool60Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0187 : BasePool := (.node gPool3p60_pool60Part0179
    gPool3p60_pool60Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0188 : BasePool := (.node gPool3p60_pool60Part0172
    gPool3p60_pool60Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0189 : BasePool := (.node gPool3p60_pool60Part0157
    gPool3p60_pool60Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0190 : BasePool := (.leaf ⟨((-7105, -1670, 1190),
    (1450, -1057, 7174), (-1450, 7126, 1343)), 3, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0191 : BasePool := (.leaf ⟨((-4465, 5614, -1798), (3170,
    385, -6670), (-4970, -4798, -2639)), 3, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0192 : BasePool := (.node gPool3p60_pool60Part0190
    gPool3p60_pool60Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0193 : BasePool := (.leaf ⟨((-4495, -1682, -5626),
    (-5710, -401, 4682), (-1370, 7190, -1055)), 3, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0194 : BasePool := (.leaf ⟨((-3745, 4054, 4922),
    (-6170, -3745, -1610), (1610, -4922, 5279)), 3, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0195 : BasePool := (.node gPool3p60_pool60Part0193
    gPool3p60_pool60Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0196 : BasePool := (.node gPool3p60_pool60Part0192
    gPool3p60_pool60Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0197 : BasePool := (.leaf ⟨((-5455,
    -4094, 2858), (-3470, 65, -6530), (3590, -6158, -1969)), 3, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0198 : BasePool := (.leaf ⟨((-545, -2254,
    -7022), (-2030, 6815, -2030), (7090, 1778, -1121)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0199 : BasePool := (.node gPool3p60_pool60Part0197
    gPool3p60_pool60Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0200 : BasePool := (.leaf ⟨((-2305,
    -6662, 2234), (890, -2609, -6862), (6970, -1870, 1615)), 3, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0201 : BasePool := (.leaf ⟨((4895, -5150,
    -2050), (-4370, -1903, -5654), (3410, 4954, -4303)), 3, 5, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0202 : BasePool := (.node gPool3p60_pool60Part0200
    gPool3p60_pool60Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0203 : BasePool := (.node gPool3p60_pool60Part0199
    gPool3p60_pool60Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0204 : BasePool := (.node gPool3p60_pool60Part0196
    gPool3p60_pool60Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0205 : BasePool := (.leaf ⟨((-145, 7366, 638), (-7030,
    -335,
    2270), (2290, -562, 7009)), 3, 5, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0206 : BasePool := (.leaf ⟨((-191, -5038, -5410), (-2750,
    -4975, 4730), (-6862, 2134, -1745)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0207 : BasePool := (.node gPool3p60_pool60Part0205
    gPool3p60_pool60Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0208 : BasePool := (.leaf ⟨((2833, 6830, -106), (-5230,
    2095, -4790), (-4394, 1910, 5633)), 4, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0209 : BasePool := (.leaf ⟨((-5105, -1930, -4990),
    (-1546,
    7135, -1178), (5122, 230, -5329)), 4, 2, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0210 : BasePool := (.node gPool3p60_pool60Part0208
    gPool3p60_pool60Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0211 : BasePool := (.node gPool3p60_pool60Part0207
    gPool3p60_pool60Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0212 : BasePool := (.leaf ⟨((271, -7390, -22), (3422,
    145,
    -6554), (6550, 230, 3425)), 4, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0213 : BasePool := (.leaf ⟨((4433, 1210, 5794), (3590,
    -6305, -1430), (4706, 3670, -4367)), 4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0214 : BasePool := (.node gPool3p60_pool60Part0212
    gPool3p60_pool60Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0215 : BasePool := (.leaf ⟨((-3425, 230, -6550), (1814,
    7135, -698), (6298, -1930, -3361)), 4, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0216 : BasePool := (.leaf ⟨((-5615, -2470, 4130), (-314,
    -6145, -4102), (4802, -3290, 4561)), 4, 2, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0217 : BasePool := (.node gPool3p60_pool60Part0215
    gPool3p60_pool60Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0218 : BasePool := (.node gPool3p60_pool60Part0214
    gPool3p60_pool60Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0219 : BasePool := (.node gPool3p60_pool60Part0211
    gPool3p60_pool60Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0220 : BasePool := (.node gPool3p60_pool60Part0204
    gPool3p60_pool60Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0221 : BasePool := (.leaf ⟨((3313, 5630, -3466), (6050,
    -4145, -950), (-2666, -2410,
    -6463)), 4, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0222 : BasePool := (.leaf ⟨((2465, 6670, -2030), (-5474,
    3185, 3818), (4318, 230, 5999)),
    4, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0223 : BasePool := (.node gPool3p60_pool60Part0221
    gPool3p60_pool60Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0224 : BasePool := (.leaf ⟨((527, -2570, -6914), (-6970,
    2095, -1310), (2414, 6610,
    -2273)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0225 : BasePool := (.leaf ⟨((-1711, -2030, -6902), (3598,
    -6385, 986), (-6230, -3130,
    2465)), 4, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0226 : BasePool := (.node gPool3p60_pool60Part0224
    gPool3p60_pool60Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0227 : BasePool := (.node gPool3p60_pool60Part0223
    gPool3p60_pool60Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0228 : BasePool := (.leaf ⟨((-5215, -3230, -4130),
    (-2974,
    -2975, 6082),
    (-4318, 5950, 799)), 4, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0229 : BasePool := (.leaf ⟨((-2161, 6970, 1198), (-6698,
    -1615, -2686),
    (-2270, -1870, 6785)), 4, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0230 : BasePool := (.node gPool3p60_pool60Part0228
    gPool3p60_pool60Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0231 : BasePool := (.leaf ⟨((2465, 4930, 4930), (-6386,
    3695, -502),
    (-2798, -4090, 5489)), 4, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0232 : BasePool := (.leaf ⟨((5537, 2470, 4234), (-3850,
    6145, 1450),
    (-3034, -3290, 5887)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0233 : BasePool := (.node gPool3p60_pool60Part0231
    gPool3p60_pool60Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0234 : BasePool := (.node gPool3p60_pool60Part0230
    gPool3p60_pool60Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0235 : BasePool := (.node gPool3p60_pool60Part0227
    gPool3p60_pool60Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0236 : BasePool := (.leaf ⟨((1615, -6970, -1870),
    (-2234, -2305, 6662), (-6862, -890, -2609)), 4, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0237 : BasePool := (.leaf ⟨((2465, -6230, 3130),
    (-986, 2975, 6698), (-6902, -2650, 161)), 4, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0238 : BasePool := (.node gPool3p60_pool60Part0236
    gPool3p60_pool60Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0239 : BasePool := (.leaf ⟨((4895, 2890, -4730),
    (1450, 5423, 4814), (5350, -4114, 3023)), 4, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0240 : BasePool := (.leaf ⟨((3505, -6358, 1406), (6490,
    3281, -1342), (530, 1870, 7135)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0241 : BasePool := (.node gPool3p60_pool60Part0239
    gPool3p60_pool60Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0242 : BasePool := (.node gPool3p60_pool60Part0238
    gPool3p60_pool60Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0243 : BasePool := (.leaf ⟨((6785, 2914, -398),
    (2270, -5825, -3950), (-1870, 3502, -6239)), 4, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0244 : BasePool := (.leaf ⟨((5825, 4186, 1798), (-230,
    3185, -6670), (-4550, 5198, 2639)), 4, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0245 : BasePool := (.node gPool3p60_pool60Part0243
    gPool3p60_pool60Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0246 : BasePool := (.leaf ⟨((1055, -6914, -2402), (4930,
    2465, -4930), (5410, -898, 4961)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0247 : BasePool := (.leaf ⟨((-145, -5774, 4618), (6670,
    -2095,
    -2410), (3190, 4118, 5249)), 4, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0248 : BasePool := (.node gPool3p60_pool60Part0246
    gPool3p60_pool60Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0249 : BasePool := (.node gPool3p60_pool60Part0245
    gPool3p60_pool60Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0250 : BasePool := (.node gPool3p60_pool60Part0242
    gPool3p60_pool60Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0251 : BasePool := (.node gPool3p60_pool60Part0235
    gPool3p60_pool60Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0252 : BasePool := (.node gPool3p60_pool60Part0220
    gPool3p60_pool60Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0253 : BasePool := (.node gPool3p60_pool60Part0189
    gPool3p60_pool60Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0254 : BasePool := (.node gPool3p60_pool60Part0126
    gPool3p60_pool60Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0255 : BasePool := (.leaf ⟨((1855, 6650, -2650), (-4570,
    -1007, -5726), (-5510, 3074, 3857)), 4, 5, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0256 : BasePool := (.leaf ⟨((-3535, -4838, -4334), (6170,
    -959, -3962), (2030, -5510, 4495)), 4, 5, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0257 : BasePool := (.node gPool3p60_pool60Part0255
    gPool3p60_pool60Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0258 : BasePool := (.leaf ⟨((3775, -6334, -562), (3730,
    2735, -5770), (5150, 2662, 4591)), 4, 5, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0259 : BasePool := (.leaf ⟨((6545, 2422, 2446), (2890,
    -6721, -1078), (1870, 1910, -6895)), 4, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0260 : BasePool := (.node gPool3p60_pool60Part0258
    gPool3p60_pool60Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0261 : BasePool := (.node gPool3p60_pool60Part0257
    gPool3p60_pool60Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0262 : BasePool := (.leaf ⟨((785, 1666, 7162), (-6770,
    2975,
    50), (-2870, -6562, 1841)), 4, 6, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0263 : BasePool := (.leaf ⟨((6655, 2834, 1538), (-3170,
    5105, 4310), (590, -4538, 5809)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0264 : BasePool := (.node gPool3p60_pool60Part0262
    gPool3p60_pool60Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0265 : BasePool := (.leaf ⟨((-5345, -5110, -70), (1190,
    -1343, 7174), (-4970, 5174, 1793)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0266 : BasePool := (.leaf ⟨((-3295, 6610, 370), (-6530,
    -3313, 1034), (1090, 134, 7313)), 4, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0267 : BasePool := (.node gPool3p60_pool60Part0265
    gPool3p60_pool60Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0268 : BasePool := (.node gPool3p60_pool60Part0264
    gPool3p60_pool60Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0269 : BasePool := (.node gPool3p60_pool60Part0261
    gPool3p60_pool60Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0270 : BasePool := (.leaf ⟨((4495, 3190, 4930), (4930,
    -5423, -986), (3190, 3886, -5423)),
    1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0271 : BasePool := (.leaf ⟨((-3285, 5220, 4080), (-1380,
    3915, -6120), (-6480, -3480, -765)), 0, 0,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0272 : BasePool := (.node gPool3p60_pool60Part0270
    gPool3p60_pool60Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0273 : BasePool := (.leaf ⟨((5665, 4370, -1870), (4730,
    -4895, 2890), (470, -3410, -6545)), 4, 0,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0274 : BasePool := (.leaf ⟨((-2575, -4550, 5230), (-2270,
    5825, 3950), (-6550, -230, -3425)), 4, 0, 6,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0275 : BasePool := (.node gPool3p60_pool60Part0273
    gPool3p60_pool60Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0276 : BasePool := (.node gPool3p60_pool60Part0272
    gPool3p60_pool60Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0277 : BasePool := (.leaf ⟨((4495, 4930, 3190), (-5234,
    5185, -638), (-2662, -1870, 6641)),
    1, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0278 : BasePool := (.leaf ⟨((-6895, 1910, -1870), (-2650,
    -4207, 5474), (350, 5774, 4607)), 1, 5, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0279 : BasePool := (.node gPool3p60_pool60Part0277
    gPool3p60_pool60Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0280 : BasePool := (.leaf ⟨((-6545, -986, -3298), (-3430,
    2465, 6070), (290, 6902, -2639)), 2, 5, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0281 : BasePool := (.leaf ⟨((-7265, 1370, 170), (1286,
    6385,
    3502), (502, 3470, -6511)), 4, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0282 : BasePool := (.node gPool3p60_pool60Part0280
    gPool3p60_pool60Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0283 : BasePool := (.node gPool3p60_pool60Part0279
    gPool3p60_pool60Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0284 : BasePool := (.node gPool3p60_pool60Part0276
    gPool3p60_pool60Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0285 : BasePool := (.node gPool3p60_pool60Part0269
    gPool3p60_pool60Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0286 : BasePool := (.leaf ⟨((-7055, 170, 2210), (-1930,
    -4097, -5846), (1090, -6154,
    3953)), 4, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0287 : BasePool := (.leaf ⟨((4145, 5542, -2606), (2410,
    -4369, -5458), (-5630, 2210,
    -4255)), 4, 6, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0288 : BasePool := (.node gPool3p60_pool60Part0286
    gPool3p60_pool60Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0289 : BasePool := (.leaf ⟨((7135, 530, -1870), (230,
    -7295,
    -1190), (-1930, 1090,
    -7055)), 4, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0290 : BasePool := (.leaf ⟨((4145, -2606, 5542), (-5630,
    -4255, 2210), (2410, -5458,
    -4369)), 4, 5, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0291 : BasePool := (.node gPool3p60_pool60Part0289
    gPool3p60_pool60Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0292 : BasePool := (.node gPool3p60_pool60Part0288
    gPool3p60_pool60Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0293 : BasePool := (.leaf ⟨((2801, 6650, -1618), (3382,
    175,
    6574), (5950,
    -3230, -2975)), 1, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0294 : BasePool := (.leaf ⟨((5455, -4990, 170), (3590,
    3745,
    -5270), (3470, 3970,
    5185)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0295 : BasePool := (.node gPool3p60_pool60Part0293
    gPool3p60_pool60Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0296 : BasePool := (.leaf ⟨((-1485, -5580, -4620),
    (-6732,
    2805, -1224), (2676,
    3960, -5643)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0297 : BasePool := (.leaf ⟨((5663, 4250, -2134), (3290,
    -1105, 6530), (3434, -5950,
    -2737)), 1, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0298 : BasePool := (.node gPool3p60_pool60Part0296
    gPool3p60_pool60Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0299 : BasePool := (.node gPool3p60_pool60Part0295
    gPool3p60_pool60Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0300 : BasePool := (.node gPool3p60_pool60Part0292
    gPool3p60_pool60Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0301 : BasePool := (.leaf ⟨((4751, 5230, 2182), (-4318,
    5185,
    -3026), (-3670, 670, 6385)), 4, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0302 : BasePool := (.leaf ⟨((4495, -3190, -4930), (-4930,
    -5423,
    -986), (-3190, 3886, -5423)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0303 : BasePool := (.node gPool3p60_pool60Part0301
    gPool3p60_pool60Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0304 : BasePool := (.leaf ⟨((-2465, 4118, -5626), (-4930,
    -5249, -1682), (-4930, 3190, 4495)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0305 : BasePool := (.leaf ⟨((3695, 5990, -2270), (1490,
    1745,
    7030), (6230, -3970, -335)), 2, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0306 : BasePool := (.node gPool3p60_pool60Part0304
    gPool3p60_pool60Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0307 : BasePool := (.node gPool3p60_pool60Part0303
    gPool3p60_pool60Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0308 : BasePool := (.leaf ⟨((-1615, 5270, -4930),
    (1630, -4655, -5510), (-7030, -2290, -145)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0309 : BasePool := (.leaf ⟨((-5665, 470, -4730),
    (-1870, 6545, 2890), (4370, 3410, -4895)), 2, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0310 : BasePool := (.node gPool3p60_pool60Part0308
    gPool3p60_pool60Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0311 : BasePool := (.leaf ⟨((4495, 5510, 2030),
    (-1090, 3295, -6530), (-5770, 3670, 2815)), 4, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0312 : BasePool := (.leaf ⟨((4779, -1380, 5472),
    (-1860, -7155, -180), (5328, -1260, -4971)), 0, 2, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0313 : BasePool := (.node gPool3p60_pool60Part0311
    gPool3p60_pool60Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0314 : BasePool := (.node gPool3p60_pool60Part0310
    gPool3p60_pool60Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0315 : BasePool := (.node gPool3p60_pool60Part0307
    gPool3p60_pool60Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0316 : BasePool := (.node gPool3p60_pool60Part0300
    gPool3p60_pool60Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0317 : BasePool := (.node gPool3p60_pool60Part0285
    gPool3p60_pool60Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0318 : BasePool := (.leaf ⟨((4275, -5916, -1188), (-5700,
    -4437, 1584), (-1980, 0, -7125)), 0, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0319 : BasePool := (.leaf ⟨((-2815, -3670, -5770),
    (-6530,
    3295, 1090), (2030, 5510, -4495)), 1, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0320 : BasePool := (.node gPool3p60_pool60Part0318
    gPool3p60_pool60Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0321 : BasePool := (.leaf ⟨((-1827, -3480, 6264), (-2136,
    6435, 2952), (-6840, -1080, -2595)), 0, 2, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0322 : BasePool := (.leaf ⟨((4779, 1380, -5472), (1860,
    -7155, -180), (-5328, -1260, -4971)), 0, 3, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0323 : BasePool := (.node gPool3p60_pool60Part0321
    gPool3p60_pool60Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0324 : BasePool := (.node gPool3p60_pool60Part0320
    gPool3p60_pool60Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0325 : BasePool := (.leaf ⟨((1395, -4500, -5700), (7020,
    -651, 2232), (-1860, -5832, 4149)),
    0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0326 : BasePool := (.leaf ⟨((-6315, -3456, 1692), (720,
    2133, 7044), (-3780, 6180, -1485)), 0, 5,
    15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0327 : BasePool := (.node gPool3p60_pool60Part0325
    gPool3p60_pool60Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0328 : BasePool := (.leaf ⟨((-2975, -5006, 4558), (3230,
    -5425, -3850), (5950, 442, 4369)), 1,
    6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0329 : BasePool := (.leaf ⟨((6767, 1010, 2806), (670,
    -7295,
    1010), (2906, -670, -6767)), 2, 2, 15,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0330 : BasePool := (.node gPool3p60_pool60Part0328
    gPool3p60_pool60Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0331 : BasePool := (.node gPool3p60_pool60Part0327
    gPool3p60_pool60Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0332 : BasePool := (.node gPool3p60_pool60Part0324
    gPool3p60_pool60Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0333 : BasePool := (.leaf ⟨((-401, 5710, 4682), (1682,
    -4495, 5626), (7190, 1370,
    -1055)), 2, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0334 : BasePool := (.leaf ⟨((7265, 1330, 370), (-994,
    6415,
    -3542), (-958, 3430, 6481)),
    4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0335 : BasePool := (.node gPool3p60_pool60Part0333
    gPool3p60_pool60Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0336 : BasePool := (.leaf ⟨((-6001, -3890, 1882), (782,
    -4145, -6074), (4250, -4730,
    3775)), 4, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0337 : BasePool := (.leaf ⟨((2209, -6370, 3038), (-3038,
    2015, 6434), (-6370, -3170,
    -2015)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0338 : BasePool := (.node gPool3p60_pool60Part0336
    gPool3p60_pool60Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0339 : BasePool := (.node gPool3p60_pool60Part0335
    gPool3p60_pool60Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0340 : BasePool := (.leaf ⟨((-1055, -6574, 3218), (370,
    -3295, -6610),
    (7310, -782, 799)), 4, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0341 : BasePool := (.leaf ⟨((-6895, -1310, -2330), (350,
    -6833, 2806), (-2650,
    2506, 6433)), 4, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0342 : BasePool := (.node gPool3p60_pool60Part0340
    gPool3p60_pool60Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0343 : BasePool := (.leaf ⟨((1615, 7106, -1258), (1630,
    -1615, -7030),
    (-7030, 1258, -1919)), 4, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0344 : BasePool := (.leaf ⟨((-405, 6048, 4236), (-6480,
    -2325, 2700), (3540,
    -3564, 5427)), 0, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0345 : BasePool := (.node gPool3p60_pool60Part0343
    gPool3p60_pool60Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0346 : BasePool := (.node gPool3p60_pool60Part0342
    gPool3p60_pool60Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0347 : BasePool := (.node gPool3p60_pool60Part0339
    gPool3p60_pool60Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0348 : BasePool := (.node gPool3p60_pool60Part0332
    gPool3p60_pool60Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0349 : BasePool := (.leaf ⟨((-1951, 2210, -6782),
    (-782, -7055, -2074), (-7090, 170, 2095)), 2, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0350 : BasePool := (.leaf ⟨((2735, -5930, 3470), (-3730,
    1855, 6110), (-5770, -4010, -2305)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0351 : BasePool := (.node gPool3p60_pool60Part0349
    gPool3p60_pool60Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0352 : BasePool := (.leaf ⟨((1825, 4006, 5942),
    (-5770, -2815, 3670), (4250, -5542, 2431)), 2, 6, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0353 : BasePool := (.leaf ⟨((-7105, 1798, -986),
    (-290, 2639, 6902), (2030, 6670, -2465)), 4, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0354 : BasePool := (.node gPool3p60_pool60Part0352
    gPool3p60_pool60Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0355 : BasePool := (.node gPool3p60_pool60Part0351
    gPool3p60_pool60Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0356 : BasePool := (.leaf ⟨((2975, 6230,
    -2650), (-986, -2465, -6902), (-6698, 3130, -161)), 1, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0357 : BasePool := (.leaf ⟨((3505, 5710,
    3130), (5510, -4495, 2030), (3470, 1370, -6385)), 1, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0358 : BasePool := (.node gPool3p60_pool60Part0356
    gPool3p60_pool60Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0359 : BasePool := (.leaf ⟨((5665, -4370,
    -1870), (-4730, -4895, -2890), (470, 3410, -6545)), 2, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0360 : BasePool := (.leaf ⟨((-2815, 3670,
    5770), (6530, 3295, 1090), (-2030, 5510, -4495)), 4, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0361 : BasePool := (.node gPool3p60_pool60Part0359
    gPool3p60_pool60Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0362 : BasePool := (.node gPool3p60_pool60Part0358
    gPool3p60_pool60Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0363 : BasePool := (.node gPool3p60_pool60Part0355
    gPool3p60_pool60Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0364 : BasePool := (.leaf ⟨((-2805, -5580, 3960), (-6732,
    1485, -2676), (1224, -4620, -5643)), 0, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0365 : BasePool := (.leaf ⟨((-4437, -5700, 1584), (-5916,
    4275, -1188), (0, -1980, -7125)), 0, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0366 : BasePool := (.node gPool3p60_pool60Part0364
    gPool3p60_pool60Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0367 : BasePool := (.leaf ⟨((6645, -3060, -1080), (-2700,
    -6579, 2028), (-1800, -1428, -7029)), 0, 5, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0368 : BasePool := (.leaf ⟨((-5355, 4500, 2400), (3060,
    5619, -3708), (-4080, -1692, -5931)), 0, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0369 : BasePool := (.node gPool3p60_pool60Part0367
    gPool3p60_pool60Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0370 : BasePool := (.node gPool3p60_pool60Part0366
    gPool3p60_pool60Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0371 : BasePool := (.leaf ⟨((2975, -5950, 3230), (-1270,
    2975, 6650), (-6650, -3230, 175)),
    1, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0372 : BasePool := (.leaf ⟨((-2465, -6230, -3130), (4930,
    -3905, 3890), (-4930, -790, 5455)), 2, 0,
    17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0373 : BasePool := (.node gPool3p60_pool60Part0371
    gPool3p60_pool60Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0374 : BasePool := (.leaf ⟨((2133, 7044, -720), (6180,
    -1485, 3780), (3456, -1692, -6315)), 0,
    1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0375 : BasePool := (.leaf ⟨((-3915, 6120, -1380), (-2088,
    -2805, -6516), (-5916, -3060, 3213)), 0, 3,
    3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0376 : BasePool := (.node gPool3p60_pool60Part0374
    gPool3p60_pool60Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0377 : BasePool := (.node gPool3p60_pool60Part0373
    gPool3p60_pool60Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0378 : BasePool := (.node gPool3p60_pool60Part0370
    gPool3p60_pool60Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0379 : BasePool := (.node gPool3p60_pool60Part0363
    gPool3p60_pool60Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0380 : BasePool := (.node gPool3p60_pool60Part0348
    gPool3p60_pool60Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0381 : BasePool := (.node gPool3p60_pool60Part0317
    gPool3p60_pool60Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0382 : BasePool := (.leaf ⟨((6453, -3240, 1596), (-3096,
    -6645, -972), (1860, 180, -7155)), 0, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0383 : BasePool := (.leaf ⟨((-7265, -1370, -170), (-1286,
    6385,
    3502), (-502, 3470, -6511)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0384 : BasePool := (.node gPool3p60_pool60Part0382
    gPool3p60_pool60Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0385 : BasePool := (.leaf ⟨((-5215, 3230, 4130), (2974,
    -2975,
    6082), (4318, 5950, 799)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0386 : BasePool := (.leaf ⟨((-4145, 4270, 4390), (-274,
    -5425, 5018),
    (6118, 2650, 3199)), 1, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0387 : BasePool := (.node gPool3p60_pool60Part0385
    gPool3p60_pool60Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0388 : BasePool := (.node gPool3p60_pool60Part0384
    gPool3p60_pool60Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0389 : BasePool := (.leaf ⟨((2465, 6230, -3130), (986,
    2975,
    6698), (6902, -2650, 161)), 1, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0390 : BasePool := (.leaf ⟨((3313, -5630, 3466), (-6050,
    -4145, -950),
    (2666, -2410, -6463)), 1, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0391 : BasePool := (.node gPool3p60_pool60Part0389
    gPool3p60_pool60Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0392 : BasePool := (.leaf ⟨((1855, -6650, 2650), (4570,
    -1007,
    -5726), (5510, 3074, 3857)), 1, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0393 : BasePool := (.leaf ⟨((3425, -6298, 1814), (-6550,
    -3361, 698),
    (230, -1930, -7135)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0394 : BasePool := (.node gPool3p60_pool60Part0392
    gPool3p60_pool60Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0395 : BasePool := (.node gPool3p60_pool60Part0391
    gPool3p60_pool60Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0396 : BasePool := (.node gPool3p60_pool60Part0388
    gPool3p60_pool60Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0397 : BasePool := (.leaf ⟨((-4097, 4654, -4030),
    (5746, 1153, -4510), (-2210, -5630, -4255)), 2, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0398 : BasePool := (.leaf ⟨((-1055, 6070, -4090),
    (7286, 1265, -2), (698, -4030, -6161)), 2, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0399 : BasePool := (.node gPool3p60_pool60Part0397
    gPool3p60_pool60Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0400 : BasePool := (.leaf ⟨((-3631, 6110, -2042),
    (-2158, 1055, 6994), (6070, 4030, 1265)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0401 : BasePool := (.leaf ⟨((-7009, -2290, 562), (638,
    -145, 7366), (-2270, 7030, 335)), 2, 3, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0402 : BasePool := (.node gPool3p60_pool60Part0400
    gPool3p60_pool60Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0403 : BasePool := (.node gPool3p60_pool60Part0399
    gPool3p60_pool60Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0404 : BasePool := (.leaf ⟨((-2095, 5774,
    -4118), (-6670, -145, 3190), (2410, 4618, 5249)), 2, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0405 : BasePool := (.leaf ⟨((1105, -6902, 2414),
    (-3590, -2639, -5902), (6370, -290, -3745)), 2, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0406 : BasePool := (.node gPool3p60_pool60Part0404
    gPool3p60_pool60Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0407 : BasePool := (.leaf ⟨((1825, 4250,
    5770), (-5942, -2431, 3670), (4006, -5542, 2815)), 3, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0408 : BasePool := (.leaf ⟨((2111, 3430, -6202),
    (-6902, 2465, -986), (1610, 6070, 3905)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0409 : BasePool := (.node gPool3p60_pool60Part0407
    gPool3p60_pool60Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0410 : BasePool := (.node gPool3p60_pool60Part0406
    gPool3p60_pool60Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0411 : BasePool := (.node gPool3p60_pool60Part0403
    gPool3p60_pool60Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0412 : BasePool := (.node gPool3p60_pool60Part0396
    gPool3p60_pool60Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0413 : BasePool := (.leaf ⟨((-607, -7226, 1450), (26,
    -1457,
    -7250), (7370, -590, 145)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0414 : BasePool := (.leaf ⟨((-1217,
    -7006, 2030), (7294, -1183, 290), (50, 2050, 7105)), 4, 1, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0415 : BasePool := (.node gPool3p60_pool60Part0413
    gPool3p60_pool60Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0416 : BasePool := (.leaf ⟨((-145,
    -4250, -6050), (3190, 5423, -3886), (6670, -2686, 1727)), 4, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0417 : BasePool := (.leaf ⟨((895, 4922,
    -5446), (5110, 3521, 4022), (5270, -4250, -2975)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0418 : BasePool := (.node gPool3p60_pool60Part0416
    gPool3p60_pool60Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0419 : BasePool := (.node gPool3p60_pool60Part0415
    gPool3p60_pool60Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0420 : BasePool := (.leaf ⟨((-2465, 5678, 4046), (2030,
    -3521, 6178), (6670, 3170, -385)), 4, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0421 : BasePool := (.leaf ⟨((2595, 6120, 3240), (-6840,
    2805, 180), (-1080, -3060, 6645)), 0, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0422 : BasePool := (.node gPool3p60_pool60Part0420
    gPool3p60_pool60Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0423 : BasePool := (.leaf ⟨((5133, -5220, -1044), (-2844,
    -3915, 5592), (-4500, -3480, -4725)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0424 : BasePool := (.leaf ⟨((-3647, 5950, 2446), (-5230,
    -1105, -5110), (-3746, -4250, 4753)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0425 : BasePool := (.node gPool3p60_pool60Part0423
    gPool3p60_pool60Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0426 : BasePool := (.node gPool3p60_pool60Part0422
    gPool3p60_pool60Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0427 : BasePool := (.node gPool3p60_pool60Part0419
    gPool3p60_pool60Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0428 : BasePool := (.leaf ⟨((5105, 3170, 4310), (-2834,
    6655, -1538), (-4538, -590, 5809)), 1, 3,
    7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0429 : BasePool := (.leaf ⟨((145, 1450, -7250), (-230,
    -7247, -1454), (-7390, 254, -97)), 1, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0430 : BasePool := (.node gPool3p60_pool60Part0428
    gPool3p60_pool60Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0431 : BasePool := (.leaf ⟨((-4495, -406, -5858), (2330,
    -6895, -1310), (-5390, -2642, 4319)), 2, 5, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0432 : BasePool := (.leaf ⟨((-2575, -5230, 4550), (6550,
    -3425, -230), (2270, 3950, 5825)), 1, 0, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0433 : BasePool := (.node gPool3p60_pool60Part0431
    gPool3p60_pool60Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0434 : BasePool := (.node gPool3p60_pool60Part0430
    gPool3p60_pool60Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0435 : BasePool := (.leaf ⟨((-2575, 5230, -4550), (-6550,
    -3425, -230), (-2270, 3950, 5825)), 4, 0,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0436 : BasePool := (.leaf ⟨((-2805, 180, -6840), (3060,
    -6579, -1428), (-6120, -3372, 2421)), 0, 6, 17,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0437 : BasePool := (.node gPool3p60_pool60Part0435
    gPool3p60_pool60Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0438 : BasePool := (.leaf ⟨((-527, 6970, -2414), (2570,
    -2095, -6610), (-6914, -1310, -2273)), 1, 3,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0439 : BasePool := (.leaf ⟨((385, -3170, 6670), (-5614,
    -4465, -1798), (4798, -4970, -2639)), 1, 3, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0440 : BasePool := (.node gPool3p60_pool60Part0438
    gPool3p60_pool60Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0441 : BasePool := (.node gPool3p60_pool60Part0437
    gPool3p60_pool60Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0442 : BasePool := (.node gPool3p60_pool60Part0434
    gPool3p60_pool60Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0443 : BasePool := (.node gPool3p60_pool60Part0427
    gPool3p60_pool60Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0444 : BasePool := (.node gPool3p60_pool60Part0412
    gPool3p60_pool60Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0445 : BasePool := (.leaf ⟨((-2815, 2030, -6530), (-526,
    -7105,
    -1982), (-6818, -290, 2849)), 2, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0446 : BasePool := (.leaf ⟨((-2273, -6610, -2414),
    (-1310,
    -2095,
    6970), (-6914, 2570, -527)), 3, 2, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0447 : BasePool := (.node gPool3p60_pool60Part0445
    gPool3p60_pool60Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0448 : BasePool := (.leaf ⟨((6699, -2160, -2268), (0,
    5355,
    -5100), (3132, 4620, 4851)), 0, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0449 : BasePool := (.leaf ⟨((-65, 6530, -3470), (6970,
    -1105, -2210),
    (-2470, -3290, -6145)), 3, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0450 : BasePool := (.node gPool3p60_pool60Part0448
    gPool3p60_pool60Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0451 : BasePool := (.node gPool3p60_pool60Part0447
    gPool3p60_pool60Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0452 : BasePool := (.leaf ⟨((3213, -5100, 4284), (84,
    -4725, -5688), (6660, 2520, -1995)), 0, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0453 : BasePool := (.leaf ⟨((4275, 5916, 1188), (5700,
    -4437,
    1584), (1980, 0, -7125)), 0, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0454 : BasePool := (.node gPool3p60_pool60Part0452
    gPool3p60_pool60Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0455 : BasePool := (.leaf ⟨((-4655, 3430, -4610), (3674,
    -2785,
    -5782), (-4418, -5930, 49)), 1, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0456 : BasePool := (.leaf ⟨((4895, -2890, 4730), (-1450,
    5423, 4814),
    (-5350, -4114, 3023)), 1, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0457 : BasePool := (.node gPool3p60_pool60Part0455
    gPool3p60_pool60Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0458 : BasePool := (.node gPool3p60_pool60Part0454
    gPool3p60_pool60Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0459 : BasePool := (.node gPool3p60_pool60Part0451
    gPool3p60_pool60Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0460 : BasePool := (.leaf ⟨((4063, -5950, -1666),
    (4270, 4145, -4390), (4466, 1450, 5713)), 4, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0461 : BasePool := (.leaf ⟨((-5777, -4510, 986), (-3890,
    3905, -4930), (2486, -4370, -5423)), 4, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0462 : BasePool := (.node gPool3p60_pool60Part0460
    gPool3p60_pool60Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0463 : BasePool := (.leaf ⟨((-4437, 5700, -1584),
    (5916, 4275, -1188), (0, -1980, -7125)), 0, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0464 : BasePool := (.leaf ⟨((4433, -1210, -5794), (-3590,
    -6305, -1430), (-4706, 3670, -4367)), 1, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0465 : BasePool := (.node gPool3p60_pool60Part0463
    gPool3p60_pool60Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0466 : BasePool := (.node gPool3p60_pool60Part0462
    gPool3p60_pool60Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0467 : BasePool := (.leaf ⟨((-3425, -230,
    6550), (-1814, 7135, -698), (-6298, -1930, -3361)), 1, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0468 : BasePool := (.leaf ⟨((2465, -6670,
    2030), (5474, 3185, 3818), (-4318, 230, 5999)), 1, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0469 : BasePool := (.node gPool3p60_pool60Part0467
    gPool3p60_pool60Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0470 : BasePool := (.leaf ⟨((-97, -7390,
    -254), (7250, -145, 1450), (-1454, -230, 7247)), 2, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0471 : BasePool := (.leaf ⟨((671, -3850, -6278),
    (-7322, -1025, -154), (-790, 6230, -3905)), 2, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0472 : BasePool := (.node gPool3p60_pool60Part0470
    gPool3p60_pool60Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0473 : BasePool := (.node gPool3p60_pool60Part0469
    gPool3p60_pool60Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0474 : BasePool := (.node gPool3p60_pool60Part0466
    gPool3p60_pool60Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0475 : BasePool := (.node gPool3p60_pool60Part0459
    gPool3p60_pool60Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0476 : BasePool := (.leaf ⟨((1035, 6888, 2484), (7320,
    -1035, -180), (180, 2484, -6963)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0477 : BasePool := (.leaf ⟨((-65, -6970, -2470), (-6530,
    -1105, 3290), (-3470, 2210, -6145)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0478 : BasePool := (.node gPool3p60_pool60Part0476
    gPool3p60_pool60Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0479 : BasePool := (.leaf ⟨((2785, 4522, 5146), (-3430,
    5729, -3178), (-5930, -1190, 4255)), 1, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0480 : BasePool := (.leaf ⟨((2465, 2798, 6386), (-4930,
    5489, -502), (-4930, -4090, 3695)), 1, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0481 : BasePool := (.node gPool3p60_pool60Part0479
    gPool3p60_pool60Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0482 : BasePool := (.node gPool3p60_pool60Part0478
    gPool3p60_pool60Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0483 : BasePool := (.leaf ⟨((-4255, 5458, -2606), (-2210,
    -4369, -5542), (-5630, -2410, 4145)), 4, 5, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0484 : BasePool := (.leaf ⟨((2465, -2798, -6386), (4930,
    5489, -502), (4930, -4090, 3695)), 4, 6, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0485 : BasePool := (.node gPool3p60_pool60Part0483
    gPool3p60_pool60Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0486 : BasePool := (.leaf ⟨((145, 4250, 6050), (-5510,
    4097,
    -2746), (-4930, -4454, 3247)), 4, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0487 : BasePool := (.leaf ⟨((-405, -6048, -4236), (6480,
    -2325, 2700), (-3540, -3564, 5427)), 0, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0488 : BasePool := (.node gPool3p60_pool60Part0486
    gPool3p60_pool60Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0489 : BasePool := (.node gPool3p60_pool60Part0485
    gPool3p60_pool60Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0490 : BasePool := (.node gPool3p60_pool60Part0482
    gPool3p60_pool60Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0491 : BasePool := (.leaf ⟨((-7105, -986, 1798), (2030,
    -2465, 6670), (-290, 6902, 2639)),
    4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0492 : BasePool := (.leaf ⟨((145, 6050, 4250), (-4930,
    3247,
    -4454), (-5510, -2746, 4097)), 4, 5, 1,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0493 : BasePool := (.node gPool3p60_pool60Part0491
    gPool3p60_pool60Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0494 : BasePool := (.leaf ⟨((527, -7310, 986), (2414,
    1105,
    6902), (-6970, -170, 2465)), 3, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0495 : BasePool := (.leaf ⟨((-2015, 6970, -1430), (-6370,
    -1105, 3590), (3170, 2210, 6305)), 1, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0496 : BasePool := (.node gPool3p60_pool60Part0494
    gPool3p60_pool60Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0497 : BasePool := (.node gPool3p60_pool60Part0493
    gPool3p60_pool60Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0498 : BasePool := (.leaf ⟨((-5643, -2676, 3960), (-4620,
    1485, -5580), (1224, -6732, -2805)), 0,
    4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0499 : BasePool := (.leaf ⟨((2133, -7044, 720), (-6180,
    -1485, 3780), (-3456, -1692, -6315)), 0, 4,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0500 : BasePool := (.node gPool3p60_pool60Part0498
    gPool3p60_pool60Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0501 : BasePool := (.leaf ⟨((435, -1044, 7308), (180,
    -7317,
    -1056), (7380, 240, -405)), 0, 5,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0502 : BasePool := (.leaf ⟨((-3915, 4296, -4572), (-3480,
    2997, 5796), (5220, 5220, 435)), 0, 5, 11,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0503 : BasePool := (.node gPool3p60_pool60Part0501
    gPool3p60_pool60Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0504 : BasePool := (.node gPool3p60_pool60Part0500
    gPool3p60_pool60Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0505 : BasePool := (.node gPool3p60_pool60Part0497
    gPool3p60_pool60Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0506 : BasePool := (.node gPool3p60_pool60Part0490
    gPool3p60_pool60Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0507 : BasePool := (.node gPool3p60_pool60Part0475
    gPool3p60_pool60Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0508 : BasePool := (.node gPool3p60_pool60Part0444
    gPool3p60_pool60Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0509 : BasePool := (.node gPool3p60_pool60Part0381
    gPool3p60_pool60Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p60_pool60Part0510 : BasePool := (.node gPool3p60_pool60Part0254
    gPool3p60_pool60Part0509)

/-- Generated certificate root. -/
noncomputable def pool60 : BasePool := gPool3p60_pool60Part0510

theorem pool60_ok : poolValid 17 29 dirs17 dirs29 pool60 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
