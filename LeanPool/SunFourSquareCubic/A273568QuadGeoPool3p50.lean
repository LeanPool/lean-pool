/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p50 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool50` for the quad geo pool3p50 case. -/
noncomputable abbrev gPool3p50_pool50_part_0000 : BasePool := (.leaf ⟨((6669, -1980, -2508), (1980,
    -1995, 6840), (-2508, -6840, -1269)), 0, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0001 : BasePool := (.leaf ⟨((-1293, 4500, -5724), (5076,
    4725,
    2568), (5220, -3480, -3915)), 0, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0002 : BasePool := (.node gPool3p50_pool50_part_0000
    gPool3p50_pool50_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0003 : BasePool := (.leaf ⟨((-765, -4080, -6120), (-6672,
    -2205, 2304), (-3096, 5760, -3453)), 0, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0004 : BasePool := (.leaf ⟨((-5397, -4500, 2304), (5004,
    -4275,
    3372), (-720, 4020, 6165)), 0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0005 : BasePool := (.node gPool3p50_pool50_part_0003
    gPool3p50_pool50_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0006 : BasePool := (.node gPool3p50_pool50_part_0002
    gPool3p50_pool50_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0007 : BasePool := (.leaf ⟨((1485, 3780, -6180), (1692,
    -6315, -3456), (-7044, -720, -2133)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0008 : BasePool := (.leaf ⟨((-4437, -5220, -2784),
    (-4284,
    435, 6012), (-4080, 5220, -3285)), 0, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0009 : BasePool := (.node gPool3p50_pool50_part_0007
    gPool3p50_pool50_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0010 : BasePool := (.leaf ⟨((-5931, -1692, 4080),
    (-3708, 5619, -3060), (-2400, -4500, -5355)), 0, 4, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0011 : BasePool := (.leaf ⟨((5517, -3156, -3780),
    (-4020, -6165, -720), (-2844, 2592, -6315)), 0, 4, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0012 : BasePool := (.node gPool3p50_pool50_part_0010
    gPool3p50_pool50_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0013 : BasePool := (.node gPool3p50_pool50_part_0009
    gPool3p50_pool50_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0014 : BasePool := (.node gPool3p50_pool50_part_0006
    gPool3p50_pool50_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0015 : BasePool := (.leaf ⟨((-4437, -2784, -5220), (4080,
    3285, -5220), (4284, -6012, -435)), 0, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0016 : BasePool := (.leaf ⟨((-6477, -3564, -180), (3060,
    -5355, -4080), (1836, -3648, 6165)), 0, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0017 : BasePool := (.node gPool3p50_pool50_part_0015
    gPool3p50_pool50_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0018 : BasePool := (.leaf ⟨((-6385, -670, -3670), (-70,
    7295, -1210), (3730, -1010, -6305)), 1, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0019 : BasePool := (.leaf ⟨((5455, 4930, -790), (3130,
    -2465, 6230), (3890, -4930, -3905)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0020 : BasePool := (.node gPool3p50_pool50_part_0018
    gPool3p50_pool50_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0021 : BasePool := (.node gPool3p50_pool50_part_0017
    gPool3p50_pool50_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0022 : BasePool := (.leaf ⟨((6305, 2210, -3170), (3590,
    -1105, 6370), (1430, -6970, -2015)), 2, 0, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0023 : BasePool := (.leaf ⟨((-6655, -2290, -2270),
    (-2890,
    6545, 1870), (1430, 2570, -6785)), 2, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0024 : BasePool := (.node gPool3p50_pool50_part_0022
    gPool3p50_pool50_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0025 : BasePool := (.leaf ⟨((-1105, -6550, 3250), (5950,
    1105, 4250), (-4250, 3250, 5105)), 2, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0026 : BasePool := (.leaf ⟨((6335, -1670, -3430), (-2030,
    -7105, -290), (-3230, 1190, -6545)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0027 : BasePool := (.node gPool3p50_pool50_part_0025
    gPool3p50_pool50_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0028 : BasePool := (.node gPool3p50_pool50_part_0024
    gPool3p50_pool50_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0029 : BasePool := (.node gPool3p50_pool50_part_0021
    gPool3p50_pool50_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0030 : BasePool := (.node gPool3p50_pool50_part_0014
    gPool3p50_pool50_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0031 : BasePool := (.leaf ⟨((-2781, 5592, -3960), (-408,
    4131, 6120), (6840, 2520,
    -1245)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0032 : BasePool := (.leaf ⟨((7029, -2028, -1080), (1428,
    6579, -3060), (1800, 2700, 6645)),
    0, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0033 : BasePool := (.node gPool3p50_pool50_part_0031
    gPool3p50_pool50_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0034 : BasePool := (.leaf ⟨((-2781, -3960, -5592),
    (-6840,
    1245, 2520), (-408, 6120,
    -4131)), 0, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0035 : BasePool := (.leaf ⟨((3789, 5748, 2700), (-6348,
    3339, 1800), (180, -3240, 6645)),
    0, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0036 : BasePool := (.node gPool3p50_pool50_part_0034
    gPool3p50_pool50_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0037 : BasePool := (.node gPool3p50_pool50_part_0033
    gPool3p50_pool50_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0038 : BasePool := (.leaf ⟨((-4913, 1666, -5270), (434,
    -6913, -2590), (-5510,
    -2030, 4495)), 1, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0039 : BasePool := (.leaf ⟨((7217, -994, -1270), (-706,
    -7183, 1610), (-1450, -1450,
    -7105)), 1, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0040 : BasePool := (.node gPool3p50_pool50_part_0038
    gPool3p50_pool50_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0041 : BasePool := (.leaf ⟨((3487, -5234, -3890), (-2434,
    -5137, 4730), (-6050,
    -950, -4145)), 1, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0042 : BasePool := (.leaf ⟨((5825, 4550, 230), (4522,
    -5729,
    -1190), (-554, 1078,
    -7295)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0043 : BasePool := (.node gPool3p50_pool50_part_0041
    gPool3p50_pool50_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0044 : BasePool := (.node gPool3p50_pool50_part_0040
    gPool3p50_pool50_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0045 : BasePool := (.node gPool3p50_pool50_part_0037
    gPool3p50_pool50_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0046 : BasePool := (.leaf ⟨((4831, -1442, 5410), (-4690,
    -4945,
    2870), (3058, -5306, -4145)), 1, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0047 : BasePool := (.leaf ⟨((-4913, -5270, 1666), (5510,
    -4495,
    2030), (-434, 2590, 6913)), 1, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0048 : BasePool := (.node gPool3p50_pool50_part_0046
    gPool3p50_pool50_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0049 : BasePool := (.leaf ⟨((3073, 3430, -5786), (6250,
    895,
    3850), (2486, -6490, -2527)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0050 : BasePool := (.leaf ⟨((5825, 230, 4550), (554,
    7295,
    -1078),
    (-4522, 1190, 5729)), 1, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0051 : BasePool := (.node gPool3p50_pool50_part_0049
    gPool3p50_pool50_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0052 : BasePool := (.node gPool3p50_pool50_part_0048
    gPool3p50_pool50_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0053 : BasePool := (.leaf ⟨((-6815, -2030, -2030), (1666,
    -7055, 1462), (-2338, 890, 6959)), 1, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0054 : BasePool := (.leaf ⟨((4463, -3850, 4466), (3850,
    6145,
    1450), (-4466, 1450, 5713)), 1, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0055 : BasePool := (.node gPool3p50_pool50_part_0053
    gPool3p50_pool50_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0056 : BasePool := (.leaf ⟨((2975, 4250, 5270), (-6758,
    1519,
    2590), (406, -5858, 4495)), 1, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0057 : BasePool := (.leaf ⟨((2353, 6946, -950), (754,
    -1247,
    -7250),
    (-6970, 2210, -1105)), 1, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0058 : BasePool := (.node gPool3p50_pool50_part_0056
    gPool3p50_pool50_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0059 : BasePool := (.node gPool3p50_pool50_part_0055
    gPool3p50_pool50_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0060 : BasePool := (.node gPool3p50_pool50_part_0052
    gPool3p50_pool50_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0061 : BasePool := (.node gPool3p50_pool50_part_0045
    gPool3p50_pool50_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0062 : BasePool := (.node gPool3p50_pool50_part_0030
    gPool3p50_pool50_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0063 : BasePool := (.leaf ⟨((4463,
    4466, -3850), (-4466, 5713, 1450), (3850, 1450, 6145)), 1, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0064 : BasePool := (.leaf ⟨((-6271, -1822,
    3470), (-3890, 2095, -5930), (478, -6854, -2735)), 1, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0065 : BasePool := (.node gPool3p50_pool50_part_0063
    gPool3p50_pool50_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0066 : BasePool := (.leaf ⟨((-6463,
    1766, 3130), (166, -6287, 3890), (3590, 3470, 5455)), 2, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0067 : BasePool := (.leaf ⟨((769, 3142,
    6650), (1190, 6545, -3230), (-7258, 1406, 175)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0068 : BasePool := (.node gPool3p50_pool50_part_0066
    gPool3p50_pool50_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0069 : BasePool := (.node gPool3p50_pool50_part_0065
    gPool3p50_pool50_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0070 : BasePool := (.leaf ⟨((3425,
    3950, 5230), (-5378, -1679, 4790), (3746, -6022, 2095)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0071 : BasePool := (.leaf ⟨((1105, -2210,
    -6970), (-7198, 911, -1430), (1286, 6998, -2015)), 2, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0072 : BasePool := (.node gPool3p50_pool50_part_0070
    gPool3p50_pool50_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0073 : BasePool := (.leaf ⟨((-5711,
    2290, -4102), (-2002, 4655, 5386), (4250, 5270, -2975)), 2, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0074 : BasePool := (.leaf ⟨((-4913, -5270,
    -1666), (5510, -4495, -2030), (434, -2590, 6913)), 2, 3, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0075 : BasePool := (.node gPool3p50_pool50_part_0073
    gPool3p50_pool50_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0076 : BasePool := (.node gPool3p50_pool50_part_0072
    gPool3p50_pool50_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0077 : BasePool := (.node gPool3p50_pool50_part_0069
    gPool3p50_pool50_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0078 : BasePool := (.leaf ⟨((6991, 2350, -538), (-62,
    1825,
    7166), (2410, -6770, 1745)), 2, 3, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0079 : BasePool := (.leaf ⟨((5551, -3170, -3718), (4718,
    2015, 5326), (-1270, -6370, 3535)), 2, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0080 : BasePool := (.node gPool3p50_pool50_part_0078
    gPool3p50_pool50_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0081 : BasePool := (.leaf ⟨((-4193, 5974, 1190), (6026,
    3857, 1870), (890, 2030, -7055)), 2, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0082 : BasePool := (.leaf ⟨((6433, 2806, 2330), (-2506,
    6833, -1310), (-2650, 350, 6895)), 2, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0083 : BasePool := (.node gPool3p50_pool50_part_0081
    gPool3p50_pool50_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0084 : BasePool := (.node gPool3p50_pool50_part_0080
    gPool3p50_pool50_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0085 : BasePool := (.leaf ⟨((4831, -4690, 3058), (-1442,
    -4945, -5306), (5410, 2870, -4145)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0086 : BasePool := (.leaf ⟨((-2975, 5270, -4250), (-6374,
    -3745, -182), (-2282, 3590, 6049)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0087 : BasePool := (.node gPool3p50_pool50_part_0085
    gPool3p50_pool50_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0088 : BasePool := (.leaf ⟨((-6463, 3130, 1766), (-3590,
    -5455, -3470), (-166, -3890, 6287)), 3, 2, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0089 : BasePool := (.leaf ⟨((1105, -6970, -2210), (-1286,
    2015, -6998), (7198, 1430, -911)), 3, 2, 9,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0090 : BasePool := (.node gPool3p50_pool50_part_0088
    gPool3p50_pool50_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0091 : BasePool := (.node gPool3p50_pool50_part_0087
    gPool3p50_pool50_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0092 : BasePool := (.node gPool3p50_pool50_part_0084
    gPool3p50_pool50_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0093 : BasePool := (.node gPool3p50_pool50_part_0077
    gPool3p50_pool50_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0094 : BasePool := (.leaf ⟨((-6463, 2410, 2666), (-950,
    4145, -6050),
    (-3466, -5630, -3313)), 3, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0095 : BasePool := (.leaf ⟨((-4193, 1190, 5974), (890,
    -7055, 2030), (6026,
    1870, 3857)), 3, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0096 : BasePool := (.node gPool3p50_pool50_part_0094
    gPool3p50_pool50_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0097 : BasePool := (.leaf ⟨((5665, -1870, -4370), (-4066,
    1615, -5962), (2462,
    6970, 209)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0098 : BasePool := (.leaf ⟨((6433, 2330, 2806), (-2650,
    6895, 350), (-2506, -1310,
    6833)), 3, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0099 : BasePool := (.node gPool3p50_pool50_part_0097
    gPool3p50_pool50_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0100 : BasePool := (.node gPool3p50_pool50_part_0096
    gPool3p50_pool50_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0101 : BasePool := (.leaf ⟨((-5711, -4102, 2290), (-4250,
    2975, -5270),
    (2002, -5386, -4655)), 3, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0102 : BasePool := (.leaf ⟨((-4031, 5858, -2030), (5950,
    2975, -3230),
    (-1742, -3394, -6335)), 3, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0103 : BasePool := (.node gPool3p50_pool50_part_0101
    gPool3p50_pool50_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0104 : BasePool := (.leaf ⟨((-4913, -1666, -5270), (-434,
    -6913,
    2590), (-5510, 2030, 4495)), 3, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0105 : BasePool := (.leaf ⟨((-5983, 3694, -2290), (-4306,
    -5567,
    2270), (-590, 3170, 6655)), 3, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0106 : BasePool := (.node gPool3p50_pool50_part_0104
    gPool3p50_pool50_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0107 : BasePool := (.node gPool3p50_pool50_part_0103
    gPool3p50_pool50_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0108 : BasePool := (.node gPool3p50_pool50_part_0100
    gPool3p50_pool50_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0109 : BasePool := (.leaf ⟨((-2575, 6550,
    2270), (-6778, -1871, -2290), (-1454, -2878, 6655)), 3, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0110 : BasePool := (.leaf ⟨((3887, 5434,
    3170), (-5066, 4913, -2210), (-3730, -1010, 6305)), 3, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0111 : BasePool := (.node gPool3p50_pool50_part_0109
    gPool3p50_pool50_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0112 : BasePool := (.leaf ⟨((5087,
    3634, 3950), (3634, -6337, 1150), (3950, 1150, -6145)), 3, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0113 : BasePool := (.leaf ⟨((-3233, 4010,
    5306), (-6650, -1855, -2650), (-106, -5930, 4417)), 4, 2, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0114 : BasePool := (.node gPool3p50_pool50_part_0112
    gPool3p50_pool50_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0115 : BasePool := (.node gPool3p50_pool50_part_0111
    gPool3p50_pool50_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0116 : BasePool := (.leaf ⟨((4801, 782, 5570), (-1090,
    -7055, 1930), (5518, -2074, -4465)), 4, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0117 : BasePool := (.leaf ⟨((-1105, -6550, -3250), (5950,
    1105, -4250), (4250, -3250, 5105)), 1, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0118 : BasePool := (.node gPool3p50_pool50_part_0116
    gPool3p50_pool50_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0119 : BasePool := (.leaf ⟨((-3453, 2304, -6120), (-5760,
    2205, 4080), (3096, 6672, 765)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0120 : BasePool := (.leaf ⟨((-3339, -6348, 1800), (5748,
    -3789, -2700), (3240, 180, 6645)), 0, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0121 : BasePool := (.node gPool3p50_pool50_part_0119
    gPool3p50_pool50_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0122 : BasePool := (.node gPool3p50_pool50_part_0118
    gPool3p50_pool50_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0123 : BasePool := (.node gPool3p50_pool50_part_0115
    gPool3p50_pool50_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0124 : BasePool := (.node gPool3p50_pool50_part_0108
    gPool3p50_pool50_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0125 : BasePool := (.node gPool3p50_pool50_part_0093
    gPool3p50_pool50_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0126 : BasePool := (.node gPool3p50_pool50_part_0062
    gPool3p50_pool50_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0127 : BasePool := (.leaf ⟨((1793, -4970, -5174), (-70,
    -5345, 5110), (-7174,
    -1190, -1343)), 4, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0128 : BasePool := (.leaf ⟨((1793, -5174, -4970), (7174,
    1343, 1190), (70, -5110,
    5345)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0129 : BasePool := (.node gPool3p50_pool50_part_0127
    gPool3p50_pool50_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0130 : BasePool := (.leaf ⟨((799, -7282, 1010), (-7310,
    -895, -670), (782, -926,
    -7295)), 4, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0131 : BasePool := (.leaf ⟨((6315, -3780, 720), (3780,
    5835,
    -2520), (720, 2520, 6915)),
    0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0132 : BasePool := (.node gPool3p50_pool50_part_0130
    gPool3p50_pool50_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0133 : BasePool := (.node gPool3p50_pool50_part_0129
    gPool3p50_pool50_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0134 : BasePool := (.leaf ⟨((2975, -5270, 4250), (-2822,
    -5185, -4454), (6154, 170,
    -4097)), 3, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0135 : BasePool := (.leaf ⟨((-5105, 4990, 1930), (4310,
    2255, 5570), (3170, 4970, -4465)),
    1, 0, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0136 : BasePool := (.node gPool3p50_pool50_part_0134
    gPool3p50_pool50_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0137 : BasePool := (.leaf ⟨((4437, -5916, 0), (-5700,
    -4275,
    -1980), (1584, 1188, -7125)),
    0, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0138 : BasePool := (.leaf ⟨((3505, -5510, -3470), (-5710,
    -4495, 1370), (-3130, 2030, -6385)), 1, 0,
    8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0139 : BasePool := (.node gPool3p50_pool50_part_0137
    gPool3p50_pool50_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0140 : BasePool := (.node gPool3p50_pool50_part_0136
    gPool3p50_pool50_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0141 : BasePool := (.node gPool3p50_pool50_part_0133
    gPool3p50_pool50_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0142 : BasePool := (.leaf ⟨((-6545, -3010, 1670), (1190,
    -5345, -4970), (3230,
    -4130, 5215)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0143 : BasePool := (.leaf ⟨((4063, -5950, -1666), (-1666,
    -2975, 6562), (-5950,
    -3230, -2975)), 4, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0144 : BasePool := (.node gPool3p50_pool50_part_0142
    gPool3p50_pool50_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0145 : BasePool := (.leaf ⟨((6545, 2890, 1870), (-986,
    5423,
    -4930), (-3298,
    4114, 5185)), 4, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0146 : BasePool := (.leaf ⟨((-3425, 6550, -230), (-5230,
    -2575, 4550), (3950, 2270,
    5825)), 1, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0147 : BasePool := (.node gPool3p50_pool50_part_0145
    gPool3p50_pool50_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0148 : BasePool := (.node gPool3p50_pool50_part_0144
    gPool3p50_pool50_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0149 : BasePool := (.leaf ⟨((-4895, 2890, 4730), (-3410,
    -6545, 470),
    (4370, -1870, 5665)), 2, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0150 : BasePool := (.leaf ⟨((5185, -4730, 2330), (1870,
    4705, 5390), (-4930,
    -3190, 4495)), 2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0151 : BasePool := (.node gPool3p50_pool50_part_0149
    gPool3p50_pool50_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0152 : BasePool := (.leaf ⟨((-4895, 4730, 2890), (4370,
    5665, -1870),
    (-3410, 470, -6545)), 3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0153 : BasePool := (.leaf ⟨((-4255, -1610, -5830),
    (-4510,
    -3905, 4370),
    (-4030, 6070, 1265)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0154 : BasePool := (.node gPool3p50_pool50_part_0152
    gPool3p50_pool50_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0155 : BasePool := (.node gPool3p50_pool50_part_0151
    gPool3p50_pool50_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0156 : BasePool := (.node gPool3p50_pool50_part_0148
    gPool3p50_pool50_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0157 : BasePool := (.node gPool3p50_pool50_part_0141
    gPool3p50_pool50_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0158 : BasePool := (.leaf ⟨((5185, 2330,
    -4730), (-4930, 4495, -3190), (1870, 5390, 4705)), 3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0159 : BasePool := (.leaf ⟨((-6699, 0, -3132),
    (-2160, 5355, 4620), (2268, 5100, -4851)), 0, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0160 : BasePool := (.node gPool3p50_pool50_part_0158
    gPool3p50_pool50_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0161 : BasePool := (.leaf ⟨((5235, 180, -5220),
    (-2988, 6165, -2784), (4284, 4080, 4437)), 0, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0162 : BasePool := (.leaf ⟨((-2805, 6120, -3060),
    (-2088, -3915, -5916), (-6516, -1380, 3213)), 0, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0163 : BasePool := (.node gPool3p50_pool50_part_0161
    gPool3p50_pool50_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0164 : BasePool := (.node gPool3p50_pool50_part_0160
    gPool3p50_pool50_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0165 : BasePool := (.leaf ⟨((4725,
    -2520, -5100), (1512, -5835, 4284), (-5484, -3780, -3213)), 0, 3, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0166 : BasePool := (.leaf ⟨((-2805,
    -3060, 6120), (-6516, 3213, -1380), (-2088, -5916, -3915)), 0, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0167 : BasePool := (.node gPool3p50_pool50_part_0165
    gPool3p50_pool50_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0168 : BasePool := (.leaf ⟨((-1265, -4370, 5830), (418,
    -5951, -4370), (7274, -418, 1265)), 1, 1, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0169 : BasePool := (.leaf ⟨((-1265, 5830, -4370), (-7274,
    -1265, 418), (-418, 4370, 5951)), 1, 2, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0170 : BasePool := (.node gPool3p50_pool50_part_0168
    gPool3p50_pool50_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0171 : BasePool := (.node gPool3p50_pool50_part_0167
    gPool3p50_pool50_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0172 : BasePool := (.node gPool3p50_pool50_part_0164
    gPool3p50_pool50_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0173 : BasePool := (.leaf ⟨((2017, 7030, -1094), (-2410,
    1745, 6770), (6694, -1490, 2767)), 1, 2,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0174 : BasePool := (.leaf ⟨((-3775, -3730, 5150), (6334,
    -2735, 2662), (562, 5770, 4591)), 1, 2, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0175 : BasePool := (.node gPool3p50_pool50_part_0173
    gPool3p50_pool50_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0176 : BasePool := (.leaf ⟨((-7153, -154, 1870), (154,
    7297,
    1190), (-1870, 1190, -7055)), 2, 1, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0177 : BasePool := (.leaf ⟨((-6545, -470, 3410), (3434,
    -385, 6538), (-238, 7370, 559)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0178 : BasePool := (.node gPool3p50_pool50_part_0176
    gPool3p50_pool50_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0179 : BasePool := (.node gPool3p50_pool50_part_0175
    gPool3p50_pool50_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0180 : BasePool := (.leaf ⟨((-7153, 1870, -154), (1870,
    7055, -1190), (-154, -1190, -7297)), 3, 2,
    3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0181 : BasePool := (.leaf ⟨((-6545, 3410, -470), (238,
    -559,
    -7370), (-3434, -6538, 385)), 3, 4, 18,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0182 : BasePool := (.node gPool3p50_pool50_part_0180
    gPool3p50_pool50_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0183 : BasePool := (.leaf ⟨((-527, 7286, -1150), (-986,
    1073, 7250), (7310, 670, 895)), 4, 4, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0184 : BasePool := (.leaf ⟨((-1105, -2210, 6970), (170,
    -7055, -2210), (7310, -170, 1105)), 4, 0, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0185 : BasePool := (.node gPool3p50_pool50_part_0183
    gPool3p50_pool50_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0186 : BasePool := (.node gPool3p50_pool50_part_0182
    gPool3p50_pool50_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0187 : BasePool := (.node gPool3p50_pool50_part_0179
    gPool3p50_pool50_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0188 : BasePool := (.node gPool3p50_pool50_part_0172
    gPool3p50_pool50_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0189 : BasePool := (.node gPool3p50_pool50_part_0157
    gPool3p50_pool50_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0190 : BasePool := (.leaf ⟨((-3285, 1380, 6480), (-5220,
    3915,
    -3480), (-4080, -6120, -765)), 0, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0191 : BasePool := (.leaf ⟨((-2465, -4930, -4930), (5474,
    -4607,
    1870), (-4318, -3026, 5185)), 4, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0192 : BasePool := (.node gPool3p50_pool50_part_0190
    gPool3p50_pool50_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0193 : BasePool := (.leaf ⟨((3723, -1260, -6264), (-1836,
    -7155, 348), (-6120, 1380, -3915)), 0, 3, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0194 : BasePool := (.leaf ⟨((-7105, 290, -2030), (-1610,
    3745,
    6170), (1270, 6370, -3535)), 2, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0195 : BasePool := (.node gPool3p50_pool50_part_0193
    gPool3p50_pool50_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0196 : BasePool := (.node gPool3p50_pool50_part_0192
    gPool3p50_pool50_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0197 : BasePool := (.leaf ⟨((-2255, -1870, 6790),
    (-6970, 1615, -1870), (-1010, -6970, -2255)), 3, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0198 : BasePool := (.leaf ⟨((-2763, -6840, -516),
    (3816, -1995, 6012), (-5700, 1980, 4275)), 0, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0199 : BasePool := (.node gPool3p50_pool50_part_0197
    gPool3p50_pool50_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0200 : BasePool := (.leaf ⟨((7125, 0, 1980),
    (-1584, 4437, 5700), (-1188, -5916, 4275)), 0, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0201 : BasePool := (.leaf ⟨((7057, 874, 2030), (-826,
    7343, -290), (-2050, 50, 7105)), 2, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0202 : BasePool := (.node gPool3p50_pool50_part_0200
    gPool3p50_pool50_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0203 : BasePool := (.node gPool3p50_pool50_part_0199
    gPool3p50_pool50_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0204 : BasePool := (.node gPool3p50_pool50_part_0196
    gPool3p50_pool50_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0205 : BasePool := (.leaf ⟨((-1441, -6862,
    2350), (-2350, -1825, -6770), (6862, -2066, -1825)), 2, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0206 : BasePool := (.leaf ⟨((2465, 6670,
    2030), (4046, 385, -6178), (-5678, 3170, -3521)), 3, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0207 : BasePool := (.node gPool3p50_pool50_part_0205
    gPool3p50_pool50_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0208 : BasePool := (.leaf ⟨((1615, 4930,
    -5270), (-2686, 5423, 4250), (6698, 986, 2975)), 1, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0209 : BasePool := (.leaf ⟨((-7105, -2030, 290),
    (-1270, 3535, -6370), (1610, -6170, -3745)), 3, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0210 : BasePool := (.node gPool3p50_pool50_part_0208
    gPool3p50_pool50_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0211 : BasePool := (.node gPool3p50_pool50_part_0207
    gPool3p50_pool50_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0212 : BasePool := (.leaf ⟨((7125,
    1980, 0), (-1188, 4275, -5916), (-1584, 5700, 4437)), 0, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0213 : BasePool := (.leaf ⟨((6699, -3132, 0),
    (3132, 6699, 0), (0, 0, 7395)), 0, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0214 : BasePool := (.node gPool3p50_pool50_part_0212
    gPool3p50_pool50_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0215 : BasePool := (.leaf ⟨((4495, -406, 5858), (2030,
    -6815, -2030), (5510, 2842, -4031)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0216 : BasePool := (.leaf ⟨((-3789, -6348, -180), (-5748,
    3339, 3240), (-2700, 1800, -6645)), 0, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0217 : BasePool := (.node gPool3p50_pool50_part_0215
    gPool3p50_pool50_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0218 : BasePool := (.node gPool3p50_pool50_part_0214
    gPool3p50_pool50_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0219 : BasePool := (.node gPool3p50_pool50_part_0211
    gPool3p50_pool50_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0220 : BasePool := (.node gPool3p50_pool50_part_0204
    gPool3p50_pool50_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0221 : BasePool := (.leaf ⟨((-1855, 5930, 4010), (3730,
    -2735, 5770), (6110, 3470, -2305)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0222 : BasePool := (.leaf ⟨((7055,
    2030, 890), (170, 2465, -6970), (-2210, 6670, 2305)), 1, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0223 : BasePool := (.node gPool3p50_pool50_part_0221
    gPool3p50_pool50_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0224 : BasePool := (.leaf ⟨((2975,
    5950, 3230), (-6230, 1025, 3850), (2650, -4270, 5425)), 3, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0225 : BasePool := (.leaf ⟨((6147, 1104,
    -3960), (4080, -765, 6120), (504, -7272, -1245)), 0, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0226 : BasePool := (.node gPool3p50_pool50_part_0224
    gPool3p50_pool50_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0227 : BasePool := (.node gPool3p50_pool50_part_0223
    gPool3p50_pool50_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0228 : BasePool := (.leaf ⟨((4149, 4668, -3960), (132,
    -4851, -5580), (-6120, 3060, -2805)), 0, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0229 : BasePool := (.leaf ⟨((2805, 6120, -3060), (-6840,
    2421, -1428), (-180, 3372, 6579)), 0, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0230 : BasePool := (.node gPool3p50_pool50_part_0228
    gPool3p50_pool50_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0231 : BasePool := (.leaf ⟨((1035, 5964, 4248), (-4020,
    -3123, 5364), (6120, -3060, 2805)), 0, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0232 : BasePool := (.leaf ⟨((-6785, -2270, 1870), (-1430,
    6655, 2890), (-2570, 2290, -6545)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0233 : BasePool := (.node gPool3p50_pool50_part_0231
    gPool3p50_pool50_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0234 : BasePool := (.node gPool3p50_pool50_part_0230
    gPool3p50_pool50_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0235 : BasePool := (.node gPool3p50_pool50_part_0227
    gPool3p50_pool50_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0236 : BasePool := (.leaf ⟨((5375, 4730, -1850), (2750,
    -4975, -4730), (-4270, 2750, -5375)), 2, 0,
    15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0237 : BasePool := (.leaf ⟨((2975, -5950, -3230), (6230,
    1025, 3850), (-2650, -4270, 5425)), 2, 0, 15,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0238 : BasePool := (.node gPool3p50_pool50_part_0236
    gPool3p50_pool50_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0239 : BasePool := (.leaf ⟨((4975, 2750, -4730), (4730,
    -5375, 1850), (-2750, -4270, -5375)), 3, 0,
    5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0240 : BasePool := (.leaf ⟨((-4465, -3170, 4970), (-1930,
    -5105, -4990), (5570, -4310, 2255)), 3, 0, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0241 : BasePool := (.node gPool3p50_pool50_part_0239
    gPool3p50_pool50_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0242 : BasePool := (.node gPool3p50_pool50_part_0238
    gPool3p50_pool50_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0243 : BasePool := (.leaf ⟨((-4415, -1870, 5630), (170,
    -7055, -2210), (5930, -1190, 4255)),
    4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0244 : BasePool := (.leaf ⟨((-2205, -5760, 4080), (5760,
    -3939, -2448), (4080, 2448, 5661)), 0, 6,
    4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0245 : BasePool := (.node gPool3p50_pool50_part_0243
    gPool3p50_pool50_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0246 : BasePool := (.leaf ⟨((1135, -5570, -4730), (6974,
    2255, -982), (2182, -4310, 5599)), 1, 3,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0247 : BasePool := (.leaf ⟨((3775, 3730, -5150), (1234,
    -6305, -3662), (-6238, 1010, -3841)), 1, 3, 15,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0248 : BasePool := (.node gPool3p50_pool50_part_0246
    gPool3p50_pool50_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0249 : BasePool := (.node gPool3p50_pool50_part_0245
    gPool3p50_pool50_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0250 : BasePool := (.node gPool3p50_pool50_part_0242
    gPool3p50_pool50_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0251 : BasePool := (.node gPool3p50_pool50_part_0235
    gPool3p50_pool50_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0252 : BasePool := (.node gPool3p50_pool50_part_0220
    gPool3p50_pool50_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0253 : BasePool := (.node gPool3p50_pool50_part_0189
    gPool3p50_pool50_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0254 : BasePool := (.node gPool3p50_pool50_part_0126
    gPool3p50_pool50_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0255 : BasePool := (.leaf ⟨((6145, 1150, -3950),
    (1150, 6337, 3634), (3950, -3634, 5087)), 1, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0256 : BasePool := (.leaf ⟨((-4319, -5390, 2642), (5858,
    -4495, 406), (1310, 2330, 6895)), 2, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0257 : BasePool := (.node gPool3p50_pool50_part_0255
    gPool3p50_pool50_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0258 : BasePool := (.leaf ⟨((-2975, -5950, -3230),
    (4558, -4369, 3850), (-5006, -442, 5425)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0259 : BasePool := (.leaf ⟨((-6767, 2606, 1450), (-1406,
    383, -7250), (-2630, -6910, 145)), 3, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0260 : BasePool := (.node gPool3p50_pool50_part_0258
    gPool3p50_pool50_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0261 : BasePool := (.node gPool3p50_pool50_part_0257
    gPool3p50_pool50_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0262 : BasePool := (.leaf ⟨((785, -4730, 5630),
    (6358, 3281, 1870), (-3694, 4642, 4415)), 3, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0263 : BasePool := (.leaf ⟨((-2095, -1310, -6970),
    (-6610, -2273, 2414), (-2570, 6914, -527)), 3, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0264 : BasePool := (.node gPool3p50_pool50_part_0262
    gPool3p50_pool50_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0265 : BasePool := (.leaf ⟨((337, 7310, -1066),
    (3250, -1105, -6550), (-6634, -170, -3263)), 4, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0266 : BasePool := (.leaf ⟨((2465, -6554, -2378),
    (-6970, -2255, -1010), (170, 2578, -6929)), 4, 6, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0267 : BasePool := (.node gPool3p50_pool50_part_0265
    gPool3p50_pool50_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0268 : BasePool := (.node gPool3p50_pool50_part_0264
    gPool3p50_pool50_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0269 : BasePool := (.node gPool3p50_pool50_part_0261
    gPool3p50_pool50_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0270 : BasePool := (.leaf ⟨((-5423, -1450, 4814), (4930,
    -145, 5510), (-986, 7250, 1073)), 4, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0271 : BasePool := (.leaf ⟨((-895,
    -6250, 3850), (7250, -145, 1450), (-1150, 3950, 6145)), 2, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0272 : BasePool := (.node gPool3p50_pool50_part_0270
    gPool3p50_pool50_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0273 : BasePool := (.leaf ⟨((2805,
    -6120, 3060), (6840, 2421, -1428), (180, 3372, 6579)), 0, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0274 : BasePool := (.leaf ⟨((-1601, 5710,
    4418), (-6082, -3505, 2326), (3890, -3130, 5455)), 2, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0275 : BasePool := (.node gPool3p50_pool50_part_0273
    gPool3p50_pool50_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0276 : BasePool := (.node gPool3p50_pool50_part_0272
    gPool3p50_pool50_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0277 : BasePool := (.leaf ⟨((1729, -7190, -22), (-4522,
    -1105, 5746), (-5590, -1330, -4655)), 2, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0278 : BasePool := (.leaf ⟨((-4625, 5770, 50), (-5626,
    -4495, -1682), (-1282, -1090, 7201)), 2, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0279 : BasePool := (.node gPool3p50_pool50_part_0277
    gPool3p50_pool50_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0280 : BasePool := (.leaf ⟨((3505, 3470, 5510), (-6446,
    2735, 2378), (-922, -5930, 4321)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0281 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (4730,
    -4705, 3190), (2330, 5390, 4495)), 2, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0282 : BasePool := (.node gPool3p50_pool50_part_0280
    gPool3p50_pool50_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0283 : BasePool := (.node gPool3p50_pool50_part_0279
    gPool3p50_pool50_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0284 : BasePool := (.node gPool3p50_pool50_part_0276
    gPool3p50_pool50_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0285 : BasePool := (.node gPool3p50_pool50_part_0269
    gPool3p50_pool50_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0286 : BasePool := (.leaf ⟨((-7395, 0, 0), (0, 6525,
    -3480),
    (0, -3480, -6525)), 0, 0, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0287 : BasePool := (.leaf ⟨((1615, 7174, -782), (6970,
    -1343, 2074), (1870, -1190, -7055)), 1, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0288 : BasePool := (.node gPool3p50_pool50_part_0286
    gPool3p50_pool50_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0289 : BasePool := (.leaf ⟨((6525, 3480, 0), (408, -765,
    -7344), (-3456, 6480, -867)), 0, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0290 : BasePool := (.leaf ⟨((-5345, -4970, -1190),
    (-4130,
    5215, -3230), (3010, -1670, -6545)), 1, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0291 : BasePool := (.node gPool3p50_pool50_part_0289
    gPool3p50_pool50_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0292 : BasePool := (.node gPool3p50_pool50_part_0288
    gPool3p50_pool50_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0293 : BasePool := (.leaf ⟨((-3775, 5150, -3730), (4730,
    -625, -5650), (-4250, -5270, -2975)), 1,
    0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0294 : BasePool := (.leaf ⟨((3905, 6230, 790), (4930,
    -2465,
    -4930), (-3890, 3130, -5455)), 2, 0, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0295 : BasePool := (.node gPool3p50_pool50_part_0293
    gPool3p50_pool50_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0296 : BasePool := (.leaf ⟨((-1995, -2520, 6660), (-2520,
    -6219, -3108), (6660, -3108, 819)), 0, 6,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0297 : BasePool := (.leaf ⟨((-1745, 7030, -1490), (-2410,
    -2017, -6694), (-6770, -1094, 2767)), 1, 6, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0298 : BasePool := (.node gPool3p50_pool50_part_0296
    gPool3p50_pool50_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0299 : BasePool := (.node gPool3p50_pool50_part_0295
    gPool3p50_pool50_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0300 : BasePool := (.node gPool3p50_pool50_part_0292
    gPool3p50_pool50_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0301 : BasePool := (.leaf ⟨((-6655, -2878, 1454), (-2290,
    1871, -6778), (2270, -6550,
    -2575)), 1, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0302 : BasePool := (.leaf ⟨((1825, -7166, -62), (6770,
    1745,
    -2410), (2350, 538, 6991)),
    1, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0303 : BasePool := (.node gPool3p50_pool50_part_0301
    gPool3p50_pool50_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0304 : BasePool := (.leaf ⟨((-4415, 5930, 170), (-4874,
    -3505, -4318), (-3382, -2690,
    6001)), 4, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0305 : BasePool := (.leaf ⟨((4193, -890, 6026), (-1190,
    7055, 1870), (-5974, -2030, 3857)),
    3, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0306 : BasePool := (.node gPool3p50_pool50_part_0304
    gPool3p50_pool50_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0307 : BasePool := (.node gPool3p50_pool50_part_0303
    gPool3p50_pool50_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0308 : BasePool := (.leaf ⟨((3915, -3480, 5220), (6120,
    765,
    -4080), (1380, 6480,
    3285)), 0, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0309 : BasePool := (.leaf ⟨((-4607, 3026, -4930), (1870,
    -5185, -4930), (-5474, -4318,
    2465)), 4, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0310 : BasePool := (.node gPool3p50_pool50_part_0308
    gPool3p50_pool50_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0311 : BasePool := (.leaf ⟨((2421, -1428, 6840), (3372,
    6579, 180), (-6120, 3060,
    2805)), 0, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0312 : BasePool := (.leaf ⟨((2975, 3230, 5950), (2650,
    5425,
    -4270), (-6230, 3850, 1025)),
    2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0313 : BasePool := (.node gPool3p50_pool50_part_0311
    gPool3p50_pool50_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0314 : BasePool := (.node gPool3p50_pool50_part_0310
    gPool3p50_pool50_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0315 : BasePool := (.node gPool3p50_pool50_part_0307
    gPool3p50_pool50_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0316 : BasePool := (.node gPool3p50_pool50_part_0300
    gPool3p50_pool50_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0317 : BasePool := (.node gPool3p50_pool50_part_0285
    gPool3p50_pool50_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0318 : BasePool := (.leaf ⟨((-6785, 1870, -2270), (-2570,
    -6545, 2290), (-1430, 2890, 6655)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0319 : BasePool := (.leaf ⟨((4495, -5510, 2030), (-5710,
    -3505,
    3130), (-1370, -3470, -6385)), 2, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0320 : BasePool := (.node gPool3p50_pool50_part_0318
    gPool3p50_pool50_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0321 : BasePool := (.leaf ⟨((5375, -1850, 4730), (-4270,
    -5375, 2750), (2750, -4730, -4975)), 3, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0322 : BasePool := (.leaf ⟨((2975, -3230, -5950), (-2650,
    5425, -4270), (6230, 3850, 1025)), 3, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0323 : BasePool := (.node gPool3p50_pool50_part_0321
    gPool3p50_pool50_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0324 : BasePool := (.node gPool3p50_pool50_part_0320
    gPool3p50_pool50_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0325 : BasePool := (.leaf ⟨((-2997, 5796,
    3480), (-5220, 435, -5220), (-4296, -4572, 3915)), 0, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0326 : BasePool := (.leaf ⟨((6645, 2700, -1800),
    (3060, -6579, 1428), (-1080, -2028, -7029)), 0, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0327 : BasePool := (.node gPool3p50_pool50_part_0325
    gPool3p50_pool50_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0328 : BasePool := (.leaf ⟨((-1995, 1980,
    6840), (-1980, 6669, -2508), (-6840, -2508, -1269)), 0, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0329 : BasePool := (.leaf ⟨((-3521, 5110,
    -4022), (4922, -895, -5446), (-4250, -5270, -2975)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0330 : BasePool := (.node gPool3p50_pool50_part_0328
    gPool3p50_pool50_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0331 : BasePool := (.node gPool3p50_pool50_part_0327
    gPool3p50_pool50_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0332 : BasePool := (.node gPool3p50_pool50_part_0324
    gPool3p50_pool50_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0333 : BasePool := (.leaf ⟨((1727, -2686, -6670), (3886,
    -5423, 3190), (-6050, -4250, 145)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0334 : BasePool := (.leaf ⟨((1135, -4730, -5570), (2182,
    5599, -4310), (6974, -982, 2255)), 1, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0335 : BasePool := (.node gPool3p50_pool50_part_0333
    gPool3p50_pool50_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0336 : BasePool := (.leaf ⟨((-6305, 3670, 1210), (1430,
    4367, -5794), (-3590, -4706, -4433)), 1, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0337 : BasePool := (.leaf ⟨((-4415, -5930, 170), (4874,
    -3505, 4318), (-3382, 2690, 6001)), 2, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0338 : BasePool := (.node gPool3p50_pool50_part_0336
    gPool3p50_pool50_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0339 : BasePool := (.node gPool3p50_pool50_part_0335
    gPool3p50_pool50_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0340 : BasePool := (.leaf ⟨((-6929, -2378, 1010), (170,
    2465, 6970), (-2578, 6554, -2255)), 2, 4,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0341 : BasePool := (.leaf ⟨((-7199, -518, 1610), (-1610,
    4255, -5830), (-518, -6026, -4255)), 2, 4, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0342 : BasePool := (.node gPool3p50_pool50_part_0340
    gPool3p50_pool50_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0343 : BasePool := (.leaf ⟨((-895, 1946, 7078), (-3430,
    -6415, 1330), (6490, -3122, 1679)), 2, 5,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0344 : BasePool := (.leaf ⟨((-4097, 5930, -1654), (-170,
    -2095, -7090), (-6154, -3890, 1297)), 4, 3, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0345 : BasePool := (.node gPool3p50_pool50_part_0343
    gPool3p50_pool50_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0346 : BasePool := (.node gPool3p50_pool50_part_0342
    gPool3p50_pool50_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0347 : BasePool := (.node gPool3p50_pool50_part_0339
    gPool3p50_pool50_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0348 : BasePool := (.node gPool3p50_pool50_part_0332
    gPool3p50_pool50_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0349 : BasePool := (.leaf ⟨((337, -1066, 7310), (6634,
    3263,
    170), (-3250,
    6550, 1105)), 4, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0350 : BasePool := (.leaf ⟨((-1601, 4418, -5710), (-3890,
    -5455, -3130), (-6082,
    2326, 3505)), 4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0351 : BasePool := (.node gPool3p50_pool50_part_0349
    gPool3p50_pool50_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0352 : BasePool := (.leaf ⟨((-2975, -3394, 5858), (-3230,
    6335, 2030), (-5950,
    -1742, -4031)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0353 : BasePool := (.leaf ⟨((-1105, -7250, -950), (7310,
    -1073, -314), (170, -986,
    7327)), 4, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0354 : BasePool := (.node gPool3p50_pool50_part_0352
    gPool3p50_pool50_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0355 : BasePool := (.node gPool3p50_pool50_part_0351
    gPool3p50_pool50_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0356 : BasePool := (.leaf ⟨((2465, -2378, -6554), (-170,
    6929, -2578),
    (6970, 1010, 2255)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0357 : BasePool := (.leaf ⟨((2805, -3060, 6120), (-3060,
    -6477, -1836), (6120,
    -1836, -3723)), 0, 5, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0358 : BasePool := (.node gPool3p50_pool50_part_0356
    gPool3p50_pool50_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0359 : BasePool := (.leaf ⟨((-6645, 1800, -2700), (-1800,
    3075, 6480),
    (2700, 6480, -2325)), 0, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0360 : BasePool := (.leaf ⟨((765, -3816, -6288), (-6120,
    -3837, 1584),
    (-4080, 5040, -3555)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0361 : BasePool := (.node gPool3p50_pool50_part_0359
    gPool3p50_pool50_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0362 : BasePool := (.node gPool3p50_pool50_part_0358
    gPool3p50_pool50_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0363 : BasePool := (.node gPool3p50_pool50_part_0355
    gPool3p50_pool50_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0364 : BasePool := (.leaf ⟨((-1601, 4418, 5710),
    (-3890, -5455, 3130), (6082, -2326, 3505)), 3, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0365 : BasePool := (.leaf ⟨((-4625, 50, 5770), (-1282,
    7201, -1090), (-5626, -1682, -4495)), 3, 4, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0366 : BasePool := (.node gPool3p50_pool50_part_0364
    gPool3p50_pool50_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0367 : BasePool := (.leaf ⟨((3505, 5510, 3470),
    (922, -4321, 5930), (6446, -2378, -2735)), 4, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0368 : BasePool := (.leaf ⟨((4193, 6026, -890), (-5974,
    3857, -2030), (-1190, 1870, 7055)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0369 : BasePool := (.node gPool3p50_pool50_part_0367
    gPool3p50_pool50_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0370 : BasePool := (.node gPool3p50_pool50_part_0366
    gPool3p50_pool50_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0371 : BasePool := (.leaf ⟨((1615, -782, 7174),
    (1870, -7055, -1190), (6970, 2074, -1343)), 1, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0372 : BasePool := (.leaf ⟨((-3775, -3730, 5150),
    (-4250, -2975, -5270), (4730, -5650, -625)), 1, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0373 : BasePool := (.node gPool3p50_pool50_part_0371
    gPool3p50_pool50_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0374 : BasePool := (.leaf ⟨((3905, 790,
    6230), (-3890, -5455, 3130), (4930, -4930, -2465)), 3, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0375 : BasePool := (.leaf ⟨((-6655, 1454,
    -2878), (2270, -2575, -6550), (-2290, -6778, 1871)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0376 : BasePool := (.node gPool3p50_pool50_part_0374
    gPool3p50_pool50_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0377 : BasePool := (.node gPool3p50_pool50_part_0373
    gPool3p50_pool50_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0378 : BasePool := (.node gPool3p50_pool50_part_0370
    gPool3p50_pool50_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0379 : BasePool := (.node gPool3p50_pool50_part_0363
    gPool3p50_pool50_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0380 : BasePool := (.node gPool3p50_pool50_part_0348
    gPool3p50_pool50_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0381 : BasePool := (.node gPool3p50_pool50_part_0317
    gPool3p50_pool50_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0382 : BasePool := (.leaf ⟨((-4415, 170, 5930), (3382,
    -6001, 2690), (4874, 4318, 3505)), 4,
    4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0383 : BasePool := (.leaf ⟨((-5133, 1044, -5220), (5220,
    -435, -5220), (-1044, -7308, -435)), 0, 4,
    16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0384 : BasePool := (.node gPool3p50_pool50_part_0382
    gPool3p50_pool50_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0385 : BasePool := (.leaf ⟨((3213, -5100, -4284), (3060,
    5355, -4080), (5916, 0, 4437)), 0, 3, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0386 : BasePool := (.leaf ⟨((-6815, -406, -2842), (-2030,
    -4495, 5510), (-2030, 5858, 4031)), 4, 6, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0387 : BasePool := (.node gPool3p50_pool50_part_0385
    gPool3p50_pool50_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0388 : BasePool := (.node gPool3p50_pool50_part_0384
    gPool3p50_pool50_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0389 : BasePool := (.leaf ⟨((-3103, 1450, 6554), (-6670,
    145, -3190), (-754, -7250, 1247)),
    3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0390 : BasePool := (.leaf ⟨((-6545, 2890, -1870), (2890,
    2431, -6358), (-1870, -6358, -3281)), 2,
    6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0391 : BasePool := (.node gPool3p50_pool50_part_0389
    gPool3p50_pool50_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0392 : BasePool := (.leaf ⟨((5423, -4250, -2686), (986,
    -2975, 6698), (-4930, -5270, -1615)),
    3, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0393 : BasePool := (.leaf ⟨((-7327, 986, -170), (-170,
    -2465, -6970), (-986, -6902, 2465)), 2, 4,
    0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0394 : BasePool := (.node gPool3p50_pool50_part_0392
    gPool3p50_pool50_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0395 : BasePool := (.node gPool3p50_pool50_part_0391
    gPool3p50_pool50_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0396 : BasePool := (.node gPool3p50_pool50_part_0388
    gPool3p50_pool50_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0397 : BasePool := (.leaf ⟨((545, -2410, -6970), (-7090,
    -2095, 170), (-2030,
    6670, -2465)), 1, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0398 : BasePool := (.leaf ⟨((-2255, 6970, 1010), (1870,
    1615, -6970), (-6790, -1870,
    -2255)), 2, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0399 : BasePool := (.node gPool3p50_pool50_part_0397
    gPool3p50_pool50_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0400 : BasePool := (.leaf ⟨((6815, 2870, 70), (-2030,
    4945,
    -5110), (-2030, 4690,
    5345)), 2, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0401 : BasePool := (.leaf ⟨((-2255, 1010, 6970), (-6790,
    -2255, -1870), (1870, -6970,
    1615)), 3, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0402 : BasePool := (.node gPool3p50_pool50_part_0400
    gPool3p50_pool50_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0403 : BasePool := (.node gPool3p50_pool50_part_0399
    gPool3p50_pool50_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0404 : BasePool := (.leaf ⟨((1745, -1490, -7030), (-5990,
    3695, -2270),
    (3970, 6230, -335)), 3, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0405 : BasePool := (.leaf ⟨((-4705, -4730, 3190), (1870,
    -5185, -4930),
    (5390, -2330, 4495)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0406 : BasePool := (.node gPool3p50_pool50_part_0404
    gPool3p50_pool50_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0407 : BasePool := (.leaf ⟨((-2325, 2700, 6480), (-2700,
    -6645,
    1800), (6480, -1800, 3075)), 0, 0, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0408 : BasePool := (.leaf ⟨((-5665, 470, 4730), (-1870,
    6545, -2890),
    (-4370, -3410, -4895)), 1, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0409 : BasePool := (.node gPool3p50_pool50_part_0407
    gPool3p50_pool50_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0410 : BasePool := (.node gPool3p50_pool50_part_0406
    gPool3p50_pool50_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0411 : BasePool := (.node gPool3p50_pool50_part_0403
    gPool3p50_pool50_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0412 : BasePool := (.node gPool3p50_pool50_part_0396
    gPool3p50_pool50_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0413 : BasePool := (.leaf ⟨((-5825, -2270,
    -3950), (-4550, 2575, 5230), (-230, 6550, -3425)), 1, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0414 : BasePool := (.leaf ⟨((-5825, 2270,
    -3950), (4550, 2575, -5230), (-230, -6550, -3425)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0415 : BasePool := (.node gPool3p50_pool50_part_0413
    gPool3p50_pool50_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0416 : BasePool := (.leaf ⟨((6895,
    350, -2650), (-2650, 1855, -6650), (350, 7150, 1855)), 4, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0417 : BasePool := (.leaf ⟨((-3789, 6348,
    -180), (5748, 3339, -3240), (-2700, -1800, -6645)), 0, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0418 : BasePool := (.node gPool3p50_pool50_part_0416
    gPool3p50_pool50_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0419 : BasePool := (.node gPool3p50_pool50_part_0415
    gPool3p50_pool50_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0420 : BasePool := (.leaf ⟨((-3915, -3480, 5220), (-5592,
    4725, -1044), (-2844, -4500, -5133)), 0, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0421 : BasePool := (.leaf ⟨((-5643, -3276, -3480), (180,
    5235, -5220), (4776, -4068, -3915)), 0, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0422 : BasePool := (.node gPool3p50_pool50_part_0420
    gPool3p50_pool50_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0423 : BasePool := (.leaf ⟨((-7155, -1836, 348), (-1260,
    3723, -6264), (1380, -6120, -3915)), 0, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0424 : BasePool := (.leaf ⟨((2805, 1224, -6732), (3960,
    5643, 2676), (5580, -4620, 1485)), 0, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0425 : BasePool := (.node gPool3p50_pool50_part_0423
    gPool3p50_pool50_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0426 : BasePool := (.node gPool3p50_pool50_part_0422
    gPool3p50_pool50_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0427 : BasePool := (.node gPool3p50_pool50_part_0419
    gPool3p50_pool50_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0428 : BasePool := (.leaf ⟨((-5615, 2630, -4030), (4130,
    -545, -6110), (-2470, -6890, -1055)), 4,
    0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0429 : BasePool := (.leaf ⟨((6435, 1080, 3480), (1224,
    -7293, 0), (3432, 576, -6525)), 0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0430 : BasePool := (.node gPool3p50_pool50_part_0428
    gPool3p50_pool50_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0431 : BasePool := (.leaf ⟨((-5661, -4080, -2448), (240,
    3555, -6480), (4752, -5040, -2589)), 0, 2, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0432 : BasePool := (.leaf ⟨((4275, 4500, -4020), (5004,
    -5397, -720), (-3372, -2304, -6165)), 0, 4, 10,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0433 : BasePool := (.node gPool3p50_pool50_part_0431
    gPool3p50_pool50_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0434 : BasePool := (.node gPool3p50_pool50_part_0430
    gPool3p50_pool50_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0435 : BasePool := (.leaf ⟨((3573, -5964, -2520), (-4620,
    -4365, 3780), (-4536, -252,
    -5835)), 0, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0436 : BasePool := (.leaf ⟨((-3915, 5592, -2844), (3480,
    4725, 4500), (5220, 1044,
    -5133)), 0, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0437 : BasePool := (.node gPool3p50_pool50_part_0435
    gPool3p50_pool50_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0438 : BasePool := (.leaf ⟨((3285, 1728, -6396), (-6480,
    2325, -2700), (1380,
    6804, 2547)), 0, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0439 : BasePool := (.leaf ⟨((-1995, 4284, 5688), (6660,
    3213, -84), (-2520, 5100,
    -4725)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0440 : BasePool := (.node gPool3p50_pool50_part_0438
    gPool3p50_pool50_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0441 : BasePool := (.node gPool3p50_pool50_part_0437
    gPool3p50_pool50_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0442 : BasePool := (.node gPool3p50_pool50_part_0434
    gPool3p50_pool50_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0443 : BasePool := (.node gPool3p50_pool50_part_0427
    gPool3p50_pool50_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0444 : BasePool := (.node gPool3p50_pool50_part_0412
    gPool3p50_pool50_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0445 : BasePool := (.leaf ⟨((-7155, 1860, -180),
    (1380, 4779, -5472), (-1260, -5328, -4971)), 0, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0446 : BasePool := (.leaf ⟨((-3915, -2844, 5592),
    (-5220, 5133, -1044), (-3480, -4500, -4725)), 0, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0447 : BasePool := (.node gPool3p50_pool50_part_0445
    gPool3p50_pool50_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0448 : BasePool := (.leaf ⟨((1245, 504,
    -7272), (3960, 6147, 1104), (6120, -4080, 765)), 0, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0449 : BasePool := (.leaf ⟨((5397, -5004, -720),
    (-4500, -4275, -4020), (2304, 3372, -6165)), 0, 1, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0450 : BasePool := (.node gPool3p50_pool50_part_0448
    gPool3p50_pool50_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0451 : BasePool := (.node gPool3p50_pool50_part_0447
    gPool3p50_pool50_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0452 : BasePool := (.leaf ⟨((4725,
    -4500, 3480), (-5076, -1293, 5220), (-2568, -5724, -3915)), 0, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0453 : BasePool := (.leaf ⟨((-2595,
    6840, -1080), (6264, 1827, -3480), (-2952, -2136, -6435)), 0, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0454 : BasePool := (.node gPool3p50_pool50_part_0452
    gPool3p50_pool50_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0455 : BasePool := (.leaf ⟨((-3339, 6348, 1800), (-5748,
    -3789, 2700), (3240, -180, 6645)), 0, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0456 : BasePool := (.leaf ⟨((5397, -720, -5004), (-2304,
    6165, -3372), (4500, 4020, 4275)), 0, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0457 : BasePool := (.node gPool3p50_pool50_part_0455
    gPool3p50_pool50_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0458 : BasePool := (.node gPool3p50_pool50_part_0454
    gPool3p50_pool50_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0459 : BasePool := (.node gPool3p50_pool50_part_0451
    gPool3p50_pool50_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0460 : BasePool := (.leaf ⟨((387, -2400, -6984), (2784,
    6525, -2088), (6840, -2520, 1245)), 0, 2,
    7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0461 : BasePool := (.leaf ⟨((-1941, 6480, -2988), (5760,
    -405, -4620), (-4212, -3540, -4941)), 0, 2, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0462 : BasePool := (.node gPool3p50_pool50_part_0460
    gPool3p50_pool50_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0463 : BasePool := (.leaf ⟨((-5427, -2700, 4236), (3564,
    2325, 6048), (-3540, 6480, -405)), 0, 3, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0464 : BasePool := (.leaf ⟨((693, -6840, -2724), (1224,
    2805, -6732), (7260, 180, 1395)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0465 : BasePool := (.node gPool3p50_pool50_part_0463
    gPool3p50_pool50_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0466 : BasePool := (.node gPool3p50_pool50_part_0462
    gPool3p50_pool50_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0467 : BasePool := (.leaf ⟨((2421, -1428, -6840), (3372,
    6579, -180), (6120, -3060, 2805)), 0, 4,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0468 : BasePool := (.leaf ⟨((6645, -2700, 1800), (-3060,
    -6579, 1428), (1080, -2028, -7029)), 0, 5, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0469 : BasePool := (.node gPool3p50_pool50_part_0467
    gPool3p50_pool50_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0470 : BasePool := (.leaf ⟨((1485, 684, -7212), (5580,
    4587,
    1584), (4620, -5760, 405)), 0, 6, 6,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0471 : BasePool := (.leaf ⟨((1035, -7308, -456), (-180,
    435,
    -7380), (7320, 1044, -117)), 0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0472 : BasePool := (.node gPool3p50_pool50_part_0470
    gPool3p50_pool50_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0473 : BasePool := (.node gPool3p50_pool50_part_0469
    gPool3p50_pool50_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0474 : BasePool := (.node gPool3p50_pool50_part_0466
    gPool3p50_pool50_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0475 : BasePool := (.node gPool3p50_pool50_part_0459
    gPool3p50_pool50_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0476 : BasePool := (.leaf ⟨((6165, -720, 4020), (-2592,
    -6315, 2844), (3156, -3780,
    -5517)), 0, 2, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0477 : BasePool := (.leaf ⟨((-6315, -2844, 2592), (-3780,
    5517, -3156), (-720, -4020,
    -6165)), 0, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0478 : BasePool := (.node gPool3p50_pool50_part_0476
    gPool3p50_pool50_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0479 : BasePool := (.leaf ⟨((1265, -4030, -6070), (-2,
    -6161, 4090), (-7286, -698,
    -1055)), 1, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0480 : BasePool := (.leaf ⟨((7313, 134, -1090), (-1034,
    3313, -6530), (370, 6610, 3295)),
    1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0481 : BasePool := (.node gPool3p50_pool50_part_0479
    gPool3p50_pool50_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0482 : BasePool := (.node gPool3p50_pool50_part_0478
    gPool3p50_pool50_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0483 : BasePool := (.leaf ⟨((-3631, 2042, 6110), (6070,
    -1265, 4030), (2158, 6994,
    -1055)), 1, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0484 : BasePool := (.leaf ⟨((-6001, 782, 4250), (3890,
    4145,
    4730), (-1882, 6074, -3775)),
    1, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0485 : BasePool := (.node gPool3p50_pool50_part_0483
    gPool3p50_pool50_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0486 : BasePool := (.leaf ⟨((-3905, 4510, -4370), (5822,
    671, -4510), (-2354, -5822,
    -3905)), 1, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0487 : BasePool := (.leaf ⟨((-4927, 4814, 2690), (-4286,
    -1073, -5930), (-3470, -5510,
    3505)), 1, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0488 : BasePool := (.node gPool3p50_pool50_part_0486
    gPool3p50_pool50_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0489 : BasePool := (.node gPool3p50_pool50_part_0485
    gPool3p50_pool50_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0490 : BasePool := (.node gPool3p50_pool50_part_0482
    gPool3p50_pool50_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0491 : BasePool := (.leaf ⟨((7295, -1090, 530), (898,
    2689,
    -6830),
    (814, 6802, 2785)), 1, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0492 : BasePool := (.leaf ⟨((7313, -1090, 134), (-370,
    -3295, -6610), (1034,
    6530, -3313)), 1, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0493 : BasePool := (.node gPool3p50_pool50_part_0491
    gPool3p50_pool50_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0494 : BasePool := (.leaf ⟨((-6001, 4250, 782), (1882,
    3775,
    -6074), (-3890,
    -4730, -4145)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0495 : BasePool := (.leaf ⟨((-3905, -4370, 4510), (2354,
    3905, 5822), (-5822, 4510,
    -671)), 1, 2, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0496 : BasePool := (.node gPool3p50_pool50_part_0494
    gPool3p50_pool50_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0497 : BasePool := (.node gPool3p50_pool50_part_0493
    gPool3p50_pool50_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0498 : BasePool := (.leaf ⟨((-3631, 6110, 2042), (-2158,
    1055, -6994),
    (-6070, -4030, 1265)), 1, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0499 : BasePool := (.leaf ⟨((1135, -4730, -5570), (7306,
    625, 958), (-142,
    -5650, 4769)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0500 : BasePool := (.node gPool3p50_pool50_part_0498
    gPool3p50_pool50_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0501 : BasePool := (.leaf ⟨((3841, -5150, -3662), (6238,
    3775, 1234),
    (1010, -3730, 6305)), 1, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0502 : BasePool := (.leaf ⟨((-4927, 2690, 4814), (3470,
    -3505, 5510), (4286,
    5930, 1073)), 1, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0503 : BasePool := (.node gPool3p50_pool50_part_0501
    gPool3p50_pool50_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0504 : BasePool := (.node gPool3p50_pool50_part_0500
    gPool3p50_pool50_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0505 : BasePool := (.node gPool3p50_pool50_part_0497
    gPool3p50_pool50_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0506 : BasePool := (.node gPool3p50_pool50_part_0490
    gPool3p50_pool50_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0507 : BasePool := (.node gPool3p50_pool50_part_0475
    gPool3p50_pool50_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0508 : BasePool := (.node gPool3p50_pool50_part_0444
    gPool3p50_pool50_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0509 : BasePool := (.node gPool3p50_pool50_part_0381
    gPool3p50_pool50_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p50_pool50_part_0510 : BasePool := (.node gPool3p50_pool50_part_0254
    gPool3p50_pool50_part_0509)

/-- Generated certificate root. -/
noncomputable def pool50 : BasePool := gPool3p50_pool50_part_0510

theorem pool50_ok : poolValid 17 29 dirs17 dirs29 pool50 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
